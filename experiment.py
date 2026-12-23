#!/usr/bin/env python3
"""
Discrete-event adversarial comparison:
  CentralLock / StaticEscrow / NaiveTransfer / ConservationFieldV1 / ConservationFieldV2

Pure standard library. Run with:  python3 -I experiment.py

Honesty notes (model assumptions, all of them favour the CentralLock baseline):
  * CentralLock leader commit is modelled as "1 RTT to leader + oracle quorum check"; the
    real Raft replication round trip (another RTT) and its AppendEntries bytes are NOT
    modelled. Leader is node 0, which is the hotspot in S1(first half)/S4(first half)/S5.
  * Leader capacity is unlimited; no queueing anywhere.
  * Local decisions are 0 ms: CPU time and WAL fsync latency are NOT modelled for any mechanism.
  * Packet size = 28 B (IPv4 + UDP header) + compact JSON payload. Every packet emitted by a
    protocol (status, pulse, transfer, request, response, heartbeat, heartbeat-ack, retries) is
    counted, including those later dropped by the network. Network-created duplicates are
    counted separately as wire bytes.
  * NaiveTransfer uses the same safe cumulative transport as ConservationField (so the comparison
    isolates the control law), and moves only half of the observed gap (charitable to it).
"""
import heapq
import json
import math
import random
import sys
from dataclasses import dataclass, field
import time
from collections import defaultdict

HDR = 28
GOSSIP = 0.05        # status period (Naive and CF)
STALE = 1.0          # CF ignores peers not heard from for this long
GAMMA = 0.4          # CF damping coefficient
DEADBAND = 0.2       # CF sender hysteresis
LAM_FLOOR = 1.0      # req/s floor for runway computation
TAU = 0.5            # demand-rate EWMA time constant (s)
LOW_RUNWAY = 0.25    # CF low-water pulse threshold (s of runway)
PULSE_INT = 0.025    # CF pulse rate limit (s)
PP_WIN = 1.0         # ping-pong window (s)
HB_INT = 0.1         # CentralLock leader heartbeat
DRAIN = 3.0          # after demand ends: freeze new transfers, keep gossiping, then audit
CRASH_FALLBACK = 2.0


WIRE_KEYS = frozenset('t f e q s r a c p aq g dq'.split())


def audit_wire(m):
    if (not WIRE_KEYS.issuperset(m) or type(m['t']) is not str or m['t'] not in ('ST', 'PL')
            or any(type(v) is not int for k, v in m.items() if k not in ('t', 'g'))
            or ('g' in m and (type(m['g']) is not list or len(m['g']) != 5
                              or any(type(v) is not int for v in m['g'])))):
        raise AssertionError('invalid V2 payload: %r' % m)


def psize(m):
    return HDR + len(json.dumps(m, separators=(',', ':')))


def pct(xs, p):
    if not xs:
        return float('nan')
    s = sorted(xs)
    return s[max(0, math.ceil(p * len(s)) - 1)]


# ----------------------------------------------------------------------------- simulator core
class Sim:
    def __init__(self, sc, mech_name, seed, nowal=False):
        self.sc, self.N, self.Q, self.seed, self.nowal = sc, sc['N'], sc['Q'], seed, nowal
        self.now = 0.0
        clocks = sc.get('clocks', [(0.0, 1.0)] * self.N)
        self.clock_offset, self.clock_rate = zip(*clocks)
        self.v2 = mech_name == 'ConservationFieldV2'
        self.trace = None
        self.emissions = None
        self.replaying = False
        self.rate_sample = None
        self.blocked_start = self.blocked_end = 0
        self.transfers = []
        self.wire_checked = self.drain_bytes = self.peak_blocked = 0
        self.crash_consumed = self.crash_balance = None
        self.regressions = set()
        self.q = []
        self.seq = 0
        self.rng = random.Random(seed * 7919 + 17)
        self.down = [False] * self.N
        self.sold = 0
        self.sold_by = [0] * self.N
        self.last_commit_t = 0.0
        self.over = 0
        self.nviol = 0
        self.viol_first = []
        self.recs = []
        self.pending_arr = {}
        self.bytes = 0
        self.wire_bytes = 0
        self.pkts = 0
        self.maxpkt = 0
        self.by_type = defaultdict(int)
        self.max_by_type = defaultdict(int)
        self.xfer_units = 0
        self.xfers = 0
        self.pingpong = 0
        self.last_x = {}
        self.frozen = False
        cr = sc.get('crash')
        self.crash_node = cr[0] if cr else None
        self.crash_armed = None
        self.crash_mode = None
        self.crashed_at = self.restart_at = self.recovered_at = None
        self.mech = MECHS[mech_name](self)

    def proper(self, i):
        return self.clock_offset[i] + self.clock_rate[i] * self.now

    def schedule(self, i, delay, fn):
        self.at(self.now + delay / self.clock_rate[i], fn, i)

    def record(self, event, *args):
        if self.trace is not None:
            self.trace.append((event, args))

    def wake(self, i):
        if not self.down[i]:
            self.record('wake' if not self.frozen else 'drain', i)
            if self.frozen:
                self.mech.drain(i)
            else:
                self.mech.wake(i)
        self.schedule(i, V2_WAKE, self.wake)

    def at(self, t, fn, *a):
        self.seq += 1
        heapq.heappush(self.q, (t, self.seq, fn, a))

    def blocked(self, i, j, t):
        p = self.sc.get('partition')
        return bool(p and p(t, i, j))

    def send(self, src, dst, msg):
        if self.down[src]:
            return
        if self.v2:
            audit_wire(msg)
            self.wire_checked += 1
            if self.emissions is not None:
                self.emissions.append((src, dst, msg))
        if self.replaying:
            return
        sz = psize(msg)
        t = msg['t']
        self.bytes += sz
        self.wire_bytes += sz
        if self.now >= self.sc['dur']:
            self.drain_bytes += sz
        self.pkts += 1
        if sz > self.maxpkt:
            self.maxpkt = sz
        self.by_type[t] += sz
        if sz > self.max_by_type[t]:
            self.max_by_type[t] = sz
        if self.blocked(src, dst, self.now):
            return
        sc, rng = self.sc, self.rng
        copies = 1
        if sc['dup'] and rng.random() < sc['dup']:
            copies = 2
            self.wire_bytes += sz
            if self.now >= sc['dur']:
                self.drain_bytes += sz
        lm = sc['latmult'](self.now)
        for _ in range(copies):
            if rng.random() < sc['loss']:
                continue
            d = sc['owd'] * lm * (1 + rng.uniform(-sc['jit'], sc['jit']))
            if sc['reorder'] and rng.random() < sc['reorder']:
                d += rng.uniform(0, 3 * sc['owd'] * lm)
            self.at(self.now + d, self._deliver, src, dst, msg)

    def _deliver(self, src, dst, msg):
        if self.down[dst] or self.blocked(src, dst, self.now):
            return
        incoming = (self.crash_armed == dst and self.sc.get('importer')
                    and msg['s'] > self.mech.recv[dst][src])
        if incoming and self.mech.consumed[dst] > 1.8 * self.mech.init[dst]:
            self.mech.credit(dst, src, msg['s'])
            self.crash_mode = 'importer after recv before ack'
            self.crash(dst)
            return
        self.record('on_msg', dst, src, msg)
        self.mech.on_msg(dst, src, msg)

    def remaining(self):
        return self.Q - self.sold

    def violate(self, what):
        self.nviol += 1
        if len(self.viol_first) < 3:
            self.viol_first.append('t=%.3f %s' % (self.now, what))

    def commit(self, node):
        self.sold += 1
        self.sold_by[node] += 1
        self.last_commit_t = self.now
        if self.sold > self.Q:
            self.over += 1
            self.violate('OVERSELL sold=%d > Q=%d' % (self.sold, self.Q))

    def note_transfer(self, i, j, amt):
        self.transfers.append((i, j, amt))
        if self.blocked(i, j, self.now):
            self.peak_blocked = max(self.peak_blocked, self.mech.sent[i][j] - self.mech.recv[j][i])
        self.xfers += 1
        self.xfer_units += amt
        lt = self.last_x.get((j, i))
        if lt is not None and self.now - lt < PP_WIN:
            self.pingpong += 1
        self.last_x[(i, j)] = self.now

    def arrive(self, rid, node):
        self.record('arrive', rid, node)
        self.pending_arr[rid] = (self.now, node, self.remaining())
        if self.down[node]:
            self.decide(rid, False)
            return
        self.mech.request(node, rid)

    def decide(self, rid, ok):
        t0, node, rem0 = self.pending_arr.pop(rid)
        false = (not ok) and self.remaining() >= 1
        self.recs.append((t0, node, ok, self.now - t0, false, rem0))

    # crash handling
    def arm_crash(self):
        if self.mech.TRANSFERS:
            self.crash_armed = self.crash_node
            self.at(self.now + CRASH_FALLBACK, self.crash_fallback)
        else:
            self.crash_mode = 'scheduled'
            self.crash(self.crash_node)

    def crash_fallback(self):
        if self.crashed_at is None:
            self.crash_mode = 'fallback(no transfer)'
            self.crash(self.crash_node)

    def crash(self, node):
        if self.crashed_at is not None:
            return
        self.crash_armed = None
        self.down[node] = True
        self.crashed_at = self.now
        if isinstance(self.mech, LedgerBase):
            self.crash_consumed = self.mech.consumed[node]
        self.mech.on_crash(node)
        if isinstance(self.mech, LedgerBase):
            self.crash_balance = self.mech.avail(node)
        self.at(self.now + self.sc['crash'][2], self.restart, node)

    def restart(self, node):
        self.down[node] = False
        self.restart_at = self.now
        self.mech.on_restart(node)

    def freeze(self):
        self.frozen = True

    def observe_recovery(self, i):
        if (self.restart_at is not None and self.recovered_at is None and i == self.crash_node
                and self.mech.caught_up(i)):
            self.recovered_at = self.now

    def observe_link(self, start):
        if isinstance(self.mech, LedgerBase):
            mass = self.mech.sent[0][1] - self.mech.recv[1][0]
            if start:
                self.blocked_start = mass
                self.peak_blocked = max(self.peak_blocked, mass)
            else:
                self.blocked_end = mass
        if start and isinstance(self.mech, ConservationFieldV1):
            self.rate_sample = [self.mech.rate(i) for i in range(self.N)]

    def run(self, reqs):
        for rid, (t, node) in enumerate(reqs):
            self.at(t, self.arrive, rid, node)
        self.mech.start()
        if self.sc.get('crash'):
            self.at(self.sc['crash'][1], self.arm_crash)
        if self.sc.get('part_win'):
            lo, hi = self.sc['part_win']
            self.at(lo, self.observe_link, True)
            self.at(hi, self.observe_link, False)
        self.at(self.sc['dur'], self.freeze)
        self.advance(self.sc['dur'] + DRAIN)
        self.final = self.mech.final_check()

    def advance(self, t_end):
        while self.q and self.q[0][0] <= t_end:
            t, _, fn, a = heapq.heappop(self.q)
            self.now = t
            fn(*a)
        self.now = t_end


# ----------------------------------------------------------------------------- CentralLock
class CentralLock:
    TRANSFERS = False

    def __init__(self, sim):
        self.sim = sim
        self.N = sim.N
        self.leader = 0
        self.stock = sim.Q
        self.decided = {}
        self.pending = {}
        self.srtt = [None] * self.N
        self.client_fail = set()

    def start(self):
        self.sim.at(0.0, self.hb)

    def quorum(self):
        s, L = self.sim, self.leader
        if s.down[L]:
            return False
        reach = 1 + sum(1 for j in range(self.N)
                        if j != L and not s.down[j]
                        and not s.blocked(L, j, s.now) and not s.blocked(j, L, s.now))
        return reach >= self.N // 2 + 1

    def leader_decide(self, rid, node):
        if rid in self.decided:
            return self.decided[rid]
        ok = self.quorum() and self.stock >= 1
        if ok:
            self.stock -= 1
            self.sim.commit(node)
            self.check()
        self.decided[rid] = ok
        return ok

    def request(self, i, rid):
        if i == self.leader:
            self.sim.decide(rid, self.leader_decide(rid, i))
            return
        self.pending[rid] = [i, 0, 0.0]
        self._send_req(rid)

    def rto(self, i):
        base = 2 * self.sim.sc['owd']
        s = self.srtt[i]
        return 3 * base if s is None else max(2 * base, 2.5 * s)

    def _send_req(self, rid):
        p = self.pending[rid]
        i = p[0]
        p[1] += 1
        p[2] = self.sim.now
        self.sim.send(i, self.leader, {'t': 'REQ', 'f': i, 'rid': rid, 'n': 1})
        self.sim.at(self.sim.now + self.rto(i) * (2 ** (p[1] - 1)), self._timeout, rid, p[1])

    def _timeout(self, rid, att):
        p = self.pending.get(rid)
        if p is None or p[1] != att:
            return
        if p[1] >= 3:
            del self.pending[rid]
            self.client_fail.add(rid)
            self.sim.decide(rid, False)
            return
        self._send_req(rid)

    def on_msg(self, i, j, m):
        t = m['t']
        if t == 'REQ':
            ok = self.leader_decide(m['rid'], m['f'])
            self.sim.send(i, j, {'t': 'RESP', 'rid': m['rid'], 'ok': int(ok)})
        elif t == 'RESP':
            p = self.pending.pop(m['rid'], None)
            if p is not None:
                if p[1] == 1:  # Karn: only unambiguous samples
                    smp = self.sim.now - p[2]
                    self.srtt[i] = smp if self.srtt[i] is None else 0.875 * self.srtt[i] + 0.125 * smp
                self.sim.decide(m['rid'], bool(m['ok']))
        elif t == 'HB':
            self.sim.send(i, j, {'t': 'HBA', 'term': 1, 'f': i, 'm': m['c']})

    def hb(self):
        s, L = self.sim, self.leader
        if not s.down[L]:
            for j in range(self.N):
                if j != L:
                    s.send(L, j, {'t': 'HB', 'term': 1, 'c': self.sim.Q - self.stock})
        s.at(s.now + HB_INT, self.hb)

    def on_crash(self, node):
        for rid, p in list(self.pending.items()):
            if p[0] == node:
                del self.pending[rid]
                self.client_fail.add(rid)
                self.sim.decide(rid, False)

    def on_restart(self, node):
        self.sim.recovered_at = self.sim.now

    def check(self):
        if self.stock < 0 or self.stock + self.sim.sold != self.sim.Q:
            self.sim.violate('central stock mismatch')

    def final_check(self):
        orph = sum(1 for rid in self.client_fail if self.decided.get(rid))
        return {'leak': self.stock + self.sim.sold - self.sim.Q, 'infl': 0, 'orph': orph,
                'ledger_vs_oracle': 0}


# ----------------------------------------------------------------------------- ledger base
class LedgerBase:
    TRANSFERS = False

    def __init__(self, sim):
        N, Q = sim.N, sim.Q
        self.sim, self.N = sim, N
        self.init = [Q // N] * N
        self.init[0] += Q - sum(self.init)
        self.consumed = [0] * N
        self.sent = [[0] * N for _ in range(N)]
        self.recv = [[0] * N for _ in range(N)]
        # Independent observers survive volatile state loss and deliberate WAL corruption.
        self.max_recv = [[0] * N for _ in range(N)]
        self.wal_consumed_hist = [0] * N
        self.wal_sent_hist = [[0] * N for _ in range(N)]
        self.wal = [{'consumed': 0, 'sent': [0] * N, 'epoch': 0} for _ in range(N)]

    def start(self):
        pass

    def avail(self, i):
        return self.init[i] + sum(self.recv[i]) - sum(self.sent[i]) - self.consumed[i]

    def note_demand(self, i):
        pass

    def after_request(self, i):
        pass

    def request(self, i, rid):
        self.note_demand(i)
        s = self.sim
        if self.avail(i) >= 1:
            self.consume(i)
            s.decide(rid, True)
        else:
            s.decide(rid, False)
        self.after_request(i)

    def consume(self, i):
        if self.avail(i) < 1:
            raise AssertionError('consume without local credit')
        value = self.consumed[i] + 1
        self.wal[i]['consumed'] = value
        self.wal_consumed_hist[i] = max(self.wal_consumed_hist[i], value)
        self.consumed[i] = value
        self.sim.commit(i)
        self.check()

    def transfer(self, i, j, amt):
        s = self.sim
        if amt < 1 or self.avail(i) < amt:
            s.violate('transfer gate breached')
            return False
        self.wal[i]['sent'][j] = self.sent[i][j] + amt          # write-ahead, then apply
        self.wal_sent_hist[i][j] = max(self.wal_sent_hist[i][j], self.wal[i]['sent'][j])
        self.sent[i][j] += amt
        s.note_transfer(i, j, amt)
        self.check()
        if s.crash_armed == i and not s.sc.get('importer'):
            s.crash_mode = 'mid-transfer(after WAL, before send)'
            s.crash(i)
            return False
        return True

    def credit(self, i, j, cumulative):
        if cumulative <= self.recv[i][j]:
            return
        self.recv[i][j] = cumulative
        self.max_recv[i][j] = max(self.max_recv[i][j], cumulative)
        self.check()
        s = self.sim
        s.observe_recovery(i)

    def check(self):
        s, nodes = self.sim, range(self.N)
        tot_avail = in_flight = 0
        for i in nodes:
            si, ri, wal = self.sent[i], self.recv[i], self.wal[i]
            if self.consumed[i] != wal['consumed'] or wal['consumed'] < self.wal_consumed_hist[i]:
                s.regressions.add('consumed')
                s.violate('WAL consumed regression at %d' % i)
            if si != wal['sent'] or wal['sent'] != self.wal_sent_hist[i]:
                s.regressions.add('sent')
                s.violate('WAL sent regression at %d' % i)
            spent = self.consumed[i] + sum(si)
            if spent > self.init[i] + sum(self.max_recv[i]):
                s.violate('spend exceeds delivered supply at %d' % i)
            for j in nodes:
                actual = self.sent[j][i]
                if not 0 <= ri[j] <= actual:
                    s.violate('recv[%d][%d]=%d outside [0,%d]' % (i, j, ri[j], actual))
                in_flight += actual - ri[j]
            tot_avail += self.init[i] + sum(ri) - spent
        if tot_avail + in_flight + s.sold != s.Q:
            s.violate('conservation diff %d' % (tot_avail + in_flight + s.sold - s.Q))
        if sum(self.consumed) != s.sold:
            s.violate('ledger consumed %d != oracle sold %d' % (sum(self.consumed), s.sold))

    def on_crash(self, i):
        self.recv[i] = [0] * self.N
        wal = self.wal[i]
        if self.sim.nowal in ('consumed', 'both'):
            wal['consumed'] = 0
        if self.sim.nowal in ('sent', 'both'):
            wal['sent'] = [0] * self.N
        self.consumed[i] = wal['consumed']
        self.sent[i] = list(wal['sent'])
        self.check()

    def caught_up(self, i):
        return all(self.recv[i][x] == self.sent[x][i] for x in range(self.N) if x != i)

    def on_restart(self, i):
        self.wal[i]['epoch'] += 1
        self.check()
        self.sim.observe_recovery(i)

    def final_check(self):
        self.check()
        N = self.N
        infl = sum(self.sent[i][j] - self.recv[j][i] for i in range(N) for j in range(N))
        leak = sum(self.avail(i) for i in range(N)) + self.sim.sold - self.sim.Q
        return {'leak': leak, 'infl': infl, 'orph': 0,
                'ledger_vs_oracle': sum(self.consumed) - self.sim.sold}


class StaticEscrow(LedgerBase):
    pass


class GossipBase(LedgerBase):
    TRANSFERS = True
    WITH_LAM = False

    def __init__(self, sim):
        super().__init__(sim)
        N = self.N
        self.rep_a = [[0] * N for _ in range(N)]
        self.rep_r = [[0] * N for _ in range(N)]
        self.rep_l = [[0.0] * N for _ in range(N)]
        self.rep_t = [[None] * N for _ in range(N)]
        self.rep_k = [[(-1, -1)] * N for _ in range(N)]
        self.seq = [0] * N
        self.est = [0.0] * N
        self.est_t = [0.0] * N
        self.last_pulse = [-1.0] * N

    def start(self):
        rng = random.Random(self.sim.seed * 31 + 7)
        for i in range(self.N):
            self.sim.schedule(i, rng.uniform(0, GOSSIP), self.tick)

    def note_demand(self, i):
        t = self.sim.proper(i)
        self.est[i] = self.est[i] * math.exp(-(t - self.est_t[i]) / TAU) + 1.0 / TAU
        self.est_t[i] = t

    def rate(self, i):
        return self.est[i] * math.exp(-(self.sim.proper(i) - self.est_t[i]) / TAU)

    def mk(self, i, j, typ, a, lam):
        self.seq[i] += 1
        m = {'t': typ, 'f': i, 'e': self.wal[i]['epoch'], 'q': self.seq[i],
             's': self.sent[i][j], 'r': self.recv[i][j], 'a': a}
        if self.WITH_LAM:
            m['l'] = int(lam * 1000)
        return m

    def broadcast(self, i, typ):
        a, lam = self.avail(i), self.rate(i)
        for j in range(self.N):
            if j != i:
                self.sim.send(i, j, self.mk(i, j, typ, a, lam))

    def send_one(self, i, j, typ):
        self.sim.send(i, j, self.mk(i, j, typ, self.avail(i), self.rate(i)))

    def tick(self, i):
        s = self.sim
        if not s.down[i]:
            if not s.frozen:
                self.control(i)
            if not s.down[i]:
                self.broadcast(i, 'ST')
        s.schedule(i, GOSSIP, self.tick)

    def control(self, i):
        pass

    def react(self, i, j, m):
        pass

    def on_msg(self, i, j, m):
        s = self.sim
        self.credit(i, j, m['s'])
        k = (m['e'], m['q'])
        if k > self.rep_k[i][j]:
            self.rep_k[i][j] = k
            self.rep_a[i][j] = m['a']
            self.rep_r[i][j] = m['r']
            self.rep_l[i][j] = m.get('l', 0) / 1000.0
            self.rep_t[i][j] = s.proper(i)
        self.react(i, j, m)

    def on_crash(self, i):
        super().on_crash(i)
        N = self.N
        self.rep_a[i] = [0] * N
        self.rep_r[i] = [0] * N
        self.rep_l[i] = [0.0] * N
        self.rep_t[i] = [None] * N
        self.rep_k[i] = [(-1, -1)] * N
        self.seq[i] = 0
        self.est[i] = 0.0
        self.est_t[i] = self.sim.proper(i)


class NaiveTransfer(GossipBase):
    """On every status from j: if my avail exceeds j's reported avail, ship half the gap.
    No in-flight accounting, no deadband, no damping, no staleness filter."""

    def react(self, i, j, m):
        s = self.sim
        if s.frozen or s.down[i]:
            return
        a = self.avail(i)
        aj = self.rep_a[i][j]
        # The receiver can temporarily report a negative balance during recv reconstruction.
        if a > 0 and a - aj >= 2:
            if self.transfer(i, j, min(a, (a - aj) // 2)):
                self.send_one(i, j, 'ST')


class ConservationFieldV1(GossipBase):
    WITH_LAM = True

    def react(self, i, j, m):
        if m['t'] == 'PL' and not self.sim.frozen and not self.sim.down[i]:
            self.control(i)

    def after_request(self, i):
        s = self.sim
        if s.frozen:
            return
        a = self.avail(i)
        lam = max(self.rate(i), LAM_FLOOR)
        if a < lam * LOW_RUNWAY and s.proper(i) - self.last_pulse[i] >= PULSE_INT:
            self.last_pulse[i] = s.proper(i)
            self.broadcast(i, 'PL')

    def control(self, i):
        s, N = self.sim, self.N
        now = s.proper(i)
        a_i = self.avail(i)
        if a_i <= 0:
            return
        lam_i = max(self.rate(i), LAM_FLOOR)
        peers = []
        A, L = a_i, lam_i
        for j in range(N):
            if j == i:
                continue
            t = self.rep_t[i][j]
            if t is None or now - t > STALE:
                continue
            infl = max(0, self.sent[i][j] - self.rep_r[i][j])   # my credits j had not yet seen
            aj = max(0, self.rep_a[i][j]) + infl
            lj = max(self.rep_l[i][j], LAM_FLOOR)
            peers.append((j, aj, lj))
            A += aj
            L += lj
        if not peers:
            return
        req = A / L
        if a_i / lam_i <= req * (1 + DEADBAND):
            return
        surplus = a_i - req * lam_i
        defs = [(req * lj - aj, j, aj, lj) for j, aj, lj in peers if aj < req * lj]
        if not defs:
            return
        D = sum(d[0] for d in defs)
        defs.sort(reverse=True)
        for d, j, aj, lj in defs:
            amt = int(GAMMA * min(surplus * d / D, d))
            if amt < 1 and d >= 1 and surplus >= 1:
                amt = 1
            cap = int((a_i * lj - aj * lam_i) / (lj + lam_i))   # pairwise bound against this snapshot
            amt = min(amt, cap, a_i)
            if amt < 1:
                continue
            if not self.transfer(i, j, amt):
                return
            a_i -= amt
            self.send_one(i, j, 'ST')


V2_WAKE = 0.02
FANOUT = 2
PROBE_GAP = 8
RANGE_EVERY = 8
MAX_OPEN_PROBES = 16  # Bounded per-edge in-flight probe history for current incarnation.
H_M = 96
FRICTION_HORIZON = 8  # flights, independent of probe cadence
FRICTION = 0.25
MEMORY = 6
SMOOTH = 1 - math.exp(-1 / MEMORY)


def ranging(p):
    return p % 2 == 0


@dataclass
class Edge:
    # Only a newer *direct* report replaces this tuple of observations.
    key: tuple = (-1, -1)
    rep_a: int = 0
    rep_r: int = 0
    dq: int = 0
    pulse: int = -1
    last_seen: int = -1
    last_probe: int = -1
    probe: int = 0
    serial: int = 0
    pending_echo: int = 0
    peer_probe: int = 0
    hold: bool = False
    open_after_credit: bool = False
    ranged: bool = False
    retry_window: int = 0
    open_ci: int = 0
    open_step: int = 0
    unacked_step: int = -1
    last_echo: int = -1
    anchor_ci: int = 0
    anchor_cj: int = 0
    anchored: bool = False
    w_bar: float = 1.0
    w_var: float = 0.0
    rtt_ci: float = 0.0
    u_bar: float = 0.0
    v_bar: float = 0.0
    cycle_bar: float = 0.0
    served: tuple = (-1, -1)
    open_probes: dict = field(default_factory=dict)

    def limit(self):
        return 5 * (self.w_bar + 3 * math.sqrt(self.w_var))

    def probe_window(self, n):
        # A piggyback may wait for both a probe interval and a sparse sweep.
        return max(self.limit(), 2 * PROBE_GAP, 2 * n, self.retry_window)

    def expired(self, step, n):
        return step - self.open_step > self.probe_window(n)

    def match_probe(self, aq):
        if not aq:
            return None
        entry = self.open_probes.get(aq)
        if entry is not None:
            return aq, entry[0], entry[1], entry[2]
        if aq == self.probe:
            return aq, self.open_ci, self.open_step, self.open_after_credit
        return None

    def open_probe(self, step, size, epoch, demand):
        self.last_probe = step
        if self.probe:
            if not self.expired(step, size):
                return None
            # A lost echo and a longer flight look identical on the local clock.
            self.ranged = False
            self.retry_window = 2 * math.ceil(self.probe_window(size))
        self.serial += 1
        n = epoch + self.serial
        measure = not self.ranged or self.serial <= 2 or self.serial % RANGE_EVERY == 0
        # Cantor pairing separates incarnations. Even IDs request immediate ranging.
        self.probe = n * (n + 1) + 2 * epoch + int(not measure)
        self.open_ci, self.open_step = demand, step
        self.open_after_credit = self.hold
        self.open_probes[self.probe] = (demand, step, self.hold)
        if len(self.open_probes) > MAX_OPEN_PROBES:
            del self.open_probes[next(iter(self.open_probes))]
        return self.probe

    def mark_credit(self):
        self.hold = True
        self.open_after_credit = False
        if self.open_probes:
            self.open_probes = {p: (ci, st, False) for p, (ci, st, _) in self.open_probes.items()}

    def new_incarnation(self, echo, clear_open=True):
        self.pending_echo = self.peer_probe = 0
        if clear_open:
            self.open_probes.clear()
        # First contact after an outage can arrive during a long backoff.
        # Retry immediately with the extended window unless this is the echo.
        if self.retry_window and not self.match_probe(echo):
            self.probe = 0
            self.last_probe = -1

    def due(self, step, n):
        if self.probe and not self.pending_echo and self.unacked_step < 0 and not self.expired(step, n):
            return False
        # Bootstrap a matched interval as soon as the first range closes.
        return (self.last_probe < 0 or (self.anchored and not self.cycle_bar and not self.probe)
                or step - self.last_probe >= max(PROBE_GAP, self.w_bar))

    def nu_peer(self):
        # Scale the remote cut by the fraction of a cycle covered by a flight.
        return self.v_bar * self.w_bar / self.cycle_bar if self.cycle_bar else 0.0


class ConservationFieldV2(LedgerBase):
    TRANSFERS = True

    def __init__(self, sim):
        super().__init__(sim)
        self.req_cnt = [0] * self.N
        self.last_control = [0] * self.N
        self.pool = [0.0] * self.N
        self.local_step = [0] * self.N
        self.seq = [0] * self.N
        self.edges = [[Edge() for _ in range(self.N)] for _ in range(self.N)]
        self.hint_key = [[(-1, -1)] * self.N for _ in range(self.N)]
        self.hint_a = [[0] * self.N for _ in range(self.N)]
        self.hint_vq = [[0] * self.N for _ in range(self.N)]
        self.hint_cursor = list(range(self.N))
        self.last_pulse = [-1] * self.N
        self.coalesced = self.stalls = self.max_cap = 0

    def start(self):
        rng = random.Random(self.sim.seed * 31 + 7)
        for i in range(self.N):
            self.sim.schedule(i, rng.uniform(0, V2_WAKE), self.sim.wake)

    def note_demand(self, i):
        self.req_cnt[i] += 1

    def on_crash(self, i):
        super().on_crash(i)
        self.last_control[i] = 0
        self.pool[i] = 0.0
        self.seq[i] = self.local_step[i] = 0
        self.edges[i] = [Edge() for _ in range(self.N)]
        self.hint_key[i] = [(-1, -1)] * self.N
        self.hint_a[i] = [0] * self.N
        self.hint_vq[i] = [0] * self.N
        self.last_pulse[i] = -1
        self.hint_cursor[i] = i

    def on_restart(self, i):
        super().on_restart(i)
        # recv is volatile even when the net balance after restart is positive.
        for j in range(self.N):
            if j != i:
                self.emit(i, j, 'PL')

    def emit(self, i, j, typ='ST', allow_ping=False):
        step, edge = self.local_step[i], self.edges[i][j]
        self.seq[i] += 1
        epoch = self.wal[i]['epoch']
        m = dict(t=typ, f=i, e=epoch, q=self.seq[i], s=self.sent[i][j], r=self.recv[i][j],
                 a=self.avail(i), c=self.req_cnt[i])
        if edge.pending_echo:
            m['aq'], edge.pending_echo = edge.pending_echo, 0
        if allow_ping:
            probe = edge.open_probe(step, self.N, epoch, self.req_cnt[i])
            if probe is not None:
                m['p'] = probe
            for _ in range(self.N - 2 if self.N - 1 > FANOUT else 0):
                k = (self.hint_cursor[i] + 1) % self.N
                while k == i or k == j:
                    k = (k + 1) % self.N
                self.hint_cursor[i] = k
                hint = self.edges[i][k]
                if hint.last_seen >= 0:
                    m['g'] = [k, *hint.key, hint.rep_a, round(hint.nu_peer() * 1000)]
                    break
        self.sim.send(i, j, m)

    def close_probe(self, i, edge, matched=None):
        step, ci = self.local_step[i], self.req_cnt[i]
        if matched is None:
            probe_id, open_ci, open_step, open_after_credit = (
                edge.probe, edge.open_ci, edge.open_step, edge.open_after_credit)
        else:
            probe_id, open_ci, open_step, open_after_credit = matched
        if ranging(probe_id):
            flight_ci = ci - open_ci
            w_steps = max(1, step - open_step)
            beta = SMOOTH if edge.ranged else 1.0
            diff = w_steps - edge.w_bar
            edge.w_bar += beta * diff
            edge.w_var = (1 - beta) * (edge.w_var + beta * diff * diff)
            self.pool[i] += SMOOTH * (flight_ci - self.pool[i])
            edge.rtt_ci += beta * (flight_ci - edge.rtt_ci)
            edge.ranged = True
        edge.probe = edge.retry_window = 0
        edge.open_probes.clear()
        if open_after_credit:
            edge.hold = False

    def observe_cut(self, i, edge, cj, echo, pulse):
        step, ci = self.local_step[i], self.req_cnt[i]
        if edge.anchored and cj >= edge.anchor_cj:
            du, dv = ci - edge.anchor_ci, cj - edge.anchor_cj
            # A low-stock pulse can reveal a burst before the next matched echo.
            if pulse and edge.cycle_bar and dv > MEMORY * max(1, edge.v_bar) and dv > 2 * du:
                weight = dv / (dv + MEMORY * edge.v_bar)
            elif echo:
                weight = SMOOTH if edge.cycle_bar else 1.0
            else:
                return
            edge.u_bar += weight * (du - edge.u_bar)
            edge.v_bar += weight * (dv - edge.v_bar)
            edge.cycle_bar += weight * (max(1, step - edge.last_echo) - edge.cycle_bar)
        elif not echo:
            return
        edge.anchored = True
        edge.anchor_ci, edge.anchor_cj, edge.last_echo = ci, cj, step

    def on_msg(self, i, j, m):
        advanced = m['s'] > self.recv[i][j]
        self.credit(i, j, m['s'])
        edge, step = self.edges[i][j], self.local_step[i]
        key = (m['e'], m['q'])
        if advanced:
            edge.mark_credit()
        fresh = key > edge.key
        if fresh:
            was_stale = edge.last_seen >= 0 and step - edge.last_seen > max(self.N, 2 * PROBE_GAP, edge.limit())
            if key[0] != edge.key[0]:
                edge.new_incarnation(m.get('aq'), clear_open=(edge.key[0] >= 0 or key[0] > 0))
                # Pre-reboot pressure is not evidence of demand in this incarnation.
                edge.u_bar = edge.v_bar = edge.cycle_bar = 0.0
                edge.anchored = False
            elif was_stale:
                edge.anchored = False
                if edge.retry_window and not edge.match_probe(m.get('aq')):
                    edge.probe = 0
                    edge.last_probe = -1
                    edge.retry_window = 0
            if m['r'] == self.sent[i][j]:
                edge.unacked_step = -1
            elif m['r'] > edge.rep_r or edge.unacked_step < 0:
                edge.unacked_step = step
            edge.key, edge.rep_a, edge.rep_r, edge.dq = key, m['a'], m['r'], m['c']
            edge.last_seen = step
            if m['t'] == 'PL':
                edge.pulse = step
        if 'g' in m:
            k, e, q, a, vq = m['g']
            if (e, q) > self.hint_key[i][k]:
                self.hint_key[i][k], self.hint_a[i][k], self.hint_vq[i][k] = (e, q), a, vq
        matched = edge.match_probe(m.get('aq')) if m['e'] == edge.key[0] else None
        echo = matched is not None
        pulse = fresh and m['t'] == 'PL'
        if echo:
            self.close_probe(i, edge, matched)
        if echo or pulse:
            self.observe_cut(i, edge, m['c'], echo, pulse)
        p = m.get('p', 0)
        new_probe = m['e'] == edge.key[0] and p > edge.peer_probe
        if new_probe:
            edge.peer_probe = edge.pending_echo = p
        urgent = m['r'] < self.sent[i][j] or m['t'] == 'PL'
        replay = m['a'] < 0 and m['r'] < self.sent[i][j]
        if replay or advanced or (new_probe and ranging(p)) or (urgent and (fresh or new_probe)):
            self.emit(i, j, allow_ping=False)

    def peers(self, i):
        step = self.local_step[i]
        for j, edge in enumerate(self.edges[i]):
            if edge.last_seen < 0 or step - edge.last_seen > max(self.N, 2 * PROBE_GAP, edge.limit()):
                continue
            infl = self.sent[i][j] - edge.rep_r
            yield j, edge, max(0, edge.rep_a + infl), infl, edge.nu_peer()

    def after_request(self, i):
        step = self.local_step[i]
        if self.last_pulse[i] == step:
            return
        a = self.avail(i)
        if a > 0 and a > PROBE_GAP * max(e.rtt_ci for e in self.edges[i]):
            return
        peers = list(self.peers(i))
        if a + sum(p[2] for p in peers) <= 0:
            return
        rich = [(aj, j) for j, _, aj, _, _ in peers if aj > max(0, a)]
        if rich:
            self.last_pulse[i] = step
            for _, j in sorted(rich, reverse=True)[:FANOUT]:
                self.emit(i, j, 'PL')

    def targets(self, i):
        step, row = self.local_step[i], self.edges[i]
        due = [j for j, e in enumerate(row) if j != i and e.due(step, self.N)]
        if len(due) <= FANOUT:
            return due
        # A bounded priority bonus cannot starve a quiet edge during a partition.
        stale = min(due, key=lambda j: (row[j].last_probe - int(row[j].unacked_step >= 0),
                                        row[j].last_seen, (j - i) % self.N))
        due.remove(stale)
        a = self.avail(i)
        low = a <= PROBE_GAP * max(e.rtt_ci for e in row)

        def gradient(j):
            e = row[j]
            # Prefer a direct cut unless inventory is scarce or a probe is overdue.
            if self.hint_key[i][j] > e.key and (low or self.hint_a[i][j] <= 0
                                               or step - e.last_probe > PROBE_GAP):
                stock, demand = self.hint_a[i][j], self.hint_vq[i][j] / 1000
            else:
                stock, demand = e.rep_a + self.sent[i][j] - e.rep_r, e.nu_peer()
            return (stock if low else demand / (1 + max(0, stock)), -e.last_probe)

        return [stale, max(due, key=gradient)]

    def drain(self, i):
        self.local_step[i] += 1
        for j in self.targets(i):
            self.emit(i, j, allow_ping=True)

    def wake(self, i):
        self.local_step[i] += 1
        # Crashing clears all direct snapshots. Retry only missing peers while in debt.
        if self.avail(i) < 0:
            for j, edge in enumerate(self.edges[i]):
                if j != i and edge.last_seen < 0:
                    self.emit(i, j, 'PL', allow_ping=False)
        elapsed = self.local_step[i] - self.last_control[i]
        urgent = any(e.pulse >= self.last_control[i] or (e.last_seen >= 0 and e.rep_a <= 0)
                     for e in self.edges[i])
        targets = self.targets(i)
        if (elapsed < 2 and not urgent) or self.control(i, elapsed, targets):
            for j in targets:
                self.emit(i, j, allow_ping=True)

    def control(self, i, delta_step, targets):
        self.last_control[i] = self.local_step[i]
        a = self.avail(i)
        if a <= 0:
            return True
        step = self.local_step[i]
        peers = list(self.peers(i))
        if not peers:
            return True
        # Forecast consumption since the snapshot (including its one-way flight).
        # Never discount credits the peer has not acknowledged.
        peers = [(j, e, infl + max(0, e.rep_a - (step - e.last_seen + e.w_bar / 2) * nu / e.w_bar)
                  if e.rep_a > 0 else aj, infl, nu) for j, e, aj, infl, nu in peers]
        A = a + sum(p[2] for p in peers)
        nu_i = self.pool[i]
        # Less than one arrival over the estimator memory is indistinguishable from silence.
        if nu_i < SMOOTH:
            nu_i = 0.0
        cuts = [e for _, e, _, _, _ in peers if e.cycle_bar]
        if not cuts:
            return True
        n_rtt = sum(e.u_bar * e.w_bar / e.cycle_bar for e in cuts) / len(cuts) + sum(p[4] for p in peers)
        req = A / max(n_rtt, 1)
        alpha = 1 / (1 + (req / H_M) ** 2)
        candidates = []
        local = sum(e.u_bar / e.cycle_bar for e in cuts) / len(cuts)
        total = local + sum(e.v_bar / e.cycle_bar for e in cuts)
        if not total:
            return True
        prior = (1 - alpha) / (len(cuts) + 1)
        wi = prior + alpha * local / total
        barrier = ((1 - alpha) * math.sqrt(wi * (1 - wi) * A)
                   + alpha * A * wi * FRICTION * req / (req + FRICTION_HORIZON)
                   if all(p[2] > 0 for p in peers) else 0.0)
        # Stock likely to sell here before a transfer arrives is not surplus.
        one_way = round(local * sum(e.w_bar for e in cuts) / (2 * len(cuts)))
        reserve = max(one_way, math.ceil(A * wi + barrier - 0.5))
        free = 1 if a == 1 else max(0, a - reserve)
        if not free:
            return True
        for j, edge, aj, infl, nu_j in peers:
            # A negative snapshot is missing historical receipts from other creditors.
            if edge.rep_a < 0:
                continue
            unacked = step - edge.unacked_step if edge.unacked_step >= 0 else 0
            if infl > 0 and unacked > edge.limit():
                self.stalls += 1
                continue
            if not edge.cycle_bar or (edge.hold and edge.rep_a != 0 and edge.pulse < step - delta_step):
                continue
            avg = (edge.u_bar + edge.v_bar) * 0.5
            u = (1 - alpha) * avg + alpha * edge.u_bar
            v = (1 - alpha) * avg + alpha * edge.v_bar
            if u + v == 0:
                continue
            cap = max(2, math.ceil(2.2 * nu_j + 1))
            self.max_cap = max(self.max_cap, cap)
            room = cap - infl
            if room <= 0:
                continue
            q_star = (a * v - aj * u) / (u + v)
            if q_star <= 0:
                continue
            age = step - edge.open_step if edge.probe and ranging(edge.probe) else 0
            w_eff = max(edge.w_bar, age, unacked)
            gamma = -math.expm1(-delta_step / ((math.e ** (1 - alpha)) * w_eff))
            if a == 1:
                if (aj == 0 and infl == 0 and nu_i < 0.45
                        and edge.v_bar > 0 and edge.v_bar > 2 * edge.u_bar
                        and edge.dq > 0 and (edge.key[0], edge.dq) > edge.served
                        and not any(b >= 1 and nu < nu_i for _, _, b, _, nu in peers)):
                    candidates.append((nu_j, j, 1))
            else:
                wj = prior + alpha * (edge.v_bar / edge.cycle_bar) / total
                deficit = A * wj - aj
                if deficit > 0 and (q_star >= 1 or aj == 0):
                    flow = gamma * min(q_star, deficit)
                    if aj == 0 or deficit >= 1 and req < H_M / 2:
                        flow = max(1, flow)
                    candidates.append((min(room, flow), j, room))
        if not candidates:
            return True
        scale = min(1.0, free / sum(c[0] for c in candidates))
        for flow, j, room in sorted(candidates, reverse=True):
            if free <= 0:
                break
            amount = min(free, room, max(int(self.edges[i][j].rep_a <= 0 or a == 1), round(flow * scale)))
            if not amount:
                continue
            edge = self.edges[i][j]
            if self.sent[i][j] - edge.rep_r + amount > max(2, math.ceil(2.2 * edge.nu_peer() + 1)):
                raise AssertionError('edge cap exceeded')
            if not self.transfer(i, j, amount):
                return False
            if a == 1:
                self.coalesced += 1
            edge.served = (edge.key[0], edge.dq)
            if edge.unacked_step < 0:
                edge.unacked_step = step
            free -= amount
            if j not in targets:
                self.emit(i, j)
        return True


MECHS = {m.__name__: m for m in (CentralLock, StaticEscrow, NaiveTransfer,
                                  ConservationFieldV1, ConservationFieldV2)}
MECH_ORDER = list(MECHS)


# ----------------------------------------------------------------------------- scenarios
def w_step(t0, a, b):
    return lambda t: a if t < t0 else b


ONE = lambda t: 1.0

SCENARIOS = [
    dict(key='S1', title='5 nodes WAN hotspot + instant reversal', N=5, Q=9500, dur=20.0, rate=500.0,
         weights=w_step(10.0, [0.8, 0.05, 0.05, 0.05, 0.05], [0.0375, 0.0375, 0.0375, 0.85, 0.0375]),
         owd=0.020, jit=0.25, loss=0.03, dup=0.0, reorder=0.05, latmult=ONE, flip=10.0),
    dict(key='S2', title='2 nodes connected -> hard partition -> heal', N=2, Q=5000, dur=20.0, rate=200.0,
         weights=w_step(10.0, [0.8, 0.2], [0.2, 0.8]),
         owd=0.020, jit=0.10, loss=0.0, dup=0.0, reorder=0.0, latmult=ONE,
         partition=lambda t, i, j: 6.0 <= t < 14.0, part_win=(6.0, 14.0), flip=10.0),
    dict(key='S2b', title='2 nodes partition, hotspot NOT flipped (control for S2)', N=2, Q=4000, dur=20.0,
         rate=200.0, weights=lambda t: [0.8, 0.2],
         owd=0.020, jit=0.10, loss=0.0, dup=0.0, reorder=0.0, latmult=ONE,
         partition=lambda t, i, j: 6.0 <= t < 14.0, part_win=(6.0, 14.0)),
    dict(key='S3', title='5 nodes 15% loss/10% dup/reorder + node1 crash, WAL restart', N=5, Q=6000,
         dur=15.0, rate=450.0,
         weights=w_step(5.0, [0.15, 0.35, 0.2, 0.15, 0.15], [0.35, 0.02, 0.33, 0.15, 0.15]),
         owd=0.020, jit=0.30, loss=0.15, dup=0.10, reorder=0.10, latmult=ONE, crash=(1, 5.0, 2.0)),
    dict(key='S4', title='Drain 10000 -> 0 with 12000 demand', N=5, Q=10000, dur=20.0, exact_n=12000,
         weights=w_step(10.0, [0.35, 0.25, 0.2, 0.12, 0.08], [0.08, 0.12, 0.2, 0.25, 0.35]),
         owd=0.020, jit=0.25, loss=0.03, dup=0.0, reorder=0.03, latmult=ONE),
    dict(key='S5', title='RTT 20ms -> 200ms spike (t in [5,12))', N=5, Q=8000, dur=18.0, rate=400.0,
         weights=lambda t: [0.4, 0.3, 0.1, 0.1, 0.1],
         owd=0.010, jit=0.20, loss=0.01, dup=0.0, reorder=0.0,
         latmult=lambda t: 10.0 if 5.0 <= t < 12.0 else 1.0),
    dict(key='S5b', title='Same RTT spike, tight supply (Q=7300 vs ~7200 demand)', N=5, Q=7300, dur=18.0,
         rate=400.0, weights=lambda t: [0.4, 0.3, 0.1, 0.1, 0.1],
         owd=0.010, jit=0.20, loss=0.01, dup=0.0, reorder=0.0,
         latmult=lambda t: 10.0 if 5.0 <= t < 12.0 else 1.0),
    dict(key='S6_strand', title='Cold nodes stop completely, node 0 takes all demand', N=5,
         Q=1000, dur=15.0, exact_n=1500, weights=w_step(5, [0.2]*5, [1, 0, 0, 0, 0]),
         owd=0.020, jit=0.25, loss=0.03, dup=0.0, reorder=0.05, latmult=ONE, flip=5.0),
    dict(key='S7_N20', title='20-node WAN hotspot flip', N=20, Q=2800, dur=6.0, rate=500.0,
         weights=w_step(3, [76] + [1]*19, [1]*19 + [76]), flip=3.0, seeds=5,
         owd=0.020, jit=0.25, loss=0.03, dup=0.0, reorder=0.05, latmult=ONE),
    dict(key='S8_crash_importer', title='Incoming transfer to a hot net importer, WAL restart',
         N=5, Q=6000, dur=15.0, rate=450.0, weights=w_step(10, [0.55] + [0.1125]*4, [0.85] + [0.0375]*4),
         owd=0.020, jit=0.25, loss=0.03, dup=0.0, reorder=0.05, latmult=ONE,
         crash=(0, 10.0, 0.5), importer=True),
    dict(key='S9_clock', title='Equal physical load, 2.5x vs 0.4x clocks, partition', N=2,
         Q=4000, dur=20.0, rate=200.0, weights=lambda t: [0.5, 0.5],
         clocks=[(1e7, 2.5), (0, 0.4)], owd=0.020, jit=0.10, loss=0.0, dup=0.0,
         reorder=0.0, latmult=ONE, partition=lambda t, i, j: 6 <= t < 14, part_win=(6, 14)),
    dict(key='S10_half_duplex', title='0 -> 1 blocked, 1 -> 0 alive', N=2, Q=4000,
         dur=20.0, rate=200.0, weights=lambda t: [0.2, 0.8],
         owd=0.020, jit=0.10, loss=0.0, dup=0.0, reorder=0.0, latmult=ONE,
         partition=lambda t, i, j: i == 0 and j == 1 and 4 <= t < 12, part_win=(4, 12)),
]
for _sc in SCENARIOS:
    _sc.setdefault('partition', None)
    _sc.setdefault('crash', None)


def gen_requests(sc, seed):
    rng = random.Random(seed * 104729 + 3)
    dur = sc['dur']
    if sc.get('exact_n'):
        times = sorted(rng.uniform(0, dur) for _ in range(sc['exact_n']))
    else:
        times, t = [], 0.0
        while True:
            t += rng.expovariate(sc['rate'])
            if t >= dur:
                break
            times.append(t)
    out = []
    for t in times:
        w = sc['weights'](t)
        x = rng.random() * sum(w)
        k = 0
        while k < len(w) - 1 and x >= w[k]:
            x -= w[k]
            k += 1
        out.append((t, k))
    return out


def ratio(n, d):
    return n / d if d else math.nan


def collect(sim):
    recs, sc, Q = sim.recs, sim.sc, sim.Q
    n = len(recs)
    ok = sum(1 for r in recs if r[2])
    fr = sum(1 for r in recs if r[4])
    lats = [r[3] * 1000 for r in recs]
    res = dict(req=n, ok=ok, fr=fr, succ=ratio(ok, n), frr=ratio(fr, n), sold=sim.sold, fill=sim.sold / Q,
               p50=pct(lats, 0.5), p99=pct(lats, 0.99), kb=sim.bytes / 1024.0,
               wkb=sim.wire_bytes / 1024.0, maxpkt=sim.maxpkt, pkts=sim.pkts,
               bytype=dict(sim.by_type), maxbytype=dict(sim.max_by_type),
               xu=sim.xfer_units, xn=sim.xfers, pp=sim.pingpong, over=sim.over, viol=sim.nviol,
               viol_first=sim.viol_first, pending=len(sim.pending_arr),
               sellout_t=sim.last_commit_t, unsold=Q - sim.sold)
    res.update(sim.final)
    active = sim.wire_bytes - sim.drain_bytes
    res.update(active=active, drain=sim.drain_bytes, active_bps=ratio(active, ok),
               drain_bps=ratio(sim.drain_bytes, ok), checked=sim.wire_checked,
               regressions=sim.regressions, peak_blocked=sim.peak_blocked,
               coalesced=getattr(sim.mech, 'coalesced', 0), stalls=getattr(sim.mech, 'stalls', 0),
               crash_consumed=sim.crash_consumed, crash_balance=sim.crash_balance,
               blocked_start=sim.blocked_start, blocked_end=sim.blocked_end,
               max_cap=getattr(sim.mech, 'max_cap', 0), rate_sample=sim.rate_sample,
               unacked=(sim.mech.sent[0][1] - sim.mech.edges[0][1].rep_r if sim.v2 else 0))
    if sc.get('part_win'):
        a, b = sc['part_win']
        w = [r for r in recs if a <= r[0] < b]
        res['part_succ'] = ratio(sum(r[2] for r in w), len(w))
        w2 = [r for r in recs if sc.get('flip', a) <= r[0] < b]
        res['part_flip_succ'] = ratio(sum(r[2] for r in w2), len(w2))
        w3 = [r for r in recs if b <= r[0] < b + 1.0]
        res['heal1s_succ'] = ratio(sum(r[2] for r in w3), len(w3))
    if sc.get('flip'):
        f = sc['flip']
        w = [r for r in recs if f <= r[0] < f + 1.0]
        res['flip1s_frr'] = ratio(sum(r[4] for r in w), len(w))
    w = [r for r in recs if r[5] > 0.10 * Q]
    res['early_frr'] = (ratio(sum(r[4] for r in w), len(w))) if w else float('nan')
    for lab, frac in (('l10', 0.10), ('l5', 0.05)):
        w = [r for r in recs if 1 <= r[5] <= frac * Q]
        res[lab + '_n'] = len(w)
        res[lab + '_frr'] = (ratio(sum(r[4] for r in w), len(w))) if w else float('nan')
        res[lab + '_ok'] = sum(r[2] for r in w)
    if sc.get('crash'):
        res['crash_mode'] = sim.crash_mode
        res['crashed_at'] = sim.crashed_at
        res['recov_ms'] = ((sim.recovered_at - sim.restart_at) * 1000
                           if sim.recovered_at is not None and sim.restart_at is not None else float('nan'))
    return res


def run_one(sc, mech, seed, nowal=False):
    sim = Sim(sc, mech, seed, nowal)
    sim.run(gen_requests(sc, seed))
    return collect(sim)


# ----------------------------------------------------------------------------- reporting
def mean(xs):
    xs = [x for x in xs if x == x]
    return sum(xs) / len(xs) if xs else float('nan')


def f_pct(x):
    return 'n/a' if x != x else '%.2f%%' % (100 * x)


V2 = 'ConservationFieldV2'


def test_wire():
    for extra in (dict(l=1), dict(a=1.0), dict(p=True), dict(t='timestamp'), dict(g=[0, 0, 0, 0, 0.0])):
        try:
            audit_wire({'t': 'ST', **extra})
        except AssertionError:
            continue
        raise AssertionError('wire accepted invalid fields')


def test_sparse_echo():
    sc = dict(SCENARIOS[1], N=4, Q=40, partition=None)
    sim = Sim(sc, V2, 0)
    sim.replaying, sim.emissions = True, []
    b = sim.mech
    edge = b.edges[0][1]

    def deliver():
        i, j, packet = sim.emissions[-1]
        b.on_msg(j, i, packet)

    for _ in range(2):
        b.emit(0, 1, allow_ping=True)
        assert ranging(edge.probe)
        deliver()
        b.local_step[0] += 2
        deliver()
    flight = edge.w_bar, edge.w_var, edge.rtt_ci, b.pool[0]
    b.emit(0, 1, allow_ping=True)
    probe = edge.probe
    before = sim.pkts, sim.wire_checked
    deliver()
    deliver()  # duplicate, still only one pending echo
    assert not ranging(probe) and before == (sim.pkts, sim.wire_checked)
    assert b.edges[1][0].pending_echo == probe
    b.local_step[0] += PROBE_GAP
    b.note_demand(0)
    b.note_demand(1)
    assert b.transfer(1, 0, 1)
    b.emit(1, 0)
    assert sim.emissions[-1][2]['aq'] == probe and not b.edges[1][0].pending_echo
    deliver()
    assert not edge.probe and edge.u_bar == edge.v_bar > 0 and edge.hold
    assert flight == (edge.w_bar, edge.w_var, edge.rtt_ci, b.pool[0])
    b.emit(0, 1, allow_ping=True)
    deliver()
    b.emit(1, 0)
    deliver()
    assert not edge.hold and not edge.probe

    b.emit(0, 2, allow_ping=True)
    assert sim.emissions[-1][2]['g'][:3] == [1, *edge.key]
    direct = edge.key, edge.rep_a, edge.rep_r
    b.emit(2, 0)
    packet = dict(sim.emissions[-1][2], g=[1, 1, 5, 999, 1000])
    audit_wire(packet)
    b.on_msg(0, 2, packet)
    assert b.hint_a[0][1] == 999 and (edge.key, edge.rep_a, edge.rep_r) == direct
    assert not sim.nviol and not any(b.final_check().values())


def test_probe_backoff():
    sim = Sim(SCENARIOS[1], V2, 1)
    sim.replaying = True
    field = sim.mech
    edge = field.edges[0][1]
    field.emit(0, 1, allow_ping=True)
    first_probe = edge.probe
    window = edge.probe_window(sim.N)
    while window <= 512:
        field.local_step[0] += window + 1
        field.emit(0, 1, allow_ping=True)
        assert not edge.ranged and ranging(edge.probe)
        assert edge.retry_window == 2 * window
        window *= 2
    assert edge.retry_window > 128
    # A slow echo for an earlier in-flight probe closes cold-start ranging in 1 RTT.
    field.on_msg(0, 1, dict(t='ST', f=1, e=0, q=1, s=0, r=0, a=1, c=0, aq=first_probe))
    assert edge.ranged and not edge.retry_window and edge.w_bar > 128
    # Re-enter backoff, then a new peer incarnation becomes visible while retrying.
    edge.open_probe(field.local_step[0], sim.N, 0, 0)
    field.local_step[0] += math.ceil(edge.probe_window(sim.N)) + 1
    field.emit(0, 1, allow_ping=True)
    old = edge.probe
    saved_win = edge.retry_window
    assert saved_win > 0
    report = dict(t='ST', f=1, e=1, q=1, s=0, r=0, a=1, c=0)
    field.on_msg(0, 1, report)
    assert field.targets(0) == [1]
    field.emit(0, 1, allow_ping=True)
    assert edge.probe > old and edge.retry_window == saved_win
    field.on_msg(0, 1, dict(report, q=2, aq=old))
    assert not edge.ranged and edge.retry_window
    field.on_msg(0, 1, dict(report, q=3, aq=edge.probe))
    assert edge.ranged and not edge.retry_window
    # Reverse half-duplex (followers -> leader blocked) must lose CentralLock quorum.
    rev_sc = dict(SCENARIOS[1], N=3, partition=lambda t, i, j: 0.0 <= t < 10.0 and i in (1, 2) and j == 0)
    csim = Sim(rev_sc, 'CentralLock', 1)
    csim.now = 1.0
    assert not csim.mech.quorum()


def test_crash_points():
    sc = dict(SCENARIOS[1], Q=4, partition=None, jit=0, crash=(0, 0, 0.1))
    cases = ('before WAL', 'after WAL before send', 'after send before recv', 'after recv before ack')
    for point in cases:
        sim = Sim(sc, V2, 0)
        b = sim.mech
        if point == cases[0]:
            sim.crash(0)
            assert b.wal[0]['sent'][1] == 0
        elif point == cases[1]:
            sim.crash_armed = 0
            committed = b.transfer(0, 1, 1)
            assert not committed and sim.down[0] and not sim.pkts
        else:
            b.transfer(0, 1, 1)
            b.emit(0, 1)
            if point == cases[2]:
                assert not b.recv[1][0] and sim.q
                sim.crash(0)
            else:
                delivery, _, _, (src, dst, packet) = heapq.heappop(sim.q)
                sim.now = delivery
                b.credit(dst, src, packet['s'])
                assert b.recv[1][0] == 1 and b.edges[0][1].rep_r == 0 and not sim.q
                sim.crash(1)
        sim.advance(0.2)
        if point == cases[0]:
            b.transfer(0, 1, 1)
        # Reconnect via the restarted peer. Only normal cumulative packets rebuild credit.
        b.emit(1, 0, allow_ping=True)
        sim.advance(0.4)
        assert b.sent[0][1] == b.recv[1][0] == b.edges[0][1].rep_r == 1
        for rid, node in enumerate([0, 1, 1, 1, 1]):
            sim.arrive(rid, node)
        assert sim.sold == 4 and not sim.recs[-1][2] and not any(b.final_check().values())
        assert not sim.over and not sim.nviol and sim.wire_checked == sim.pkts
    return ', '.join(cases)


def test_reboot_snapshot():
    # Node 1 imports a unit and spends both. Node 2 still owns one unit.
    sc = dict(SCENARIOS[1], N=3, Q=3, partition=None, jit=0, crash=(1, 0, 0.1))
    sim = Sim(sc, V2, 0)
    b = sim.mech
    b.transfer(0, 1, 1)
    b.emit(0, 1)
    sim.advance(0.1)
    sim.arrive(0, 1)
    sim.arrive(1, 1)
    sim.crash(1)
    # Only node 2 has supplied a snapshot. Local -1 plus peer +1 sums to zero.
    sim.advance(0.2)
    b.emit(2, 1)
    sim.advance(0.225)
    assert b.avail(1) == -1 and sum(p[2] for p in b.peers(1)) == 1
    before = sim.by_type['PL']
    sim.arrive(2, 1)
    assert sim.by_type['PL'] == before
    direct = b.edges[0][1]
    assert (direct.rep_a, direct.rep_r) == (-1, 0)
    assert next(p[2] for p in b.peers(0) if p[0] == 1) == 0
    sim.advance(0.4)
    assert b.avail(1) == 0 and not sim.nviol and not any(b.final_check().values())


def test_multi_creditor_replay():
    sc = dict(SCENARIOS[1], N=3, Q=12, partition=None)
    sim = Sim(sc, V2, 0)
    sim.replaying, sim.emissions = True, []
    b = sim.mech
    for j in (0, 2):
        assert b.transfer(j, 1, 1)
        b.credit(1, j, 1)
    for rid in range(6):
        sim.arrive(rid, 1)
    b.on_crash(1)
    b.on_restart(1)
    assert b.avail(1) == -2
    # Drop both initial pulses. One creditor responds to the retry.
    sim.emissions.clear()
    b.wake(1)
    pulses = {j: m for _, j, m in sim.emissions if m['t'] == 'PL'}
    assert set(pulses) == {0, 2} and all('p' not in m for m in pulses.values())
    b.on_msg(0, 1, pulses[0])
    replay = sim.emissions[-1][2]
    assert replay['t'] == 'ST' and replay['s'] == 1 and 'p' not in replay
    b.on_msg(1, 0, replay)
    assert b.avail(1) == -1
    # New demand and two matched cuts must not authorize a fresh grant while negative.
    for rid in (6, 7):
        sim.arrive(rid, 1)
        b.emit(0, 1, allow_ping=True)
        b.on_msg(1, 0, sim.emissions[-1][2])
        b.on_msg(0, 1, sim.emissions[-1][2])
    assert b.edges[0][1].v_bar > 0 and b.edges[0][1].rep_a == -1
    assert b.control(0, 1, []) and b.sent[0][1] == 1
    sim.emissions.clear()
    b.wake(1)
    retries = [(j, m) for _, j, m in sim.emissions if m['t'] == 'PL']
    assert [j for j, _ in retries] == [2]
    b.on_msg(2, 1, retries[0][1])
    b.on_msg(1, 2, sim.emissions[-1][2])
    assert b.avail(1) == 0
    sim.emissions.clear()
    b.wake(1)
    assert all(m['t'] != 'PL' for _, _, m in sim.emissions)
    b.emit(1, 0)
    b.on_msg(0, 1, sim.emissions[-1][2])
    assert b.control(0, 1, []) and b.sent[0][1] > 1
    b.on_msg(1, 0, sim.emissions[-1][2])
    assert not sim.nviol and not any(b.final_check().values())


def test_last_unit():
    sc = dict(SCENARIOS[1], Q=2, dur=2, partition=None, jit=0)
    sim = Sim(sc, V2, 0)
    sim.run([(k / 100, 1) for k in range(150)])
    assert sim.sold == 2 and sim.transfers == [(0, 1, 1)] and sim.mech.coalesced == 1
    assert not any(sim.final.values()) and not sim.nviol and sim.wire_checked == sim.pkts


def ledger_snapshot(sim):
    b = sim.mech
    return json.dumps([b.consumed, b.sent, b.recv, sim.transfers], separators=(',', ':')).encode()


def test_replay():
    sc = dict(SCENARIOS[1], Q=500, dur=4, rate=160, partition=None,
              weights=w_step(2, [0.95, 0.05], [0.05, 0.95]), loss=0.08, dup=0.1, reorder=0.1)
    source = Sim(sc, V2, 7)
    source.trace, source.emissions = [], []
    source.run(gen_requests(sc, 7))
    assert source.transfers and not source.nviol and not any(source.final.values())
    expected = ledger_snapshot(source)
    for clocks in ([(0, 1), (0, 1)], [(1e7, 2.5), (0, 0.4)]):
        replay = Sim(dict(sc, clocks=clocks), V2, 7)
        replay.emissions = []
        replay.replaying = True  # Recorded deliveries are the only network inputs.
        b = replay.mech
        handlers = dict(arrive=replay.arrive, on_msg=b.on_msg, wake=b.wake, drain=b.drain)
        for index, (event, args) in enumerate(source.trace):
            replay.now = index / clocks[0][1]
            handlers[event](*args)
        assert ledger_snapshot(replay) == expected and not replay.nviol
        assert replay.wire_checked == source.pkts and replay.emissions == source.emissions
        assert json.dumps(replay.emissions, separators=(',', ':')).encode() == json.dumps(
            source.emissions, separators=(',', ':')).encode()
    return len(source.trace), len(source.transfers)


def aggregate(rows, field, op=mean):
    values = [r[field] for r in rows if math.isfinite(r[field])]
    return op(values) if values else math.nan


def summary(rows, field, op=max, fmt='%.1f'):
    def display(v):
        if not math.isfinite(v):
            return 'n/a'
        return f_pct(v) if fmt == '%' else fmt % v
    return '/'.join(display(aggregate(rows, field, f)) for f in (mean, op))


def report(sc, results):
    print("\n## %s  %s  (N=%d Q=%d RTT=%gms loss=%g%% dup=%g%% reorder=%g%% seeds=%d)" % (
        sc['key'], sc['title'], sc['N'], sc['Q'], 2000*sc['owd'], 100*sc['loss'],
        100*sc['dup'], 100*sc['reorder'], len(results[V2])))
    print('| mechanism | over max | violations max | abs leak max | flight left max | success mean/min | '
          'false reject mean/max | fill mean/min | unsold mean/max | p50 ms | p99 ms mean/max | '
          'transfer units mean | transfers mean | pingpong mean/max |')
    print('|' + '---|' * 14)
    for name, rows in results.items():
        print('| %s | %d | %d | %d | %d | %s | %s | %s | %s | %.1f | %s | %.1f | %.1f | %s |' % (
            name, aggregate(rows, 'over', max), aggregate(rows, 'viol', max),
            max(abs(r['leak']) for r in rows), aggregate(rows, 'infl', max),
            summary(rows, 'succ', min, '%'), summary(rows, 'frr', max, '%'),
            summary(rows, 'fill', min, '%'), summary(rows, 'unsold'), aggregate(rows, 'p50'),
            summary(rows, 'p99'), aggregate(rows, 'xu'), aggregate(rows, 'xn'), summary(rows, 'pp')))
    print('\n| mechanism | active wire B | drain wire B | active B/success | drain B/success | '
          'emitted packets | max packet B | emitted bytes by tag (mean B/max packet B) |')
    print('|' + '---|' * 8)
    for name, rows in results.items():
        tags = sorted({t for r in rows for t in r['bytype']})
        details = ', '.join('%s=%.1f/%d' % (t, mean([r['bytype'].get(t, 0) for r in rows]),
                            max(r['maxbytype'].get(t, 0) for r in rows)) for t in tags)
        print('| %s | %.1f | %.1f | %.2f | %.2f | %.1f | %d | %s |' % (
            name, aggregate(rows, 'active'), aggregate(rows, 'drain'), aggregate(rows, 'active_bps'),
            aggregate(rows, 'drain_bps'), aggregate(rows, 'pkts'), aggregate(rows, 'maxpkt', max), details))
    print('\nDiagnostics (mean/max unless stated, missing windows excluded)')
    for name, rows in results.items():
        parts = ['FR >10%%=%s' % summary(rows, 'early_frr', max, '%'),
                 'FR last10%%=%s' % summary(rows, 'l10_frr', max, '%'),
                 'FR last5%%=%s' % summary(rows, 'l5_frr', max, '%'),
                 'last5%% seeds=%d' % sum(r['l5_n'] > 0 for r in rows),
                 'orphan grants=' + summary(rows, 'orph')]
        if sc.get('flip'):
            parts.append('FR flip+1s=' + summary(rows, 'flip1s_frr', max, '%'))
        if sc.get('part_win'):
            for field, label in [('part_succ', 'partition'), ('part_flip_succ', 'post-flip partition'),
                                 ('heal1s_succ', 'heal+1s')]:
                parts.append(label + ' success mean/min=' + summary(rows, field, min, '%'))
        if sc.get('crash'):
            parts.append('modes=%s crash range=%.3f..%.3f rebuild ms=%s' % (
                sorted({r['crash_mode'] for r in rows}), aggregate(rows, 'crashed_at', min),
                aggregate(rows, 'crashed_at', max), summary(rows, 'recov_ms')))
            if name != 'CentralLock':
                parts.append('pre-crash consumed min=%d reset balance min=%d' % (
                    aggregate(rows, 'crash_consumed', min), aggregate(rows, 'crash_balance', min)))
        if sc['key'] == 'S4':
            parts.append('last5%% requests/sales mean=%.1f/%.1f last commit s=%.2f' % (
                aggregate(rows, 'l5_n'), aggregate(rows, 'l5_ok'), aggregate(rows, 'sellout_t')))
        if sc['key'] == 'S9_clock' and name == 'ConservationFieldV1':
            rates = [mean([r['rate_sample'][i] for r in rows]) for i in (0, 1)]
            parts.append('local rates at partition=%.2f/%.2f ratio=%.2f (expected 6.25)' % (
                *rates, ratio(rates[1], rates[0])))
        if sc['key'] == 'S10_half_duplex':
            parts.append('blocked mass start/peak/end maxima=%d/%d/%d' % tuple(
                aggregate(rows, k, max) for k in ('blocked_start', 'peak_blocked', 'blocked_end')))
            if name == V2:
                parts.append('cap max=%d stalled checks=%s final unacked max=%d' % (
                    aggregate(rows, 'max_cap', max), summary(rows, 'stalls'), aggregate(rows, 'unacked', max)))
        if name == V2:
            parts.append('DAG sends=' + summary(rows, 'coalesced'))
        print('  %s  %s' % (name, ', '.join(parts)))


def main():
    start = time.monotonic()
    if not __debug__:
        raise RuntimeError('Run without -O to keep invariant checks enabled')
    print('# Conservation Field  |  V1 vs V2.2 (ConservationFieldV2)  |  deterministic seeds starting at 1')
    print('V1 cadence=%g, damping=%g, deadband=%g, EWMA=%g, low=%g, pulse=%g, stale=%g (local s)' % (
          GOSSIP, GAMMA, DEADBAND, TAU, LOW_RUNWAY, PULSE_INT, STALE))
    print('V2.2 local cadence=%g s, regular control=2 steps, probe gap=%d steps, ranging=first 2 then every %d and on timeout (unbounded 2x backoff), '
          'memory=%d cycles, H_M=%d, friction=%g over %d flights, flight factor=2.2, probe fanout<=%d, retry missing peers while negative'
          % (V2_WAKE, PROBE_GAP, RANGE_EVERY, MEMORY, H_M, FRICTION, FRICTION_HORIZON, FANOUT))
    print('Wire includes network duplicates. Active=[0,duration), drain=%g s. Both use all client successes.' % DRAIN)
    test_wire()
    print('PASS wire negative cases 5/5')
    test_probe_backoff()
    print('PASS local probe backoff, retry on new incarnation, stale echo ignored')
    test_sparse_echo()
    print('PASS sparse echo  piggyback updates demand only, post-credit cut releases hold, hints isolated')
    print('PASS crash 4/4  ' + test_crash_points())
    test_reboot_snapshot()
    print('PASS reboot snapshot  negative balance compensated before clamp, no PL at A=0')
    test_multi_creditor_replay()
    print('PASS multi-creditor replay  retry missing peers, replay only below zero, resume at zero')
    test_last_unit()
    print('PASS Q=2 [1,0]  sold=2 unsold=0 DAG transfers=1')
    print('PASS causal trace replay  events=%d transfers=%d two fresh clock configurations, byte-identical ledgers and transfers' % test_replay())
    failures = []
    main_runs = checked = negative_checked = 0
    for sc in SCENARIOS:
        seeds = range(1, sc.get('seeds', 10) + 1)
        results = {}
        for name in MECH_ORDER:
            rows = [run_one(sc, name, seed) for seed in seeds]
            results[name] = rows
            for seed, r in zip(seeds, rows):
                main_runs += 1
                bad = [field for field in ('over', 'viol', 'leak', 'infl', 'ledger_vs_oracle', 'pending') if r[field]]
                if sc.get('crash') and not math.isfinite(r['recov_ms']):
                    bad.append('no recovery')
                if sc.get('importer') and name.startswith('ConservationField'):
                    if (r['crash_mode'] != 'importer after recv before ack' or r['crash_balance'] >= 0
                            or r['crash_consumed'] <= 1.8 * (sc['Q'] // sc['N'])):
                        bad.append('importer not exercised')
                if name == V2:
                    checked += r['checked']
                    if r['checked'] != r['pkts']:
                        bad.append('wire')
                    if sc['key'] == 'S10_half_duplex' and (r['peak_blocked'] > r['max_cap'] or not r['stalls'] or r['unacked']):
                        bad.append('half duplex cap/stall')
                    if sc['key'] == 'S6_strand' and r['unsold']:
                        bad.append('stranded quota')
                    if sc['key'] == 'S3' and r['crash_mode'] != 'mid-transfer(after WAL, before send)':
                        bad.append('exporter not exercised')
                    if sc['key'] == 'S2' and r['ok'] != r['req']:
                        bad.append('partition reversal')
                    if sc['key'] == 'S9_clock' and r['part_succ'] != 1:
                        bad.append('clock drift partition')
                if bad:
                    failures.append((sc['key'], name, seed, bad, r['viol_first']))
        if sc['key'] == 'S9_clock' and aggregate(results[V2], 'succ') < 0.995:
            failures.append((sc['key'], V2, 'clock drift mean success'))
        report(sc, results)
        print('[run] %s done (%.1fs)' % (sc['key'], time.monotonic() - start), file=sys.stderr)
    print('\n## S3 WAL negative controls (V2, incarnation retained)')
    for mode in ('consumed', 'sent', 'both'):
        rows = [run_one(SCENARIOS[3], V2, seed, mode) for seed in range(1, 11)]
        expected = {'consumed', 'sent'} if mode == 'both' else {mode}
        caught = sum(r['regressions'] == expected and r['viol'] > 0 for r in rows)
        negative_checked += sum(r['checked'] for r in rows)
        if caught != len(rows) or any(r['checked'] != r['pkts'] for r in rows):
            failures.append(('WAL/wire', mode, caught))
        print('noWAL-%s  exact regression=%d/%d violations mean/max=%s oversell seeds=%d mean/max=%s '
              'heal diff mean/max=%s consumed-sold mean=%.1f first=%s' % (
                  mode, caught, len(rows), summary(rows, 'viol'), sum(r['over'] > 0 for r in rows),
                  summary(rows, 'over'), summary(rows, 'leak'), aggregate(rows, 'ledger_vs_oracle'), rows[0]['viol_first'][:1]))
    print('\n## Hard assertions')
    print('Zero-time wire audited at emission  main=%d negative=%d (extra tests audited separately)' % (checked, negative_checked))
    print('Main runs=%d  WAL negative runs=30  elapsed=%.1fs' % (main_runs, time.monotonic() - start))
    if failures:
        print('FAILED', failures)
        sys.exit(1)
    print('ALL PASSED  zero oversell, audit violations, leak, residual flight, ledger mismatch or pending requests in main runs.')


if __name__ == '__main__':
    main()
