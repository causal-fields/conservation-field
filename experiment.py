#!/usr/bin/env python3
"""
Discrete-event adversarial comparison:
  CentralLock / StaticEscrow / NaiveTransfer / ConservationField

Pure standard library. Run with:  python3 -I /tmp/conservation_field_exp/experiment.py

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

    def at(self, t, fn, *a):
        self.seq += 1
        heapq.heappush(self.q, (t, self.seq, fn, a))

    def blocked(self, i, j, t):
        p = self.sc.get('partition')
        return bool(p and p(t, i, j))

    def send(self, src, dst, msg):
        if self.down[src]:
            return
        sz = psize(msg)
        t = msg['t']
        self.bytes += sz
        self.wire_bytes += sz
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

    def arrive(self, rid, node):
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
        self.mech.on_crash(node)
        self.at(self.now + self.sc['crash'][2], self.restart, node)

    def restart(self, node):
        self.down[node] = False
        self.restart_at = self.now
        self.mech.on_restart(node)

    def freeze(self):
        self.frozen = True

    def run(self, reqs):
        for rid, (t, node) in enumerate(reqs):
            self.at(t, self.arrive, rid, node)
        self.mech.start()
        if self.sc.get('crash'):
            self.at(self.sc['crash'][1], self.arm_crash)
        self.at(self.sc['dur'], self.freeze)
        t_end = self.sc['dur'] + DRAIN
        while self.q:
            t, _, fn, a = heapq.heappop(self.q)
            if t > t_end:
                break
            self.now = t
            fn(*a)
        self.now = t_end
        self.final = self.mech.final_check()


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
                        if j != L and not s.down[j] and not s.blocked(L, j, s.now))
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
            self.wal[i]['consumed'] = self.consumed[i] + 1     # write-ahead, then apply
            self.consumed[i] += 1
            s.commit(i)
            self.check()
            s.decide(rid, True)
        else:
            s.decide(rid, False)
        self.after_request(i)

    def transfer(self, i, j, amt):
        s = self.sim
        if amt < 1 or self.avail(i) < amt:
            s.violate('transfer gate breached')
            return False
        self.wal[i]['sent'][j] = self.sent[i][j] + amt          # write-ahead, then apply
        self.sent[i][j] += amt
        s.xfers += 1
        s.xfer_units += amt
        lt = s.last_x.get((j, i))
        if lt is not None and s.now - lt < PP_WIN:
            s.pingpong += 1
        s.last_x[(i, j)] = s.now
        self.check()
        if s.crash_armed is not None and s.crash_armed == i:
            s.crash_mode = 'mid-transfer(after WAL, before send)'
            s.crash(i)
            return False
        return True

    def check(self):
        """Full network audit after every grant / transfer / credit change.
        (a) receiver never credits more than the sender's cumulative sent;
        (b) every node's spend <= init + everything peers ever sent it (sender-side truth);
        (c) node ledgers agree with the ground-truth oracle of granted units;
        (d) sum(avail) + in-flight + sold == Q exactly (integers)."""
        s, N = self.sim, self.N
        tot_av = 0
        infl = 0
        for i in range(N):
            si, ri = self.sent[i], self.recv[i]
            spent = self.consumed[i] + sum(si)
            credit = self.init[i]
            for j in range(N):
                sji = self.sent[j][i]
                credit += sji
                if ri[j] > sji:
                    s.violate('recv[%d][%d]=%d > sent[%d][%d]=%d' % (i, j, ri[j], j, i, sji))
                infl += sji - ri[j]
            if spent > credit:
                s.violate('node %d spent %d > credit bound %d' % (i, spent, credit))
            tot_av += self.init[i] + sum(ri) - sum(si) - self.consumed[i]
        if tot_av + infl + s.sold - s.Q != 0:
            s.violate('conservation diff %d' % (tot_av + infl + s.sold - s.Q))
        if sum(self.consumed) != s.sold:
            s.violate('ledger consumed %d != oracle sold %d' % (sum(self.consumed), s.sold))

    def on_crash(self, i):
        self.recv[i] = [0] * self.N                    # volatile memory lost
        if self.sim.nowal:
            self.consumed[i] = 0
            self.sent[i] = [0] * self.N
            self.wal[i] = {'consumed': 0, 'sent': [0] * self.N, 'epoch': 0}
        else:
            self.consumed[i] = self.wal[i]['consumed']
            self.sent[i] = list(self.wal[i]['sent'])
        self.check()

    def caught_up(self, i):
        return all(self.recv[i][x] == self.sent[x][i] for x in range(self.N) if x != i)

    def on_restart(self, i):
        if not self.sim.nowal:
            self.wal[i]['epoch'] += 1
        if self.caught_up(i):
            self.sim.recovered_at = self.sim.now

    def final_check(self):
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
            self.sim.at(rng.uniform(0, GOSSIP), self.tick, i)

    def note_demand(self, i):
        t = self.sim.now
        self.est[i] = self.est[i] * math.exp(-(t - self.est_t[i]) / TAU) + 1.0 / TAU
        self.est_t[i] = t

    def rate(self, i):
        return self.est[i] * math.exp(-(self.sim.now - self.est_t[i]) / TAU)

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
        s.at(s.now + GOSSIP, self.tick, i)

    def control(self, i):
        pass

    def react(self, i, j, m):
        pass

    def on_msg(self, i, j, m):
        s = self.sim
        if m['s'] > self.recv[i][j]:
            self.recv[i][j] = m['s']                      # monotone max: idempotent under dup/reorder
            self.check()
            if (s.restart_at is not None and s.recovered_at is None and i == s.crash_node
                    and self.caught_up(i)):
                s.recovered_at = s.now
        k = (m['e'], m['q'])
        if k > self.rep_k[i][j]:
            self.rep_k[i][j] = k
            self.rep_a[i][j] = m['a']
            self.rep_r[i][j] = m['r']
            self.rep_l[i][j] = m.get('l', 0) / 1000.0
            self.rep_t[i][j] = s.now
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
        self.est_t[i] = self.sim.now


class NaiveTransfer(GossipBase):
    """On every status from j: if my avail exceeds j's reported avail, ship half the gap.
    No in-flight accounting, no deadband, no damping, no staleness filter."""

    def react(self, i, j, m):
        s = self.sim
        if s.frozen or s.down[i]:
            return
        a = self.avail(i)
        aj = self.rep_a[i][j]
        if a - aj >= 2:
            if self.transfer(i, j, (a - aj) // 2):
                self.send_one(i, j, 'ST')


class ConservationField(GossipBase):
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
        if a < lam * LOW_RUNWAY and s.now - self.last_pulse[i] >= PULSE_INT:
            self.last_pulse[i] = s.now
            self.broadcast(i, 'PL')

    def control(self, i):
        s, N = self.sim, self.N
        now = s.now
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
            cap = int((a_i * lj - aj * lam_i) / (lj + lam_i))   # never invert runway order
            amt = min(amt, cap, a_i)
            if amt < 1:
                continue
            if not self.transfer(i, j, amt):
                return
            a_i -= amt
            self.send_one(i, j, 'ST')


MECHS = {'CentralLock': CentralLock, 'StaticEscrow': StaticEscrow,
         'NaiveTransfer': NaiveTransfer, 'ConservationField': ConservationField}
MECH_ORDER = ['CentralLock', 'StaticEscrow', 'NaiveTransfer', 'ConservationField']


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


def collect(sim):
    recs, sc, Q = sim.recs, sim.sc, sim.Q
    n = len(recs)
    ok = sum(1 for r in recs if r[2])
    fr = sum(1 for r in recs if r[4])
    lats = [r[3] * 1000 for r in recs]
    res = dict(req=n, ok=ok, fr=fr, succ=ok / n, frr=fr / n, sold=sim.sold, fill=sim.sold / Q,
               p50=pct(lats, 0.5), p99=pct(lats, 0.99), kb=sim.bytes / 1024.0,
               wkb=sim.wire_bytes / 1024.0, maxpkt=sim.maxpkt, pkts=sim.pkts,
               bytype=dict(sim.by_type), maxbytype=dict(sim.max_by_type),
               xu=sim.xfer_units, xn=sim.xfers, pp=sim.pingpong, over=sim.over, viol=sim.nviol,
               viol_first=sim.viol_first, pending=len(sim.pending_arr),
               sellout_t=sim.last_commit_t, unsold=Q - sim.sold)
    res.update(sim.final)
    if sc.get('part_win'):
        a, b = sc['part_win']
        w = [r for r in recs if a <= r[0] < b]
        res['part_succ'] = sum(r[2] for r in w) / len(w)
        w2 = [r for r in recs if sc.get('flip', a) <= r[0] < b]
        res['part_flip_succ'] = sum(r[2] for r in w2) / len(w2)
        w3 = [r for r in recs if b <= r[0] < b + 1.0]
        res['heal1s_succ'] = sum(r[2] for r in w3) / len(w3)
    if sc.get('flip'):
        f = sc['flip']
        w = [r for r in recs if f <= r[0] < f + 1.0]
        res['flip1s_frr'] = sum(r[4] for r in w) / len(w)
    w = [r for r in recs if r[5] > 0.10 * Q]
    res['early_frr'] = (sum(r[4] for r in w) / len(w)) if w else float('nan')
    for lab, frac in (('l10', 0.10), ('l5', 0.05)):
        w = [r for r in recs if 1 <= r[5] <= frac * Q]
        res[lab + '_n'] = len(w)
        res[lab + '_frr'] = (sum(r[4] for r in w) / len(w)) if w else float('nan')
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


def main():
    t_start = time.time()
    seeds = list(range(1, 11))
    results = {}
    failures = []
    for sc in SCENARIOS:
        for m in MECH_ORDER:
            rs = [run_one(sc, m, s) for s in seeds]
            results[(sc['key'], m)] = rs
            for s, r in zip(seeds, rs):
                bad = []
                if r['over']:
                    bad.append('over=%d' % r['over'])
                if r['viol']:
                    bad.append('viol=%d %s' % (r['viol'], r['viol_first']))
                if r['leak'] != 0:
                    bad.append('leak=%d' % r['leak'])
                if r['infl'] != 0:
                    bad.append('inflight=%d' % r['infl'])
                if r['ledger_vs_oracle'] != 0:
                    bad.append('ledger_vs_oracle=%d' % r['ledger_vs_oracle'])
                if r['pending']:
                    bad.append('pending=%d' % r['pending'])
                if bad:
                    failures.append('%s %s seed=%d: %s' % (sc['key'], m, s, '; '.join(bad)))
            print('[run] %s %-17s done (%.1fs)' % (sc['key'], m, time.time() - t_start), file=sys.stderr)

    # negative control: S3 without WAL. The auditor MUST catch it, otherwise the checker is vacuous.
    s3 = next(sc for sc in SCENARIOS if sc['key'] == 'S3')
    nowal = [run_one(s3, 'ConservationField', s, nowal=True) for s in seeds]
    nowal_caught = all(r['viol'] > 0 for r in nowal)
    if not nowal_caught:
        failures.append('S3-noWAL negative control NOT detected by auditor (checker vacuous?)')

    out = []
    P = out.append
    P('# Conservation Field adversarial experiment (10 seeds per cell; "worst" = worst seed)\n')
    P('Params: GOSSIP=%dms GAMMA=%.2f DEADBAND=%.2f TAU=%.1fs LOW_RUNWAY=%.2fs PULSE_INT=%dms STALE=%.1fs\n'
      % (GOSSIP * 1000, GAMMA, DEADBAND, TAU, LOW_RUNWAY, PULSE_INT * 1000, STALE))
    for sc in SCENARIOS:
        k = sc['key']
        P('\n## %s: %s  (Q=%d, RTT=%dms, loss=%d%%, dup=%d%%, reorder=%d%%)\n'
          % (k, sc['title'], sc['Q'], sc['owd'] * 2000, sc['loss'] * 100, sc['dup'] * 100, sc['reorder'] * 100))
        P('| mech | oversell(max) | violations(max) | heal diff(max abs) | inflight left(max) | success mean/min '
          '| false-rej mean/max | sold/Q mean/min | P50 ms | P99 ms mean/max | tx KB mean | wire KB mean '
          '| max pkt B | xfer units mean | pingpong mean/max |')
        P('|' + '---|' * 15)
        for m in MECH_ORDER:
            rs = results[(k, m)]
            P('| %s | %d | %d | %d | %d | %s / %s | %s / %s | %s / %s | %.1f | %.1f / %.1f | %.1f | %.1f | %d | %.0f | %.1f / %d |' % (
                m, max(r['over'] for r in rs), max(r['viol'] for r in rs),
                max(abs(r['leak']) for r in rs), max(r['infl'] for r in rs),
                f_pct(mean([r['succ'] for r in rs])), f_pct(min(r['succ'] for r in rs)),
                f_pct(mean([r['frr'] for r in rs])), f_pct(max(r['frr'] for r in rs)),
                f_pct(mean([r['fill'] for r in rs])), f_pct(min(r['fill'] for r in rs)),
                mean([r['p50'] for r in rs]), mean([r['p99'] for r in rs]), max(r['p99'] for r in rs),
                mean([r['kb'] for r in rs]), mean([r['wkb'] for r in rs]), max(r['maxpkt'] for r in rs),
                mean([r['xu'] for r in rs]), mean([r['pp'] for r in rs]), max(r['pp'] for r in rs)))
        P('\nPacket bytes by type (mean KB per run / max single packet B):')
        for m in MECH_ORDER:
            rs = results[(k, m)]
            types = sorted(set(t for r in rs for t in r['bytype']))
            if not types:
                P('  %-17s : (no packets)' % m)
                continue
            P('  %-17s : ' % m + ', '.join('%s=%.1fKB/%dB' % (
                t, mean([r['bytype'].get(t, 0) / 1024.0 for r in rs]),
                max(r['maxbytype'].get(t, 0) for r in rs)) for t in types))
        P('\nScenario-specific:')
        for m in MECH_ORDER:
            rs = results[(k, m)]
            parts = []
            if sc.get('flip'):
                parts.append('false-rej in 1s after flip mean/max=%s/%s' % (
                    f_pct(mean([r['flip1s_frr'] for r in rs])), f_pct(max(r['flip1s_frr'] for r in rs))))
            if sc.get('part_win'):
                parts.append('success during partition mean/min=%s/%s' % (
                    f_pct(mean([r['part_succ'] for r in rs])), f_pct(min(r['part_succ'] for r in rs))))
                parts.append('success [flip or part start,heal) mean/min=%s/%s' % (
                    f_pct(mean([r['part_flip_succ'] for r in rs])), f_pct(min(r['part_flip_succ'] for r in rs))))
                parts.append('success first 1s after heal mean=%s' % f_pct(mean([r['heal1s_succ'] for r in rs])))
            if sc.get('crash'):
                modes = sorted(set(r['crash_mode'] for r in rs))
                parts.append('crash mode=%s at t=%.3f..%.3f' % (
                    modes, min(r['crashed_at'] for r in rs), max(r['crashed_at'] for r in rs)))
                parts.append('recv rebuild after restart mean/max=%.1f/%.1fms' % (
                    mean([r['recov_ms'] for r in rs]), max(r['recov_ms'] for r in rs)))
                parts.append('orphan grants(leader committed, client told no) mean/max=%.1f/%d' % (
                    mean([r['orph'] for r in rs]), max(r['orph'] for r in rs)))
            parts.append('false-rej while remaining>10%%Q mean/max=%s/%s' % (
                f_pct(mean([r['early_frr'] for r in rs])), f_pct(max(r['early_frr'] for r in rs))))
            if k != 'S4' and mean([r['l10_n'] for r in rs]) > 0:
                parts.append('false-rej in last10%% mean=%s (reqs=%.0f)' % (
                    f_pct(mean([r['l10_frr'] for r in rs])), mean([r['l10_n'] for r in rs])))
            if k == 'S4':
                parts.append('last10%%: reqs=%.0f sold=%.0f false-rej mean/max=%s/%s' % (
                    mean([r['l10_n'] for r in rs]), mean([r['l10_ok'] for r in rs]),
                    f_pct(mean([r['l10_frr'] for r in rs])), f_pct(max(r['l10_frr'] for r in rs))))
                parts.append('last5%%: reqs=%.0f sold=%.0f false-rej mean/max=%s/%s' % (
                    mean([r['l5_n'] for r in rs]), mean([r['l5_ok'] for r in rs]),
                    f_pct(mean([r['l5_frr'] for r in rs])), f_pct(max(r['l5_frr'] for r in rs))))
                parts.append('unsold at end mean/max=%.1f/%d' % (
                    mean([r['unsold'] for r in rs]), max(r['unsold'] for r in rs)))
                parts.append('last sale t mean=%.2fs' % mean([r['sellout_t'] for r in rs]))
            if m == 'CentralLock' and not sc.get('crash'):
                parts.append('orphans max=%d' % max(r['orph'] for r in rs))
            P('  %-17s : %s' % (m, '; '.join(parts) if parts else '-'))

    P('\n## S3-noWAL negative control (ConservationField, consumed/sent NOT persisted)\n')
    P('auditor caught violation in %d/%d seeds; violations mean=%.0f; oversell events mean/max=%.1f/%d; '
      'heal diff mean/max=%.1f/%d; ledger-vs-oracle mean=%.1f' % (
          sum(1 for r in nowal if r['viol'] > 0), len(nowal), mean([r['viol'] for r in nowal]),
          mean([r['over'] for r in nowal]), max(r['over'] for r in nowal),
          mean([r['leak'] for r in nowal]), max(r['leak'] for r in nowal),
          mean([r['ledger_vs_oracle'] for r in nowal])))
    P('first violation sample: %s' % nowal[0]['viol_first'][:2])

    P('\n## Hard assertions')
    if failures:
        P('FAILED (%d):' % len(failures))
        for f in failures[:50]:
            P('  ' + f)
    else:
        P('ALL PASSED: every main run had 0 oversell, 0 audit violations, heal diff == 0, '
          'in-flight == 0, ledger == oracle; noWAL control detected in all seeds.')
    P('\nelapsed %.1fs' % (time.time() - t_start))
    print('\n'.join(out))
    if failures:
        sys.exit(1)


if __name__ == '__main__':
    main()
