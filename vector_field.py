#!/usr/bin/env python3
"""Run with python3 -I vector_field.py. All durable state is simulated in memory.

One shared probe/echo transport carries K cuts. The unmodified V2.2 control
method makes independent proposals on each lane. Complementary grants fill blocked bundles
after scalar proposals. No controller can query the event queue or auditor.
"""
import heapq
import json
import math
import random
import runpy
from dataclasses import dataclass
from pathlib import Path

# -I excludes the script directory. Load the existing implementation without
# editing sys.path, importing a shadow module or creating bytecode in the repo.
base = runpy.run_path(str(Path(__file__).with_name('experiment.py')))
V22, Edge, GAP = (base[key] for key in ('ConservationFieldV2', 'Edge', 'PROBE_GAP'))
CENTRAL, STATIC, SCALAR, VECTOR = METHODS = (
    'CentralLock', 'StaticVectorEscrow', 'IndependentScalarFields', 'VectorConservationField')


def assign_seats_interval_graph(orders, C):
    """Assign check-in/boarding-time zero-switch seats via interval-graph coloring.

    Per-leg capacity conservation guarantees a conflict-free, zero-switch seat
    assignment at check-in/boarding time (interval graphs are perfect); it does
    not lock immutable physical seat numbers at booking time.
    """
    busy, free, seats = [], [], {}
    opened = 0
    for oid, l, r in sorted(orders, key=lambda x: (x[1], x[2], x[0])):
        if l < 0 or l >= r or oid in seats:
            raise ValueError('invalid or duplicate order')
        while busy and busy[0][0] <= l:
            heapq.heappush(free, heapq.heappop(busy)[1])
        if free:
            seat = heapq.heappop(free)
        else:
            if opened >= C:
                raise ValueError('interval clique exceeds capacity')
            seat = opened
            opened += 1
        seats[oid] = seat
        heapq.heappush(busy, (r, seat))
    return seats


def verify_seats(orders, seats, C, K):
    # Check the grid directly, independent of sweep order and heap state.
    occupied = [set() for _ in range(K)]
    assert len(seats) == len(orders) == len({o[0] for o in orders})
    for oid, l, r in orders:
        s = seats[oid]
        assert type(s) is int and 0 <= s < C and 0 <= l < r <= K
        for k in range(l, r):
            assert s not in occupied[k], 'seat overlap'
            occupied[k].add(s)
            assert len(occupied[k]) <= C
    counts = list(map(len, occupied))
    assert len(set(seats.values())) == max(counts)
    return counts


def seat_audit(orders, legs, C, K):
    """Recount one ticket's seat on every leg of [start, end) from a K x C grid.

    legs maps (order ID, leg) to a seat. A switch is a leg whose seat differs
    from the previous leg of the same ticket. A conflict is an extra occupant.
    """
    grid = [[[] for _ in range(C)] for _ in range(K)]
    for (oid, k), seat in legs.items():
        grid[k][seat].append(oid)
    conflicts = sum(len(cell) - 1 for row in grid for cell in row if len(cell) > 1)
    switches = cells = 0
    for oid, l, r in orders:
        seen = [s for k in range(l, r) for s in range(C) if oid in grid[k][s]]
        assert len(seen) == r - l and len(legs) >= r - l, 'ticket missing a leg'
        cells += len(seen)
        switches += sum(a != b for a, b in zip(seen, seen[1:]))
    assert cells == len(legs), 'seat outside a ticket interval'
    return switches, conflicts, cells


class ZeroTimeWireAuditor:
    required = frozenset('t f e q h s r a c'.split())
    optional = frozenset('p aq d b g w u'.split())

    def __init__(self, n, K):
        self.n, self.K = n, K
        self.checked = self.bytes = 0

    def check(self, i, j, m):
        assert 0 <= i < self.n and 0 <= j < self.n and i != j
        assert self.required <= m.keys() <= self.required | self.optional
        assert type(m['t']) is str and m['t'] in ('ST', 'PL') and m['f'] == i
        for key, value in m.items():
            if key in ('s', 'r', 'a', 'c', 'b', 'u'):
                assert type(value) is tuple and all(type(x) is int and x >= 0 for x in value)
                if key == 'b':
                    width = self.K + 1
                    assert len(value) % width == 0
                    for z in range(0, len(value), width):
                        assert any(value[z:z+self.K]) and value[z+self.K] > 0
                else:
                    assert len(value) == self.K
            elif key != 't':
                assert type(value) is int and value >= 0
        assert m.get('w', 0) in (0, i + 1, j + 1)
        assert m['h'] in (0, 1) and m['q'] > 0
        payload = json.dumps(m, separators=(',', ':')).encode()
        self.checked += 1
        self.bytes += 28 + len(payload)
        return payload


class Node:
    def __init__(self, init, n):
        self.init = tuple(init)
        zero = (0,) * len(init)
        self.sent, self.recv = [zero] * n, [zero] * n
        self.grants, self.accepted = [0] * n, [0] * n
        # A post-booking echo or a lost-probe budget releases held[j].
        # Slot i holds locally returned bundles. One peer's echo must not
        # cancel another peer's hold.
        self.held = [list(zero) for _ in range(n)]
        self.booked = [0] * n
        self.hold_until = [0] * n
        self.a, self.consumed, self.returned = list(init), list(zero), list(zero)
        self.active = {}
        # Immutable local transactions. Only consumed, returned and sent are
        # durable. recv is RAM: a reboot wipes it and the spendable balance may
        # be negative until every peer has replayed its sent high-water mark.
        self.wal = []
        self.epoch = self.seq = 0
        self.demand = [0] * len(init)
        self.attempts = 0
        self.pressure = {}
        self.healing = set()

    @property
    def reserved(self):
        return [sum(col) for col in zip(*self.held)]

    def debit(self, kind, key, delta):
        assert any(delta) and all(0 <= v and (not v or v <= a) for v, a in zip(delta, self.a))
        self.commit(kind, key, delta)

    def release_order(self, oid):
        # The owner resolves the entire original vector. Duplicate, foreign and
        # unknown IDs cannot create a second credit, including after replay.
        if oid not in self.active:
            return False
        self.commit('release', oid, self.active[oid])
        return True

    def commit(self, kind, key, delta):
        self.wal.append((kind, key, delta, self.epoch))
        self.apply(kind, key, delta)

    def apply(self, kind, key, delta):
        if kind == 'release':
            original = self.active.pop(key)
            assert original == delta
            for k, v in enumerate(delta):
                self.returned[k] += v
                self.a[k] += v
            return
        if kind == 'order':
            self.active[key] = delta
            for k, v in enumerate(delta):
                self.consumed[k] += v
                for row in self.held:
                    take = min(row[k], v)
                    row[k] -= take
                    v -= take
        else:
            j, coupled = key
            self.grants[j] += int(bool(coupled))
            self.sent[j] = tuple(x + y for x, y in zip(self.sent[j], delta))
        for k, v in enumerate(delta):
            self.a[k] -= v

    def restore(self, omit=None):
        zero = (0,) * len(self.init)
        self.sent, self.recv = [zero] * len(self.sent), [zero] * len(self.recv)
        self.a, self.consumed, self.returned = list(self.init), list(zero), list(zero)
        self.active.clear()
        self.grants, self.accepted = [0] * len(self.sent), [0] * len(self.recv)
        self.held = [list(zero) for _ in self.sent]
        self.booked = [0] * len(self.sent)
        self.hold_until = [0] * len(self.sent)
        if omit:
            self.wal = [row for row in self.wal if row[0] != omit]
        for kind, key, delta, _ in self.wal:
            self.apply(kind, key, delta)
        self.seq = 0
        self.epoch += 1
        self.pressure.clear()


class Auditor:
    """External ACKs, debit events and delivered high waters outlive Node.restore.

    Recompute the changed row after each mutation. Other rows are immutable
    during that event. Rescan every row and every link again at the end.
    """
    def __init__(self, nodes, capacity, rail):
        self.nodes, self.capacity, self.rail = nodes, capacity, rail
        self.init = [x.init for x in nodes]
        self.K = len(self.init[0])
        assert tuple(map(sum, zip(*self.init))) == capacity
        self.orders, self.released, self.transfers = {}, set(), []
        self.refunds = [[0] * self.K for _ in nodes]
        self.sales = [[0] * self.K for _ in nodes]
        self.total = [0] * self.K
        self.sent = [[[0] * self.K for _ in nodes] for _ in nodes]
        self.max_recv = [[[0] * self.K for _ in nodes] for _ in nodes]
        self.stock = list(capacity)
        self.flight = [0] * self.K
        self.previous = self.init.copy()
        self.checks = 0
        self.progress = [0] * len(nodes)
        self.last_grant = {}
        self.turns = self.pingpong = self.nway_turns = self.nway_pingpong = self.cycle_pingpong = 0
        self.coupled_graph = [{} for _ in range(self.K)]
        self.seat_switches = self.seat_conflicts = self.seat_cells = 0

    def _clear_progress_node(self, i):
        for g in self.coupled_graph:
            g.pop(i, None)
            for dsts in g.values():
                dsts.discard(i)

    def confirmed(self, i, order):
        oid, qty = order
        assert oid not in self.orders and self.nodes[i].wal[-1][:3] == ('order', oid, qty)
        self.orders[oid] = (i, qty)
        self.progress[i] += 1
        self._clear_progress_node(i)
        for k, v in enumerate(qty):
            self.sales[i][k] += v
            self.total[k] += v
            assert self.total[k] <= self.capacity[k], 'oversell'
        self.check(i)

    def released_ack(self, i, oid):
        owner, qty = self.orders[oid]
        assert i == owner and oid not in self.released
        self.released.add(oid)
        self.progress[i] += 1
        self._clear_progress_node(i)
        for k, v in enumerate(qty):
            self.refunds[i][k] += v
            self.total[k] -= v
            assert self.total[k] >= 0
        self.check(i)
        assert self.nodes[i].wal[-1][:3] == ('release', oid, qty), 'release before WAL'

    def moved(self, i, j, delta, coupled):
        assert self.nodes[i].wal[-1][:3] == ('send', (j, coupled), delta)
        if coupled:
            # Pairwise (1) and N-way (2) grants are oriented by different rules.
            pair = (min(i, j), max(i, j), coupled)
            changes = self.progress[i] + self.progress[j]
            last, prior = self.last_grant.get(pair, (i, changes))
            if last != i:
                if coupled == 1:
                    self.turns += 1
                    self.pingpong += int(changes == prior)
                else:
                    self.nway_turns += 1
                    self.nway_pingpong += int(changes == prior)
            self.last_grant[pair] = (i, changes)
            # Detect >= 3-node directed zero-progress coupled transfer cycles.
            cycle_found = False
            for k, v in enumerate(delta):
                if not v:
                    continue
                g = self.coupled_graph[k]
                seen = {j}
                frontier = [(dst, 1) for dst in g.get(j, ()) if dst != i]
                for nxt, _ in frontier:
                    seen.add(nxt)
                idx = 0
                while idx < len(frontier):
                    cur, dist = frontier[idx]
                    idx += 1
                    for nxt in g.get(cur, ()):
                        if nxt == i and dist >= 1:
                            cycle_found = True
                            break
                        if nxt not in seen:
                            seen.add(nxt)
                            frontier.append((nxt, dist + 1))
                    if cycle_found:
                        break
                g.setdefault(i, set()).add(j)
            if cycle_found:
                self.cycle_pingpong += 1
                self.nway_pingpong += 1
        self.transfers.append((i, j, delta, coupled))
        for k, v in enumerate(delta):
            self.sent[i][j][k] += v
            self.flight[k] += v
        self.check(i)

    def received(self, i, j, packet, old):
        for k, v in enumerate(packet):
            assert v <= self.sent[j][i][k]
            self.max_recv[i][j][k] = max(self.max_recv[i][j][k], v)
            assert self.nodes[i].recv[j][k] == max(v, old[k])
            self.flight[k] -= max(0, v - old[k])
        self.check(i)

    def rebooted(self, i, old):
        for j, row in enumerate(old):
            for k, v in enumerate(row):
                self.flight[k] += v - self.nodes[i].recv[j][k]
        self.check(i)

    def check(self, i):
        self.checks += 1
        node = self.nodes[i]
        assert node.consumed == self.sales[i], 'consumed regression'
        assert node.returned == self.refunds[i], 'returned regression'
        for j, row in enumerate(node.sent):
            assert row == tuple(self.sent[i][j]), 'sent regression'
        for k in range(self.K):
            supply = self.init[i][k]
            delivered = supply
            for j, row in enumerate(node.recv):
                high = self.max_recv[i][j][k]
                assert 0 <= row[k] <= high <= self.nodes[j].sent[i][k]
                supply += row[k] - node.sent[j][k]
                delivered += high - self.sent[i][j][k]
            assert 0 <= node.returned[k] <= node.consumed[k]
            net = self.sales[i][k] - self.refunds[i][k]
            assert delivered >= net, 'spend above delivered supply'
            balance = supply - net
            assert balance == node.a[k] and (balance >= 0 or node.healing), 'local balance'
            self.stock[k] += balance - self.previous[i][k]
            assert self.flight[k] >= 0 and self.stock[k] + self.flight[k] + self.total[k] == self.capacity[k]
        self.previous[i] = tuple(node.a)

    def finish(self):
        recorded, released = {}, set()
        for i, node in enumerate(self.nodes):
            self.check(i)
            active = {}
            for kind, key, qty, _ in node.wal:
                if kind == 'order':
                    assert key not in recorded
                    recorded[key] = (i, qty)
                    active[key] = qty
                elif kind == 'release':
                    assert active.pop(key) == qty
                    released.add(key)
            assert active == node.active
            for j, row in enumerate(node.sent):
                assert row == self.nodes[j].recv[i], 'residual flight'
        assert recorded == self.orders and released == self.released and not any(self.flight)
        active = [(oid, qty) for oid, (_, qty) in self.orders.items() if oid not in released]
        if self.rail:
            orders = []
            for oid, qty in active:
                nz = [k for k, v in enumerate(qty) if v]
                assert nz, 'empty active order'
                l, r = nz[0], nz[-1] + 1
                seats_needed = qty[l]
                assert seats_needed >= 1 and qty == tuple(
                    seats_needed if l <= k < r else 0 for k in range(self.K))
                for p in range(seats_needed):
                    orders.append(((oid, p), l, r))
            seats = assign_seats_interval_graph(orders, self.capacity[0])
            assert verify_seats(orders, seats, self.capacity[0], self.K) == self.total
            legs = {(tid, k): seats[tid] for tid, l, r in orders for k in range(l, r)}
            switches, conflicts, cells = seat_audit(orders, legs, self.capacity[0], self.K)
            assert switches == conflicts == 0 and cells == sum(self.total)
            self.seat_switches += switches
            self.seat_conflicts += conflicts
            self.seat_cells += cells
        for k in range(self.K):
            assert sum(qty[k] for _, qty in active) == self.total[k]
            assert sum(x.a[k] for x in self.nodes) + self.total[k] == self.capacity[k], 'leak'


def interval(K, l, r):
    return tuple(int(l <= k < r) for k in range(K))


def fits(stock, qty):
    # A lane in post-reboot debt does not block a bundle that does not use it.
    return all(a >= v for a, v in zip(stock, qty) if v)


class Lane(V22):
    """Adapter for the original V2.2 control, peers, close_probe and observe_cut.

    Proposals are staged, then debited in one vector transaction per recipient.
    No lane observes the other lanes' demand or can make a partial sale.
    """
    def __init__(self, n, steps):
        self.N, self.local_step = n, steps
        self.edges = [[Edge() for _ in steps] for _ in steps]
        self.pool, self.req_cnt = [0.] * n, [0] * n
        self.last_control, self.sent = [0] * n, [None] * n
        self.max_cap = self.stalls = self.coalesced = 0

    def avail(self, i):
        return self.balance

    def transfer(self, i, j, amount):
        self.plan[j][self.k] = amount
        return True

    def propose(self, i, node, k, plan):
        self.k, self.plan, self.balance = k, plan, node.a[k] - node.reserved[k]
        self.sent[i] = [row[k] for row in node.sent]
        # All recipients get one consolidated report after the control pass.
        self.control(i, self.local_step[i] - self.last_control[i], range(self.N))


@dataclass
class Cut:
    own: int = -1
    peer: int = 0
    previous: int = 0
    vote: int = 0
    challenger: int = 0
    flips: int = 0
    steady: int = 0

    def observe(self, i, j, own, peer):
        # Compare attempts between matched echoes only. Require two successive
        # contrary samples to turn a previously oriented edge. Zero means unset.
        if self.own < 0:
            # A single miss may predate the first echo. Orient a one-sided
            # cut immediately, without guessing between two active endpoints.
            if bool(own) != bool(peer):
                self.vote = 1 + (i if own else j)
        else:
            if own > self.own:
                self.previous = self.own
            a, b = own - self.own, peer - self.peer
            vote = self.vote
            if a or b:
                winner = 1 + (i if (a, -i) > (b, -j) else j)
                if not self.vote or winner == self.vote or winner == self.challenger:
                    self.flips += int(bool(self.vote) and winner != self.vote)
                    self.vote, self.challenger = winner, 0
                else:
                    self.challenger = winner
            else:
                self.challenger = 0
            self.steady = self.steady + 1 if vote and vote == self.vote else 0
        self.own, self.peer = own, peer


class Field:
    def __init__(self, initial, method, emit, audit):
        self.nodes, self.method = initial, method
        self.n, self.K = len(initial), len(initial[0].init)
        self.emit_packet, self.audit = emit, audit
        self.active, self.vector = method in (SCALAR, VECTOR), method == VECTOR
        self.steps = [0] * self.n
        self.lanes = [Lane(self.n, self.steps) for _ in range(self.K)] if self.active else []
        self.reports = [{} for _ in initial]
        self.anchor = [{} for _ in initial]
        self.claim_step = [{} for _ in initial]
        self.coupled_in = [set() for _ in initial]
        self.last_own_step = [-1] * self.n
        self.echoed_step = [[-1] * self.n for _ in initial]
        self.last_pulse = [-1] * self.n
        self.cuts = self.stalls = self.last = self.nway = 0

    def request(self, i, order):
        node = self.nodes[i]
        oid, qty = order
        node.attempts += 1
        ok = fits(node.a, qty)
        # Keep advertising misses while gossip catches up. Only a bundle the
        # visible pool can supply should exert pressure on individual lanes.
        if not self.vector or ok or fits(self.pool(i), qty):
            for k, v in enumerate(qty):
                node.demand[k] += v
                if self.active:
                    self.lanes[k].req_cnt[i] += v
        if ok:
            node.debit('order', oid, qty)
            node.pressure.pop(qty, None)
            self.coupled_in[i].clear()
            self.audit.confirmed(i, order)
        elif self.vector:
            node.pressure[qty] = node.attempts
        if self.active and not ok and self.last_pulse[i] != self.steps[i]:
            rich = [j for j, m in self.reports[i].items()
                    if any(a < v and b for a, b, v in zip(node.a, m['a'], qty))]
            if rich:
                self.last_pulse[i] = self.steps[i]
                for j in rich[:base['FANOUT']]:
                    self.emit(i, j, 'PL')
        return ok

    def release_order(self, i, oid):
        if not self.nodes[i].release_order(oid):
            return False
        self.coupled_in[i].clear()
        self.audit.released_ack(i, oid)
        x = self.nodes[i]
        qty = x.wal[-1][2]
        # Do not immediately split a returned bundle with recent local misses.
        if self.vector and any(x.pressure.get(qty, 0) > c.previous for c in self.anchor[i].values()):
            self.reserve(i, i, qty)
        return True

    def reserve(self, i, slot, qty):
        x = self.nodes[i]
        if not any(x.held[slot]):
            # Same local step budget as a lost probe. Only unspent local
            # stock is held. Neither expiry nor an echo can undo a debit.
            edge = self.lanes[0].edges[i][slot]
            x.hold_until[slot] = self.steps[i] + max(edge.limit(), 2 * GAP, 2 * self.n)
        x.booked[slot] = x.seq
        for k, v in enumerate(qty):
            x.held[slot][k] += v

    def reachable(self, i, j):
        edge = self.lanes[0].edges[i][j]
        if j in self.nodes[i].healing or self.reports[i][j]['h']:
            return False
        if (edge.retry_window or (edge.probe and edge.expired(self.steps[i], self.n))) and edge.last_seen < edge.open_step:
            return False
        return self.steps[i] - edge.last_seen <= max(self.n, 2 * GAP, edge.limit())

    def pool(self, i):
        rows = [m['a'] for j, m in self.reports[i].items() if self.reachable(i, j)]
        return [max(0, a) + sum(row[k] for row in rows) for k, a in enumerate(self.nodes[i].a)]

    def emit(self, i, j, tag='ST', probe=False, ack=0):
        x = self.nodes[i]
        x.seq += 1
        m = dict(t=tag, f=i, e=x.epoch, q=x.seq, h=int(j in x.healing),
                 s=x.sent[j], r=x.recv[j], a=tuple(max(0, v) for v in x.a), c=tuple(x.demand))
        if self.vector:
            cut = self.anchor[i].get(j, Cut())
            m['d'], m['g'], m['w'] = x.attempts, x.grants[j], cut.vote
            # Echo progress ages votes, not outstanding demand. Even an empty
            # gateway must advertise a miss before it can learn the whole pool.
            m['b'] = tuple(v for qty, seen in x.pressure.items()
                           if not fits(x.a, qty) for v in (*qty, seen))
            if m['b'] and self.n > 2:
                # Partition each deficit in donor-ID order at the requesting
                # node's cut. A donor also subtracts its own unacked debits.
                before = [p['a'] for peer, p in self.reports[i].items()
                          if peer < j and self.reachable(i, peer)]
                if before:
                    m['u'] = tuple(map(sum, zip(*before)))
        aq = ack or (self.lanes[0].edges[i][j].peer_probe if self.active else 0)
        if aq:
            m['aq'] = aq
        if probe:
            # Unique even probe identifiers request an immediate ranging echo.
            z = x.epoch + x.seq
            m['p'] = z * (z + 1) + 2 * x.epoch
            step = self.steps[i]
            for k, lane in enumerate(self.lanes):
                e = lane.edges[i][j]
                if e.probe and e.expired(step, self.n):
                    if e.retry_window:
                        e.ranged = False
                        e.retry_window = 2 * math.ceil(e.probe_window(self.n))
                    else:
                        e.retry_window = math.ceil(e.probe_window(self.n))
                e.started = x.seq
                e.probe, e.open_ci, e.open_step = m['p'], x.demand[k], step
                e.last_probe, e.open_after_credit = step, e.hold
                e.open_probes[m['p']] = (x.demand[k], step, e.hold)
                if len(e.open_probes) > base['MAX_OPEN_PROBES']:
                    del e.open_probes[next(iter(e.open_probes))]
                e.serial += 1
        self.emit_packet(i, j, m)

    def credit(self, i, j, m):
        x = self.nodes[i]
        old = x.recv[j]
        if m['s'] == old:
            return False
        new = tuple(map(max, old, m['s']))
        if old == new:
            return False
        x.recv[j] = new
        if self.vector and m['g'] > x.accepted[j]:
            x.accepted[j] = m['g']
            self.coupled_in[i].add(j)
            free = [a - b for a, b in zip(x.a, x.reserved)]
            after = [a + v - w for a, v, w in zip(free, new, old)]
            completed = False
            for qty in sorted(x.pressure, key=x.pressure.get, reverse=True):
                if not fits(free, qty) and fits(after, qty):
                    self.reserve(i, j, qty)
                    completed = True
                    break
            if not completed and self.n > 2:
                delta_in = [v - w for v, w in zip(new, old)]
                for qty in sorted(x.pressure, key=x.pressure.get, reverse=True):
                    if any(delta_in[k] and free[k] < qty[k] for k in range(self.K)):
                        part = tuple(min(qty[k], max(0, after[k])) for k in range(self.K))
                        if any(part):
                            self.reserve(i, j, part)
                        break
        for k, v in enumerate(new):
            if v > old[k]:
                x.a[k] += v - old[k]
                edge = self.lanes[k].edges[i][j]
                edge.mark_credit()
        self.audit.received(i, j, m['s'], old)
        return True

    def receive(self, i, j, m):
        advanced = self.credit(i, j, m)
        key, step = (m['e'], m['q']), self.steps[i]
        first = self.lanes[0].edges[i][j]
        fresh = key > first.key
        matched_first = first.match_probe(m.get('aq')) if m['e'] >= first.key[0] else None
        matched = matched_first is not None
        x = self.nodes[i]
        if fresh:
            self.reports[i][j] = m
        if matched:
            x.healing.discard(j)
            if self.vector:
                self.echoed_step[i][j] = max(self.echoed_step[i][j], matched_first[2])
                # A matched probe opened after the booking ends only the hold
                # booked against this peer, plus the local returned-bundle hold.
                for slot in (j, i):
                    if first.started > x.booked[slot]:
                        x.held[slot] = [0] * self.K
                self.anchor[i].setdefault(j, Cut()).observe(i, j, x.attempts, m['d'])
        for k, lane in enumerate(self.lanes):
            e = lane.edges[i][j]
            em = e.match_probe(m.get('aq')) if matched else None
            if fresh:
                was_stale = e.last_seen >= 0 and step - e.last_seen > max(self.n, 2 * GAP, e.limit())
                if m['e'] != e.key[0]:
                    e.new_incarnation(m.get('aq'), clear_open=(e.key[0] >= 0 or m['e'] > 0))
                    e.anchored = False
                    e.u_bar = e.v_bar = e.cycle_bar = 0.
                elif was_stale:
                    e.anchored = False
                    if e.retry_window and not em:
                        e.probe = 0
                        e.last_probe = -1
                        e.retry_window = 0
                if m['r'][k] == x.sent[j][k]:
                    e.unacked_step = -1
                elif m['r'][k] > e.rep_r or e.unacked_step < 0:
                    e.unacked_step = step
                e.key, e.rep_a, e.rep_r, e.dq = key, m['a'][k], m['r'][k], m['c'][k]
                e.last_seen = step
                if m['t'] == 'PL':
                    e.pulse = step
            if matched:
                lane.close_probe(i, e, em)
                self.cuts += int(e.anchored)
            if matched or (fresh and m['t'] == 'PL'):
                lane.observe_cut(i, e, m['c'][k], matched, fresh and m['t'] == 'PL')
        p = m.get('p', 0)
        if self.active and m['e'] == first.key[0] and p > first.peer_probe:
            first.peer_probe = p
        if 'p' in m or advanced or (fresh and (m['t'] == 'PL' or m['r'] != x.sent[j])):
            self.emit(i, j, ack=m.get('p', 0))

    def restart(self, i, omit=None):
        x = self.nodes[i]
        old = x.recv
        x.restore(omit)
        if self.active:
            # recv was RAM. Peers rebuild it by replaying sent high waters.
            x.healing = set(range(self.n)) - {i}
        self.audit.rebooted(i, old)
        if not self.active:
            return
        self.reports[i].clear()
        self.anchor[i].clear()
        self.claim_step[i].clear()
        self.coupled_in[i].clear()
        self.last_own_step[i] = -1
        self.echoed_step[i] = [-1] * self.n
        self.steps[i], self.last_pulse[i] = 0, -1
        for lane in self.lanes:
            lane.edges[i] = [Edge() for _ in self.nodes]
            lane.pool[i] = lane.last_control[i] = 0
        for j in sorted(x.healing):
            self.emit(i, j, 'PL', probe=True)

    @staticmethod
    def complementary(own, peer, qty):
        # Two or more whole copies on every lane allow ordinary bulk flow.
        return (not fits(own, qty) and not fits(peer, qty)
                and all(a + b >= v for a, b, v in zip(own, peer, qty))
                and any(max(a, b) < 2*v for a, b, v in zip(own, peer, qty)))

    @staticmethod
    def rank(attempts, node):
        # Base-2 aging is a design choice. Attempt counts are monotone, but
        # claim eligibility can change as the locally visible pool changes.
        return attempts.bit_length(), node

    def multileg(self, i, j, qty):
        """True when no single holder complements j's bundle, yet the holders
        visible to i cover it together. Pairwise coupling handles the rest."""
        views = {c: m['a'] for c, m in self.reports[i].items() if self.reachable(i, c)}
        views[i] = tuple(max(0, v) for v in self.nodes[i].a)
        target = views[j]
        if fits(target, qty):
            return False
        if any(fits([a + b for a, b in zip(row, target)], qty) for c, row in views.items() if c != j):
            return False
        return fits([sum(col) for col in zip(*views.values())], qty)

    def room(self, i, j, k, plan, step):
        x, e = self.nodes[i], self.lanes[k].edges[i][j]
        flight = x.sent[j][k] - e.rep_r
        if flight and e.unacked_step >= 0 and step - e.unacked_step > e.limit():
            self.stalls += 1
            return 0
        if not e.cycle_bar or e.hold:
            return 0
        return max(0, max(2, math.ceil(2.2 * e.nu_peer() + 1)) - flight - plan[j][k])

    def third_party_confirmed(self, i, j, qty, verify):
        # Pairwise-coverable bundles need no third-party stock confirmation.
        own = [max(0, v) for v in self.nodes[i].a]
        peer = self.reports[i][j]['a']
        if fits([a + b for a, b in zip(own, peer)], qty):
            return True
        step = self.steps[i]
        cstep = self.claim_step[i].setdefault((j, qty), step)
        confirmed = [a + b for a, b in zip(own, peer)]
        missing_peers = []
        for c, rep in self.reports[i].items():
            if c == j or not self.reachable(i, c):
                continue
            if not any(rep['a'][k] and confirmed[k] < qty[k] for k in range(self.K)):
                continue
            edge = self.lanes[0].edges[i][c]
            fresh_limit = max(2 * GAP, math.ceil(3 * edge.w_bar))
            if edge.last_echo >= cstep and step - edge.last_echo <= fresh_limit:
                for k in range(self.K):
                    confirmed[k] += rep['a'][k]
            else:
                missing_peers.append(c)
        if fits(confirmed, qty):
            return True
        verify.update(missing_peers)
        return False

    def couple(self, i, plan):
        """Unblock rejected vectors with stranded stock.

        Pairwise: both sides are short, jointly sufficient and outside the
        ordinary bulk regime, and both endpoints agree on the recipient.
        N-way (n > 2): order feasible claims by strict total causal rank
        (attempts.bit_length(), node_id), protect locally feasible waiting
        bundles, verify third-party cached stock with a fresh echo before
        donating, and converge missing legs onto the global winner.
        Preserve scalar proposals on unrelated edges and resources.
        """
        x, step = self.nodes[i], self.steps[i]
        coupled, verify = {}, set()
        free = [a - b - sum(row[k] for row in plan) for k, (a, b) in enumerate(zip(x.a, x.reserved))]
        reports = self.reports[i]
        pool = self.pool(i)
        feasible = [q for q in x.pressure if fits(pool, q)]
        own = [q for q in feasible if not fits(x.a, q)]
        if own:
            self.last_own_step[i] = step
        mine = self.rank(x.attempts, i) if own else (0, i)
        peer_info = {}
        active_claims = set()
        for j, m in reports.items():
            cut = self.anchor[i].get(j)
            if not cut or not self.reachable(i, j):
                continue
            b, width = m['b'], self.K + 1
            blocked = {b[z:z+self.K]: b[z+self.K] for z in range(0, len(b), width)}
            remote = {q: seen for q, seen in blocked.items() if fits(pool, q)}
            theirs = self.rank(m['d'], j) if remote else (0, j)
            peer_info[j] = (m, cut, blocked, remote, theirs)
            for q in remote:
                active_claims.add((j, q))
        for key in list(self.claim_step[i]):
            if key not in active_claims:
                del self.claim_step[i][key]
        top_rank = mine
        top_peer = None
        for j, (m, cut, blocked, remote, theirs) in peer_info.items():
            if remote and theirs > top_rank:
                top_rank = theirs
                top_peer = j
        # Keep legs needed by any locally-feasible waiting bundle out of N-way donations.
        if self.n > 2:
            keep_local = [0] * self.K
            for q in feasible:
                if fits(x.a, q):
                    for k, v in enumerate(q):
                        keep_local[k] = max(keep_local[k], v)
            if any(keep_local):
                for k, v in enumerate(keep_local):
                    if v:
                        free[k] = min(free[k], max(0, x.a[k] - max(x.reserved[k], v) - sum(row[k] for row in plan)))
            # If a single peer holds the unique global causal rank, prevent scalar
            # proposals to lower-ranked peers from starving the winner's needed legs.
            if top_peer is not None:
                tm, _, _, tremote, _ = peer_info[top_peer]
                top_qty = max(tremote, key=tremote.get)
                for k, v in enumerate(top_qty):
                    deficit_k = max(0, v - tm['a'][k])
                    if not deficit_k or free[k] >= deficit_k:
                        continue
                    for other in peer_info:
                        if other == top_peer or not plan[other][k]:
                            continue
                        take = min(plan[other][k], deficit_k - free[k])
                        plan[other][k] -= take
                        free[k] += take
        # Larger monotone rank wins. Arrival order is not a tie breaker.
        for j in sorted(peer_info, key=lambda peer: peer_info[peer][4], reverse=True):
            m, cut, blocked, remote, theirs = peer_info[j]
            earlier = m.get('u', (0,) * self.K)
            # Apply the same deficit budget to competing scalar proposals.
            # Leave independent traffic and subsequent successful orders alone.
            if blocked and max(blocked.values()) == m['d']:
                for k, amount in enumerate(plan[j]):
                    if not amount or not any(q[k] for q in blocked):
                        continue
                    if not remote and len(reports) == self.n - 1:
                        limit = 0
                    elif earlier[k] and remote and m['c'][k] <= max(q[k] for q in remote):
                        missing = max(q[k] for q in remote) - m['a'][k] - earlier[k]
                        limit = max(0, missing - (x.sent[j][k] - m['r'][k]))
                    else:
                        continue
                    plan[j][k] = min(amount, limit)
                    free[k] += amount - plan[j][k]
            # A multi-leg sink (or the global causal-rank winner for n > 2) keeps
            # its partial legs out of scalar flow toward lower-ranked peers.
            if mine > theirs:
                for qty in own:
                    if not ((self.n > 2 and mine == top_rank) or self.multileg(i, i, qty)):
                        continue
                    for k, v in enumerate(qty):
                        keep = max(0, plan[j][k] - max(0, x.a[k] - v)) if v else 0
                        plan[j][k] -= keep
                        free[k] += keep
            # Async cuts can freeze in mutual deference: each endpoint votes
            # the other as recipient. Once the local vote survived a further
            # matched cut, the monotone (rank, id) key picks one recipient.
            defer = cut.vote == j + 1 and m['w'] == i + 1 and cut.steady > 0
            mono_mine, mono_theirs = self.rank(x.attempts, i), self.rank(m['d'], j)
            # Once both sides agree, keep the receiver's complementary units
            # out of counterflow while the missing pieces are travelling.
            if (self.n == 2 or mine >= top_rank) and (
                    cut.vote == m['w'] == i + 1 or (defer and mono_mine > mono_theirs)):
                for qty in own:
                    if not self.complementary(x.a, m['a'], qty):
                        continue
                    for k, v in enumerate(qty):
                        keep = max(0, plan[j][k] - max(0, x.a[k] - v))
                        plan[j][k] -= keep
                        free[k] += keep
            if self.n > 2 and (j in self.coupled_in[i] or any(x.held[j])):
                continue
            paired = False
            if (self.n == 2 or theirs >= top_rank) and (
                    cut.vote == j + 1 and (m['w'] == j + 1 or (defer and mono_theirs > mono_mine))):
                for qty in sorted(remote, key=remote.get, reverse=True):
                    if not self.complementary(x.a, m['a'], qty):
                        continue
                    deficit = [max(0, v - a) for v, a in zip(qty, m['a'])]
                    need = [max(0, v - earlier[k] - (x.sent[j][k] - m['r'][k]) - plan[j][k])
                            for k, v in enumerate(deficit)]
                    if not any(need) or not fits(free, need):
                        continue
                    if all(self.room(i, j, k, plan, step) >= v for k, v in enumerate(need) if v):
                        for k, v in enumerate(need):
                            if v:
                                plan[j][k] += v
                                free[k] -= v
                                coupled[j, k] = 1
                        paired = True
                        break
            if paired or not remote:
                continue
            if j in self.coupled_in[i] or any(x.held[j]):
                continue
            if self.n > 2 and not own and self.last_own_step[i] >= 0 and self.echoed_step[i][j] <= self.last_own_step[i]:
                verify.add(j)
                continue
            top_deficit = None
            if self.n > 2 and top_peer is not None and j != top_peer:
                tm, _, _, tremote, _ = peer_info[top_peer]
                top_qty = max(tremote, key=tremote.get)
                top_deficit = [max(0, v - a) for v, a in zip(top_qty, tm['a'])]
            for qty in sorted(remote, key=remote.get, reverse=True):
                gateway = not any(a and v for a, v in zip(m['a'], qty))
                rank_winner = self.n > 2 and theirs == top_rank and theirs > mine and not fits(m['a'], qty)
                # A gateway must not pull an assembled ticket away from a
                # waiting buyer. Ordinary scalar flow still serves excess.
                if gateway and not rank_winner and (
                        qty in x.pressure or (x.attempts and not x.pressure and cut.vote == i + 1)):
                    continue
                # A partial holder can also finish from a single complete donor
                # when no feasible local buyer is waiting for those resources.
                uncontested = not gateway and not feasible and fits(x.a, qty)
                if not (rank_winner or uncontested or self.multileg(i, j, qty)
                        or (gateway and sum(bool(v) for v in qty) > 1)
                        or (x.pressure and not own and self.complementary(x.a, m['a'], qty))):
                    continue
                if not self.third_party_confirmed(i, j, qty, verify):
                    continue
                legs = 0
                for k, v in enumerate(qty):
                    if not v or free[k] <= 0 or m['a'][k] >= v:
                        continue
                    if theirs < mine and any(q[k] for q in own):
                        continue
                    if top_deficit is not None and top_deficit[k] > 0:
                        continue
                    want = v - m['a'][k] - earlier[k] - (x.sent[j][k] - m['r'][k]) - plan[j][k]
                    give = min(want, free[k])
                    if give > 0:
                        give = min(give, self.room(i, j, k, plan, step))
                    if give > 0:
                        plan[j][k] += give
                        free[k] -= give
                        coupled[j, k] = 2
                        legs += 1
                if legs:
                    self.nway += legs
                    break
        return coupled, verify

    def wake(self, i, drain):
        self.steps[i] += 1
        x, step = self.nodes[i], self.steps[i]
        if self.vector:
            for slot, deadline in enumerate(x.hold_until):
                if deadline and step > deadline:
                    x.held[slot] = [0] * self.K
                    x.hold_until[slot] = 0
        plan = [[0] * self.K for _ in self.nodes]
        coupled_legs, verify = {}, set()
        if not drain and any(v > 0 for v in x.a):
            for k, lane in enumerate(self.lanes):
                if x.a[k] <= 0:
                    continue
                if step - lane.last_control[i] < 2 and not any(
                        m['a'][k] == 0 or m['t'] == 'PL' for m in self.reports[i].values()):
                    continue
                lane.propose(i, x, k, plan)
            if self.vector:
                coupled_legs, verify = self.couple(i, plan)
        for j, row in enumerate(plan):
            if i == j:
                continue
            e = self.lanes[0].edges[i][j]
            probe = (e.due(step, self.n) or j in verify) and (not e.probe or e.expired(step, self.n))
            # Recovery ST replays existing debits. A healing peer cannot be a
            # target for a fresh grant on that edge until it closes a probe.
            if j in x.healing or (j in self.reports[i] and self.reports[i][j]['h']):
                row = [0] * self.K
            if any(row):
                coupled = 0
                for k, v in enumerate(row):
                    if not v:
                        continue
                    edge = self.lanes[k].edges[i][j]
                    assert x.sent[j][k] - edge.rep_r + v <= max(2, math.ceil(2.2 * edge.nu_peer() + 1))
                    if edge.unacked_step < 0:
                        edge.unacked_step = step
                    self.last += int(x.a[k] == 1)
                    if (j, k) in coupled_legs:
                        coupled = max(coupled, coupled_legs[j, k])
                        edge.served = (edge.key[0], edge.dq)
                delta = tuple(row)
                assert all(a - b >= v for a, b, v in zip(x.a, x.reserved, delta) if v)
                x.debit('send', (j, coupled), delta)
                self.audit.moved(i, j, delta, coupled)
            if probe or any(row):
                self.emit(i, j, probe=probe)


@dataclass(frozen=True)
class Case:
    name: str
    n: int
    K: int
    C: int | tuple
    duration: int
    requests: int
    trap: bool = False
    micro: bool = False
    split: tuple = ()
    nway: bool = False
    crash: bool = False
    shift: bool = False
    refunds: bool = False
    balanced: bool = False

    @property
    def rail(self):
        return isinstance(self.C, int)

    @property
    def capacity(self):
        return (self.C,) * self.K if self.rail else self.C


CASES = (
    Case('V1_complementary_trap', 2, 6, 1, 40, 32, trap=True),
    Case('V1b_complementary_bulk', 2, 6, 10, 80, 100, trap=True),
    Case('V2_12306_mixed_rush', 5, 9, 120, 100, 320),
    Case('V3_hotspot_shift', 5, 6, 96, 100, 240, shift=True),
    Case('V4_partition_skewed_clock', 3, 6, 120, 100, 144, split=(20, 72)),
    Case('V5_crash_reboot', 4, 6, 96, 110, 240, crash=True),
    Case('V6_micro_last_seat', 3, 4, 4, 50, 60, micro=True),
    Case('V7_refund_recirculation', 2, 6, 12, 120, 268, refunds=True),
    Case('V8a_mismatch_recovery', 2, 4, (8, 16, 3, 8), 200, 400, refunds=True),
    Case('V8b_balanced_layout', 2, 4, (8, 16, 3, 8), 200, 400, refunds=True, balanced=True),
    Case('V9_nway_3leg_starvation', 3, 3, 1, 60, 36, nway=True),
    Case('V9b_nway_4leg_starvation', 4, 4, 1, 80, 48, nway=True),
)
SEEDS = range(1, 11)


def distribute(sc, method):
    if method == CENTRAL:
        return [list(sc.capacity)] + [[0] * sc.K for _ in range(sc.n - 1)]
    if sc.balanced:
        return [[v // 2 for v in sc.capacity], [v - v // 2 for v in sc.capacity]]
    if not sc.rail:
        cpu, ram, gpu, nvme = sc.capacity
        return [[cpu, ram, 0, nvme // 2], [0, 0, gpu, nvme - nvme // 2]]
    if sc.trap:
        return [[sc.C * int(k % 2 == i) for k in range(sc.K)] for i in range(sc.n)]
    if sc.micro:
        return [[1] * sc.K, [2, 1, 2, 1], [1, 2, 1, 2]]
    if sc.nway:
        # Node i holds only leg i. No pair of nodes can cover a full ticket.
        return [[sc.C * int(k == i) for k in range(sc.K)] for i in range(sc.n)]
    return [[sc.C // sc.n + int(i < sc.C % sc.n)] * sc.K for i in range(sc.n)]


JOBS = ((1, 2, 0, 1), (2, 4, 1, 2), (4, 8, 2, 2), (1, 6, 0, 2))


def workload(sc, seed):
    rng = random.Random(seed * 104729 + 3)
    if not sc.rail:
        out = []
        for t in sorted(rng.uniform(0, sc.duration) for _ in range(sc.requests)):
            hot = int(t // 50) % 2
            i = hot if rng.random() < .65 else 1 - hot
            qty = rng.choices(JOBS, weights=(1, 5, 3, 1))[0]
            out.append((t, i, qty, t + rng.uniform(6, 14)))
        return out
    full = (1,) * sc.K
    if sc.refunds:
        # Each node sells six complete layers before the first wake. Four
        # layers use three adjacent tickets. Cancel opposite halves in waves.
        out = []
        for i in range(sc.n):
            out.extend([(.01, i, full, None), (.01, i, full, 12 + 4*i)])
            for wave in range(4):
                for l, r in ((0, 1), (1, 3), (3, 6)):
                    cancel = (l < 3) == (i == 0)
                    end = 25 + 21*wave + rng.uniform(0, 2) if cancel else None
                    out.append((.02, i, interval(sc.K, l, r), end))
        for k in range((sc.requests - len(out)) // 2):
            t = k + rng.uniform(.3, .7)
            for i in rng.sample(range(sc.n), sc.n):
                out.append((t, i, full, None))
        return out
    if sc.trap or sc.micro or sc.nway:
        # Paired equal demand is the adversarial symmetry, with independently
        # jittered burst positions and shuffled order of arrivals at each burst.
        out = []
        for b in range(sc.requests // sc.n):
            t = (b + rng.uniform(.35, .65)) * sc.duration * sc.n / sc.requests
            for i in rng.sample(range(sc.n), sc.n):
                out.append((t, i, full, None))
        return out
    out = []
    for t in sorted(rng.uniform(0, sc.duration) for _ in range(sc.requests)):
        if sc.split:
            i = rng.randrange(sc.n)
        else:
            hot = 1 if sc.crash else (4 if sc.shift and t >= sc.duration / 2 else 0)
            i = hot if rng.random() < (.72 if sc.crash or sc.shift else .56) else rng.randrange(sc.n)
        u = rng.random()
        if u < .32:
            l, r = 0, sc.K
        elif sc.shift and u < .76:
            l, r = (0, 3) if i == 0 else (3, 6)
        else:
            length = rng.randint(1, 2) if u > .68 else rng.randint(3, sc.K - 1)
            l = rng.randrange(sc.K - length + 1)
            r = l + length
        out.append((t, i, interval(sc.K, l, r), None))
    return out


class Simulation:
    """Only the harness knows simulation coordinates, skew and fault windows."""
    def __init__(self, sc, method, seed, record=False, replay=False, initial=None):
        self.sc, self.method = sc, method
        self.rng = random.Random(7919 * seed + 17)
        self.rates = [1.] * sc.n
        if sc.split:
            self.rates[:2] = [2.5, .4]
        self.queue, self.seq, self.now = [], 0, 0.
        self.record, self.replay = record, replay
        self.inputs, self.outputs = [], []
        self.wire = ZeroTimeWireAuditor(sc.n, sc.K)
        self.emitted = self.duplicates = self.drops = 0
        self.attempts = self.false = self.part = self.part_ok = self.down_reject = 0
        self.acks, self.releases = {}, set()
        self.rebooked = 0
        self.down = set()
        self.crashed = self.restored = self.lost_receipts = 0
        rows = distribute(sc, method) if initial is None else initial
        nodes = [Node(row, sc.n) for row in rows]
        self.audit = Auditor(nodes, sc.capacity, sc.rail)
        self.field = Field(nodes, method, self.send, self.audit)

    def at(self, t, kind, *args):
        self.seq += 1
        heapq.heappush(self.queue, (t, self.seq, kind, args))

    def partition(self):
        p = self.sc.split
        return bool(p and p[0] <= self.now < p[1])

    def send(self, i, j, m):
        self.emitted += 1
        payload = self.wire.check(i, j, m)
        if self.record or self.replay:
            self.outputs.append((i, j, payload))
        if self.replay:
            return
        if self.partition() and 0 in (i, j):
            self.drops += 1
            return
        copies = 1 + int(self.rng.random() < .07)
        if copies == 2:
            self.duplicates += 1
            self.wire.bytes += 28 + len(payload)
        for _ in range(copies):
            if self.rng.random() < (.12 if self.sc.crash else .03):
                self.drops += 1
                continue
            delay = self.rng.uniform(.65, 1.35)
            if self.rng.random() < .08:
                delay += self.rng.uniform(0, 3)
            self.at(self.now + delay, 'message', j, i, m)

    def arrive(self, i, order):
        self.attempts += 1
        part = self.partition()
        self.part += int(part)
        # Ideal pooled oracle: instantaneous reliable access whenever connected.
        # No replication, queue, RPC traffic or majority checks are charged.
        if i in self.down:
            self.down_reject += 1
            ok = False
        elif self.method == CENTRAL:
            # Isolated minority leader cannot commit without a majority quorum.
            quorum = not part or 1 >= self.sc.n // 2 + 1
            ok = quorum and 0 not in self.down and self.field.request(0, order)
        else:
            ok = self.field.request(i, order)
        self.part_ok += int(ok and part)
        if ok:
            oid, qty = order
            assert oid not in self.acks
            self.acks[oid] = (0 if self.method == CENTRAL else i, qty)
            if self.sc.rail and self.releases and qty == (1,) * self.sc.K:
                self.rebooked += 1
        else:
            self.false += int(all(a + v <= c for a, v, c in
                                  zip(self.audit.total, order[1], self.sc.capacity)))

    def dispatch(self, kind, args):
        i = args[0]
        if kind == 'tick':
            self.at(self.now + 1 / self.rates[i], 'tick', i)
            kind, args = 'wake', (i, self.now >= self.sc.duration)
        if kind in ('wake', 'message') and i in self.down:
            return
        if kind == 'message' and self.partition() and 0 in args[:2]:
            self.drops += 1
            return
        if self.record:
            self.inputs.append((kind, args))
        if kind == 'wake':
            self.field.wake(*args)
        elif kind == 'arrival':
            self.arrive(*args)
        elif kind == 'release':
            _, oid = args
            if oid in self.acks:
                owner, _ = self.acks[oid]
                ok = self.field.release_order(owner, oid)
                assert ok and oid not in self.releases
                self.releases.add(oid)
        elif kind == 'message':
            _, j, m = args
            x = self.field.nodes[i]
            if (self.sc.crash and i == 1 and not self.crashed and self.now >= self.sc.duration / 3
                    and any(a > b for a, b in zip(x.consumed, x.init))
                    and any(a > b for a, b in zip(m['s'], x.recv[j]))):
                # Actual importer, credited a fresh vector but has not ACKed it.
                assert self.field.credit(i, j, m)
                self.crash(i)
            else:
                self.field.receive(*args)
        elif kind == 'crash':
            self.crash(i)
        elif kind == 'restart':
            x = self.field.nodes[i]
            before = sum(map(sum, x.recv))
            self.field.restart(i)
            self.lost_receipts = before - sum(map(sum, x.recv))
            self.down.remove(i)
            self.restored += 1
        else:
            raise AssertionError(kind)

    def crash(self, i):
        self.down.add(i)
        self.crashed += 1
        self.at(self.now + 7, 'restart', i)

    def settle(self, horizon=60):
        # Drain-only wakes and peer replies until every rebooted node healed.
        end = self.now + horizon
        while self.queue and self.queue[0][0] <= end and any(x.healing for x in self.field.nodes):
            self.now, _, kind, args = heapq.heappop(self.queue)
            self.dispatch(kind, args)
        assert not any(x.healing for x in self.field.nodes), 'heal incomplete'

    def run(self, requests):
        for oid, (t, i, qty, end) in enumerate(requests):
            assert 0 <= i < self.sc.n and len(qty) == self.sc.K and any(qty)
            assert all(type(v) is int and v >= 0 for v in qty)
            self.at(t, 'arrival', i, (oid, qty))
            if end is not None and end <= self.sc.duration:
                assert t < end
                self.at(end, 'release', i, oid)
        if self.field.active:
            for i in range(self.sc.n):
                self.at(.05 / self.rates[i], 'tick', i)
        elif self.sc.crash:
            self.at(self.sc.duration / 3, 'crash', 1)
        end = self.sc.duration + 60
        while self.queue and self.queue[0][0] <= end:
            self.now, _, kind, args = heapq.heappop(self.queue)
            if kind == 'release' and self.sc.rail and self.sc.refunds and not self.releases:
                assert tuple(self.audit.total) == self.sc.capacity, 'incomplete prefill'
            self.dispatch(kind, args)
        assert self.attempts == len(requests)
        assert self.releases == {oid for oid in self.acks if requests[oid][3] is not None
                                 and requests[oid][3] <= self.sc.duration}
        if self.sc.crash:
            assert self.crashed == self.restored == 1, ('crash not exercised', self.method)
            if self.field.active:
                assert self.lost_receipts > 0 and not self.field.nodes[1].healing
        self.finish()

    def finish(self):
        assert self.acks == self.audit.orders, 'client ACK set differs from confirmed orders'
        assert self.releases == self.audit.released
        self.audit.finish()
        assert self.emitted == self.wire.checked
        assert not self.down
        # Count any reversal on a directed pair and segment, including those
        # caused by real demand shifts. No arbitrary physical-time window.
        history = {}
        self.reversals = self.coupled = self.nway = self.bundle_reversals = 0
        for i, j, delta, is_bundle in self.audit.transfers:
            self.coupled += int(bool(is_bundle))
            self.nway += int(is_bundle == 2)
            for k, v in enumerate(delta):
                if not v:
                    continue
                pair = (min(i, j), max(i, j), k)
                last, kind = history.get(pair, (i, 0))
                self.reversals += int(last != i)
                # A bundle leg sent back over the lane it arrived on.
                self.bundle_reversals += int(last != i and bool(kind or is_bundle))
                history[pair] = (i, is_bundle)


    def metrics(self):
        left = self.sc.C - max(self.audit.total) if self.sc.rail else 0
        return dict(ok=len(self.acks), false=self.false, legs=sum(self.audit.total),
                    rebooked=self.rebooked, net=tuple(self.audit.total),
                    jobs=tuple(sum(qty == job for _, qty in self.acks.values()) for job in JOBS),
                    released=len(self.releases), active=len(self.acks)-len(self.releases),
                    full_left=left, part=self.part, part_ok=self.part_ok, turns=self.audit.turns, pingpong=self.audit.pingpong,
                    flips=sum(c.flips for row in self.field.anchor for c in row.values()),
                    moves=len(self.audit.transfers), coupled=self.coupled, reverse=self.reversals,
                    bundle_reverse=self.bundle_reversals,
                    nway=self.nway, nway_turns=self.audit.nway_turns, nway_pingpong=self.audit.nway_pingpong,
                    cycle_pingpong=self.audit.cycle_pingpong,
                    rank_bits=sum(x.attempts.bit_length() for x in self.field.nodes),
                    dups=self.duplicates, drops=self.drops,
                    seat_switches=self.audit.seat_switches, seat_conflicts=self.audit.seat_conflicts,
                    seat_cells=self.audit.seat_cells,
                    last=self.field.last,
                    stalls=self.field.stalls + sum(l.stalls for l in self.field.lanes),
                    checks=self.audit.checks, pkts=self.emitted, wire=self.wire.bytes,
                    lost=self.lost_receipts, down=self.down_reject, cuts=self.field.cuts)


def test_wire():
    w = ZeroTimeWireAuditor(2, 2)
    valid = dict(t='ST', f=0, e=0, q=1, h=0, s=(0, 0), r=(0, 0), a=(1, 0), c=(1, 1))
    w.check(0, 1, valid)
    invalid = [dict(ms=1), dict(timestamp=0), dict(rate=1), dict(t='TIME'), dict(p=True),
               dict(s=(1.0, 0)), dict(a=(-1, 1)), dict(r=(0,)), dict(c=(1, False)),
               dict(b=(0, 0, 1)), dict(b=(1, 1)), dict(w=3), dict(b=(0, 2, .5)), dict(g='1'), dict(d=2.5),
               dict(u=(1,)), dict(u=(0, 1.0)), dict(u=(-1, 0))]
    for bad in invalid:
        try:
            w.check(0, 1, {**valid, **bad})
        except AssertionError:
            continue
        raise AssertionError(('wire accepted malformed packet', bad))
    assert w.checked == 1
    return len(invalid)


def test_seats():
    orders = [(19, 2, 5), (5, 0, 2), (4, 1, 4)]
    seats = assign_seats_interval_graph(orders, 2)
    assert seats[19] == seats[5]
    verify_seats(orders, seats, 2, 5)
    for bad in ({19: 0, 5: 0, 4: 0}, {19: 2, 5: 0, 4: 1}, {19: 0, 5: 0}):
        try:
            verify_seats(orders, bad, 2, 5)
        except AssertionError:
            continue
        raise AssertionError('invalid seating accepted')
    legs = {(oid, k): seats[oid] for oid, l, r in orders for k in range(l, r)}
    assert seat_audit(orders, legs, 2, 5) == (0, 0, 8)
    switched = {**legs, (4, 2): 1 - seats[4]}
    clash = {**legs, (19, 2): seats[4]}
    assert seat_audit(orders, switched, 2, 5)[0] == 2
    assert seat_audit(orders, clash, 2, 5)[1] >= 1
    try:
        assign_seats_interval_graph(orders, 1)
    except ValueError:
        pass
    else:
        raise AssertionError('uncolorable clique accepted')
    # Multi-seat party orders (qty > 1) expand to one boarding-time seat per passenger.
    sc = Case('party seats', 2, 3, 3, 20, 2)
    sim = Simulation(sc, VECTOR, 1, initial=((3, 3, 3), (0, 0, 0)))
    sim.run([(1, 0, (2, 2, 0), None), (2, 0, (1, 1, 1), None)])
    assert len(sim.acks) == 2 and sim.audit.seat_switches == 0 and sim.audit.seat_conflicts == 0
    assert sim.audit.seat_cells == 7


def test_partial_healing():
    nodes = [Node(row, 3) for row in ((0, 0), (2, 0), (0, 2))]
    audit, wire = Auditor(nodes, (2, 2), True), ZeroTimeWireAuditor(3, 2)
    queue = []

    def send(i, j, msg):
        wire.check(i, j, msg)
        queue.append((j, i, msg))

    field = Field(nodes, VECTOR, send, audit)

    def deliver(block=None):
        while queue:
            i, j, msg = queue.pop(0)
            if block not in (i, j):
                field.receive(i, j, msg)

    for i, qty in ((1, (2, 0)), (2, (0, 1))):
        nodes[i].debit('send', (0, 0), qty)
        audit.moved(i, 0, qty, 0)
        field.emit(i, 0)
        deliver()
    assert field.request(0, (0, (0, 1)))
    field.restart(0)
    deliver(block=2)
    x = nodes[0]
    assert x.a == [2, -1] and x.healing == {2}
    for oid in (1, 2):
        assert not field.request(1, (oid, (1, 0)))
        deliver(block=2)
        field.wake(0, False)
        deliver(block=2)
    assert x.sent[1] == (1, 0) and x.a == [1, -1]
    field.emit(0, 2, probe=True)
    deliver()
    assert not x.healing and x.a == [1, 0]
    audit.finish()


def test_competing_bundles():
    # Sell the fourth leg before gossip. Only the three-leg ticket can fit.
    # The gateway retries just once, well after two idle probe rounds.
    sc = Case('competing bundles', 3, 4, 1, 80, 4)
    feasible = (1, 1, 1, 0)
    requests = [(0, 0, (0, 0, 0, 1), None), (.01, 0, (1, 1, 1, 1), None),
                (.02, 2, feasible, None), (75, 2, feasible, None)]
    packets = 0
    for initial in (((1, 0, 0, 1), (0, 1, 0, 0), (0, 0, 1, 0)),
                    ((1, 0, 0, 1), (0, 1, 1, 0), (0, 0, 0, 0))):
        for seed in SEEDS:
            sim = Simulation(sc, VECTOR, seed, initial=initial)
            sim.run(requests)
            assert set(sim.acks) == {0, 3} and sim.acks[3] == (2, feasible)
            assert sim.nway and not sim.audit.seat_switches and not sim.audit.seat_conflicts
            assert sim.emitted == sim.wire.checked > 0
            packets += sim.emitted
    print(f'PASS competing (1,1,1,1) vs (1,1,1,0) partial+empty gateway starved=0/{2*len(SEEDS)} '
          f'oversells=0 leaks=0 seat_switches=0 wire_audited={packets}/{packets}')


def test_infeasible_competitor():
    # Three valid sales leave (1,1,0) and (0,1,0) before the first wake.
    sc = Case('infeasible competitor', 2, 3, 2, 1000, 2003)
    feasible = (1, 1, 0)
    requests = [(0, 0, (0, 0, 1), None), (0, 1, (0, 0, 1), None), (0, 1, (1, 0, 0), None)]
    for t in range(sc.duration):
        requests.extend([(t + .5, 0, (1, 1, 1), None), (t + .5, 1, feasible, None)])
    moves = misses = 0
    for seed in SEEDS:
        sim = Simulation(sc, VECTOR, seed)
        sim.run(requests)
        assert len(sim.acks) == 4 and {0, 1, 2} <= sim.acks.keys()
        assert sim.acks[max(sim.acks)] == (1, feasible) and sim.audit.transfers
        assert sim.field.nodes[0].demand == [0, 0, 1]
        moves += len(sim.audit.transfers)
        misses += sim.false
    print(f'PASS two-node (1,1,1) vs (1,1,0) fulfilled={len(SEEDS)}/{len(SEEDS)} '
          f'transfers={moves} false={misses}/{sc.duration * len(SEEDS)} oversells=0 leaks=0')


def test_grant_budget():
    sc = Case('two donors', 3, 2, 2, 80, 1)
    for seed in SEEDS:
        sim = Simulation(sc, VECTOR, seed, initial=((1, 1), (1, 1), (0, 0)))
        sim.run([(20, 2, (1, 1), None)])
        assert len(sim.audit.transfers) == 1 and sim.field.nodes[2].a == [1, 1]
        # Drop every echo after booking. Only the local reservation expires.
        f = sim.field
        x = f.nodes[2]
        f.reserve(2, 0, (1, 1))
        assert x.reserved == [1, 1]
        while f.steps[2] <= x.hold_until[0]:
            f.wake(2, True)
        assert x.reserved == [0, 0] and x.a == [1, 1]
        sim.finish()


def test_last_unit():
    sc = Case('cold donor', 2, 1, 2, 64, 64)
    for method in (SCALAR, VECTOR):
        sim = Simulation(sc, method, 1)
        sim.run([(i + .5, 1, (1,), None) for i in range(sc.requests)])
        assert len(sim.audit.orders) == 2 and sim.audit.transfers == [(0, 1, (1,), False)]
        assert sim.field.last == 1


def test_demand_priority():
    sc = CASES[0]
    for hot in (0, 1):
        sim = Simulation(sc, VECTOR, 1)
        sim.run([(t + .5, i, (1,)*sc.K, None) for t in range(0, sc.duration, 2) for i in (0, 1, hot)])
        assert len(sim.audit.transfers) == len(sim.acks) == 1
        i, j, delta, coupled = sim.audit.transfers[0]
        assert coupled and (i, j) == (1 - hot, hot) and sum(delta) == sc.K // 2
        assert next(iter(sim.acks.values()))[0] == hot


def snapshot(sim):
    rows = [(x.a, x.consumed, x.returned, x.active, x.sent, x.recv, x.wal, x.reserved) for x in sim.field.nodes]
    return json.dumps((rows, sim.acks, sorted(sim.releases), sim.audit.transfers), separators=(',', ':')).encode()


def test_replay(sc, seed):
    source = Simulation(sc, VECTOR, seed, record=True)
    source.run(workload(sc, seed))
    assert bool(source.releases) == sc.refunds
    assert source.duplicates and source.drops
    if not sc.balanced:
        assert source.coupled
    expected = snapshot(source)
    schedules = []
    for rates in ([1.] * sc.n, [2.5, .4] + [1.] * (sc.n - 2)):
        replay = Simulation(sc, VECTOR, seed, replay=True)
        replay.rates = rates
        # Replay supplies the wake order as well as the deliveries. Each local
        # scheduler advances independently. No fresh network delivery is allowed.
        due = [.05 / rate for rate in rates]
        for kind, args in source.inputs:
            if kind == 'wake':
                i = args[0]
                replay.now = due[i]
                due[i] += 1 / replay.rates[i]
            replay.dispatch(kind, args)
        replay.finish()
        schedules.append(due)
        assert snapshot(replay) == expected and replay.outputs == source.outputs
        assert replay.wire.checked == source.wire.checked == len(source.outputs)
    assert schedules[0] != schedules[1]
    print(f'PASS causal replay {sc.name} 2/2 events={len(source.inputs)} packets={len(source.outputs)} '
          f'transfers={len(source.audit.transfers)} coupled={source.coupled} releases={len(source.releases)}')


def test_refund_recovery():
    # Replay the same sale with durable and deliberately broken refund paths.
    # The external ACK ledger survives both faults, even when the WAL is stale.
    mutable = stale = 0
    for seed in SEEDS:
        sc = CASES[8] if seed % 2 else CASES[7]
        for naive in (False, True):
            sim = Simulation(sc, VECTOR, seed)
            sim.run(workload(sc, seed))
            oid = max((o for o in sim.acks if o not in sim.releases), key=lambda o: sum(sim.acks[o][1]))
            i, qty = sim.acks[oid]
            x = sim.field.nodes[i]
            assert not sim.field.release_order(1 - i, oid)
            assert not sim.field.release_order(i, -1)
            if naive:
                x.active.pop(oid)
                for k, v in enumerate(qty):
                    x.consumed[k] -= v
                    x.a[k] += v
                try:
                    sim.audit.released_ack(i, oid)
                except AssertionError as exc:
                    if str(exc) != 'consumed regression':
                        raise
                    mutable += 1
                try:
                    sim.field.restart(i)
                except AssertionError as exc:
                    if str(exc) != 'returned regression':
                        raise
                    stale += 1
            else:
                balance = x.a.copy()
                sim.dispatch('release', (i, oid))
                sim.field.restart(i)
                assert not any(map(any, x.recv)) and x.healing, 'recv must be volatile'
                sim.settle()
                assert x.a == [a + v for a, v in zip(balance, qty)]
                assert not sim.field.release_order(i, oid)
                sim.arrive(i, (sc.requests, qty))
                assert sc.requests in sim.acks and x.a == balance
                sim.finish()
    assert mutable == stale == len(SEEDS)
    print(f'PASS durable refund/reboot/reuse={len(SEEDS)}/{len(SEEDS)} duplicate, foreign and unknown rejected')
    print(f'PASS naive-mutable-refund detected={mutable}/{len(SEEDS)} stale_replay={stale}/{len(SEEDS)} missed=0')


def negative_controls():
    sc = next(c for c in CASES if c.crash)
    for mode, kind in (('consumed', 'order'), ('sent', 'send')):
        caught = packets = 0
        for seed in SEEDS:
            # Run through real importer failure, drain, and positive audit first.
            # Then lose only the selected durable entries at a second reboot.
            sim = Simulation(sc, VECTOR, seed)
            sim.run(workload(sc, seed))
            packets += sim.wire.checked
            victim = max(range(sc.n), key=lambda i: sum(row[0] == kind for row in sim.field.nodes[i].wal))
            assert any(row[0] == kind for row in sim.field.nodes[victim].wal)
            try:
                sim.field.restart(victim, omit=kind)
            except AssertionError as exc:
                if str(exc) != mode + ' regression':
                    raise
                caught += 1
        assert caught == len(SEEDS)
        print(f'PASS noWAL-{mode} detected={caught}/{len(SEEDS)} missed=0 audited_packets={packets}')
    # Verify >= 3-node directed zero-progress coupled cycle detection.
    nodes = [Node(row, 3) for row in ((1, 0), (1, 0), (1, 0))]
    aud = Auditor(nodes, (3, 0), True)
    for src, dst in ((0, 1), (1, 2), (2, 0)):
        nodes[src].debit('send', (dst, 2), (1, 0))
        aud.moved(src, dst, (1, 0), 2)
    assert aud.cycle_pingpong == 1 and aud.nway_pingpong == 1
    print('PASS 3-node cyclic pingpong auditor detected=1/1')


def report(sc, results):
    print(f'\n{sc.name} N={sc.n} K={sc.K} C={sc.C} requests={sc.requests * len(SEEDS)}')
    if not sc.rail:
        print(f'  total={sc.capacity} per_node_static_scalar_vector={distribute(sc, STATIC)}')
    print('method orders min..max released active false occupied full_left moves coupled reversals '
          'turns max_turns pingpong last stalls packets bytes checks')
    for method, rows in results.items():
        totals = {k: sum(row[k] for row in rows) for k in rows[0] if k not in ('net', 'jobs')}
        sales = [row['ok'] for row in rows]
        print(method, totals['ok'], f'{min(sales)}..{max(sales)}', totals['released'], totals['active'],
              totals['false'], totals['legs'] if sc.rail else '-', totals['full_left'] if sc.rail else '-',
              totals['moves'], totals['coupled'], totals['reverse'], totals['turns'], max(r['turns'] for r in rows),
              *(totals[k] for k in ('pingpong', 'last', 'stalls', 'pkts', 'wire', 'checks')))
        if sc.split:
            print('  partition accepted=%d/%d (%.3f%%)' % (totals['part_ok'], totals['part'],
                                                          100 * totals['part_ok'] / totals['part']))
        if sc.crash:
            print(f"  reboots={len(rows)} down_rejections={totals['down']} receipt_units_rebuilt={totals['lost']}")
        if sc.refunds and sc.rail:
            print(f"  full_after_refunds={totals['rebooked']} above_full_refunds={totals['rebooked'] - 2*len(rows)}")
        if not sc.rail:
            jobs, net = (tuple(map(sum, zip(*(r[key] for r in rows)))) for key in ('jobs', 'net'))
            print(f'  admitted_by_type={jobs} net_active_resources={net}')
    if sc.nway:
        for method in (SCALAR, VECTOR):
            rows = results[method]
            print(f"  {method} starved_seeds={sum(bool(r['full_left']) for r in rows)}/{len(rows)} "
                  f"nway_legs={sum(r['nway'] for r in rows)} nway_turns={sum(r['nway_turns'] for r in rows)} "
                  f"duplicates={sum(r['dups'] for r in rows)} drops={sum(r['drops'] for r in rows)}")
    if sc.shift:
        print(f'PASS both 0-4 endpoints reoriented from 0 to 4 exactly once={len(SEEDS)}/{len(SEEDS)}')
    if sc.refunds:
        for method in (STATIC, SCALAR):
            diff = [v['ok'] - b['ok'] for v, b in zip(results[VECTOR], results[method])]
            print(f'  vector vs {method} orders={sum(diff):+d} wins={sum(d > 0 for d in diff)} '
                  f'ties={diff.count(0)} losses={sum(d < 0 for d in diff)}')
            if not sc.rail and not sc.balanced:
                assert sum(diff) > 0
                assert sum(r['false'] for r in results[VECTOR]) < sum(r['false'] for r in results[method])


def main():
    if not __debug__:
        raise RuntimeError('Run without -O to enable all audits')
    print('Vector conservation field | deterministic seeds 1..10 | exact sums, min..max orders per seed')
    print('V2.2 scalar proposals first. Pairwise votes and ranked feasible claims use only local stock and gossip.')
    print('Donor-ID prefixes split a leg at the reported cut. Stale cuts may disagree. Only local soft holds expire.')
    print('Matched attempt deltas, lower ID ties, two contrary cuts to switch. Local wake order only, no wire time.')
    print('CentralLock = ideal instantaneous pooled online admission at node 0, requires majority quorum, RPC cost omitted.')
    print('Static and both fields share the same split, including alternating V1/V1b and V6 remainder.')
    print('V1/V1b/V6/V9 use paired bursts. Every case runs on the async network: jitter, 7% duplication,')
    print('8% extra delay, 3% loss (V5 12%). V4 isolates node 0, local schedulers 2.5x/0.4x/1x.')
    print('V5 crashes importer 1 after credit before ACK. recv is RAM, wiped on reboot and rebuilt only from')
    print('idempotent peer replay max(recv, sent). Static/central lose ingress 1 at one third of demand duration.')
    print('V9 gives node i only leg i of a full ticket (3 and 4 legs), so no pair can cover a ticket.')
    print('V7 sells out before cancellation. Per seed 2 full refunds and 4 waves of 1+2 vs 3 returned legs.')
    print(f'V8a/b share CPU/RAM/GPU/NVMe totals and workloads. Jobs={JOBS}, weights=1/5/3/1, durations=6..14.')
    print('Releases stop at workload end. Drain delivers transfers only. Orders are gross admissions, active is net.')
    print('false = rejected with pooled capacity. occupied = active seat-legs. full_left = pooled full trips left.')
    print('moves = transfer debits, coupled = moves including complementary units, reversals = all pair-lane changes.')
    print('turns = coupled pair direction changes, max_turns per seed, pingpong = turns without intervening admission')
    print('or release at either endpoint. last = last-unit lanes moved, stalls = breaker checks. Bytes include headers,')
    print('duplicates, drops and drain. Wire audit counts original packets before network faults.')
    n = test_wire()
    print(f'PASS invalid wire rejected={n}/{n}')
    test_seats()
    print('PASS touching intervals reuse a seat, bad coloring/capacity rejected=4/4')
    test_partial_healing()
    print('PASS post-crash send (1,0) with balance [2,-1], full replay healed remaining debt')
    test_competing_bundles()
    test_infeasible_competitor()
    test_grant_budget()
    print(f'PASS two donors one grant, lost-echo local hold expiry={len(SEEDS)}/{len(SEEDS)}')
    test_last_unit()
    print('PASS scalar [1,0] cold donor=2/2, one transfer each')
    test_demand_priority()
    print('PASS asymmetric demand=2/2, hotter recipient wins with either node ID')
    print('Fixed-input replay under 1x and 2.5x/0.4x verifies byte-identical packets, WAL, ACKs and transfers.')
    for sc in CASES:
        if sc.shift or sc.refunds:
            test_replay(sc, 6)
    test_refund_recovery()
    negative_controls()
    runs = checked = colored = assigned = checks = cuts = turns = 0
    switches = conflicts = cells = nway_turns = 0
    for sc in CASES:
        results = {method: [] for method in METHODS}
        for seed in SEEDS:
            requests = workload(sc, seed)
            assert len(requests) == sc.requests
            for method in METHODS:
                sim = Simulation(sc, method, seed)
                sim.run(requests)
                row = sim.metrics()
                results[method].append(row)
                if sim.field.active:
                    assert row['cuts'] > 0
                assert not row['pingpong'] and not row['nway_pingpong'] and row['turns'] <= row['flips']
                if method == VECTOR:
                    if sc.trap or sc.micro:
                        # Scalar lanes may still reverse under jitter. Bundle
                        # grants (pairwise or N-way) must not.
                        assert not row['full_left'] and not row['bundle_reverse']
                    if sc.shift:
                        for i, j in ((0, 4), (4, 0)):
                            cut = sim.field.anchor[i][j]
                            assert cut.flips == 1 and cut.vote == 5
                    if sc.refunds and not sc.balanced:
                        assert row['coupled'] and row['released'] and row['active']
                        if sc.rail:
                            assert row['rebooked'] == 6 and not row['full_left']
                            assert {sim.acks[o][0] for o in sim.releases} == {0, 1}
                            returned = sorted(sum(sim.acks[o][1]) for o in sim.releases)
                            assert returned == [1]*4 + [2]*4 + [3]*4 + [6]*2
                        else:
                            assert row['jobs'][1] and row['moves']
                    if sc.nway:
                        assert not row['full_left'] and not row['nway_pingpong']
                        assert row['nway_turns'] <= (sc.n - 1) * row['rank_bits']
                if sc.rail:
                    assert row['seat_switches'] == row['seat_conflicts'] == 0
                    switches += row['seat_switches']
                    conflicts += row['seat_conflicts']
                    cells += row['seat_cells']
                if sc.rail:
                    colored += 1
                    assigned += row['active']
                runs += 1
                checked += row['pkts']
                checks += row['checks']
                cuts += row['cuts']
                turns += row['turns']
                nway_turns += row['nway_turns']
        vec, sca = results[VECTOR], results[SCALAR]
        if sc.nway:
            assert sum(r['dups'] for r in vec) and sum(r['drops'] for r in vec)
            assert sum(r['nway'] for r in vec)
        if (sc.trap and sc.C == 1) or sc.micro or sc.nway:
            # Async jitter lets scalar flow succeed by chance on some seeds,
            # so the check is aggregate: scalar starves somewhere, vector never.
            assert sum(bool(r['full_left']) for r in sca) > 0, 'scalar did not starve'
            assert sum(r['ok'] for r in vec) > sum(r['ok'] for r in sca)
            assert sum(r['coupled'] for r in vec)
        if sc.split:
            assert sum(r['part_ok'] for r in results[CENTRAL]) == 0
            assert sum(r['part_ok'] for r in results[VECTOR]) > sum(r['part_ok'] for r in results[CENTRAL])
            assert sum(r['stalls'] for r in results[VECTOR]) > 0
        if sc.trap and sc.C > 1:
            # Bulk flow is untouched: seeds without a coupled grant reproduce
            # scalar rejections exactly; coupling only rescues stranded tails.
            assert all(v['false'] == s['false'] for v, s in zip(vec, sca) if not v['coupled'])
            assert sum(r['false'] for r in vec) <= sum(r['false'] for r in sca)
        if not sc.rail and not sc.balanced:
            assert all(sum(r['jobs'][k] for r in results[VECTOR]) > 0 for k in range(len(JOBS)))
        report(sc, results)
    print(f'\nPASS main runs={runs}/{len(CASES) * len(SEEDS) * len(METHODS)} failed=0 ledger_checks={checks} '
          f'matched_leg_cuts={cuts} wire_audited={checked}/{checked}')
    print(f'PASS boarding-time rail interval coloring={colored}/{colored} assigned_orders={assigned}/{assigned} '
          f'seat_legs_checked={cells} seat_switches={switches} seat_conflicts={conflicts}')
    print(f'PASS weighted resource audits={runs-colored}/{runs-colored} oversells=0 negative_balances=0 mass_errors=0')
    print(f'PASS WAL_mismatches=0 residual_flight=0 leaks=0 coupled_turns={turns} coupled_pingpong=0 '
          f'nway_turns={nway_turns} nway_pingpong=0 cycle_pingpong=0')
    print('Limits: simulated in-memory WAL and crash faults, no disk/CPU latency, no global FIFO. '
          'Interval-graph coloring proves check-in/boarding-time zero-switch seat assignment from leg-capacity conservation, not booking-time fixed seats.')
    print('Fixed-input replay does not imply identical live schedules. Scalar moves may reverse. Local votes can disagree.')
    print('A greedy central pool is no offline optimum. Results cover these workloads only, no throughput or liveness guarantee.')


if __name__ == '__main__':
    main()
