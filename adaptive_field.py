#!/usr/bin/env python3
"""
Adaptive Causal Horizon V3 + Dual-Monotone Reversible Lifecycle.

Strictly preserves:
  - Zero-Global-Time & Non-Degeneration: local monotonic proper time (tau_i) is
    used ONLY for local wakeup scheduling. Zero wall-clock timestamps, ms, or
    /sec rates on any wire packet (reuses experiment.audit_wire unchanged).
  - Zero central coordinator, leader, lock, 2PC, global lease, or timeout
    reclamation.
  - experiment.py and blind_eval.py remain 100% unmodified (frozen V2.2).
"""
from dataclasses import dataclass
import math
from pathlib import Path
import random
import sys

REPO_DIR = Path(__file__).resolve().parent
if str(REPO_DIR) not in sys.path:
    sys.path.insert(0, str(REPO_DIR))

import experiment as exp

# Retained structural / protocol-mechanical constants (explicitly documented):
V3_WAKE = exp.V2_WAKE          # Local proper-time scheduler tick (0.02 s local; scheduling only)
FANOUT = exp.FANOUT            # Structural gossip degree = 2 (1 stalest liveness + 1 steepest gradient)
PROBE_GAP = exp.PROBE_GAP      # Local scheduler cadence ratio (8 steps between regular probes)
RANGE_EVERY = exp.RANGE_EVERY  # Structural ranging sparsification divisor (every 8th probe)

# Tuning parameters expressed in units of e. Writing a number as a function of
# e does not derive it: each value below is a design choice that replaced a
# V2.2 literal, and a different choice would be equally consistent.
EULER_E = math.e
# Per-edge EMA memory in edge cycles. 2e ~= 5.44 is a chosen window length.
M_EDGE_BASE = 2.0 * EULER_E
# Last-unit stop rule. The 1/e risk level is a choice; given that choice,
# P(>=1 local arrival in one RTT flight) = 1 - exp(-nu_i) < 1/e  <=>  nu_i < -ln(1 - 1/e)
# follows exactly from the Poisson model.
POISSON_STOP_THRESH = -math.log(1.0 - 1.0 / EULER_E)
# Hysteresis coefficient. sigmoid(-1) = 1/(1+e) ~= 0.2689 replaced FRICTION=0.25;
# no physical energy scale sets it.
GIBBS_BARRIER = 1.0 / (1.0 + EULER_E)


CONSTANT_AUDIT_TABLE = [
    (
        'H_M (V2.1=64, V2.2=96)',
        'REPLACED (estimator + tuned prior)',
        'Gamma-Exponential right-censored survival horizon H_eff (in RTT flights)',
        'Posterior H_e = (H_0 + sum(rev_flights) + active_flights_since_rev) / (1 + rev_count) is derived; '
        'prior H_0 = e^2 * (1 + ln(N_vis)) is a tuning parameter. Floor = observed demand-bearing flights '
        'since the last reversal (right-censored survival already seen)',
    ),
    (
        'MEMORY (6) & SMOOTH',
        'REPLACED (tuning parameter + derived cap)',
        'Reversal-adaptive per-edge EMA window M_edge, base 2*e ~= 5.44',
        'Base 2e is a chosen window. Cap T_rev / e is derived: first-order feedback with delay T is '
        'non-oscillatory iff gain * T <= 1/e (Lambert-W critical damping)',
    ),
    (
        '0.45 (last-unit guard)',
        'REPLACED (tuning parameter)',
        'Poisson stop threshold -ln(1 - 1/e) ~= 0.4587',
        'The 1/e risk level is chosen; only its mapping to nu_i via 1 - exp(-nu_i) is derived',
    ),
    (
        'FRICTION (0.25)',
        'REPLACED (tuning parameter)',
        'Hysteresis coefficient 1 / (1 + e) ~= 0.2689',
        'Chosen value close to the V2.2 literal; not derived from the model',
    ),
    (
        'FRICTION_HORIZON (8)',
        'REPLACED (tuning parameter)',
        'Node structural window M_node = e * (1 + ln(N_vis))',
        'Logarithmic growth in visible peers is a modelling choice; the factor e is chosen',
    ),
    (
        '2.2 (in-flight cap factor)',
        'REPLACED (derived)',
        'Two-flight Poisson bound ceil(2*nu_j + sqrt(2*nu_j) + 1)',
        'Mean + 1-sigma over delivery flight + ack flight (mu + sqrt(mu) + 1); the 1-sigma width is a choice',
    ),
    (
        'barrier sqrt term',
        'DERIVED',
        'Binomial standard deviation sqrt(w_i * (1 - w_i) * A)',
        'Spread of A units split with share w_i; no free parameter',
    ),
    (
        '5 * (w_bar + 3*w_std)',
        'REPLACED (tuning parameter)',
        '2*e * (w_bar + 3*w_std) ~= 5.44 * 3-sigma bound',
        'The multiplier 2e and the 3-sigma width are both chosen',
    ),
    (
        'V2_WAKE (0.02s local)',
        'RETAINED (structural)',
        'Local proper-time wakeup scheduler tick',
        'Pure local scheduling cadence; never placed on wire or compared across nodes',
    ),
    (
        'FANOUT (2)',
        'RETAINED (structural)',
        'Minimal 2-edge gossip degree',
        '1 stalest peer (liveness/anti-entropy) + 1 steepest gradient peer (convergence)',
    ),
    (
        'PROBE_GAP (8), RANGE_EVERY (8)',
        'RETAINED (structural)',
        'Local probe pacing & ranging sparsification ratio',
        'Pure local step cadence & power-of-2 sparsification duty cycle (1/8 ranging)',
    ),
]


def format_constant_audit_table():
    lines = [
        '| V2.2 Constant | V3 Status | V3 Replacement | Derived vs Chosen |',
        '|---|---|---|---|',
    ]
    for old, status, repl, basis in CONSTANT_AUDIT_TABLE:
        lines.append('| %s | %s | %s | %s |' % (old, status, repl, basis))
    return '\n'.join(lines)


def ranging(p):
    return p % 2 == 0


# ----------------------------------------------------------------------------- Dual-Monotone Ledger
def valid_order(i, order_id, consumed):
    return (type(i) is int and 0 <= i < len(consumed)
            and type(order_id) is tuple and len(order_id) == 2
            and type(order_id[0]) is int and order_id[0] == i
            and type(order_id[1]) is int and 1 <= order_id[1] <= consumed[i])


class DualMonotoneLedger(exp.LedgerBase):
    """
    Reversible conservation ledger using two strictly monotone WAL-persisted
    counters per node:
      - consumed[i]: monotone non-decreasing total local consumptions
      - returned[i]: monotone non-decreasing total local refunds/releases
        subject to 0 <= returned[i] <= consumed[i]

    Exact local availability:
      avail_i = init_i + returned_i + sum_j recv[i][j] - sum_j sent[i][j] - consumed[i]

    Global conservation invariant at every step:
      sum_i avail_i + sum_{i,j} (sent[i][j] - recv[j][i]) + (sold - refunded) == Q
    """

    def __init__(self, sim):
        super().__init__(sim)
        self.returned = [0] * self.N
        self.wal_returned_hist = [0] * self.N
        for i in range(self.N):
            self.wal[i]['returned'] = 0
        # Durable WAL records written atomically with 'returned'. Applied
        # refund IDs make client retries idempotent; refunded order IDs keep a
        # fresh refund ID from refunding the same order twice.
        self.wal_refund_ids = [{} for _ in range(self.N)]
        self.wal_refunded_orders = [set() for _ in range(self.N)]

    def avail(self, i):
        return (
            self.init[i]
            + self.returned[i]
            + sum(self.recv[i])
            - sum(self.sent[i])
            - self.consumed[i]
        )

    def refund(self, i, refund_id, order_id):
        """Apply a client refund RPC at the selling node.

        order_id = (seller, k) names the seller's k-th sale, which the seller
        can check against its own durable consumed counter. Returns True when
        the refund is applied or was already applied (idempotent ACK).
        """
        if not valid_order(i, order_id, self.consumed):
            return False
        if refund_id in self.wal_refund_ids[i]:
            return self.wal_refund_ids[i][refund_id] == order_id
        if order_id in self.wal_refunded_orders[i]:
            return False
        value = self.returned[i] + 1
        self.wal[i]['returned'] = value  # write-ahead, monotone non-decreasing
        self.wal_refund_ids[i][refund_id] = order_id
        self.wal_refunded_orders[i].add(order_id)
        self.wal_returned_hist[i] = max(self.wal_returned_hist[i], value)
        self.returned[i] = value
        self.sim.note_refund(i, order_id)
        self.check()
        self.after_refund(i)
        return True

    def after_refund(self, i):
        pass

    def check(self):
        s, nodes = self.sim, range(self.N)
        refunded_oracle = getattr(s, 'refunded', 0)
        tot_avail = in_flight = 0
        for i in nodes:
            si, ri, wal = self.sent[i], self.recv[i], self.wal[i]
            if self.consumed[i] != wal['consumed'] or wal['consumed'] < self.wal_consumed_hist[i]:
                s.regressions.add('consumed')
                s.violate('WAL consumed regression at %d' % i)
            if self.returned[i] != wal['returned'] or wal['returned'] < self.wal_returned_hist[i]:
                s.regressions.add('returned')
                s.violate('WAL returned regression at %d' % i)
            if not (0 <= self.returned[i] <= self.consumed[i]):
                s.violate('returned[%d]=%d outside [0, consumed=%d]' % (i, self.returned[i], self.consumed[i]))
            if len(self.wal_refunded_orders[i]) != wal['returned']:
                s.violate('refunded orders %d != WAL returned %d at %d' % (
                    len(self.wal_refunded_orders[i]), wal['returned'], i))
            if si != wal['sent'] or wal['sent'] != self.wal_sent_hist[i]:
                s.regressions.add('sent')
                s.violate('WAL sent regression at %d' % i)
            spent = self.consumed[i] + sum(si)
            if spent > self.init[i] + self.returned[i] + sum(self.max_recv[i]):
                s.violate('spend exceeds delivered+returned supply at %d' % i)
            for j in nodes:
                actual = self.sent[j][i]
                if not 0 <= ri[j] <= actual:
                    s.violate('recv[%d][%d]=%d outside [0,%d]' % (i, j, ri[j], actual))
                in_flight += actual - ri[j]
            tot_avail += self.init[i] + self.returned[i] + sum(ri) - spent
        net_sold = s.sold - refunded_oracle
        if tot_avail + in_flight + net_sold != s.Q:
            s.violate('conservation diff %d' % (tot_avail + in_flight + net_sold - s.Q))
        if sum(self.consumed) != s.sold:
            s.violate('ledger consumed %d != oracle sold %d' % (sum(self.consumed), s.sold))
        if sum(self.returned) != refunded_oracle:
            s.violate('ledger returned %d != oracle refunded %d' % (sum(self.returned), refunded_oracle))

    def on_crash(self, i):
        self.recv[i] = [0] * self.N
        wal = self.wal[i]
        if self.sim.nowal in ('consumed', 'both'):
            wal['consumed'] = 0
        if self.sim.nowal in ('sent', 'both'):
            wal['sent'] = [0] * self.N
        if self.sim.nowal == 'returned':
            wal['returned'] = 0
        self.consumed[i] = wal['consumed']
        self.returned[i] = wal['returned']
        self.sent[i] = list(wal['sent'])
        self.check()

    def final_check(self):
        self.check()
        N = self.N
        refunded_oracle = getattr(self.sim, 'refunded', 0)
        net_sold = self.sim.sold - refunded_oracle
        infl = sum(self.sent[i][j] - self.recv[j][i] for i in range(N) for j in range(N))
        leak = sum(self.avail(i) for i in range(N)) + net_sold - self.sim.Q
        ledger_diff = abs(sum(self.consumed) - self.sim.sold) + abs(sum(self.returned) - refunded_oracle)
        return {'leak': leak, 'infl': infl, 'orph': 0, 'ledger_vs_oracle': ledger_diff}


# ----------------------------------------------------------------------------- Adaptive Edge & V3
@dataclass
class AdaptiveEdge:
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
    last_demand: int = -1
    credit_cut: tuple = ()
    # Dimensionless causal cycle & reversal-interval state (zero wall-clock time):
    range_samples: int = 0
    echo_cycles: int = 0
    grad_sign: int = 0
    cycles_since_rev: int = 0
    active_flights_since_rev: float = 0.0
    rev_count: int = 0
    rev_cycles_sum: int = 0
    rev_interval_sum: float = 0.0

    def limit(self):
        return 2.0 * EULER_E * (self.w_bar + 3.0 * math.sqrt(self.w_var))

    def expired(self, step, n):
        return step - self.open_step > max(self.limit(), 2 * PROBE_GAP, 2 * n)

    def due(self, step, n):
        if self.probe and not self.pending_echo and self.unacked_step < 0 and not self.expired(step, n):
            return False
        return (
            self.last_probe < 0
            or (self.serial == 1 and not self.probe)
            or step - self.last_probe >= max(PROBE_GAP, self.w_bar)
        )

    def nu_peer(self):
        return self.v_bar * self.w_bar / self.cycle_bar if self.cycle_bar else 0.0

    def flight_cap(self):
        # Exact 2-flight Poisson upper bound (delivery + ack): mu + sqrt(mu) + 1
        mu = 2.0 * self.nu_peer()
        return max(2, math.ceil(mu + math.sqrt(mu) + 1.0))


class ConservationFieldV3(DualMonotoneLedger):
    """
    Adaptive Causal Horizon V3 + Dual-Monotone Reversible Lifecycle.
    V2.2 literals are replaced by estimators where a derivation exists and by
    documented tuning parameters elsewhere (see CONSTANT_AUDIT_TABLE).
    Zero-Time Wire compatible with experiment.audit_wire.
    """
    TRANSFERS = True
    ZERO_TIME_WIRE = True

    def __init__(self, sim):
        super().__init__(sim)
        self.req_cnt = [0] * self.N
        self.last_control = [0] * self.N
        self.pool = [0.0] * self.N
        self.pool_samples = [0] * self.N
        self.local_step = [0] * self.N
        self.seq = [0] * self.N
        self.edges = [[AdaptiveEdge() for _ in range(self.N)] for _ in range(self.N)]
        self.hint_key = [[(-1, -1)] * self.N for _ in range(self.N)]
        self.hint_a = [[0] * self.N for _ in range(self.N)]
        self.hint_vq = [[0] * self.N for _ in range(self.N)]
        self.hint_cursor = list(range(self.N))
        self.last_pulse = [-1] * self.N
        self.coalesced = self.stalls = self.max_cap = 0
        self.reversals_detected = 0
        # Fractional transfer remainder per edge, so sub-unit flows add up
        # instead of being rounded away on every control step.
        self.carry = [[0.0] * self.N for _ in range(self.N)]

    def start(self):
        rng = random.Random(self.sim.seed * 31 + 7)
        for i in range(self.N):
            self.sim.schedule(i, rng.uniform(0, V3_WAKE), self.sim.wake)

    def note_demand(self, i):
        self.req_cnt[i] += 1

    def on_crash(self, i):
        super().on_crash(i)
        self.last_control[i] = 0
        self.pool[i] = 0.0
        self.pool_samples[i] = 0
        self.seq[i] = self.local_step[i] = 0
        self.edges[i] = [AdaptiveEdge() for _ in range(self.N)]
        self.hint_key[i] = [(-1, -1)] * self.N
        self.hint_a[i] = [0] * self.N
        self.hint_vq[i] = [0] * self.N
        self.last_pulse[i] = -1
        self.hint_cursor[i] = i
        self.carry[i] = [0.0] * self.N

    def on_restart(self, i):
        super().on_restart(i)
        for j in range(self.N):
            if j != i:
                self.emit(i, j, 'PL')

    def _visible_count(self, i):
        step = self.local_step[i]
        vis = 1
        for j, edge in enumerate(self.edges[i]):
            if j != i and edge.last_seen >= 0 and step - edge.last_seen <= max(self.N, 2 * PROBE_GAP, edge.limit()):
                vis += 1
        return max(2, vis)

    def _structural_window(self, n_vis):
        # Dimensionless gossip mixing memory scale: e * (1 + ln(N_vis))
        return EULER_E * (1.0 + math.log(max(2, n_vis)))

    def _edge_window(self, i, edge):
        if edge.rev_count > 0:
            mean_rev_cycles = edge.rev_cycles_sum / edge.rev_count
            # Exponential filter tracking bound: time constant <= T_rev / e
            m_cap = max(EULER_E, min(M_EDGE_BASE, mean_rev_cycles / EULER_E))
        else:
            m_cap = M_EDGE_BASE
        return max(1.0, min(m_cap, float(edge.cycles_since_rev + 1)))

    def _low_water_threshold(self, i):
        # Expected local arrivals over max(2 RTT flights, 1 probe gap)
        best = 0.0
        for e in self.edges[i]:
            if e.rtt_ci > 0.0:
                span_flights = max(2.0, PROBE_GAP / max(1.0, e.w_bar))
                cand = span_flights * e.rtt_ci
                if cand > best:
                    best = cand
        return best

    def emit(self, i, j, typ='ST', allow_ping=False):
        step, edge = self.local_step[i], self.edges[i][j]
        self.seq[i] += 1
        epoch = self.wal[i]['epoch']
        m = dict(
            t=typ,
            f=i,
            e=epoch,
            q=self.seq[i],
            s=self.sent[i][j],
            r=self.recv[i][j],
            a=self.avail(i),
            c=self.req_cnt[i],
        )
        if edge.pending_echo:
            m['aq'], edge.pending_echo = edge.pending_echo, 0
        if allow_ping:
            edge.last_probe = step
            if edge.probe and edge.expired(step, self.N):
                edge.probe = 0
            if not edge.probe:
                edge.serial += 1
                n = epoch + edge.serial
                measure = edge.serial <= 2 or edge.serial % RANGE_EVERY == 0
                edge.probe = m['p'] = n * (n + 1) + 2 * epoch + int(not measure)
                edge.open_ci, edge.open_step = self.req_cnt[i], step
                edge.open_after_credit = edge.hold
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

    def close_probe(self, i, edge):
        step, ci = self.local_step[i], self.req_cnt[i]
        if ranging(edge.probe):
            flight_ci = ci - edge.open_ci
            w_steps = max(1, step - edge.open_step)
            edge.range_samples += 1
            smooth_r = 1.0 - math.exp(-1.0 / M_EDGE_BASE)
            beta = max(smooth_r, 1.0 / edge.range_samples)
            diff = w_steps - edge.w_bar
            edge.w_bar += beta * diff
            edge.w_var = (1.0 - beta) * (edge.w_var + beta * diff * diff)
            self.pool_samples[i] += 1
            beta_pool = max(smooth_r, 1.0 / self.pool_samples[i])
            self.pool[i] += beta_pool * (flight_ci - self.pool[i])
            edge.rtt_ci += beta * (flight_ci - edge.rtt_ci)
            edge.ranged = True
        edge.probe = 0
        if edge.open_after_credit:
            edge.hold = False

    def observe_cut(self, i, edge, cj, echo, pulse):
        step, ci = self.local_step[i], self.req_cnt[i]
        if edge.anchored and cj >= edge.anchor_cj:
            du, dv = ci - edge.anchor_ci, cj - edge.anchor_cj
            dt_steps = max(1, step - edge.last_echo)
            if echo:
                edge.echo_cycles += 1
                edge.cycles_since_rev += 1
                tot_d = du + dv
                if tot_d > 0:
                    edge.active_flights_since_rev += max(1.0, dt_steps / max(1.0, edge.w_bar))
                # Exact 2-sigma Pearson chi-squared test for demand-gradient sign flip:
                # (dv - du)^2 > 4 * (du + dv)  (p < 0.0455 under equal Poisson arrival rates)
                if tot_d >= 4 and (dv - du) * (dv - du) > 4 * tot_d:
                    new_sign = 1 if dv > du else -1
                    if edge.grad_sign != 0 and new_sign == -edge.grad_sign:
                        edge.rev_count += 1
                        self.reversals_detected += 1
                        rev_cycles = max(1, edge.cycles_since_rev)
                        edge.rev_cycles_sum += rev_cycles
                        edge.rev_interval_sum += max(1.0, edge.active_flights_since_rev)
                        edge.cycles_since_rev = 0
                        edge.active_flights_since_rev = 0.0
                    edge.grad_sign = new_sign

            m_edge = self._edge_window(i, edge)
            if pulse and edge.cycle_bar and dv > m_edge * max(1.0, edge.v_bar) and dv > 2 * du:
                weight = dv / (dv + m_edge * edge.v_bar)
            elif echo:
                weight = (1.0 - math.exp(-1.0 / m_edge)) if edge.cycle_bar else 1.0
            else:
                return
            edge.u_bar += weight * (du - edge.u_bar)
            edge.v_bar += weight * (dv - edge.v_bar)
            edge.cycle_bar += weight * (dt_steps - edge.cycle_bar)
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
            edge.hold, edge.open_after_credit = True, False
            edge.credit_cut = self.req_cnt[i], max(edge.dq, m['c'])
            self.carry[i][j] = 0.0
        fresh = key > edge.key
        if fresh:
            if key[0] != edge.key[0]:
                edge.pending_echo = edge.peer_probe = 0
                edge.u_bar = edge.v_bar = edge.cycle_bar = 0.0
                edge.anchored = False
                edge.grad_sign = 0
                edge.cycles_since_rev = 0
                edge.active_flights_since_rev = 0.0
            elif step - edge.last_seen > max(self.N, 2 * PROBE_GAP, edge.limit()):
                edge.anchored = False
            if m['r'] == self.sent[i][j]:
                edge.unacked_step = -1
            elif m['r'] > edge.rep_r or edge.unacked_step < 0:
                edge.unacked_step = step
            if m['c'] > edge.dq:
                edge.last_demand = step
            edge.key, edge.rep_a, edge.rep_r, edge.dq = key, m['a'], m['r'], m['c']
            edge.last_seen = step
            if m['t'] == 'PL':
                edge.pulse = step
        if 'g' in m:
            k, e, q, a, vq = m['g']
            if (e, q) > self.hint_key[i][k]:
                self.hint_key[i][k], self.hint_a[i][k], self.hint_vq[i][k] = (e, q), a, vq
        echo = edge.probe != 0 and m.get('aq') == edge.probe and m['e'] == edge.key[0]
        pulse = fresh and m['t'] == 'PL'
        if echo:
            self.close_probe(i, edge)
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
        if a > 0 and a > self._low_water_threshold(i):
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
        stale = min(
            due,
            key=lambda j: (
                row[j].last_probe - int(row[j].unacked_step >= 0),
                row[j].last_seen,
                (j - i) % self.N,
            ),
        )
        due.remove(stale)
        a = self.avail(i)
        low = a <= self._low_water_threshold(i)

        def gradient(j):
            e = row[j]
            if self.hint_key[i][j] > e.key and (
                low or self.hint_a[i][j] <= 0 or step - e.last_probe > PROBE_GAP
            ):
                stock, demand = self.hint_a[i][j], self.hint_vq[i][j] / 1000.0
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
        if self.avail(i) < 0:
            for j, edge in enumerate(self.edges[i]):
                if j != i and edge.last_seen < 0:
                    self.emit(i, j, 'PL', allow_ping=False)
        elapsed = self.local_step[i] - self.last_control[i]
        urgent = any(
            e.pulse >= self.last_control[i] or (e.last_seen >= 0 and e.rep_a <= 0)
            for e in self.edges[i]
        )
        targets = self.targets(i)
        if (elapsed < 2 and not urgent) or self.control(i, elapsed, targets):
            for j in targets:
                self.emit(i, j, allow_ping=True)

    def _causal_horizon(self, cuts, m_node):
        # Bayesian Gamma-Exponential right-censored survival estimator (in RTT flights):
        # Tuned prior H_0 = e * M_node flights; updates online from active
        # demand-bearing flights and 2-sigma chi-squared gradient reversals.
        # Right-censoring: the current gradient has already survived the
        # demand-bearing flights observed since its last reversal (counted in
        # w_bar units), so the posterior mean is never below that.
        h_0 = EULER_E * m_node
        h_sum = seen = 0.0
        for e in cuts:
            h_e = (h_0 + e.rev_interval_sum + e.active_flights_since_rev) / (1.0 + e.rev_count)
            h_sum += h_e
            seen += e.active_flights_since_rev
        return max(1.0, h_sum / len(cuts), seen / len(cuts))

    def control(self, i, delta_step, targets):
        self.last_control[i] = self.local_step[i]
        # Only a continuing positive flow can inherit fractional credit.
        carry, self.carry[i] = self.carry[i], [0.0] * self.N
        a = self.avail(i)
        if a <= 0:
            return True
        step = self.local_step[i]
        peers = list(self.peers(i))
        if not peers:
            return True
        smooth_edge = 1.0 - math.exp(-1.0 / M_EDGE_BASE)
        peers = [
            (
                j,
                e,
                infl + max(0, e.rep_a - (step - e.last_seen + e.w_bar / 2.0) * nu / max(1.0, e.w_bar))
                if e.rep_a > 0
                else aj,
                infl,
                nu if nu >= smooth_edge else 0.0,
            )
            for j, e, aj, infl, nu in peers
        ]
        A = a + sum(p[2] for p in peers)
        cuts = [e for _, e, _, _, _ in peers if e.cycle_bar]
        if not cuts:
            return True
        m_node = self._structural_window(len(cuts) + 1)
        nu_i = self.pool[i]
        if nu_i < smooth_edge:
            nu_i = 0.0
        n_rtt = sum(e.u_bar * e.w_bar / e.cycle_bar for e in cuts) / len(cuts) + sum(p[4] for p in peers)
        req = A / max(n_rtt, 1.0)
        h_eff = self._causal_horizon(cuts, m_node)
        alpha = 1.0 / (1.0 + (req / h_eff) ** 2)
        candidates = []
        local = sum(e.u_bar / e.cycle_bar for e in cuts) / len(cuts)
        total = local + sum(e.v_bar / e.cycle_bar for e in cuts)
        if not total:
            return True
        # Fade the uniform prior with measured arrivals instead of switching
        # off all hysteresis when the local estimate falls below resolution.
        prior_weight = (1.0 - alpha) * min(1.0, self.pool[i] / smooth_edge)
        prior = prior_weight / (len(cuts) + 1)
        share = lambda d: prior + (1.0 - prior_weight) * (d / total)
        wi = share(local)
        barrier = (
            (1.0 - alpha) * math.sqrt(wi * (1.0 - wi) * A)
            + alpha * A * wi * GIBBS_BARRIER * req / (req + m_node)
            if all(p[2] > 0 for p in peers)
            else 0.0
        )
        one_way = round(local * sum(e.w_bar for e in cuts) / (2.0 * len(cuts)))
        reserve = max(one_way, math.ceil(A * wi + barrier - 0.5))
        free = 1 if a == 1 else max(0, a - reserve)
        if not free:
            return True
        for j, edge, aj, infl, nu_j in peers:
            if edge.rep_a < 0:
                continue
            unacked = step - edge.unacked_step if edge.unacked_step >= 0 else 0
            if infl > 0 and unacked > edge.limit():
                self.stalls += 1
                continue
            if not edge.cycle_bar or (edge.hold and edge.rep_a != 0 and edge.pulse < step - delta_step):
                continue
            # A stocked donor that just sent us inventory needs evidence of a
            # reversed demand gradient before we push it back. Use the same
            # two-sigma cut as observe_cut. Replenish below one unit or the
            # same delivery + ACK / probe-gap cover as _low_water_threshold.
            if edge.credit_cut and aj > max(1, nu_j * max(2, PROBE_GAP / edge.w_bar)):
                ci, cj = edge.credit_cut
                du, dv = self.req_cnt[i] - ci, edge.dq - cj
                if dv <= du or (dv - du) ** 2 <= 4 * (du + dv):
                    continue
            avg = (edge.u_bar + edge.v_bar) * 0.5
            u = (1.0 - alpha) * avg + alpha * edge.u_bar
            v = (1.0 - alpha) * avg + alpha * edge.v_bar
            if u + v == 0:
                continue
            cap = edge.flight_cap()
            self.max_cap = max(self.max_cap, cap)
            room = cap - infl
            if room <= 0:
                continue
            q_star = (a * v - aj * u) / (u + v)
            if q_star <= 0:
                continue
            age = step - edge.open_step if edge.probe and ranging(edge.probe) else 0
            w_eff = max(edge.w_bar, age, unacked)
            gamma = -math.expm1(-delta_step / ((2.0 - alpha) * w_eff))
            if a == 1:
                if (
                    edge.rep_a == 0
                    and infl == 0
                    # A sparse ranging sample can outlive the local burst.
                    # Matched cuts also measure local arrivals on this edge.
                    and min(nu_i, edge.u_bar * edge.w_bar / edge.cycle_bar) < POISSON_STOP_THRESH
                    and edge.v_bar > 0
                    and edge.v_bar > 2 * edge.u_bar
                    and edge.last_demand >= 0
                    and step - edge.last_demand <= max(self.N, PROBE_GAP, edge.limit())
                    and (edge.key[0], edge.dq) > edge.served
                    and not any(b >= 1 and not flight and other.last_echo >= other.last_demand >= 0
                                and step - other.last_demand <= max(PROBE_GAP, other.w_bar)
                                and (nu, k) < (nu_i, i) for k, other, b, flight, nu in peers)
                ):
                    candidates.append((edge.nu_peer(), j, 1))
            else:
                wj = share(edge.v_bar / edge.cycle_bar)
                deficit = A * wj - aj
                if deficit > 0 and (q_star >= 1 or aj == 0):
                    flow = gamma * min(q_star, deficit)
                    if aj == 0 or (deficit >= 1 and req < h_eff / 2.0):
                        flow = max(1.0, flow)
                    candidates.append((min(room, flow), j, room))
        if not candidates:
            return True
        scale = min(1.0, free / sum(c[0] for c in candidates))
        for flow, j, room in sorted(candidates, reverse=True):
            if free <= 0:
                break
            owed = (carry[j] if a > 1 else 0.0) + flow * scale
            whole = int(owed)
            amount = min(free, room, max(int(self.edges[i][j].rep_a <= 0 or a == 1), whole))
            # Keep only the fractional remainder; units blocked by free/room are
            # recomputed from fresh state next step rather than banked.
            self.carry[i][j] = max(0.0, min(owed - amount, owed - whole))
            if not amount:
                continue
            edge = self.edges[i][j]
            if self.sent[i][j] - edge.rep_r + amount > edge.flight_cap():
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


# ----------------------------------------------------------------------------- Negative Control
class NaiveMutableRefund(exp.ConservationFieldV2):
    """
    Explicit Negative Control: mutates consumed[i] -= 1 in place on refund
    instead of maintaining a dual-monotone returned[i] counter.

    Failure modes arise from the harness alone, with no injected replay:
      1. WAL monotonicity violation (consumed[i] < wal_consumed_hist[i]).
      2. The decrement is not idempotent and ignores refund_id, so a client
         retry of the same refund RPC returns a second unit. That phantom
         stock is later sold: REAL OVERSELL (net_sold > Q).
    """
    ZERO_TIME_WIRE = True

    def refund(self, i, refund_id, order_id):
        if self.consumed[i] < 1:
            return False
        # Anti-pattern: in-place decrement breaks monotone WAL semantics!
        self.consumed[i] -= 1
        self.wal[i]['consumed'] = self.consumed[i]
        self.sim.note_refund(i, order_id)
        self.check()
        return True

    def check(self):
        # Independent hardened auditor (aware of oracle net_sold = sold - refunded)
        s, nodes = self.sim, range(self.N)
        refunded_oracle = getattr(s, 'refunded', 0)
        tot_avail = in_flight = 0
        for i in nodes:
            si, ri, wal = self.sent[i], self.recv[i], self.wal[i]
            if self.consumed[i] != wal['consumed'] or wal['consumed'] < self.wal_consumed_hist[i]:
                s.regressions.add('consumed')
                s.violate('WAL consumed monotonicity regression at %d (cur=%d < hist=%d)' % (
                    i, wal['consumed'], self.wal_consumed_hist[i]
                ))
            if si != wal['sent'] or wal['sent'] != self.wal_sent_hist[i]:
                s.regressions.add('sent')
                s.violate('WAL sent regression at %d' % i)
            spent = self.consumed[i] + sum(si)
            for j in nodes:
                actual = self.sent[j][i]
                if not 0 <= ri[j] <= actual:
                    s.violate('recv[%d][%d]=%d outside [0,%d]' % (i, j, ri[j], actual))
                in_flight += actual - ri[j]
            tot_avail += self.init[i] + sum(ri) - spent
        net_sold = s.sold - refunded_oracle
        if tot_avail + in_flight + net_sold != s.Q:
            s.violate('conservation diff %d' % (tot_avail + in_flight + net_sold - s.Q))
        if sum(self.consumed) != net_sold:
            s.violate('mutable ledger consumed %d != oracle net_sold %d' % (sum(self.consumed), net_sold))

    def final_check(self):
        self.check()
        N = self.N
        refunded_oracle = getattr(self.sim, 'refunded', 0)
        net_sold = self.sim.sold - refunded_oracle
        infl = sum(self.sent[i][j] - self.recv[j][i] for i in range(N) for j in range(N))
        leak = sum(self.avail(i) for i in range(N)) + net_sold - self.sim.Q
        return {'leak': leak, 'infl': infl, 'orph': 0, 'ledger_vs_oracle': sum(self.consumed) - net_sold}


# ----------------------------------------------------------------------------- Fair Adapters for Frozen Baselines under Refund Waves
class DualMonotoneV1(DualMonotoneLedger, exp.ConservationFieldV1):
    """Frozen ConservationFieldV1 control law mounted on DualMonotoneLedger for fair refund-wave benchmarking."""
    TRANSFERS = True

    def on_crash(self, i):
        if self.sim.nowal == 'returned':
            self.wal[i]['returned'] = 0
        self.returned[i] = self.wal[i]['returned']
        exp.ConservationFieldV1.on_crash(self, i)


class DualMonotoneV2(DualMonotoneLedger, exp.ConservationFieldV2):
    """Frozen ConservationFieldV2 (V2.2) control law mounted on DualMonotoneLedger for fair refund-wave benchmarking."""
    TRANSFERS = True
    ZERO_TIME_WIRE = True

    def on_crash(self, i):
        if self.sim.nowal == 'returned':
            self.wal[i]['returned'] = 0
        self.returned[i] = self.wal[i]['returned']
        exp.ConservationFieldV2.on_crash(self, i)


class ReversibleCentralLock(exp.CentralLock):
    """CentralLock oracle baseline extended with leader-side atomic refund for refund-wave chaos worlds."""

    def __init__(self, sim):
        super().__init__(sim)
        self.consumed = [0] * self.N
        self.refund_ids = {}
        self.refunded_orders = set()

    def leader_decide(self, rid, node):
        fresh = rid not in self.decided
        ok = super().leader_decide(rid, node)
        if fresh and ok:
            self.consumed[node] += 1
        return ok

    def refund(self, i, refund_id, order_id):
        if not valid_order(i, order_id, self.consumed) or not self.quorum():
            return False
        if refund_id in self.refund_ids:
            return self.refund_ids[refund_id] == order_id
        if order_id in self.refunded_orders:
            return False
        self.refund_ids[refund_id] = order_id
        self.refunded_orders.add(order_id)
        self.stock += 1
        self.sim.note_refund(i, order_id)
        self.check()
        return True

    def check(self):
        net_sold = self.sim.sold - getattr(self.sim, 'refunded', 0)
        if self.stock < 0 or self.stock + net_sold != self.sim.Q:
            self.sim.violate('central stock mismatch (stock=%d net_sold=%d Q=%d)' % (
                self.stock, net_sold, self.sim.Q
            ))

    def final_check(self):
        net_sold = self.sim.sold - getattr(self.sim, 'refunded', 0)
        orph = sum(1 for rid in self.client_fail if self.decided.get(rid))
        return {'leak': self.stock + net_sold - self.sim.Q, 'infl': 0, 'orph': orph, 'ledger_vs_oracle': 0}


if __name__ == '__main__':
    print('# ConservationFieldV3 Constant Elimination Audit')
    print(format_constant_audit_table())
