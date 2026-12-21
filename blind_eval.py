#!/usr/bin/env python3
"""
Out-of-distribution (OOD) regression suite for ConservationFieldV2 (V2.2)
imported directly from experiment.py without modification.

Run with:  python3 -I blind_eval.py [--freeze-sha256 HEX]

Fresh seeds: 101..110 (disjoint from experiment.py's seeds 1..10).
Scenarios:
  H1  Multi-Wave Random Hotspot Hopping + Bursty Traffic (7 nodes, asymmetric WAN)
  H2  Compound Chaos Storm (9 nodes, 0.4x..2.5x skew, 12% loss, 8% dup/reorder, RTT spike, 2 crashes)
  H3  Heterogeneous 10x Link Latency + Opposite Clock Skew (3 nodes, equal real demand, partition)
  H4  Three-Way Split & Staggered Healing Cascade (6 nodes, 3 islands -> partial heal -> endgame drain)
  H5  Ultra-Scarce Micro-Inventory Quantization (8 nodes, tiny Q=40, 120 requests, 4 silent nodes)
  H6a Mid-Run Dynamic Clock-Rate Flip (2 nodes, equal [0.5, 0.5] load, 2.5x <-> 0.4x swap at t=10s)
  H6b Silent Last-Packet Loss Recovery + Receiver Reboot (3 nodes, skewed clocks, zero global clock)
"""
import argparse
import hashlib
import heapq
import math
from pathlib import Path
import random
import re
import sys
import time

EXPERIMENT_PATH = Path(__file__).resolve().with_name('experiment.py')


def verify_experiment(expected):
    digest = hashlib.sha256(EXPERIMENT_PATH.read_bytes()).hexdigest()
    if expected is not None and digest != expected:
        raise SystemExit('experiment.py SHA-256 mismatch: expected %s, got %s' % (expected, digest))
    return digest


# Check the requested source before importing any of its code.
if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--freeze-sha256', metavar='HEX', type=str.lower,
                        help='require this experiment.py SHA-256 before and after evaluation')
    expected = parser.parse_args().freeze_sha256
    if expected is not None and not re.fullmatch('[0-9a-f]{64}', expected):
        parser.error('--freeze-sha256 requires exactly 64 hexadecimal digits')
    sha_before = verify_experiment(expected)

sys.path.insert(0, str(EXPERIMENT_PATH.parent))
import experiment as exp
from experiment import (
    CRASH_FALLBACK,
    DRAIN,
    MECH_ORDER,
    ONE,
    V2,
    CentralLock,
    ConservationFieldV1,
    ConservationFieldV2,
    LedgerBase,
    NaiveTransfer,
    Sim,
    StaticEscrow,
    aggregate,
    audit_wire,
    collect,
    f_pct,
    mean,
    psize,
    ratio,
    summary,
)

BLIND_SEEDS = tuple(range(101, 111))


class BlindSim(Sim):
    """Thin OOD harness subclass around experiment.Sim supporting per-edge OWD,
    multiple non-overlapping node crashes, continuous mid-run clock-rate flips,
    and targeted wire-drop hooks without altering any mechanism or ledger logic."""

    def __init__(self, sc, mech_name, seed, nowal=False):
        sc_local = dict(sc)
        super().__init__(sc_local, mech_name, seed, nowal)
        self.clock_offset = list(self.clock_offset)
        self.clock_rate = list(self.clock_rate)
        self.crash_specs = list(sc.get('crashes', []))
        self.active_crash = None
        self.crash_log = []
        self.dropped_targeted = 0
        self.clock_flips_done = 0
        self.part_alloc = None
        self.max_owner_skew = 0.0
        self.pre_flip_xu = 0
        self.pre_flip_pp = 0
        self.xfers_at_stop = 0
        self.xu_at_stop = 0
        self.infl_at_stop = 0
        self.infl_at_freeze = 0
        self.infl_at_std_drain = 0

    def _update_owner_skew(self):
        if isinstance(self.mech, LedgerBase):
            ideal = self.Q / self.N
            for i in range(self.N):
                owned = self.mech.init[i] + sum(self.mech.recv[i]) - sum(self.mech.sent[i])
                dev = abs(owned - ideal)
                if dev > self.max_owner_skew:
                    self.max_owner_skew = dev

    def note_transfer(self, i, j, amt):
        super().note_transfer(i, j, amt)
        self._update_owner_skew()

    def _flip_clocks(self, new_rates):
        for i, r_new in enumerate(new_rates):
            tau_now = self.proper(i)
            self.clock_rate[i] = float(r_new)
            self.clock_offset[i] = tau_now - self.clock_rate[i] * self.now
        self.clock_flips_done += 1
        self.pre_flip_xu = self.xfer_units
        self.pre_flip_pp = self.pingpong

    def _sample_partition_onset(self):
        if isinstance(self.mech, LedgerBase):
            b = self.mech
            self.part_alloc = [
                b.init[i] + sum(b.recv[i]) - sum(b.sent[i]) for i in range(self.N)
            ]
        else:
            self.part_alloc = [self.Q / self.N] * self.N

    def _sample_demand_stop(self):
        self.xfers_at_stop = self.xfers
        self.xu_at_stop = self.xfer_units
        if isinstance(self.mech, LedgerBase):
            b = self.mech
            self.infl_at_stop = sum(
                b.sent[i][j] - b.recv[j][i] for i in range(self.N) for j in range(self.N)
            )

    def _sample_std_drain(self):
        if isinstance(self.mech, LedgerBase):
            b = self.mech
            self.infl_at_std_drain = sum(
                b.sent[i][j] - b.recv[j][i] for i in range(self.N) for j in range(self.N)
            )

    def freeze(self):
        if isinstance(self.mech, LedgerBase):
            b = self.mech
            self.infl_at_freeze = sum(
                b.sent[i][j] - b.recv[j][i] for i in range(self.N) for j in range(self.N)
            )
        super().freeze()

    def send(self, src, dst, msg):
        edge_owd = self.sc.get('edge_owd')
        drop_pred = self.sc.get('drop_pred')
        if edge_owd is None and drop_pred is None:
            return super().send(src, dst, msg)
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
        if drop_pred is not None and drop_pred(self, src, dst, msg):
            self.dropped_targeted += 1
            return
        sc, rng = self.sc, self.rng
        copies = 1
        if sc['dup'] and rng.random() < sc['dup']:
            copies = 2
            self.wire_bytes += sz
            if self.now >= sc['dur']:
                self.drain_bytes += sz
        base_owd = edge_owd(src, dst, self.now) if edge_owd is not None else sc['owd']
        lm = sc['latmult'](self.now)
        for _ in range(copies):
            if rng.random() < sc['loss']:
                continue
            d = base_owd * lm * (1 + rng.uniform(-sc['jit'], sc['jit']))
            if sc['reorder'] and rng.random() < sc['reorder']:
                d += rng.uniform(0, 3 * base_owd * lm)
            self.at(self.now + d, self._deliver, src, dst, msg)

    def _deliver(self, src, dst, msg):
        if not self.crash_specs:
            return super()._deliver(src, dst, msg)
        if self.down[dst] or self.blocked(src, dst, self.now):
            return
        if (
            self.active_crash is not None
            and self.active_crash[1]['kind'] == 'importer'
            and self.crash_armed == dst
            and isinstance(self.mech, LedgerBase)
            and msg.get('s', 0) > self.mech.recv[dst][src]
        ):
            spec = self.active_crash[1]
            min_cons = spec.get('min_consumed', self.mech.init[dst] + 1)
            if self.mech.consumed[dst] >= min_cons:
                self.mech.credit(dst, src, msg['s'])
                self.crash_mode = 'importer after recv before ack'
                self.crash(dst)
                return
        self.record('on_msg', dst, src, msg)
        self.mech.on_msg(dst, src, msg)

    def _arm_multi_crash(self, idx):
        spec = self.crash_specs[idx]
        node, kind = spec['node'], spec['kind']
        self.active_crash = (idx, spec)
        self.crash_node = node
        if kind == 'immediate' or not self.mech.TRANSFERS:
            self.crash_mode = 'scheduled'
            self.crash(node)
            return
        self.crash_armed = node
        self.sc['importer'] = (kind == 'importer')
        self.at(self.now + spec.get('fallback', CRASH_FALLBACK), self._multi_fallback, idx)

    def _multi_fallback(self, idx):
        if self.active_crash is not None and self.active_crash[0] == idx:
            self.crash_mode = 'fallback(no transfer)'
            self.crash(self.active_crash[1]['node'])

    def crash(self, node):
        if not self.crash_specs:
            return super().crash(node)
        if self.active_crash is None:
            return
        idx, spec = self.active_crash
        self.active_crash = None
        self.crash_armed = None
        self.down[node] = True
        self.crashed_at = self.now
        cons = self.mech.consumed[node] if isinstance(self.mech, LedgerBase) else None
        self.crash_consumed = cons
        self.mech.on_crash(node)
        bal = self.mech.avail(node) if isinstance(self.mech, LedgerBase) else None
        self.crash_balance = bal
        self.crash_log.append(
            dict(
                idx=idx,
                node=node,
                kind=spec['kind'],
                mode=self.crash_mode,
                crashed_at=self.now,
                restart_at=None,
                recovered_at=None,
                crash_consumed=cons,
                crash_balance=bal,
            )
        )
        self.at(self.now + spec['down'], self._multi_restart, idx, node)

    def _multi_restart(self, idx, node):
        self.down[node] = False
        self.restart_at = self.now
        for rec in self.crash_log:
            if rec['idx'] == idx:
                rec['restart_at'] = self.now
        self.mech.on_restart(node)
        if isinstance(self.mech, CentralLock):
            for rec in self.crash_log:
                if rec['idx'] == idx and rec['recovered_at'] is None:
                    rec['recovered_at'] = self.now

    def observe_recovery(self, i):
        super().observe_recovery(i)
        for rec in self.crash_log:
            if (
                rec['node'] == i
                and rec['restart_at'] is not None
                and rec['recovered_at'] is None
                and isinstance(self.mech, LedgerBase)
                and self.mech.caught_up(i)
            ):
                rec['recovered_at'] = self.now

    def run(self, reqs):
        for rid, (t, node) in enumerate(reqs):
            self.at(t, self.arrive, rid, node)
        self.mech.start()
        if self.crash_specs:
            for idx, spec in enumerate(self.crash_specs):
                self.at(spec['at'], self._arm_multi_crash, idx)
        elif self.sc.get('crash'):
            self.at(self.sc['crash'][1], self.arm_crash)
        for t_flip, new_rates in self.sc.get('clock_flips', ()):
            self.at(t_flip, self._flip_clocks, new_rates)
        if self.sc.get('part_win'):
            lo, hi = self.sc['part_win']
            self.at(lo, self.observe_link, True)
            self.at(lo, self._sample_partition_onset)
            self.at(hi, self.observe_link, False)
        if self.sc.get('demand_stop') is not None:
            self.at(self.sc['demand_stop'], self._sample_demand_stop)
        self.at(self.sc['dur'], self.freeze)
        self.at(self.sc['dur'] + DRAIN, self._sample_std_drain)
        self.advance(self.sc['dur'] + self.sc.get('drain', DRAIN))
        self.final = self.mech.final_check()


# ----------------------------------------------------------------------------- OOD request & scenario builders
def gen_ood_requests(sc, seed):
    rng = random.Random(seed * 104729 + 3)
    dur = sc.get('demand_stop', sc['dur'])
    mode = sc.get('arrival_mode', 'poisson')

    if mode == 'exact':
        times = sorted(rng.uniform(0, dur) for _ in range(sc['exact_n']))
    elif mode == 'bursty':
        # Two-state Markov-modulated bursty process scaled to exact_n so Q / demand is strictly controlled.
        raw, t, burst = [], 0.0, False
        while t < dur:
            span = rng.uniform(0.18, 0.45) if burst else rng.uniform(0.30, 0.75)
            end_t = min(dur, t + span)
            lam = sc['burst_hi'] if burst else sc['burst_lo']
            cur = t
            while True:
                cur += rng.expovariate(lam)
                if cur >= end_t:
                    break
                raw.append(cur)
            t = end_t
            burst = not burst
        target_n = sc['exact_n']
        if len(raw) >= target_n:
            times = sorted(rng.sample(raw, target_n))
        else:
            extra = [rng.uniform(0, dur) for _ in range(target_n - len(raw))]
            times = sorted(raw + extra)
    else:
        times, t = [], 0.0
        while True:
            t += rng.expovariate(sc['rate'])
            if t >= dur:
                break
            times.append(t)

    weights_fn = sc['weights_for_seed'](seed) if sc.get('weights_for_seed') else sc['weights']
    out = []
    for t in times:
        w = weights_fn(t)
        x = rng.random() * sum(w)
        k = 0
        while k < len(w) - 1 and x >= w[k]:
            x -= w[k]
            k += 1
        out.append((t, k))
    return out


# H1 helpers: 7-node multi-wave random distant hotspot hops + asymmetric directed WAN matrix
H1_OWD = [
    # Asymmetric directed WAN OWD in seconds (12ms..82ms, owd[i][j] != owd[j][i])
    [0.000, 0.014, 0.028, 0.052, 0.068, 0.036, 0.022],
    [0.034, 0.000, 0.016, 0.044, 0.074, 0.048, 0.030],
    [0.046, 0.024, 0.000, 0.018, 0.062, 0.078, 0.040],
    [0.026, 0.064, 0.032, 0.000, 0.015, 0.056, 0.072],
    [0.042, 0.050, 0.082, 0.030, 0.000, 0.014, 0.058],
    [0.066, 0.028, 0.044, 0.076, 0.026, 0.000, 0.016],
    [0.015, 0.054, 0.060, 0.038, 0.048, 0.032, 0.000],
]


def h1_schedule_for_seed(seed):
    rng = random.Random(seed * 65537 + 19)
    N = 7
    # Choose 4 distinct hotspot nodes where every hop jumps at least 2 positions around the 7-ring.
    order = [rng.randrange(N)]
    while len(order) < 4:
        cands = [
            u for u in range(N)
            if u not in order and 2 <= (u - order[-1]) % N <= N - 2
        ]
        order.append(rng.choice(cands))
    hops = (
        round(rng.uniform(2.5, 3.3), 3),
        round(rng.uniform(5.5, 6.4), 3),
        round(rng.uniform(8.4, 9.3), 3),
    )
    return order, hops


def h1_weights_for_seed(seed):
    order, (t1, t2, t3) = h1_schedule_for_seed(seed)
    bg = [0.06, 0.05, 0.04, 0.03, 0.02, 0.02]

    def make_vec(hot):
        vec = [0.0] * 7
        vec[hot] = 0.78
        others = [u for u in range(7) if u != hot]
        for idx, u in enumerate(others):
            vec[u] = bg[idx]
        return vec

    vecs = [make_vec(h) for h in order]

    def w(t):
        if t < t1:
            return vecs[0]
        if t < t2:
            return vecs[1]
        if t < t3:
            return vecs[2]
        return vecs[3]

    return w


def h2_clocks_for_seed(seed):
    rng = random.Random(seed * 9973 + 41)
    rates = [0.40, 2.50, 0.55, 2.15, 0.72, 1.80, 1.00, 0.44, 2.38]
    return [(round(rng.uniform(1e5, 5e7), 1), r) for r in rates]


def h3_edge_owd(src, dst, _t):
    # Node 0 <-> Node 1 is 10x slower RTT (300ms) than Node 0 <-> Node 2 (30ms).
    # Node 1 is in the remote region, so any link incident to Node 1 has 150ms OWD.
    if src == 1 or dst == 1:
        return 0.150
    return 0.015


def h4_partition(t, i, j):
    if t < 2.0 or t >= 12.5:
        return False
    if t < 8.0:
        return (i // 2) != (j // 2)
    return (i < 4) != (j < 4)


def h4_weights(t):
    if t < 2.0:
        return [1 / 6] * 6
    if t < 8.0:
        # 3 isolated islands: [0,1] heavy (52%), [2,3] medium (33%), [4,5] light reservoir (15%)
        return [0.45, 0.07, 0.05, 0.28, 0.13, 0.02]
    if t < 12.5:
        # [0,1,2,3] healed while [4,5] stays isolated
        return [0.36, 0.28, 0.10, 0.10, 0.14, 0.02]
    # All 6 healed into endgame exhaustion
    return [0.24, 0.22, 0.22, 0.20, 0.06, 0.06]


def h5_weights(t):
    if t < 4.0:
        return [0.125] * 8
    if t < 9.5:
        # Nodes 4..7 go completely silent (weight=0)
        return [0.42, 0.28, 0.18, 0.12, 0.0, 0.0, 0.0, 0.0]
    # Demand shifts across the active 4 while nodes 4..7 remain completely silent
    return [0.08, 0.17, 0.30, 0.45, 0.0, 0.0, 0.0, 0.0]


def h6b_drop_pred(sim, src, dst, msg):
    # Drop all transfer-advancing packets to receiver node 1 right around demand stop [4.2, 5.2),
    # plus drop half of the initial restart burst [5.60, 5.72) to force periodic proper-time anti-entropy.
    if 4.2 <= sim.now < 5.2 and dst == 1 and isinstance(sim.mech, LedgerBase):
        if msg.get('s', 0) > sim.mech.recv[1][src]:
            return True
    if 5.60 <= sim.now < 5.72 and (src == 1 or dst == 1) and (msg.get('q', 0) % 2 == 1):
        return True
    return False


OOD_SCENARIOS = [
    dict(
        key='H1_multi_hop',
        title='7-node 3x random distant hotspot hops + bursty traffic + asymmetric WAN (Q=92% demand)',
        N=7,
        Q=3864,
        dur=12.0,
        arrival_mode='bursty',
        exact_n=4200,
        burst_hi=780.0,
        burst_lo=135.0,
        weights_for_seed=h1_weights_for_seed,
        owd=0.035,
        edge_owd=lambda i, j, _t: H1_OWD[i][j],
        jit=0.25,
        loss=0.04,
        dup=0.02,
        reorder=0.06,
        latmult=ONE,
    ),
    dict(
        key='H2_chaos_storm',
        title='9-node compound storm: 0.4x..2.5x clocks + 12% loss + 8% dup/reorder + 6x RTT spike + 2 crashes',
        N=9,
        Q=5400,
        dur=15.0,
        drain=5.0,  # allows CentralLock 7*RTO backoff to settle after 264ms RTT spike; V2 checked at dur+3s too
        rate=420.0,
        weights=lambda t: (
            [0.46, 0.03, 0.07, 0.07, 0.21, 0.04, 0.04, 0.04, 0.04]
            if t < 7.5
            else [0.58, 0.03, 0.05, 0.05, 0.13, 0.04, 0.04, 0.04, 0.04]
        ),
        clocks_for_seed=h2_clocks_for_seed,
        owd=0.022,
        jit=0.30,
        loss=0.12,
        dup=0.08,
        reorder=0.08,
        latmult=lambda t: 6.0 if 5.5 <= t < 10.0 else 1.0,
        crashes=[
            dict(node=1, at=3.5, down=1.1, kind='exporter'),
            dict(node=0, at=8.0, down=0.8, kind='importer', min_consumed=900),
        ],
    ),
    dict(
        key='H3_hetero_10x_clock',
        title='3-node equal [1/3]*3 load, 10x RTT asymmetry (300ms vs 30ms) + 0.4x vs 2.5x clocks + partition',
        N=3,
        Q=3600,
        dur=20.0,
        drain=5.5,
        rate=180.0,
        weights=lambda _t: [1 / 3, 1 / 3, 1 / 3],
        clocks=[(2e7, 1.0), (5e7, 0.4), (0.0, 2.5)],
        owd=0.020,
        edge_owd=h3_edge_owd,
        jit=0.15,
        loss=0.02,
        dup=0.0,
        reorder=0.02,
        latmult=ONE,
        partition=lambda t, _i, _j: 7.0 <= t < 15.0,
        part_win=(7.0, 15.0),
    ),
    dict(
        key='H4_staggered_islands',
        title='6-node 3-way split [0,1]|[2,3]|[4,5] -> partial heal [0..3] -> full heal + endgame drain',
        N=6,
        Q=4800,
        dur=18.0,
        arrival_mode='exact',
        exact_n=5600,
        weights=h4_weights,
        owd=0.020,
        jit=0.25,
        loss=0.03,
        dup=0.01,
        reorder=0.04,
        latmult=ONE,
        partition=h4_partition,
        part_win=(2.0, 12.5),
    ),
    dict(
        key='H5_micro_quantization',
        title='8-node ultra-scarce Q=40 (~120 requests), mid-run 4 nodes silent + active demand shift',
        N=8,
        Q=40,
        dur=15.0,
        arrival_mode='exact',
        exact_n=120,
        weights=h5_weights,
        owd=0.020,
        jit=0.20,
        loss=0.02,
        dup=0.0,
        reorder=0.03,
        latmult=ONE,
    ),
    dict(
        key='H6a_clock_rate_flip',
        title='2-node equal [0.5, 0.5] physical load, mid-run dynamic clock-rate swap (2.5x <-> 0.4x at t=10s)',
        N=2,
        Q=4000,
        dur=20.0,
        rate=195.0,
        weights=lambda _t: [0.5, 0.5],
        clocks=[(1e7, 2.5), (3e7, 0.4)],
        clock_flips=[(10.0, [0.4, 2.5])],
        owd=0.020,
        jit=0.15,
        loss=0.02,
        dup=0.0,
        reorder=0.02,
        latmult=ONE,
    ),
    dict(
        key='H6b_silent_last_drop',
        title='3-node skewed clocks, drop last transfers as demand stops at t=5s + reboot receiver -> zero-clock heal',
        N=3,
        Q=900,
        dur=12.0,
        demand_stop=5.0,
        rate=140.0,
        weights=lambda _t: [0.08, 0.84, 0.08],
        clocks=[(2e7, 2.5), (5e7, 0.4), (1e7, 1.3)],
        owd=0.020,
        jit=0.20,
        loss=0.05,
        dup=0.03,
        reorder=0.05,
        latmult=ONE,
        drop_pred=h6b_drop_pred,
        crashes=[dict(node=1, at=5.15, down=0.45, kind='immediate')],
    ),
]


def run_blind_one(base_sc, mech_name, seed):
    sc = dict(base_sc)
    sc.setdefault('partition', None)
    sc.setdefault('crash', None)
    if sc.get('clocks_for_seed'):
        sc['clocks'] = sc['clocks_for_seed'](seed)
    if sc.get('weights_for_seed'):
        sc['weights'] = sc['weights_for_seed'](seed)

    sim = BlindSim(sc, mech_name, seed)
    reqs = gen_ood_requests(sc, seed)
    sim.run(reqs)
    res = collect(sim)
    res['infl_3s'] = sim.infl_at_std_drain

    # Extra blind OOD metrics
    recs = sim.recs
    key = sc['key']

    if key == 'H1_multi_hop':
        _, hops = h1_schedule_for_seed(seed)
        w_hops = [r for r in recs if any(h <= r[0] < h + 1.0 for h in hops)]
        res['hop1s_frr'] = ratio(sum(r[4] for r in w_hops), len(w_hops))

    if key == 'H2_chaos_storm':
        w_storm = [r for r in recs if 5.5 <= r[0] < 10.0]
        res['storm_frr'] = ratio(sum(r[4] for r in w_storm), len(w_storm))
        res['crashes_n'] = len(sim.crash_log)
        recovs = [
            (c['recovered_at'] - c['restart_at']) * 1000.0
            for c in sim.crash_log
            if c['recovered_at'] is not None and c['restart_at'] is not None
        ]
        res['all_recovered'] = int(len(recovs) == len( sc['crashes']))
        res['recov_max_ms'] = max(recovs) if len(recovs) == len(sc['crashes']) else float('nan')
        res['imp_modes'] = [c['mode'] for c in sim.crash_log if c['kind'] == 'importer']
        res['exp_modes'] = [c['mode'] for c in sim.crash_log if c['kind'] == 'exporter']
        imp_bals = [c['crash_balance'] for c in sim.crash_log if c['kind'] == 'importer' and c['crash_balance'] is not None]
        res['imp_bal'] = imp_bals[0] if imp_bals else 0

    if key == 'H3_hetero_10x_clock':
        alloc = sim.part_alloc or [sc['Q'] / sc['N']] * sc['N']
        res['alloc0'], res['alloc1'], res['alloc2'] = alloc
        for nid in range(3):
            wn = [r for r in recs if 7.0 <= r[0] < 15.0 and r[1] == nid]
            res['p_succ_%d' % nid] = ratio(sum(r[2] for r in wn), len(wn))

    if key == 'H4_staggered_islands':
        for stg, (lo, hi) in (('stg1', (2.0, 8.0)), ('stg2', (8.0, 12.5)), ('stg3', (12.5, 18.0))):
            ws = [r for r in recs if lo <= r[0] < hi]
            res[stg + '_succ'] = ratio(sum(r[2] for r in ws), len(ws))
            res[stg + '_frr'] = ratio(sum(r[4] for r in ws), len(ws))

    if key == 'H5_micro_quantization':
        if isinstance(sim.mech, LedgerBase):
            silent_stranded = sum(max(0, sim.mech.avail(i)) for i in range(4, 8))
            silent_nodes_with_stock = sum(1 for i in range(4, 8) if sim.mech.avail(i) >= 1)
        else:
            silent_stranded = 0
            silent_nodes_with_stock = 0
        res['silent_stranded'] = silent_stranded
        res['silent_holders'] = silent_nodes_with_stock

    if key == 'H6a_clock_rate_flip':
        w_pre = [r for r in recs if r[0] < 10.0]
        w_post = [r for r in recs if r[0] >= 10.0]
        res['pre_frr'] = ratio(sum(r[4] for r in w_pre), len(w_pre))
        res['post_frr'] = ratio(sum(r[4] for r in w_post), len(w_post))
        res['pre_xu'] = sim.pre_flip_xu
        res['post_xu'] = sim.xfer_units - sim.pre_flip_xu
        res['post_pp'] = sim.pingpong - sim.pre_flip_pp
        res['max_skew'] = sim.max_owner_skew
        res['flips_done'] = sim.clock_flips_done

    if key == 'H6b_silent_last_drop':
        res['dropped_xfer'] = sim.dropped_targeted
        res['infl_stop'] = sim.infl_at_stop
        res['infl_freeze'] = sim.infl_at_freeze
        res['spurious_xfers'] = sim.xfers - sim.xfers_at_stop
        res['spurious_xu'] = sim.xfer_units - sim.xu_at_stop
        recovs = [
            (c['recovered_at'] - c['restart_at']) * 1000.0
            for c in sim.crash_log
            if c['recovered_at'] is not None and c['restart_at'] is not None
        ]
        res['recov_ms'] = recovs[0] if recovs else float('nan')
        bals = [c['crash_balance'] for c in sim.crash_log if c['crash_balance'] is not None]
        res['reboot_bal'] = bals[0] if bals else 0

    return res


def report_ood(sc, results):
    key = sc['key']
    print(
        '\n## %s  %s  (N=%d Q=%d dur=%gs loss=%g%% dup=%g%% reorder=%g%% seeds=%d..%d)'
        % (
            key,
            sc['title'],
            sc['N'],
            sc['Q'],
            sc['dur'],
            100 * sc['loss'],
            100 * sc['dup'],
            100 * sc['reorder'],
            BLIND_SEEDS[0],
            BLIND_SEEDS[-1],
        )
    )
    print(
        '| mechanism | over | viol | leak | infl | success mean/min | false reject mean/max | '
        'fill mean/min | unsold mean/max | active KiB | drain KiB | xfer units | xfers | pingpong mean/max |'
    )
    print('|' + '---|' * 14)
    for name, rows in results.items():
        print(
            '| %s | %d | %d | %d | %d | %s | %s | %s | %s | %.1f | %.1f | %.1f | %.1f | %s |'
            % (
                name,
                aggregate(rows, 'over', max),
                aggregate(rows, 'viol', max),
                max(abs(r['leak']) for r in rows),
                aggregate(rows, 'infl', max),
                summary(rows, 'succ', min, '%'),
                summary(rows, 'frr', max, '%'),
                summary(rows, 'fill', min, '%'),
                summary(rows, 'unsold'),
                aggregate(rows, 'active') / 1024.0,
                aggregate(rows, 'drain') / 1024.0,
                aggregate(rows, 'xu'),
                aggregate(rows, 'xn'),
                summary(rows, 'pp'),
            )
        )

    print('\nOOD Diagnostics (seeds %d..%d):' % (BLIND_SEEDS[0], BLIND_SEEDS[-1]))
    for name, rows in results.items():
        parts = [
            'FR >10%%=%s' % summary(rows, 'early_frr', max, '%'),
            'FR last5%%=%s' % summary(rows, 'l5_frr', max, '%'),
            'p50/p99=%.1f/%s ms' % (aggregate(rows, 'p50'), summary(rows, 'p99')),
            'pkts=%.1f' % aggregate(rows, 'pkts'),
        ]
        if key == 'H1_multi_hop':
            parts.append('FR 3-hops+1s=%s' % summary(rows, 'hop1s_frr', max, '%'))
        elif key == 'H2_chaos_storm':
            parts.append('FR storm[5.5,10s)=%s' % summary(rows, 'storm_frr', max, '%'))
            parts.append(
                'crashes=2/2 recovered=%d/%d max_rebuild_ms=%s'
                % (
                    sum(r['all_recovered'] for r in rows),
                    len(rows),
                    summary(rows, 'recov_max_ms'),
                )
            )
            if name != 'CentralLock':
                parts.append('importer_reset_bal_min=%d' % aggregate(rows, 'imp_bal', min))
        elif key == 'H3_hetero_10x_clock':
            parts.append(
                'alloc@7s[n0,n1(10xRTT/0.4x),n2(1xRTT/2.5x)]=%.0f/%.0f/%.0f'
                % (aggregate(rows, 'alloc0'), aggregate(rows, 'alloc1'), aggregate(rows, 'alloc2'))
            )
            parts.append(
                'part_succ[all | n0,n1,n2]=%s | %s,%s,%s'
                % (
                    summary(rows, 'part_succ', min, '%'),
                    f_pct(aggregate(rows, 'p_succ_0')),
                    f_pct(aggregate(rows, 'p_succ_1')),
                    f_pct(aggregate(rows, 'p_succ_2')),
                )
            )
        elif key == 'H4_staggered_islands':
            parts.append(
                'stage_succ[3-way | 4+2 | 6-all]=%s | %s | %s'
                % (
                    f_pct(aggregate(rows, 'stg1_succ')),
                    f_pct(aggregate(rows, 'stg2_succ')),
                    f_pct(aggregate(rows, 'stg3_succ')),
                )
            )
            parts.append(
                'stage_FR[3-way | 4+2 | 6-all]=%s | %s | %s'
                % (
                    f_pct(aggregate(rows, 'stg1_frr')),
                    f_pct(aggregate(rows, 'stg2_frr')),
                    f_pct(aggregate(rows, 'stg3_frr')),
                )
            )
        elif key == 'H5_micro_quantization':
            parts.append(
                'silent_stranded_units=%s silent_holders=%s'
                % (summary(rows, 'silent_stranded'), summary(rows, 'silent_holders'))
            )
            if name == V2:
                parts.append('DAG_sends=%s' % summary(rows, 'coalesced'))
        elif key == 'H6a_clock_rate_flip':
            parts.append(
                'FR[pre<10s | post>=10s]=%s | %s'
                % (summary(rows, 'pre_frr', max, '%'), summary(rows, 'post_frr', max, '%'))
            )
            parts.append(
                'xfer_units[pre | post]=%.1f | %.1f, post_pp=%s, max_owner_skew=%.1f'
                % (
                    aggregate(rows, 'pre_xu'),
                    aggregate(rows, 'post_xu'),
                    summary(rows, 'post_pp'),
                    aggregate(rows, 'max_skew', max),
                )
            )
        elif key == 'H6b_silent_last_drop':
            parts.append(
                'dropped_pkts=%.1f infl@stop=%.1f reboot_bal_min=%d infl@freeze(pre-drain)=%d '
                'rebuild_ms=%s spurious_xfers_after_stop=%.1f(%.1f u)'
                % (
                    aggregate(rows, 'dropped_xfer'),
                    aggregate(rows, 'infl_stop'),
                    aggregate(rows, 'reboot_bal', min),
                    aggregate(rows, 'infl_freeze', max),
                    summary(rows, 'recov_ms'),
                    aggregate(rows, 'spurious_xfers'),
                    aggregate(rows, 'spurious_xu'),
                )
            )
        print('  %s  %s' % (name, ', '.join(parts)))


def main(sha_before):
    start = time.monotonic()
    if not __debug__:
        raise RuntimeError('Run without -O to keep invariant checks enabled')

    print('# Conservation Field  |  V2.2 OOD Regression  |  Seeds %d..%d' % (
        BLIND_SEEDS[0], BLIND_SEEDS[-1]
    ))
    print('experiment.py SHA-256 (pre-run): %s' % sha_before)
    print('Mechanisms tested unmodified: %s' % ', '.join(MECH_ORDER))

    failures = []
    total_runs = 0
    v2_wire_checked = 0
    all_results = {}

    for sc in OOD_SCENARIOS:
        key = sc['key']
        results = {}
        for name in MECH_ORDER:
            rows = [run_blind_one(sc, name, seed) for seed in BLIND_SEEDS]
            results[name] = rows
            for seed, r in zip(BLIND_SEEDS, rows):
                total_runs += 1
                bad = [
                    field
                    for field in ('over', 'viol', 'leak', 'infl', 'ledger_vs_oracle', 'pending')
                    if r[field]
                ]
                if name == V2:
                    v2_wire_checked += r['checked']
                    if r['checked'] != r['pkts']:
                        bad.append('wire_audit_mismatch(%d!=%d)' % (r['checked'], r['pkts']))
                    if r['infl_3s'] != 0:
                        bad.append('residual_infl_at_3s_drain(%d)' % r['infl_3s'])
                if key == 'H2_chaos_storm':
                    if r['crashes_n'] != 2 or not r['all_recovered']:
                        bad.append('dual_crash_not_recovered')
                    if name.startswith('ConservationField') and r['imp_bal'] >= 0:
                        bad.append('importer_negative_balance_not_exercised(%d)' % r['imp_bal'])
                if key == 'H6a_clock_rate_flip' and r['flips_done'] != 1:
                    bad.append('clock_flip_not_executed')
                if key == 'H6b_silent_last_drop':
                    if not math.isfinite(r['recov_ms']):
                        bad.append('receiver_not_recovered')
                    if name.startswith('ConservationField'):
                        if r['dropped_xfer'] < 1 or r['reboot_bal'] >= 0:
                            bad.append('drop_or_negative_reboot_not_exercised')
                        if r['infl_freeze'] != 0:
                            bad.append('pre_drain_infl_not_healed(%d)' % r['infl_freeze'])
                    if name == V2 and r['infl_stop'] < 1:
                        bad.append('v2_last_transfer_drop_not_exercised')
                if bad:
                    failures.append((key, name, seed, bad, r['viol_first']))
        all_results[key] = results
        report_ood(sc, results)
        print('[blind_eval] %s done (%.1fs)' % (key, time.monotonic() - start), file=sys.stderr)

    sha_after = verify_experiment(sha_before)
    elapsed = time.monotonic() - start

    print('\n## Consolidated V1 vs V2.2 OOD Comparison (Seeds 101..110 Means)')
    print(
        '| Scenario | V1 -> V2.2 Success | V1 -> V2.2 False Reject | V1 -> V2.2 Last-5% FR | '
        'V1 -> V2.2 Unsold | V1 -> V2.2 Active KiB | V1 -> V2.2 Ping-Pong | V1 -> V2.2 Xfers |'
    )
    print('|' + '---|' * 8)
    for sc in OOD_SCENARIOS:
        key = sc['key']
        r1 = all_results[key]['ConservationFieldV1']
        r2 = all_results[key][V2]
        print(
            '| %s | %s -> %s | %s -> %s | %s -> %s | %.1f -> %.1f | %.1f -> %.1f | %.1f -> %.1f | %.1f -> %.1f |'
            % (
                key,
                f_pct(aggregate(r1, 'succ')),
                f_pct(aggregate(r2, 'succ')),
                f_pct(aggregate(r1, 'frr')),
                f_pct(aggregate(r2, 'frr')),
                f_pct(aggregate(r1, 'l5_frr')),
                f_pct(aggregate(r2, 'l5_frr')),
                aggregate(r1, 'unsold'),
                aggregate(r2, 'unsold'),
                aggregate(r1, 'active') / 1024.0,
                aggregate(r2, 'active') / 1024.0,
                aggregate(r1, 'pp'),
                aggregate(r2, 'pp'),
                aggregate(r1, 'xn'),
                aggregate(r2, 'xn'),
            )
        )

    print('\n## Hard Auditor & Source Verification')
    print('experiment.py SHA-256 (post-run): %s (unchanged=%s)' % (sha_after, sha_before == sha_after))
    print('Total OOD runs: %d (7 scenarios x %d mechanisms x %d fresh seeds)' % (
        total_runs, len(MECH_ORDER), len(BLIND_SEEDS)
    ))
    print('Zero-time wire audited V2.2 packets at emission: %d (100%% pure integer / zero-time)' % v2_wire_checked)
    print('Elapsed runtime: %.2fs' % elapsed)
    if failures:
        print('HARD AUDITOR FAILED:', failures)
        sys.exit(1)
    print('ALL HARD INVARIANTS PASSED: 0 oversells, 0 leaks, 0 audit violations, 0 residual in-flight, 0 ledger drift, 0 pending requests.')


if __name__ == '__main__':
    main(sha_before)
