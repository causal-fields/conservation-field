#!/usr/bin/env python3
"""
Upgraded #2 Verification & Adversarial Chaos Fuzzer for ConservationFieldV3.

Verifies:
  0. Frozen baselines (experiment.py, blind_eval.py) SHA-256 unchanged pre/post.
  1. Constant Elimination Audit Table (V2.2 empirical constants -> V3 math/structural).
  2. Strict Audits:
     - Zero-Time Wire negative tests (5 invalid payloads rejected).
     - Causal Trace Replay Invariance under 1.0x vs 2.5x/0.4x skewed clocks
       WITH active reversible refund/release waves (bit-for-bit identical
       ledgers and emitted wire packets).
     - Explicit Negative Control (NaiveMutableRefund) vs Dual-Monotone V3
       under crash + refund waves (10/10 caught with WAL regression + real
       oversell vs 10/10 clean pass).
  3. Part A: Transparent regression comparison (V1 vs frozen V2.2 vs V3-Adaptive)
     on experiment.py S1..S10 and blind_eval.py H1..H6b (honest wins/ties/losses).
  4. Part B: 30 randomized adversarial chaos worlds per master seed
     (N in [2,14], Q in [15,3000], asymmetric links, base RTT 1..180ms
     before fault multipliers and jitter, 0.25x..4.0x clocks + mid-run rate flips,
     random traffic regimes, 15%..40% reversible refund/release waves,
     asymmetric 0%..25% packet drops, blackholes/partitions, crashes & reboots).

Run with:  python3 -I chaos_fuzz.py
"""
from collections import defaultdict
import hashlib
import heapq
import json
import math
from pathlib import Path
import random
import statistics
import sys
import time

REPO_DIR = Path(__file__).resolve().parent
if str(REPO_DIR) not in sys.path:
    sys.path.insert(0, str(REPO_DIR))

EXPERIMENT_PATH = REPO_DIR / 'experiment.py'
BLIND_EVAL_PATH = REPO_DIR / 'blind_eval.py'

import experiment as exp
import blind_eval as be
import adaptive_field as af

MASTER_SEEDS = (20261221, 20261222)
PART_A_EXP_SEEDS = (1, 2, 3)
PART_A_S7_SEEDS = (1, 2, 3)
PART_A_OOD_SEEDS = (101, 102, 103)
NUM_CHAOS_WORLDS = 30
TIE_FR_EPS = 0.0005  # 0.05 percentage points tie band for honest win/tie/loss
# Refund client harness (simulated seconds, harness-side only, never on the wire):
# duplicates of one refund RPC land within REFUND_RETRY_WINDOW of the original;
# a refused or unreachable RPC is retried after REFUND_RETRY_GAP.
REFUND_RETRY_WINDOW = 0.5
REFUND_RETRY_GAP = 0.1
REFUND_DUP_RANGE = (0.20, 0.40)


def sha256_file(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def median(xs):
    xs = [x for x in xs if math.isfinite(x)]
    return statistics.median(xs) if xs else float('nan')


# ----------------------------------------------------------------------------- Chaos / Reversible Simulator
class ChaosSim(be.BlindSim):
    """
    Reversible adversarial discrete-event simulator extending BlindSim without
    modifying experiment.py or blind_eval.py.

    Supports:
      - Custom mechanism class injection (V1, frozen V2.2, V3-Adaptive,
        ReversibleCentralLock, NaiveMutableRefund) without mutating exp.MECHS.
      - Strict Zero-Time Wire auditing on every emitted packet of V2.2 & V3.
      - Directed asymmetric OWD matrix and directed asymmetric loss matrix.
      - Dual-monotone refund/release wave oracle accounting (net_sold = sold - refunded).
      - Hardened oversell check: net_sold <= Q at every instant.
    """

    def __init__(self, sc, mech_name, mech_cls, seed, nowal=False):
        sc_local = dict(sc)
        self.sc = sc_local
        self.N = sc_local['N']
        self.Q = sc_local['Q']
        self.seed = seed
        self.nowal = nowal
        self.now = 0.0
        clocks = sc_local.get('clocks', [(0.0, 1.0)] * self.N)
        self.clock_offset = [float(c[0]) for c in clocks]
        self.clock_rate = [float(c[1]) for c in clocks]
        self.mech_name = mech_name
        self.v2 = mech_name in ('ConservationFieldV2', 'ConservationFieldV3', 'DualMonotoneV2', 'NaiveMutableRefund')
        self.zero_time_wire = bool(getattr(mech_cls, 'ZERO_TIME_WIRE', False) or mech_name == 'ConservationFieldV2')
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
        self.refunded = 0
        self.refunded_by = [0] * self.N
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
        cr = sc_local.get('crash')
        self.crash_node = cr[0] if cr else None
        self.crash_armed = None
        self.crash_mode = None
        self.crashed_at = self.restart_at = self.recovered_at = None

        # BlindSim tracking fields
        self.crash_specs = list(sc_local.get('crashes', []))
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

        # Refund client harness: orders are (seller, k), the seller's k-th sale.
        # Its own PRNG keeps network draws independent of refund choices.
        self.refund_rng = random.Random(seed * 7907 + 101)
        self.refund_dup = sc_local.get('refund_dup', 0.0)
        self.open_orders = [[] for _ in range(self.N)]
        self.refunded_orders = set()
        self.refund_rpcs = self.refund_dups_sent = self.refund_dups_applied = self.refund_retries = 0
        self.next_refund_id = 0

        self.mech = mech_cls(self)

    def remaining(self):
        return self.Q - (self.sold - self.refunded)

    def commit(self, node):
        self.sold += 1
        self.sold_by[node] += 1
        self.open_orders[node].append((node, self.sold_by[node]))
        self.last_commit_t = self.now
        net_sold = self.sold - self.refunded
        if net_sold > self.Q:
            self.over += 1
            self.violate('OVERSELL net_sold=%d > Q=%d (sold=%d refunded=%d)' % (
                net_sold, self.Q, self.sold, self.refunded
            ))

    def note_refund(self, node, order_id):
        # Oracle: an order is refunded at most once. A second application of
        # the same order hands out a phantom unit that the oracle never counts.
        if order_id in self.refunded_orders:
            self.refund_dups_applied += 1
            self.violate('DUPLICATE_REFUND_APPLIED order=%r at node %d' % (order_id, node))
            return
        self.refunded_orders.add(order_id)
        self.refunded += 1
        self.refunded_by[node] += 1
        if self.refunded > self.sold:
            self.violate('REFUND_EXCEEDS_SOLD refunded=%d > sold=%d' % (self.refunded, self.sold))

    def trigger_refund(self, pref_node):
        """A customer asks to refund one open order, preferably sold at pref_node.

        The refund RPC goes to the real seller with a fresh refund_id. With
        probability sc['refund_dup'] the client times out and retries the same
        refund_id 1-2 more times, so duplicates race the original.
        """
        if self.frozen:
            return
        sellers = [pref_node] if self.open_orders[pref_node] else [n for n in range(self.N) if self.open_orders[n]]
        if not sellers:
            return
        seller = self.refund_rng.choice(sellers)
        book = self.open_orders[seller]
        pos = self.refund_rng.randrange(len(book))
        book[pos], book[-1] = book[-1], book[pos]
        order_id = book.pop()
        self.next_refund_id += 1
        refund_id = self.next_refund_id
        self.refund_rpc(seller, refund_id, order_id)
        if self.refund_rng.random() < self.refund_dup:
            for _ in range(self.refund_rng.randint(1, 2)):
                self.refund_dups_sent += 1
                self.at(self.now + self.refund_rng.uniform(0.0, REFUND_RETRY_WINDOW),
                        self.refund_rpc, seller, refund_id, order_id)

    def refund_rpc(self, seller, refund_id, order_id):
        if self.frozen:
            return
        if not self.down[seller]:
            self.refund_rpcs += 1
            self.record('refund', seller, refund_id, order_id)
            if self.mech.refund(seller, refund_id, order_id):
                return
        # Seller unreachable or refusing for now: the client retries the same id.
        self.refund_retries += 1
        self.at(self.now + REFUND_RETRY_GAP, self.refund_rpc, seller, refund_id, order_id)

    def send(self, src, dst, msg):
        if self.down[src]:
            return
        if self.zero_time_wire:
            exp.audit_wire(msg)
            self.wire_checked += 1
            if self.emissions is not None:
                self.emissions.append((src, dst, msg))
        if self.replaying:
            return
        sz = exp.psize(msg)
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
        drop_pred = self.sc.get('drop_pred')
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
        edge_owd = sc.get('edge_owd')
        base_owd = edge_owd(src, dst, self.now) if edge_owd is not None else sc['owd']
        loss_mat = sc.get('loss_mat')
        edge_loss = loss_mat[src][dst] if loss_mat is not None else sc['loss']
        lm = sc['latmult'](self.now)
        for _ in range(copies):
            if rng.random() < edge_loss:
                continue
            d = base_owd * lm * (1.0 + rng.uniform(-sc['jit'], sc['jit']))
            if sc['reorder'] and rng.random() < sc['reorder']:
                d += rng.uniform(0.0, 3.0 * base_owd * lm)
            self.at(self.now + d, self._deliver, src, dst, msg)

    def _deliver(self, src, dst, msg):
        if not self.crash_specs:
            return exp.Sim._deliver(self, src, dst, msg)
        if self.down[dst] or self.blocked(src, dst, self.now):
            return
        if (
            self.active_crash is not None
            and self.active_crash[1]['kind'] == 'importer'
            and self.crash_armed == dst
            and isinstance(self.mech, exp.LedgerBase)
            and msg.get('s', 0) > self.mech.recv[dst][src]
        ):
            spec = self.active_crash[1]
            net_cons = self.mech.consumed[dst] - (
                self.mech.returned[dst] if hasattr(self.mech, 'returned') else 0
            )
            min_cons = spec.get('min_consumed', self.mech.init[dst] + 1)
            if net_cons >= min_cons:
                self.mech.credit(dst, src, msg['s'])
                self.crash_mode = 'importer after recv before ack'
                self.crash(dst)
                return
        self.record('on_msg', dst, src, msg)
        self.mech.on_msg(dst, src, msg)

    def run_with_refunds(self, reqs, refund_events=()):
        for t_ref, pref_node in refund_events:
            self.at(t_ref, self.trigger_refund, pref_node)
        self.run(reqs)


def collect_chaos(sim):
    res = exp.collect(sim)
    net_sold = sim.sold - sim.refunded
    res['gross_sold'] = sim.sold
    res['refunded'] = sim.refunded
    res['net_sold'] = net_sold
    res['unsold'] = sim.Q - net_sold
    res['fill'] = net_sold / sim.Q
    res['turnover'] = sim.sold / sim.Q
    res['infl_3s'] = sim.infl_at_std_drain
    res['reversals'] = getattr(sim.mech, 'reversals_detected', 0)
    res['refund_dups_sent'] = sim.refund_dups_sent
    res['refund_dups_applied'] = sim.refund_dups_applied
    res['unacked'] = (
        sim.mech.sent[0][1] - sim.mech.edges[0][1].rep_r
        if hasattr(sim.mech, 'edges') and sim.N >= 2
        else 0
    )
    return res


# ----------------------------------------------------------------------------- Strict Audits
def audit_wire_negative():
    for extra in (
        dict(l=1),
        dict(a=1.0),
        dict(p=True),
        dict(t='timestamp'),
        dict(g=[0, 0, 0, 0, 0.0]),
        dict(ts=12345),
        dict(rate=10),
    ):
        try:
            exp.audit_wire({'t': 'ST', **extra})
        except AssertionError:
            continue
        raise AssertionError('Zero-time wire audit accepted invalid payload: %r' % extra)
    return 7


def audit_refund_rejections():
    sc = dict(exp.SCENARIOS[1], N=2, Q=4, partition=None, clocks=[(0., 1.)] * 2)
    rejected = 0
    for cls in (af.ConservationFieldV3, af.ReversibleCentralLock):
        sim = ChaosSim(sc, cls.__name__, cls, 1)
        b = sim.mech
        for rid in range(2):
            sim.arrive(rid, 0)
        assert sim.sold == 2
        for seller, order in ((1, (0, 1)), (0, None), (0, (0, 0)), (0, (0, 3))):
            assert b.refund(seller, 1, order) is False
            rejected += 1
        assert sim.refunded == 0
        assert b.refund(0, 1, (0, 1)) is True
        b.on_crash(0)
        b.on_restart(0)
        assert b.refund(0, 1, (0, 1)) is True
        for refund_id, order in ((2, (0, 1)), (1, (0, 2)), (1, (1, 1))):
            assert b.refund(0, refund_id, order) is False
            rejected += 1
        assert sim.refunded == 1 and not sim.refund_dups_applied
        assert not any(b.final_check().values()) and not sim.over and not sim.nviol
        assert sim.wire_checked == sim.pkts
    return rejected


def ledger_snapshot_v3(sim):
    b = sim.mech
    return json.dumps(
        [b.consumed, b.returned, b.sent, b.recv, sim.transfers],
        separators=(',', ':'),
    ).encode()


def audit_causal_replay_invariance():
    """
    Verify bit-for-bit Causal Trace Replay Invariance for ConservationFieldV3
    under 1.0x vs 2.5x/0.4x skewed clocks WITH active refund/release waves.
    """
    sc = dict(
        exp.SCENARIOS[1],
        N=3,
        Q=450,
        dur=5.0,
        rate=150.0,
        partition=None,
        weights=exp.w_step(2.5, [0.85, 0.10, 0.05], [0.05, 0.10, 0.85]),
        loss=0.08,
        dup=0.10,
        reorder=0.10,
        clocks=[(0.0, 1.0), (0.0, 1.0), (0.0, 1.0)],
        refund_dup=0.30,
    )
    reqs = exp.gen_requests(sc, 19)
    rng = random.Random(2026)
    refunds = sorted((rng.uniform(1.0, 4.2), rng.randrange(3)) for _ in range(110))

    source = ChaosSim(sc, 'ConservationFieldV3', af.ConservationFieldV3, 19)
    source.trace, source.emissions = [], []
    source.run_with_refunds(reqs, refunds)

    assert source.transfers, 'replay test must exercise transfers'
    assert source.refunded >= 50, 'replay test must exercise refund wave (got %d)' % source.refunded
    assert source.refund_dups_sent and not source.refund_dups_applied, 'replay must carry duplicate refund RPCs'
    assert not source.nviol and not source.over and not any(source.final.values())
    assert source.wire_checked == source.pkts

    expected_ledger = ledger_snapshot_v3(source)
    expected_wire = json.dumps(source.emissions, separators=(',', ':')).encode()

    clock_configs = (
        [(0.0, 1.0), (0.0, 1.0), (0.0, 1.0)],
        [(1e7, 2.5), (0.0, 0.4), (5e6, 1.75)],
        [(9e7, 0.25), (3e7, 4.0), (1e6, 0.6)],
    )
    for clocks in clock_configs:
        replay = ChaosSim(dict(sc, clocks=clocks), 'ConservationFieldV3', af.ConservationFieldV3, 19)
        replay.emissions = []
        replay.replaying = True
        b = replay.mech
        handlers = dict(
            arrive=replay.arrive,
            on_msg=b.on_msg,
            wake=b.wake,
            drain=b.drain,
            refund=b.refund,  # (seller, refund_id, order_id), duplicates included
        )
        for idx, (ev, args) in enumerate(source.trace):
            replay.now = idx / clocks[0][1]
            handlers[ev](*args)
        assert ledger_snapshot_v3(replay) == expected_ledger, 'ledger mismatch under clocks %r' % (clocks,)
        assert json.dumps(replay.emissions, separators=(',', ':')).encode() == expected_wire, (
            'emitted wire packet mismatch under clocks %r' % (clocks,)
        )
        assert not replay.nviol and not replay.over
        assert replay.wire_checked == source.pkts

    return len(source.trace), len(source.transfers), source.refunded, source.refund_dups_sent, len(clock_configs)


def audit_live_skewed_clocks():
    """
    Live (not replayed) runs under skewed per-node clock rates in [0.25x, 4.0x].
    Wake cadence follows each node's local clock, so message interleavings
    really change (the V3 causal traces must differ from the 1.0x run).
    Checks 0 oversell, 0 leaks / audit violations, 100% zero-time wire, and
    efficiency: V3 vs frozen V2.2 (DualMonotone adapter) under identical clocks.
    """
    base = dict(
        exp.SCENARIOS[1],
        N=6,
        Q=900,
        dur=8.0,
        rate=170.0,
        partition=None,
        weights=exp.w_step(4.0, [0.50, 0.20, 0.10, 0.10, 0.05, 0.05], [0.05, 0.05, 0.10, 0.10, 0.20, 0.50]),
        loss=0.06,
        dup=0.06,
        reorder=0.08,
        refund_dup=0.30,
    )
    rng = random.Random(MASTER_SEEDS[0] + 11)
    log_rates = [round(math.exp(rng.uniform(math.log(0.25), math.log(4.0))), 3) for _ in range(base['N'])]
    configs = (
        ('1.0x', [1.0] * 6, ()),
        ('0.25x/4.0x', [0.25, 4.0, 0.25, 4.0, 0.25, 4.0], ()),
        ('4.0x/0.25x', [4.0, 0.25, 4.0, 0.25, 4.0, 0.25], ()),
        ('log-uniform', log_rates, ()),
        ('log-uniform+flip', log_rates, ((4.0, [round(1.0 / r, 3) for r in log_rates]),)),
    )
    seeds = (31, 32, 33)
    rows = []
    for label, rates, flips in configs:
        res = {'ConservationFieldV2': [], 'ConservationFieldV3': []}
        hashes = []
        for seed in seeds:
            sc = dict(base, clocks=[(1e6 * k, r) for k, r in enumerate(rates)], clock_flips=list(flips))
            reqs = exp.gen_requests(sc, seed)
            rng = random.Random(seed)
            refunds = sorted((rng.uniform(1.0, 6.5), k % 6) for k in range(150))
            assert len({t for t, _ in refunds}) == len(refunds)
            for mname, mcls in (('ConservationFieldV2', af.DualMonotoneV2), ('ConservationFieldV3', af.ConservationFieldV3)):
                sim = ChaosSim(sc, mname, mcls, seed)
                if mname == 'ConservationFieldV3':
                    sim.trace = []
                sim.run_with_refunds(reqs, refunds)
                r = collect_chaos(sim)
                bad = [f for f in ('over', 'viol', 'leak', 'infl', 'ledger_vs_oracle', 'pending') if r[f]]
                if r['checked'] != r['pkts']:
                    bad.append('wire')
                if sim.refund_dups_applied or not sim.refund_dups_sent:
                    bad.append('refund_dups')
                assert not bad, ('live skewed clocks', label, mname, seed, bad, r['viol_first'])
                res[mname].append(r)
                if mname == 'ConservationFieldV3':
                    hashes.append(hashlib.sha256(repr(sim.trace).encode()).hexdigest())
        rows.append((label, rates, res, hashes))

    base_hashes = rows[0][3]
    for label, _, _, hashes in rows[1:]:
        assert all(h != b for h, b in zip(hashes, base_hashes)), 'skewed clocks %s did not change interleavings' % label
    return rows, seeds


def audit_ranging():
    """Keep demand off the slow node until the fault so every transfer tests the long RTT."""
    rows = []
    for label, start in (('150ms cold', 0), ('10ms -> 150ms', 6)):
        sc = dict(N=2, Q=20, dur=start + 6, clocks=[(0, 4), (0, 1)], partition=None,
                  owd=.075, jit=0, loss=0, dup=0, reorder=0,
                  latmult=lambda t, jump=start: 1 / 15 if t < jump else 1)
        requests = [(start + k / 100, 1) for k in range(600)]
        paired = []
        for cls in (exp.ConservationFieldV2, af.ConservationFieldV3):
            results = []
            for seed in range(1, 11):
                sim = ChaosSim(sc, cls.__name__, cls, seed)
                edge = sim.mech.edges[0][1]
                samples = []

                def sample():
                    samples.append((edge.ranged, edge.w_bar, edge.retry_window))

                sim.at(start, sample)
                sim.at(sc['dur'], sample)
                sim.run(requests)
                before, after = samples
                assert before[0] == bool(start) and before[1] <= 3, (label, cls, seed, before)
                # 150 ms is 30 fast-clock wakes, up to one wake of quantization.
                assert after[0] and abs(after[1] - .150 * 4 / exp.V2_WAKE) <= 1 and not after[2], (
                    label, cls, seed, after)
                r = collect_chaos(sim)
                assert r['xn'] and r['ok'] == sc['Q'] and r['xu'] == sc['Q'] // 2
                assert r['checked'] == r['pkts'] and not any(sim.final.values())
                assert not (r['over'] or r['viol'] or r['pending'] or r['refund_dups_applied'])
                results.append(r)
            paired.append(results)
            print('PASS 4x/1x %s %s seeds=1..10 sold=20/20 each transfers=%d false=%d/%d' % (
                label, cls.__name__, sum(r['xn'] for r in results), sum(r['fr'] for r in results),
                sum(r['req'] for r in results)))
        rows.append(paired)
        print('  V3 vs V2.2 FR (+/-0.05pp): %d W / %d T / %d L' % compare_wtl(
            [(a['frr'], b['frr']) for a, b in zip(*paired)], eps=TIE_FR_EPS))
    return rows


def audit_mutable_refund_negative_control(trials=10):
    """
    Explicit Negative Control: NaiveMutableRefund vs ConservationFieldV3
    across 10 randomized crash + refund-wave trials.
    """
    neg_caught = 0
    neg_oversell = neg_dup_trials = 0
    neg_over_sum = 0
    neg_viol_sum = 0
    pos_passed = 0
    pos_wire = 0
    pos_refunded_sum = 0
    neg_dups_sent = neg_dups_applied = pos_dups_sent = 0

    for t in range(trials):
        seed = 5000 + t
        rng = random.Random(seed * 4099 + 13)
        N = rng.randint(3, 6)
        Q = rng.randint(120, 400)
        sc = dict(
            key='NEG_MUTABLE_%d' % t,
            N=N,
            Q=Q,
            dur=8.0,
            drain=4.5,
            arrival_mode='exact',
            exact_n=int(Q * 2.2),
            weights=exp.w_step(4.0, [0.65] + [0.35 / (N - 1)] * (N - 1),
                               [0.10] + [0.90 / (N - 1)] * (N - 1)),
            owd=0.015,
            jit=0.20,
            loss=0.04,
            dup=0.03,
            reorder=0.04,
            latmult=exp.ONE,
            partition=None,
            crash=None,
            crashes=[dict(node=0, at=3.2, down=0.4, kind='immediate')],
        )
        reqs = be.gen_ood_requests(sc, seed)
        # Refund wave on node 0 right before crash at t=3.2s, followed by heavy demand
        refunds = sorted((rng.uniform(1.0, 3.1), 0) for _ in range(int(Q * 0.30)))
        sc['refund_dup'] = round(rng.uniform(*REFUND_DUP_RANGE), 3)

        # 1) Negative Control: NaiveMutableRefund
        sim_neg = ChaosSim(sc, 'NaiveMutableRefund', af.NaiveMutableRefund, seed)
        sim_neg.run_with_refunds(reqs, refunds)
        caught = ('consumed' in sim_neg.regressions) and (sim_neg.nviol > 0) and (sim_neg.over > 0)
        neg_dup_trials += int(sim_neg.refund_dups_applied > 0)
        if caught and sim_neg.refund_dups_applied:
            neg_caught += 1
        if sim_neg.over > 0:
            neg_oversell += 1
        neg_over_sum += sim_neg.over
        neg_viol_sum += sim_neg.nviol
        neg_dups_sent += sim_neg.refund_dups_sent
        neg_dups_applied += sim_neg.refund_dups_applied

        # 2) Positive Control: ConservationFieldV3 (Dual-Monotone)
        sim_pos = ChaosSim(sc, 'ConservationFieldV3', af.ConservationFieldV3, seed)
        sim_pos.run_with_refunds(reqs, refunds)
        ok_pos = (
            sim_pos.over == 0
            and sim_pos.nviol == 0
            and not any(sim_pos.final.values())
            and sim_pos.wire_checked == sim_pos.pkts
            and len(sim_pos.pending_arr) == 0
            and sim_pos.refunded >= int(Q * 0.15)
            and sim_pos.refund_dups_applied == 0
        )
        if ok_pos:
            pos_passed += 1
        pos_wire += sim_pos.wire_checked
        pos_refunded_sum += sim_pos.refunded
        pos_dups_sent += sim_pos.refund_dups_sent

    return dict(
        trials=trials,
        neg_caught=neg_caught,
        neg_oversell=neg_oversell,
        neg_dup_trials=neg_dup_trials,
        neg_over_mean=neg_over_sum / trials,
        neg_viol_mean=neg_viol_sum / trials,
        pos_passed=pos_passed,
        pos_wire=pos_wire,
        pos_refunded_mean=pos_refunded_sum / trials,
        neg_dups_sent=neg_dups_sent,
        neg_dups_applied=neg_dups_applied,
        pos_dups_sent=pos_dups_sent,
    )


# ----------------------------------------------------------------------------- Part A: Frozen S1-S10 & H1-H6b Regression
def run_part_a():
    mechs = [
        ('ConservationFieldV1', exp.ConservationFieldV1),
        ('ConservationFieldV2', exp.ConservationFieldV2),
        ('ConservationFieldV3', af.ConservationFieldV3),
    ]
    rows_summary = []
    failures = []
    wire_checked_v2 = 0
    wire_checked_v3 = 0
    total_runs = 0

    # 1) experiment.py S1..S10
    for sc in exp.SCENARIOS:
        seeds = PART_A_S7_SEEDS if sc['key'] == 'S7_N20' else PART_A_EXP_SEEDS
        res_by_mech = {}
        for mname, mcls in mechs:
            mrows = []
            for seed in seeds:
                sim = ChaosSim(sc, mname, mcls, seed)
                sim.run(exp.gen_requests(sc, seed))
                r = collect_chaos(sim)
                mrows.append(r)
                total_runs += 1
                bad = [f for f in ('over', 'viol', 'leak', 'infl', 'ledger_vs_oracle', 'pending') if r[f]]
                if mname == 'ConservationFieldV2':
                    wire_checked_v2 += r['checked']
                    if r['checked'] != r['pkts']:
                        bad.append('wire')
                if mname == 'ConservationFieldV3':
                    wire_checked_v3 += r['checked']
                    if r['checked'] != r['pkts']:
                        bad.append('wire')
                    if sc['key'] == 'S10_half_duplex' and (r['peak_blocked'] > r['max_cap'] or not r['stalls'] or r['unacked']):
                        bad.append('half_duplex_cap_or_stall')
                    if sc['key'] == 'S6_strand' and r['unsold']:
                        bad.append('stranded_quota(%d)' % r['unsold'])
                    if sc['key'] == 'S9_clock' and r['part_succ'] != 1.0:
                        bad.append('clock_partition(%.4f)' % r['part_succ'])
                if bad:
                    failures.append(('PartA:' + sc['key'], mname, seed, bad, r['viol_first']))
            res_by_mech[mname] = mrows
        rows_summary.append((sc['key'], len(seeds), res_by_mech))

    # 2) blind_eval.py H1..H6b
    for base_sc in be.OOD_SCENARIOS:
        seeds = PART_A_OOD_SEEDS
        res_by_mech = {}
        for mname, mcls in mechs:
            mrows = []
            for seed in seeds:
                sc = dict(base_sc)
                sc.setdefault('partition', None)
                sc.setdefault('crash', None)
                if sc.get('clocks_for_seed'):
                    sc['clocks'] = sc['clocks_for_seed'](seed)
                if sc.get('weights_for_seed'):
                    sc['weights'] = sc['weights_for_seed'](seed)
                sim = ChaosSim(sc, mname, mcls, seed)
                sim.run(be.gen_ood_requests(sc, seed))
                r = collect_chaos(sim)
                mrows.append(r)
                total_runs += 1
                bad = [f for f in ('over', 'viol', 'leak', 'infl', 'ledger_vs_oracle', 'pending') if r[f]]
                if mname == 'ConservationFieldV2':
                    wire_checked_v2 += r['checked']
                    if r['checked'] != r['pkts']:
                        bad.append('wire')
                if mname == 'ConservationFieldV3':
                    wire_checked_v3 += r['checked']
                    if r['checked'] != r['pkts']:
                        bad.append('wire')
                    if r['infl_3s'] != 0:
                        bad.append('infl_3s(%d)' % r['infl_3s'])
                if bad:
                    failures.append(('PartA:' + sc['key'], mname, seed, bad, r['viol_first']))
            res_by_mech[mname] = mrows
        rows_summary.append((base_sc['key'], len(seeds), res_by_mech))

    return rows_summary, failures, total_runs, wire_checked_v2, wire_checked_v3


# ----------------------------------------------------------------------------- Part B: 30 Randomized Chaos Worlds
def make_chaos_world(idx, master_rng):
    """
    Deterministically synthesize one adversarial chaos world from master_rng.
    Never hand-tuned. Covers:
      - N in [2, 14], Q in [15, 3000] (log-uniform)
      - Base RTT in [1ms, 180ms] from two asymmetric one-way delays
      - Severe skewed clocks in [0.25x, 4.0x] + mid-run clock rate flip
      - Traffic regime in {zipf_hotspot, hotspot_teleport, multi_wave_burst, silent_tail}
      - Reversible refund/release waves (15%..40% of Q)
      - Asymmetric packet drops [0%, 25%], dup [0%, 12%], reorder [0%, 15%]
      - Partition or unidirectional blackhole + heal
      - 1..2 node crashes & reboots (including net-importer crashes)
    """
    world_seed = master_rng.randrange(100000, 999999)
    rng = random.Random(world_seed)

    N = rng.randint(2, 14)
    # Log-uniform Q in [15, 3000]
    Q = int(round(math.exp(rng.uniform(math.log(15.0), math.log(3000.0)))))
    Q = max(15, min(3000, Q))
    dur = round(rng.uniform(9.0, 14.0), 2)

    # Asymmetric OWD matrix: directed OWD in [0.5ms, 90ms] -> RTT in [1ms, 180ms]
    # Use log-uniform per-edge base so fast LANs, WANs, and mixed links all appear
    owd_lo = rng.uniform(0.0005, 0.015)
    owd_hi = rng.uniform(max(owd_lo + 0.005, 0.020), 0.090)
    owd_mat = [[0.0] * N for _ in range(N)]
    owd_vals = []
    for i in range(N):
        for j in range(N):
            if i != j:
                val = math.exp(rng.uniform(math.log(owd_lo), math.log(owd_hi)))
                owd_mat[i][j] = round(val, 5)
                owd_vals.append(owd_mat[i][j])
    mean_owd = sum(owd_vals) / len(owd_vals)
    rtts = {(i, j): owd_mat[i][j] + owd_mat[j][i] for i in range(N) for j in range(i)}
    max_rtt = max(rtts.values())

    # Asymmetric directed loss matrix in [0%, 25%]
    max_loss = rng.uniform(0.02, 0.25)
    loss_mat = [[0.0] * N for _ in range(N)]
    for i in range(N):
        for j in range(N):
            if i != j:
                loss_mat[i][j] = round(rng.uniform(0.0, max_loss), 4)
    mean_loss = sum(loss_mat[i][j] for i in range(N) for j in range(N) if i != j) / (N * (N - 1))
    dup = round(rng.uniform(0.0, 0.12), 3)
    reorder = round(rng.uniform(0.0, 0.15), 3)
    jit = round(rng.uniform(0.10, 0.35), 3)

    # Severe skewed clocks in [0.25x, 4.0x] + mid-run clock rate flip
    init_rates = [round(math.exp(rng.uniform(math.log(0.25), math.log(4.0))), 3) for _ in range(N)]
    clocks = [(round(rng.uniform(0.0, 5e7), 1), r) for r in init_rates]
    t_flip = round(rng.uniform(0.35 * dur, 0.68 * dur), 2)
    flipped_rates = [round(max(0.25, min(4.0, 1.0 / r)), 3) for r in init_rates]
    rng.shuffle(flipped_rates)
    clock_flips = [(t_flip, flipped_rates)]

    # Traffic regime
    regime = rng.choice(('zipf_hotspot', 'hotspot_teleport', 'multi_wave_burst', 'silent_tail'))
    refund_frac = round(rng.uniform(0.15, 0.40), 3)
    # Demand scaled to exercise sellout + re-circulation of refunded units
    demand_mult = rng.uniform(1.05, 1.55)
    exact_n = max(40, min(2600, int(round(Q * (demand_mult + refund_frac)))))

    def make_zipf(order, s_exp):
        raw = [0.0] * N
        for rank, node in enumerate(order):
            raw[node] = 1.0 / ((rank + 1) ** s_exp)
        tot = sum(raw)
        return [x / tot for x in raw]

    perm0 = list(range(N))
    rng.shuffle(perm0)
    if regime == 'zipf_hotspot':
        s_exp = rng.uniform(1.1, 2.2)
        w0 = make_zipf(perm0, s_exp)
        weights_fn = lambda _t, _w=w0: _w
        arrival_mode = 'exact'
    elif regime == 'hotspot_teleport':
        k_hops = rng.randint(2, 3)
        hop_times = sorted(round(rng.uniform(0.18 * dur, 0.80 * dur), 2) for _ in range(k_hops))
        vecs = []
        last_hot = -1
        for _ in range(k_hops + 1):
            cands = [u for u in range(N) if u != last_hot]
            hot = rng.choice(cands)
            last_hot = hot
            hot_w = rng.uniform(0.65, 0.85)
            rem = (1.0 - hot_w) / (N - 1)
            vec = [rem] * N
            vec[hot] = hot_w
            vecs.append(vec)

        def weights_fn(t, _ht=hop_times, _vs=vecs):
            for idx_h, th in enumerate(_ht):
                if t < th:
                    return _vs[idx_h]
            return _vs[-1]

        arrival_mode = 'exact'
    elif regime == 'multi_wave_burst':
        t_shift = round(rng.uniform(0.35 * dur, 0.65 * dur), 2)
        perm1 = list(range(N))
        rng.shuffle(perm1)
        if perm1[0] == perm0[0] and N > 1:
            perm1[0], perm1[1] = perm1[1], perm1[0]
        w0 = make_zipf(perm0, rng.uniform(1.2, 2.0))
        w1 = make_zipf(perm1, rng.uniform(1.2, 2.0))
        weights_fn = exp.w_step(t_shift, w0, w1)
        arrival_mode = 'bursty'
    else:  # silent_tail
        t_silent = round(rng.uniform(0.28 * dur, 0.50 * dur), 2)
        w0 = [1.0 / N] * N
        n_active = max(1, N // 2)
        active_nodes = set(perm0[:n_active])
        w1 = [0.0] * N
        for u in active_nodes:
            w1[u] = rng.uniform(0.5, 2.5)
        tot1 = sum(w1)
        w1 = [x / tot1 for x in w1]
        weights_fn = exp.w_step(t_silent, w0, w1)
        arrival_mode = 'exact'

    # Network fault: partition or unidirectional blackhole (heals >= 2.0s before dur)
    fault_kind = rng.choice(('symmetric_partition', 'unidirectional_blackhole', 'rtt_spike_and_partition'))
    p_lo = round(rng.uniform(0.20 * dur, 0.42 * dur), 2)
    p_hi = round(min(dur - 2.2, p_lo + rng.uniform(1.2, 2.8)), 2)
    if p_hi <= p_lo + 0.4:
        p_hi = p_lo + 0.8

    if fault_kind == 'unidirectional_blackhole':
        b_src = rng.randrange(N)
        b_dst = rng.choice([u for u in range(N) if u != b_src])
        part_fn = lambda t, i, j, _lo=p_lo, _hi=p_hi, _s=b_src, _d=b_dst: (
            _lo <= t < _hi and i == _s and j == _d
        )
        latmult_fn = exp.ONE
    elif fault_kind == 'symmetric_partition':
        split = max(1, N // 2)
        part_fn = lambda t, i, j, _lo=p_lo, _hi=p_hi, _sp=split: (
            _lo <= t < _hi and ((i < _sp) != (j < _sp))
        )
        latmult_fn = exp.ONE
    else:
        split = max(1, N // 2)
        spike_mult = round(rng.uniform(2.5, 5.0), 2)
        part_fn = lambda t, i, j, _lo=p_lo, _hi=p_hi, _sp=split: (
            _lo <= t < _hi and ((i < _sp) != (j < _sp))
        )
        latmult_fn = lambda t, _lo=p_lo, _hi=p_hi, _sm=spike_mult: _sm if _lo <= t < _hi else 1.0

    # The fault multiplier applies only to links still open in both directions.
    multiplier = latmult_fn(p_lo)
    fault_rtts = [rtt * multiplier for (i, j), rtt in rtts.items()
                  if not part_fn(p_lo, i, j) and not part_fn(p_lo, j, i)]

    # 1..2 crashes & reboots (including net-importer crashes), restarting >= 2.0s before dur
    n_crashes = 1 if N <= 3 else rng.choice((1, 2))
    crashes = []
    crash_nodes = rng.sample(range(N), n_crashes)
    if n_crashes == 1:
        t_c = round(rng.uniform(0.25 * dur, 0.55 * dur), 2)
        kind = rng.choice(('importer', 'exporter', 'immediate'))
        crashes.append(dict(
            node=crash_nodes[0],
            at=t_c,
            down=round(rng.uniform(0.35, 1.0), 2),
            kind=kind,
            min_consumed=max(2, int(1.1 * (Q // N))),
            fallback=1.2,
        ))
    else:
        t_c1 = round(rng.uniform(0.18 * dur, 0.36 * dur), 2)
        t_c2 = round(rng.uniform(0.48 * dur, 0.65 * dur), 2)
        crashes.append(dict(
            node=crash_nodes[0],
            at=t_c1,
            down=round(rng.uniform(0.35, 0.85), 2),
            kind='exporter',
            fallback=1.0,
        ))
        crashes.append(dict(
            node=crash_nodes[1],
            at=t_c2,
            down=round(rng.uniform(0.35, 0.85), 2),
            kind='importer',
            min_consumed=max(2, int(1.1 * (Q // N))),
            fallback=1.0,
        ))

    # Reversible refund/release waves: 1..3 waves totaling refund_frac of Q
    n_waves = rng.randint(1, 3)
    n_refunds = max(3, int(round(Q * refund_frac)))
    refund_events = []
    wave_centers = sorted(rng.uniform(0.22 * dur, 0.78 * dur) for _ in range(n_waves))
    per_wave = [n_refunds // n_waves] * n_waves
    per_wave[0] += n_refunds - sum(per_wave)
    for wc, cnt in zip(wave_centers, per_wave):
        lo_w = max(0.15 * dur, wc - 0.6)
        hi_w = min(dur - 1.2, wc + 0.6)
        for _ in range(cnt):
            refund_events.append((rng.uniform(lo_w, hi_w), rng.randrange(N)))
    refund_events.sort()
    refund_dup = round(random.Random(world_seed * 31 + 7).uniform(*REFUND_DUP_RANGE), 3)

    # Drain must accommodate 0.25x slow clock + 25% loss + 180ms RTT + CentralLock 7*RTO
    drain_s = round(max(6.0, 25.0 * max_rtt), 2)

    sc = dict(
        key='W%02d' % (idx + 1),
        world_seed=world_seed,
        N=N,
        Q=Q,
        dur=dur,
        drain=drain_s,
        arrival_mode=arrival_mode,
        exact_n=exact_n,
        burst_hi=max(60.0, exact_n / dur * 2.4),
        burst_lo=max(10.0, exact_n / dur * 0.4),
        weights=weights_fn,
        clocks=clocks,
        clock_flips=clock_flips,
        owd=mean_owd,
        edge_owd=lambda i, j, _t, _m=owd_mat: _m[i][j],
        loss=mean_loss,
        loss_mat=loss_mat,
        dup=dup,
        reorder=reorder,
        jit=jit,
        latmult=latmult_fn,
        partition=part_fn,
        part_win=(p_lo, p_hi),
        crash=None,
        crashes=crashes,
        refund_dup=refund_dup,
        # Metadata for transparent reporting
        meta=dict(
            regime=regime,
            fault=fault_kind,
            rtt_ms_range=(1000 * min(rtts.values()), 1000 * max_rtt),
            fault_rtt_ms_range=(1000 * min(fault_rtts), 1000 * max(fault_rtts)) if fault_rtts else None,
            multiplier=multiplier,
            clock_range=(min(init_rates + flipped_rates), max(init_rates + flipped_rates)),
            max_loss_pct=100 * max(map(max, loss_mat)),
            refund_target_pct=round(100 * refund_frac, 1),
            refund_dup_pct=round(100 * refund_dup, 1),
            n_crashes=n_crashes,
        ),
    )
    reqs = be.gen_ood_requests(sc, world_seed)
    return sc, reqs, refund_events


def run_part_b(master_seed):
    master_rng = random.Random(master_seed)
    mechs = [
        ('CentralLock', af.ReversibleCentralLock),
        ('ConservationFieldV1', af.DualMonotoneV1),
        ('ConservationFieldV2', af.DualMonotoneV2),
        ('ConservationFieldV3', af.ConservationFieldV3),
    ]
    worlds_out = []
    failures = []
    wire_v2 = 0
    wire_v3 = 0
    total_runs = 0

    for idx in range(NUM_CHAOS_WORLDS):
        sc, reqs, refund_events = make_chaos_world(idx, master_rng)
        sc['key'] = '%d/%s' % (master_seed, sc['key'])
        w_res = {}
        for mname, mcls in mechs:
            sim = ChaosSim(sc, mname, mcls, sc['world_seed'])
            sim.run_with_refunds(reqs, refund_events)
            r = collect_chaos(sim)
            w_res[mname] = r
            total_runs += 1
            bad = [f for f in ('over', 'viol', 'leak', 'infl', 'ledger_vs_oracle', 'pending') if r[f]]
            if r['refund_dups_applied']:
                bad.append('duplicate_refund_applied(%d)' % r['refund_dups_applied'])
            if mname == 'ConservationFieldV2':
                wire_v2 += r['checked']
                if r['checked'] != r['pkts']:
                    bad.append('wire_mismatch(%d!=%d)' % (r['checked'], r['pkts']))
            if mname == 'ConservationFieldV3':
                wire_v3 += r['checked']
                if r['checked'] != r['pkts']:
                    bad.append('wire_mismatch(%d!=%d)' % (r['checked'], r['pkts']))
            if bad:
                failures.append((sc['key'], mname, sc['world_seed'], bad, r['viol_first']))
        worlds_out.append((sc, w_res))
        if (idx + 1) % 5 == 0:
            print('[chaos_fuzz] Part B %d world %d/%d done' % (master_seed, idx + 1, NUM_CHAOS_WORLDS), file=sys.stderr)

    return worlds_out, failures, total_runs, wire_v2, wire_v3


def fr_band(rows_a, rows_b):
    """Two-sigma binomial noise band of the difference of two pooled false-reject rates."""
    na, nb = sum(r['req'] for r in rows_a), sum(r['req'] for r in rows_b)
    p = (sum(r['fr'] for r in rows_a) + sum(r['fr'] for r in rows_b)) / (na + nb)
    return 2.0 * math.sqrt(p * (1.0 - p) * (1.0 / na + 1.0 / nb))


def pooled_fr(rows):
    return sum(r['fr'] for r in rows) / sum(r['req'] for r in rows)


def compare_wtl(pairs, lower_is_better=True, eps=0.0):
    wins = ties = losses = 0
    for v2_val, v3_val in pairs:
        if not (math.isfinite(v2_val) and math.isfinite(v3_val)):
            ties += 1
            continue
        diff = (v2_val - v3_val) if lower_is_better else (v3_val - v2_val)
        if diff > eps:
            wins += 1
        elif diff < -eps:
            losses += 1
        else:
            ties += 1
    return wins, ties, losses


def main():
    if not __debug__:
        raise RuntimeError('Run without -O to keep all assertions active')

    exp_sha_pre = sha256_file(EXPERIMENT_PATH)
    be_sha_pre = sha256_file(BLIND_EVAL_PATH)

    print('# Conservation Field V3 (Adaptive Causal Horizon + Dual-Monotone Reversible Lifecycle)')
    print('Frozen experiment.py SHA-256 (pre-run):  %s' % exp_sha_pre)
    print('Frozen blind_eval.py SHA-256 (pre-run):  %s' % be_sha_pre)
    print('Master PRNG seeds: %s  |  Part A seeds: exp=%s (S7=%s), ood=%s  |  Part B worlds per seed: %d' % (
        MASTER_SEEDS, PART_A_EXP_SEEDS, PART_A_S7_SEEDS, PART_A_OOD_SEEDS, NUM_CHAOS_WORLDS
    ))

    # ------------------------------------------------------------------------- 1. Constant Audit Table
    print('\n## 1. Eliminated Empirical Constants vs Retained Mathematical / Structural Constants')
    print(af.format_constant_audit_table())

    # ------------------------------------------------------------------------- 2. Strict Audits
    print('\n## 2. Strict Protocol & Negative-Control Audits')
    n_wire_neg = audit_wire_negative()
    print('PASS Zero-Time Wire negative cases: %d/%d invalid payloads rejected' % (n_wire_neg, n_wire_neg))

    rejected = audit_refund_rejections()
    print('PASS V3 and CentralLock invalid refunds rejected=%d/%d, reboot retries idempotent, '
          'oversells=0 double_credits=0' % (rejected, rejected))
    tr_ev, tr_xf, tr_ref, tr_dup, n_clk = audit_causal_replay_invariance()
    print(
        'PASS Causal Trace Replay Invariance (with refunds): events=%d transfers=%d refunded=%d '
        'duplicate_refund_rpcs=%d clock_configs=%d (1.0x vs 2.5x/0.4x vs 0.25x/4.0x) '
        '-> bit-for-bit identical ledgers & wire packets'
        % (tr_ev, tr_xf, tr_ref, tr_dup, n_clk)
    )

    neg = audit_mutable_refund_negative_control(trials=10)
    assert neg['neg_caught'] == neg['trials'] and neg['pos_passed'] == neg['trials'], (
        'Negative control audit failed: %r' % (neg,)
    )
    print(
        'PASS NaiveMutableRefund Negative Control vs Dual-Monotone V3 (%d crash+refund trials, '
        '%d%%..%d%% of refund RPCs retried 1-2x, no injected replay):'
        % (neg['trials'], 100 * REFUND_DUP_RANGE[0], 100 * REFUND_DUP_RANGE[1])
    )
    print(
        '  NaiveMutableRefund (consumed -= 1): CAUGHT=%d/%d  oversell_trials=%d/%d  '
        'mean_oversell=%.1f  mean_audit_violations=%.1f  duplicate_rpcs=%d  duplicates_applied=%d'
        % (
            neg['neg_caught'], neg['trials'], neg['neg_oversell'], neg['trials'],
            neg['neg_over_mean'], neg['neg_viol_mean'], neg['neg_dups_sent'], neg['neg_dups_applied'],
        )
    )
    print(
        '  ConservationFieldV3 (Dual-Monotone): PASS=%d/%d  oversell=0  leaks=0  '
        'audit_violations=0  mean_refunded=%.1f  duplicate_rpcs=%d  duplicates_applied=0  wire_audited=%d (100%%)'
        % (neg['pos_passed'], neg['trials'], neg['pos_refunded_mean'], neg['pos_dups_sent'], neg['pos_wire'])
    )
    ranging_rows = audit_ranging()
    skew_rows, skew_seeds = audit_live_skewed_clocks()
    print(
        '\nLive skewed-clock runs (not replayed; N=6, Q=900, 150 refunds with 30%% duplicate retries, seeds=%s). '
        'Every V2.2 and V3 run: 0 oversell, 0 leaks, 0 audit violations, 0 duplicate refunds applied, '
        '100%% zero-time wire. V3 causal traces differ from the 1.0x run in every skewed config.'
        % (skew_seeds,)
    )
    print('| Clocks (per-node rate) | V2.2 / V3 FR | 2-sigma band | V2.2 / V3 Unsold | V2.2 / V3 Fill | V2.2 / V3 Pkts |')
    print('|' + '---|' * 6)
    for label, rates, res, _ in skew_rows:
        r2, r3 = res['ConservationFieldV2'], res['ConservationFieldV3']
        f2, f3, band = pooled_fr(r2), pooled_fr(r3), fr_band(r2, r3)
        print('| %s %s | %s / %s | %.2fpp | %.1f / %.1f | %.4f / %.4f | %.0f / %.0f |' % (
            label, rates, exp.f_pct(f2), exp.f_pct(f3), 100 * band,
            exp.aggregate(r2, 'unsold'), exp.aggregate(r3, 'unsold'),
            exp.aggregate(r2, 'fill'), exp.aggregate(r3, 'fill'),
            exp.aggregate(r2, 'pkts'), exp.aggregate(r3, 'pkts'),
        ))
        # Efficiency preserved: skew must not strand stock, and V3 must stay
        # within binomial noise of V2.2 under the identical clocks.
        assert all(r['unsold'] == 0 for r in r3), ('skewed clocks stranded stock', label)
        assert f3 - f2 <= band, ('skewed clocks FR regression', label, f2, f3, band)

    # ------------------------------------------------------------------------- 3. Part A Regression
    t_a0 = time.monotonic()
    part_a_rows, part_a_failures, part_a_runs, part_a_wire_v2, part_a_wire_v3 = run_part_a()
    print('[chaos_fuzz] Part A complete in %.1fs' % (time.monotonic() - t_a0), file=sys.stderr)

    print('\n## 3. Part A — Transparent Regression: V1 vs Frozen V2.2 vs V3-Adaptive (S1–S10 & H1–H6b)')
    print(
        '| Scenario | Seeds | V1 / V2.2 / V3 Success | V1 / V2.2 / V3 False Reject | '
        'V2.2 -> V3 Last-5% FR | V2.2 -> V3 Unsold | V2.2 -> V3 Active KiB | '
        'V2.2 -> V3 Ping-Pong | V3 vs V2.2 (FR) |'
    )
    print('|' + '---|' * 9)

    pa_fr_pairs = []
    pa_unsold_pairs = []
    pa_kib_pairs = []
    pa_pp_pairs = []

    for key, n_seeds, res in part_a_rows:
        r1 = res['ConservationFieldV1']
        r2 = res['ConservationFieldV2']
        r3 = res['ConservationFieldV3']
        s1, s2, s3 = exp.aggregate(r1, 'succ'), exp.aggregate(r2, 'succ'), exp.aggregate(r3, 'succ')
        fr1, fr2, fr3 = exp.aggregate(r1, 'frr'), exp.aggregate(r2, 'frr'), exp.aggregate(r3, 'frr')
        l5_2, l5_3 = exp.aggregate(r2, 'l5_frr'), exp.aggregate(r3, 'l5_frr')
        u2, u3 = exp.aggregate(r2, 'unsold'), exp.aggregate(r3, 'unsold')
        k2, k3 = exp.aggregate(r2, 'active') / 1024.0, exp.aggregate(r3, 'active') / 1024.0
        pp2, pp3 = exp.aggregate(r2, 'pp'), exp.aggregate(r3, 'pp')

        pa_fr_pairs.append((fr2, fr3))
        pa_unsold_pairs.append((u2, u3))
        pa_kib_pairs.append((k2, k3))
        pa_pp_pairs.append((pp2, pp3))

        diff_fr = fr2 - fr3
        if diff_fr > TIE_FR_EPS:
            verdict = 'WIN (%+.2fpp)' % (-100 * diff_fr)
        elif diff_fr < -TIE_FR_EPS:
            verdict = 'LOSS (%+.2fpp)' % (-100 * diff_fr)
        else:
            verdict = 'TIE (%+.2fpp)' % (-100 * diff_fr)

        print(
            '| %s | %d | %s / %s / %s | %s / %s / %s | %s -> %s | %.1f -> %.1f | '
            '%.1f -> %.1f | %.1f -> %.1f | %s |'
            % (
                key, n_seeds,
                exp.f_pct(s1), exp.f_pct(s2), exp.f_pct(s3),
                exp.f_pct(fr1), exp.f_pct(fr2), exp.f_pct(fr3),
                exp.f_pct(l5_2), exp.f_pct(l5_3),
                u2, u3, k2, k3, pp2, pp3, verdict,
            )
        )

    pa_fr_wtl = compare_wtl(pa_fr_pairs, lower_is_better=True, eps=TIE_FR_EPS)
    pa_fr_exact = compare_wtl(pa_fr_pairs, lower_is_better=True, eps=0.0)
    pa_u_wtl = compare_wtl(pa_unsold_pairs, lower_is_better=True, eps=0.05)
    pa_k_wtl = compare_wtl(pa_kib_pairs, lower_is_better=True, eps=1.0)
    pa_pp_wtl = compare_wtl(pa_pp_pairs, lower_is_better=True, eps=0.5)
    print(
        '\nPart A Summary (19 frozen scenarios, V3-Adaptive vs frozen V2.2):\n'
        '  FR (+/-0.05pp band):   %d W / %d T / %d L   (exact: %d W / %d T / %d L)\n'
        '  Unsold (+/-0.05 u):    %d W / %d T / %d L\n'
        '  Active KiB (+/-1 KiB): %d W / %d T / %d L\n'
        '  Ping-Pong (+/-0.5):    %d W / %d T / %d L\n'
        '  Runs: %d  |  Zero-Time Wire audited: V2.2=%d, V3=%d (100%%)'
        % (
            *pa_fr_wtl, *pa_fr_exact, *pa_u_wtl, *pa_k_wtl, *pa_pp_wtl,
            part_a_runs, part_a_wire_v2, part_a_wire_v3,
        )
    )

    print('\nExplicit regression checks vs frozen V2.2 (unsold: one integer unit per run; FR: 2-sigma binomial band):')
    pa_res = {key: res for key, _, res in part_a_rows}
    for key in ('S7_N20', 'H5_micro_quantization'):
        r2, r3 = pa_res[key]['ConservationFieldV2'], pa_res[key]['ConservationFieldV3']
        f2, f3, band = pooled_fr(r2), pooled_fr(r3), fr_band(r2, r3)
        u2, u3 = [r['unsold'] for r in r2], [r['unsold'] for r in r3]
        unsold_ok = all(b <= a + 1 for a, b in zip(u2, u3))
        fr_ok = f3 - f2 <= band
        print('  %s: unsold per seed V2.2=%s V3=%s (%s) | FR V2.2=%s V3=%s diff=%+.2fpp band=%.2fpp (%s)' % (
            key, u2, u3, 'PASS' if unsold_ok else 'FAIL',
            exp.f_pct(f2), exp.f_pct(f3), 100 * (f3 - f2), 100 * band, 'PASS' if fr_ok else 'FAIL',
        ))
        if not (unsold_ok and fr_ok):
            part_a_failures.append(('PartA:' + key, 'ConservationFieldV3', 'all', ['regression_vs_v2.2'], None))

    # ------------------------------------------------------------------------- 4. Part B Chaos Worlds
    t_b0 = time.monotonic()
    worlds_out, part_b_failures = [], []
    part_b_runs = part_b_wire_v2 = part_b_wire_v3 = 0
    print('\n## 4. Part B — Randomized Adversarial Chaos Worlds (with 15%–40% Refund Waves)')
    for master_seed in MASTER_SEEDS:
        worlds, failures, runs, wire2, wire3 = run_part_b(master_seed)
        worlds_out.extend(worlds)
        part_b_failures.extend(failures)
        part_b_runs += runs
        part_b_wire_v2 += wire2
        part_b_wire_v3 += wire3
        v2 = [w['ConservationFieldV2'] for _, w in worlds]
        v3 = [w['ConservationFieldV3'] for _, w in worlds]
        pairs = [(a['frr'], b['frr']) for a, b in zip(v2, v3)]
        print('Master %d (%d worlds) V3 vs V2.2 FR (+/-0.05pp): %d W / %d T / %d L '
              '(exact: %d W / %d T / %d L), pooled FR V2.2=%s V3=%s, unsold V2.2=%d V3=%d' % (
                  master_seed, len(worlds), *compare_wtl(pairs, eps=TIE_FR_EPS), *compare_wtl(pairs),
                  exp.f_pct(pooled_fr(v2)), exp.f_pct(pooled_fr(v3)),
                  sum(r['unsold'] for r in v2), sum(r['unsold'] for r in v3)))
    print('[chaos_fuzz] Part B complete in %.1fs' % (time.monotonic() - t_b0), file=sys.stderr)
    print(
        'Note: Frozen V1 and V2.2 are mounted on DualMonotoneLedger adapters (control laws 100% unmodified) '
        'solely to enable fair benchmarking under continuous refund/release waves.'
    )
    print(
        'RTT sums both directed delays before jitter/reordering. Fault RTT covers open round trips only. '
        'Loss is the largest directed drop probability before partitions. Clocks include flips.\n'
        '\n| Master/World | N | Q | Base RTT ms | Fault RTT ms (multiplier) | Clocks | MaxLoss | Regime / Fault | Ref(V3) | '
        'CL / V1 / V2.2 / V3 FR | V2.2 -> V3 Unsold | V2.2 -> V3 Wire KiB | V2.2 -> V3 PP | V3 vs V2.2 |'
    )
    print('|' + '---|' * 14)

    pb_by_mech = {m: [] for m in ('CentralLock', 'ConservationFieldV1', 'ConservationFieldV2', 'ConservationFieldV3')}
    pb_fr_pairs = []
    pb_u_pairs = []
    pb_kib_pairs = []
    pb_pp_pairs = []

    for sc, w_res in worlds_out:
        for mname, r in w_res.items():
            pb_by_mech[mname].append(r)
        rc = w_res['CentralLock']
        r1 = w_res['ConservationFieldV1']
        r2 = w_res['ConservationFieldV2']
        r3 = w_res['ConservationFieldV3']
        meta = sc['meta']

        pb_fr_pairs.append((r2['frr'], r3['frr']))
        pb_u_pairs.append((r2['unsold'], r3['unsold']))
        pb_kib_pairs.append((r2['wkb'], r3['wkb']))
        pb_pp_pairs.append((r2['pp'], r3['pp']))

        diff_fr = r2['frr'] - r3['frr']
        if diff_fr > TIE_FR_EPS:
            tag = 'WIN'
        elif diff_fr < -TIE_FR_EPS:
            tag = 'LOSS'
        else:
            tag = 'TIE'

        short_reg = {
            'zipf_hotspot': 'zipf',
            'hotspot_teleport': 'teleport',
            'multi_wave_burst': 'burst',
            'silent_tail': 'silent',
        }[meta['regime']]
        short_flt = {
            'symmetric_partition': 'part',
            'unidirectional_blackhole': 'blackhole',
            'rtt_spike_and_partition': 'spike+part',
        }[meta['fault']]

        fault_rtt = meta['fault_rtt_ms_range']
        print(
            '| %s | %d | %d | %.2f..%.2f | %s (%.2fx) | %.3fx..%.3fx | %.2f%% | %s/%s | %d | '
            '%s / %s / %s / %s | %d -> %d | %.1f -> %.1f | %d -> %d | %s |'
            % (
                sc['key'], sc['N'], sc['Q'],
                *meta['rtt_ms_range'], '%.2f..%.2f' % fault_rtt if fault_rtt else 'blocked', meta['multiplier'],
                meta['clock_range'][0], meta['clock_range'][1],
                meta['max_loss_pct'],
                short_reg, short_flt,
                r3['refunded'],
                exp.f_pct(rc['frr']), exp.f_pct(r1['frr']), exp.f_pct(r2['frr']), exp.f_pct(r3['frr']),
                r2['unsold'], r3['unsold'],
                r2['wkb'], r3['wkb'],
                r2['pp'], r3['pp'],
                tag,
            )
        )

    print('\n### Part B Aggregate Summary Across %d Chaos Worlds' % len(worlds_out))
    central = pb_by_mech['CentralLock']
    print('CentralLock client fulfilled=%d rejected=%d (including orph=%d committed without client success)' % (
        sum(r['ok'] for r in central), sum(r['req'] - r['ok'] for r in central), sum(r['orph'] for r in central)))
    print(
        '| Mechanism | FR mean / med / worst | Unsold mean / med / worst | '
        'Wire KiB mean / med / worst | Active KiB mean | Ping-Pong mean / med / worst | '
        'Turnover (Gross/Q) mean | Reversals mean |'
    )
    print('|' + '---|' * 8)
    for mname in ('CentralLock', 'ConservationFieldV1', 'ConservationFieldV2', 'ConservationFieldV3'):
        rows = pb_by_mech[mname]
        frs = [r['frr'] for r in rows]
        uns = [r['unsold'] for r in rows]
        wkbs = [r['wkb'] for r in rows]
        akbs = [r['active'] / 1024.0 for r in rows]
        pps = [r['pp'] for r in rows]
        turns = [r['turnover'] for r in rows]
        revs = [r['reversals'] for r in rows]
        print(
            '| %s | %s / %s / %s | %.1f / %.1f / %d | %.1f / %.1f / %.1f | %.1f | %.1f / %.1f / %d | %.2fx | %.1f |'
            % (
                mname,
                exp.f_pct(exp.mean(frs)), exp.f_pct(median(frs)), exp.f_pct(max(frs)),
                exp.mean(uns), median(uns), max(uns),
                exp.mean(wkbs), median(wkbs), max(wkbs),
                exp.mean(akbs),
                exp.mean(pps), median(pps), max(pps),
                exp.mean(turns),
                exp.mean(revs),
            )
        )

    pb_fr_wtl = compare_wtl(pb_fr_pairs, lower_is_better=True, eps=TIE_FR_EPS)
    pb_fr_exact = compare_wtl(pb_fr_pairs, lower_is_better=True, eps=0.0)
    pb_u_wtl = compare_wtl(pb_u_pairs, lower_is_better=True, eps=0.0)
    pb_k_wtl = compare_wtl(pb_kib_pairs, lower_is_better=True, eps=1.0)
    pb_pp_wtl = compare_wtl(pb_pp_pairs, lower_is_better=True, eps=0.0)

    print(
        f'\nPart B V3-Adaptive vs Frozen V2.2 Head-to-Head ({len(worlds_out)} Chaos Worlds):\n'
        '  False Reject (+/-0.05pp): %d W / %d T / %d L   (exact: %d W / %d T / %d L)\n'
        '  Unsold units (exact):     %d W / %d T / %d L\n'
        '  Wire KiB (+/-1 KiB):      %d W / %d T / %d L\n'
        '  Ping-Pong (exact):        %d W / %d T / %d L'
        % (*pb_fr_wtl, *pb_fr_exact, *pb_u_wtl, *pb_k_wtl, *pb_pp_wtl)
    )

    v2_rows, v3_rows = pb_by_mech['ConservationFieldV2'], pb_by_mech['ConservationFieldV3']
    unsold_regress = [sc['key'] for sc, w in worlds_out
                      if w['ConservationFieldV3']['unsold'] > w['ConservationFieldV2']['unsold'] + 1]
    fr_regress = [sc['key'] for sc, w in worlds_out
                  if w['ConservationFieldV3']['frr'] - w['ConservationFieldV2']['frr']
                  > fr_band([w['ConservationFieldV2']], [w['ConservationFieldV3']])]
    pf2, pf3, pband = pooled_fr(v2_rows), pooled_fr(v3_rows), fr_band(v2_rows, v3_rows)
    u2_sum, u3_sum = sum(r['unsold'] for r in v2_rows), sum(r['unsold'] for r in v3_rows)
    dups_sent = sum(r['refund_dups_sent'] for rows in pb_by_mech.values() for r in rows)
    print(
        '  Worlds with V3 unsold > V2.2 unsold + 1 unit: %d/%d %s\n'
        '  Worlds with V3 FR above V2.2 by more than the 2-sigma band: %d/%d %s\n'
        '  Pooled FR V2.2=%s V3=%s (band %.2fpp) | total unsold V2.2=%d V3=%d\n'
        '  Duplicate refund RPCs injected across all %d runs: %d, applied twice: %d'
        % (len(unsold_regress), len(worlds_out), unsold_regress, len(fr_regress), len(worlds_out), fr_regress,
           exp.f_pct(pf2), exp.f_pct(pf3), 100 * pband, u2_sum, u3_sum, part_b_runs, dups_sent,
           sum(r['refund_dups_applied'] for rows in pb_by_mech.values() for r in rows))
    )
    # Individual random worlds expose trade-offs. Gate the pooled benchmark
    # and keep the per-world regression lists separate from safety failures.
    print('Part B performance vs V2.2: per-world=%s, pooled FR=%s, aggregate unsold=%s' % (
        'REGRESSION' if fr_regress or unsold_regress else 'PASS',
        'REGRESSION' if pf3 - pf2 > pband else 'PASS',
        'REGRESSION' if u3_sum > u2_sum + len(worlds_out) else 'PASS'))
    if pf3 - pf2 > pband or u3_sum > u2_sum + len(worlds_out):
        part_b_failures.append(('PartB', 'ConservationFieldV3', 'all', ['aggregate_regression_vs_v2.2'], None))

    # ------------------------------------------------------------------------- 5. Hard Auditor & Freeze Check
    exp_sha_post = sha256_file(EXPERIMENT_PATH)
    be_sha_post = sha256_file(BLIND_EVAL_PATH)
    all_failures = part_a_failures + part_b_failures

    print('\n## 5. Hard Auditor & Frozen-Baseline Integrity Verification')
    print('experiment.py SHA-256 unchanged: %s (%s)' % (exp_sha_pre == exp_sha_post, exp_sha_post))
    print('blind_eval.py SHA-256 unchanged: %s (%s)' % (be_sha_pre == be_sha_post, be_sha_post))
    skew_runs = 2 * len(skew_rows) * len(skew_seeds)
    ranging_runs = sum(len(group) for pair in ranging_rows for group in pair)
    normal_runs = part_a_runs + part_b_runs + skew_runs + ranging_runs + neg['trials']
    print('Normal and positive runs: A=%d + B=%d + live skew=%d + ranging=%d + positive=%d = %d' % (
        part_a_runs, part_b_runs, skew_runs, ranging_runs, neg['trials'], normal_runs))
    print('Negative controls only: oversell=%d/%d, duplicate refunds applied=%d/%d, caught=%d/%d' % (
        neg['neg_oversell'], neg['trials'], neg['neg_dup_trials'], neg['trials'], neg['neg_caught'], neg['trials']))
    print('Total benchmark and control runs=%d (standalone protocol and replay tests counted separately)' % (
        normal_runs + neg['trials']))
    for idx, (name, a, b, positive) in enumerate((
            ('ConservationFieldV2', part_a_wire_v2, part_b_wire_v2, 0),
            ('ConservationFieldV3', part_a_wire_v3, part_b_wire_v3, neg['pos_wire']))):
        skew = sum(r['checked'] for _, _, res, _ in skew_rows for r in res[name])
        ranging = sum(r['checked'] for pair in ranging_rows for r in pair[idx])
        print('Zero-Time Wire audited %s: A=%d + B=%d + live skew=%d + ranging=%d + positive=%d = %d' % (
            name, a, b, skew, ranging, positive, a + b + skew + ranging + positive))

    if exp_sha_pre != exp_sha_post or be_sha_pre != be_sha_post:
        print('FAILED: frozen baseline modified!')
        sys.exit(1)
    if all_failures:
        print('HARD AUDITOR FAILED (%d failures):' % len(all_failures))
        for f in all_failures[:20]:
            print(' ', f)
        sys.exit(1)

    print(
        f'HARD INVARIANTS PASSED for {normal_runs} normal and positive runs: 0 oversells, 0 leaks, 0 audit violations, '
        '0 residual in-flight, 0 ledger drift, 0 pending requests, '
        '0 duplicate refunds applied, 100%% Zero-Time Wire compliance, '
        'Causal Replay Invariance PASS, Live Skewed-Clock PASS, S7/H5 vs V2.2 PASS, '
        'NaiveMutableRefund Negative Control %d/%d CAUGHT without injected replay.' % (neg['neg_caught'], neg['trials'])
    )


if __name__ == '__main__':
    main()
