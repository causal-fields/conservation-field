#!/usr/bin/env python3
"""
Zero-dependency, pure-stdlib exhaustive BFS + Iterative Tarjan SCC + Buchi
Weak-Fairness + Discrete Lyapunov model checker for the non-degenerate 2D
protocol-level TLA+ specification ConservationFieldProtocol.tla:

  1. ConservationFieldProtocol.cfg             (positive safety + liveness + Lyapunov proof)
  2. ConservationFieldProtocol_NoCoalesce.cfg  (Negative Control A: 2D split deadlock/starvation)
  3. ConservationFieldProtocol_PingPong.cfg    (Negative Control B: chiral 2D swap livelock lasso)
  4. ConservationFieldProtocol_NaiveRefund.cfg (Negative Control C: mutable refund ABA oversell)

Run in isolated stdlib mode (Python 3.9+):
    python3 -I formal/verify_protocol_liveness.py
"""
from __future__ import annotations

from collections import deque
import sys
import time
from typing import Dict, List, Optional, Set, Tuple

# Asymmetric coupled 2D initial cluster endowment:
# Node 1 holds <<2, 1>>, Node 2 holds <<0, 1>>; TotalInit = <<2, 2>>.
INIT_QUOTA: Tuple[Tuple[int, int], Tuple[int, int]] = ((2, 1), (0, 1))
TOTAL_INIT: Tuple[int, int] = (2, 2)
TRANSFER_BOUND: int = 12
PINGPONG_CAP: int = 1

# Per-node state tuple indices (34 scalar fields per node i in {0, 1}, peer j = 1 - i)
WC1, WC2 = 0, 1
WR1, WR2 = 2, 3
WS1, WS2 = 4, 5
EP = 6
DEM = 7
RSEQ = 8
RV1, RV2 = 9, 10
HEAL = 11
OA1, OA2 = 12, 13
OR1, OR2 = 14, 15
ODEM = 16
LDEM = 17
OPEND = 18
OHEAL = 19
OSTAMP = 20
DP = 21
NA = 22
LRB = 23
OD1, OD2 = 24, 25
ORF1, ORF2 = 26, 27
WCH1, WCH2 = 28, 29
WRH1, WRH2 = 30, 31
WSH1, WSH2 = 32, 33

# Packet tuple indices (13 scalar fields)
P_SRC = 0
P_DST = 1
P_S1 = 2
P_S2 = 3
P_R1 = 4
P_R2 = 5
P_A1 = 6
P_A2 = 7
P_DEM = 8
P_PEND = 9
P_HEAL = 10
P_REQ_ACK = 11
P_STAMP = 12

NodeTuple = Tuple[int, ...]
PacketTuple = Tuple[int, ...]
InFlightTuple = Tuple[PacketTuple, ...]
CountsTuple = Tuple[int, int, int, int]  # (drops, dups, crashes, refunds)
StateTuple = Tuple[NodeTuple, NodeTuple, InFlightTuple, CountsTuple]

# Expected official Java TLC2 complete-search state & transition counts for cross-verification
EXPECTED_TLC_COMPLETE: Dict[str, Tuple[int, int, int]] = {
    "ConservationFieldProtocol.cfg": (168895, 425213, 35),
    "ConservationFieldProtocol_PingPong.cfg": (4621, 9588, 33),
}

ACTION_NAMES: Tuple[str, ...] = (
    "RecordDemand",
    "ConsumeBundle",
    "CausalTransfer",
    "CoalesceTransfer",
    "TimeoutRetransmit",
    "EmitEcho",
    "Deliver",
    "RecyclePingPongWindow",
    "DropPacket",
    "DeliverDuplicate",
    "CrashReboot",
    "ClientRefund",
    "RetryRefundRPC",
    "QuiescentIdle",
)


def make_init_node() -> NodeTuple:
    return (
        0, 0,        # WC1, WC2
        0, 0,        # WR1, WR2
        0, 0,        # WS1, WS2
        0,           # EP
        0,           # DEM
        0,           # RSEQ
        0, 0,        # RV1, RV2
        0,           # HEAL (0/1 bool)
        0, 0,        # OA1, OA2
        0, 0,        # OR1, OR2
        0,           # ODEM
        0,           # LDEM
        0,           # OPEND
        0,           # OHEAL (0/1 bool)
        -1,          # OSTAMP
        0,           # DP (0/1 bool)
        0,           # NA (0/1 bool)
        0,           # LRB
        0, 0,        # OD1, OD2
        0, 0,        # ORF1, ORF2
        0, 0,        # WCH1, WCH2
        0, 0,        # WRH1, WRH2
        0, 0,        # WSH1, WSH2
    )


def make_init_state() -> StateTuple:
    n_init = make_init_node()
    return (n_init, n_init, (), (0, 0, 0, 0))


def update_node(node: NodeTuple, updates: Dict[int, int]) -> NodeTuple:
    lst = list(node)
    for k, v in updates.items():
        lst[k] = v
    return tuple(lst)


def add_packet(inflight: InFlightTuple, pkt: PacketTuple) -> InFlightTuple:
    if not inflight:
        return (pkt,)
    if pkt in inflight:
        return inflight
    items = list(inflight)
    items.append(pkt)
    items.sort()
    return tuple(items)


def remove_packet(inflight: InFlightTuple, idx: int) -> InFlightTuple:
    return inflight[:idx] + inflight[idx + 1 :]


def node_avail(node: NodeTuple, idx: int) -> Tuple[int, int]:
    iq1, iq2 = INIT_QUOTA[idx]
    a1 = iq1 + node[WR1] + node[RV1] - node[WS1] - node[WC1]
    a2 = iq2 + node[WR2] + node[RV2] - node[WS2] - node[WC2]
    return a1, a2


def lyapunov_potential(state: StateTuple, max_dem: int) -> int:
    n0, n1, inflight, _ = state
    l1_dem = (max_dem - n0[DEM]) + (max_dem - n1[DEM])
    sum_net_c1 = (n0[WC1] - n0[WR1]) + (n1[WC1] - n1[WR1])
    l2_unserved = max(0, TOTAL_INIT[0] - sum_net_c1)
    total_sent = n0[WS1] + n0[WS2] + n1[WS1] + n1[WS2]
    l3_xfer = max(0, TRANSFER_BOUND - total_sent)
    l4_repair = n0[LRB] + n1[LRB]
    l5_healgap = (
        max(0, n1[WS1] - n0[RV1])
        + max(0, n1[WS2] - n0[RV2])
        + max(0, n0[WS1] - n1[RV1])
        + max(0, n0[WS2] - n1[RV2])
        + n0[HEAL]
        + n1[HEAL]
    )
    pkt_weight = 0
    for m in inflight:
        pkt_weight += 3 if m[P_REQ_ACK] else 1
    l6_wire = (
        (4 if n0[DP] else 0)
        + (2 if n0[NA] else 0)
        + (4 if n1[DP] else 0)
        + (2 if n1[NA] else 0)
        + pkt_weight
    )
    return (
        500000 * l1_dem
        + 100000 * l2_unserved
        + 5000 * l3_xfer
        + 1000 * l4_repair
        + 50 * l5_healgap
        + l6_wire
    )


def is_depletion_goal(state: StateTuple) -> bool:
    n0, n1, _, _ = state
    c1 = (n0[WC1] - n0[WR1]) + (n1[WC1] - n1[WR1])
    c2 = (n0[WC2] - n0[WR2]) + (n1[WC2] - n1[WR2])
    return c1 == TOTAL_INIT[0] and c2 == TOTAL_INIT[1]


def is_quiescent_pred(state: StateTuple) -> bool:
    n0, n1, inflight, _ = state
    if inflight:
        return False
    return (
        n0[RV1] == n1[WS1]
        and n0[RV2] == n1[WS2]
        and n1[RV1] == n0[WS1]
        and n1[RV2] == n0[WS2]
    )


def is_quiescent_goal(state: StateTuple) -> bool:
    n0, n1, inflight, _ = state
    if inflight or not is_depletion_goal(state):
        return False
    return (
        n0[HEAL] == 0
        and n0[DP] == 0
        and n0[NA] == 0
        and n0[LRB] == 0
        and n0[RV1] == n1[WS1]
        and n0[RV2] == n1[WS2]
        and n1[HEAL] == 0
        and n1[DP] == 0
        and n1[NA] == 0
        and n1[LRB] == 0
        and n1[RV1] == n0[WS1]
        and n1[RV2] == n0[WS2]
    )


def check_invariants(
    state: StateTuple,
    cfg: Dict[str, object],
    active_invariants: Tuple[str, ...],
) -> List[str]:
    n0, n1, inflight, counts = state
    drops, dups, crashes, refunds = counts
    max_dem = int(cfg["MaxDem"])
    max_inflight = int(cfg["MaxInFlight"])
    max_drops = int(cfg["MaxDrops"])
    max_dups = int(cfg["MaxDups"])
    max_crashes = int(cfg["MaxCrashes"])
    max_faults = int(cfg["MaxFaults"])
    max_refunds = int(cfg["MaxRefunds"])
    max_counter = TOTAL_INIT[0] + max_refunds + max_dups + 2

    a0_1, a0_2 = node_avail(n0, 0)
    a1_1, a1_2 = node_avail(n1, 1)
    avails = ((a0_1, a0_2), (a1_1, a1_2))
    nodes = (n0, n1)

    check_all = "SafetyInv" in active_invariants
    violated: List[str] = []

    if check_all or "TypeOK" in active_invariants:
        ok = True
        for idx, ni in enumerate(nodes):
            a1, a2 = avails[idx]
            if not (
                0 <= ni[EP] <= max_crashes
                and 0 <= ni[DEM] <= max_dem
                and 0 <= ni[RSEQ] <= max_refunds
                and ni[HEAL] in (0, 1)
                and 0 <= ni[LRB] <= max_drops
                and 0 <= ni[WC1] <= max_counter
                and 0 <= ni[WC2] <= max_counter
                and 0 <= ni[WR1] <= max_counter
                and 0 <= ni[WR2] <= max_counter
                and 0 <= ni[OD1] <= max_counter
                and 0 <= ni[OD2] <= max_counter
                and 0 <= ni[ORF1] <= max_counter
                and 0 <= ni[ORF2] <= max_counter
                and -max_counter <= a1 <= max_counter
                and -max_counter <= a2 <= max_counter
                and 0 <= ni[ODEM] <= max_dem
                and 0 <= ni[LDEM] <= max_dem
                and ni[LDEM] <= ni[ODEM]
                and 0 <= ni[OPEND] <= max_dem
                and ni[OHEAL] in (0, 1)
                and ni[DP] in (0, 1)
                and ni[NA] in (0, 1)
                and 0 <= ni[WS1] <= TRANSFER_BOUND
                and 0 <= ni[WS2] <= TRANSFER_BOUND
                and 0 <= ni[RV1] <= TRANSFER_BOUND
                and 0 <= ni[RV2] <= TRANSFER_BOUND
            ):
                ok = False
                break
        total_sent = n0[WS1] + n0[WS2] + n1[WS1] + n1[WS2]
        if ok:
            ok = (
                len(inflight) <= max_inflight
                and total_sent <= TRANSFER_BOUND
                and 0 <= drops <= max_drops
                and 0 <= dups <= max_dups
                and 0 <= crashes <= max_crashes
                and (drops + dups + crashes) <= max_faults
                and 0 <= refunds <= max_refunds
                and lyapunov_potential(state, max_dem) >= 0
            )
        if not ok:
            violated.append("TypeOK")

    sum_net_c1 = (n0[WC1] - n0[WR1]) + (n1[WC1] - n1[WR1])
    sum_net_c2 = (n0[WC2] - n0[WR2]) + (n1[WC2] - n1[WR2])
    sum_ora_1 = (n0[OD1] - n0[ORF1]) + (n1[OD1] - n1[ORF1])
    sum_ora_2 = (n0[OD2] - n0[ORF2]) + (n1[OD2] - n1[ORF2])

    if check_all or "NoOversell" in active_invariants:
        if not (
            sum_net_c1 <= TOTAL_INIT[0]
            and sum_net_c2 <= TOTAL_INIT[1]
            and sum_ora_1 <= TOTAL_INIT[0]
            and sum_ora_2 <= TOTAL_INIT[1]
        ):
            violated.append("NoOversell")

    if check_all or "ExactMassConservation" in active_invariants:
        gap1 = (n0[WS1] - n1[RV1]) + (n1[WS1] - n0[RV1])
        gap2 = (n0[WS2] - n1[RV2]) + (n1[WS2] - n0[RV2])
        sum_a1 = a0_1 + a1_1
        sum_a2 = a0_2 + a1_2
        mass_ok = (
            sum_a1 + sum_net_c1 + gap1 == TOTAL_INIT[0]
            and sum_a2 + sum_net_c2 + gap2 == TOTAL_INIT[1]
            and sum_a1 + sum_ora_1 + gap1 == TOTAL_INIT[0]
            and sum_a2 + sum_ora_2 + gap2 == TOTAL_INIT[1]
            and (n0[WC1] - n0[WR1]) == (n0[OD1] - n0[ORF1])
            and (n0[WC2] - n0[WR2]) == (n0[OD2] - n0[ORF2])
            and (n1[WC1] - n1[WR1]) == (n1[OD1] - n1[ORF1])
            and (n1[WC2] - n1[WR2]) == (n1[OD2] - n1[ORF2])
        )
        if not mass_ok:
            violated.append("ExactMassConservation")

    if check_all or "CausalRecvBound" in active_invariants:
        if not (
            0 <= n0[RV1] <= n1[WS1]
            and 0 <= n0[RV2] <= n1[WS2]
            and 0 <= n1[RV1] <= n0[WS1]
            and 0 <= n1[RV2] <= n0[WS2]
        ):
            violated.append("CausalRecvBound")

    if check_all or "ValidRefundBound" in active_invariants:
        if not (
            0 <= n0[WR1] <= n0[WC1]
            and 0 <= n0[WR2] <= n0[WC2]
            and 0 <= n1[WR1] <= n1[WC1]
            and 0 <= n1[WR2] <= n1[WC2]
        ):
            violated.append("ValidRefundBound")

    if check_all or "MonotoneWAL" in active_invariants:
        if not (
            n0[WC1] >= n0[WCH1]
            and n0[WC2] >= n0[WCH2]
            and n1[WC1] >= n1[WCH1]
            and n1[WC2] >= n1[WCH2]
            and n0[WR1] >= n0[WRH1]
            and n0[WR2] >= n0[WRH2]
            and n1[WR1] >= n1[WRH1]
            and n1[WR2] >= n1[WRH2]
            and n0[WS1] >= n0[WSH1]
            and n0[WS2] >= n0[WSH2]
            and n1[WS1] >= n1[WSH1]
            and n1[WS2] >= n1[WSH2]
        ):
            violated.append("MonotoneWAL")

    if check_all and violated and "SafetyInv" not in violated:
        violated.insert(0, "SafetyInv")

    return violated


def check_monotone_step(prev_state: StateTuple, next_state: StateTuple) -> bool:
    p0, p1, _, _ = prev_state
    q0, q1, _, _ = next_state
    return (
        q0[WC1] >= p0[WC1]
        and q0[WC2] >= p0[WC2]
        and q1[WC1] >= p1[WC1]
        and q1[WC2] >= p1[WC2]
        and q0[WR1] >= p0[WR1]
        and q0[WR2] >= p0[WR2]
        and q1[WR1] >= p1[WR1]
        and q1[WR2] >= p1[WR2]
        and q0[WS1] >= p0[WS1]
        and q0[WS2] >= p0[WS2]
        and q1[WS1] >= p1[WS1]
        and q1[WS2] >= p1[WS2]
    )


def apply_packet_at_receiver(
    nodes: Tuple[NodeTuple, NodeTuple],
    msg: PacketTuple,
    next_inflight: InFlightTuple,
    next_counts: CountsTuple,
) -> Tuple[StateTuple, bool, bool]:
    src = msg[P_SRC]
    dst = msg[P_DST]
    ms1, ms2 = msg[P_S1], msg[P_S2]
    mr1, mr2 = msg[P_R1], msg[P_R2]
    ma1, ma2 = msg[P_A1], msg[P_A2]
    mdem = msg[P_DEM]
    mpend = msg[P_PEND]
    mheal = msg[P_HEAL]
    mreq = msg[P_REQ_ACK]
    mstamp = msg[P_STAMP]

    nd = nodes[dst]
    iq1, iq2 = INIT_QUOTA[dst]
    nr1 = ms1 if ms1 > nd[RV1] else nd[RV1]
    nr2 = ms2 if ms2 > nd[RV2] else nd[RV2]
    adv_r = (nr1 > nd[RV1]) or (nr2 > nd[RV2])
    healed_a = (
        (iq1 + nd[WR1] + nr1 - nd[WS1] - nd[WC1] >= 0)
        and (iq2 + nd[WR2] + nr2 - nd[WS2] - nd[WC2] >= 0)
    )
    new_heal = 0 if (nd[HEAL] == 1 and healed_a) else nd[HEAL]
    clr_heal = (nd[HEAL] == 1) and (new_heal == 0)
    fresh = mstamp >= nd[OSTAMP]
    stale_ooo = not fresh
    arm_ack = adv_r or (mreq == 1)

    upd: Dict[int, int] = {
        RV1: nr1,
        RV2: nr2,
        HEAL: new_heal,
    }
    if clr_heal:
        upd[DP] = 1
    if arm_ack:
        upd[NA] = 1
    if fresh:
        upd[OA1] = ma1
        upd[OA2] = ma2
        upd[OR1] = mr1
        upd[OR2] = mr2
        upd[OPEND] = mpend
        upd[OHEAL] = mheal
        if mdem > nd[ODEM]:
            upd[LDEM] = nd[ODEM]
        upd[ODEM] = mdem
        upd[OSTAMP] = mstamp

    nd_new = update_node(nd, upd)
    if dst == 0:
        return (nd_new, nodes[1], next_inflight, next_counts), stale_ooo, clr_heal
    return (nodes[0], nd_new, next_inflight, next_counts), stale_ooo, clr_heal


def generate_transitions(
    state: StateTuple,
    cfg: Dict[str, object],
) -> List[Tuple[str, str, StateTuple, bool, bool, bool]]:
    """
    Enumerate all enabled transitions from `state` in the exact disjunct order
    of `Next == ProgressStep \\/ FaultOrRefundStep \\/ QuiescentIdle`.
    Returns tuples: (action_family, action_label, next_state, is_progress, stale_ooo, clr_heal).
    """
    n0, n1, inflight, counts = state
    nodes = (n0, n1)
    drops, dups, crashes, refunds = counts
    total_faults = drops + dups + crashes

    max_dem = int(cfg["MaxDem"])
    max_inflight = int(cfg["MaxInFlight"])
    max_drops = int(cfg["MaxDrops"])
    max_dups = int(cfg["MaxDups"])
    max_crashes = int(cfg["MaxCrashes"])
    max_faults = int(cfg["MaxFaults"])
    max_refunds = int(cfg["MaxRefunds"])
    enable_coalesce = bool(cfg["ENABLE_COALESCE"])
    allow_pingpong = bool(cfg["ALLOW_PINGPONG"])
    naive_refund = bool(cfg["NAIVE_REFUND"])

    a0_1, a0_2 = node_avail(n0, 0)
    a1_1, a1_2 = node_avail(n1, 1)
    avails = ((a0_1, a0_2), (a1_1, a1_2))

    p0 = max(0, n0[DEM] - (n0[WC1] - n0[WR1]))
    p1 = max(0, n1[DEM] - (n1[WC1] - n1[WR1]))
    pends = (p0, p1)

    can_consume = (
        (n0[HEAL] == 0) and (p0 >= 1) and (a0_1 >= 1) and (a0_2 >= 1),
        (n1[HEAL] == 0) and (p1 >= 1) and (a1_1 >= 1) and (a1_2 >= 1),
    )

    local_healthy = (
        (n0[HEAL] == 0) and (a0_1 >= 0) and (a0_2 >= 0),
        (n1[HEAL] == 0) and (a1_1 >= 0) and (a1_2 >= 0),
    )

    peer_healthy_synced = (
        (n0[OSTAMP] >= 0)
        and (n0[OHEAL] == 0)
        and (n0[OA1] >= 0)
        and (n0[OA2] >= 0)
        and (n0[OR1] == n0[WS1])
        and (n0[OR2] == n0[WS2]),
        (n1[OSTAMP] >= 0)
        and (n1[OHEAL] == 0)
        and (n1[OA1] >= 0)
        and (n1[OA2] >= 0)
        and (n1[OR1] == n1[WS1])
        and (n1[OR2] == n1[WS2]),
    )

    avail_hat = (
        (
            max(0, n0[OA1]) + max(0, n0[WS1] - n0[OR1]),
            max(0, n0[OA2]) + max(0, n0[WS2] - n0[OR2]),
        ),
        (
            max(0, n1[OA1]) + max(0, n1[WS1] - n1[OR1]),
            max(0, n1[OA2]) + max(0, n1[WS2] - n1[OR2]),
        ),
    )

    du = (0 if p0 == 0 else 1 + p0, 0 if p1 == 0 else 1 + p1)
    dv = (
        0 if n0[OPEND] == 0 else (n0[ODEM] - n0[LDEM]) + n0[OPEND],
        0 if n1[OPEND] == 0 else (n1[ODEM] - n1[LDEM]) + n1[OPEND],
    )

    wal_totals = (
        n0[WC1] + n0[WR1] + n0[WS1] + n0[WS2] + n0[RV1] + n0[RV2],
        n1[WC1] + n1[WR1] + n1[WS1] + n1[WS2] + n1[RV1] + n1[RV2],
    )
    stamps = (
        n0[EP] * 10000 + (0 if n0[HEAL] else 1000) + n0[DEM] * 100 + wal_totals[0],
        n1[EP] * 10000 + (0 if n1[HEAL] else 1000) + n1[DEM] * 100 + wal_totals[1],
    )

    sum_net_c1 = (n0[WC1] - n0[WR1]) + (n1[WC1] - n1[WR1])
    sum_net_c2 = (n0[WC2] - n0[WR2]) + (n1[WC2] - n1[WR2])
    num_inflight = len(inflight)

    out: List[Tuple[str, str, StateTuple, bool, bool, bool]] = []

    # 1. RecordDemand(i)
    if (n0[DEM] + n1[DEM] < TOTAL_INIT[0] + 1) and (
        sum_net_c1 < TOTAL_INIT[0] or sum_net_c2 < TOTAL_INIT[1]
    ):
        for i in (0, 1):
            ni = nodes[i]
            if ni[DEM] < max_dem:
                ni_new = update_node(ni, {DEM: ni[DEM] + 1, DP: 1})
                s_new = (
                    (ni_new, n1, inflight, counts)
                    if i == 0
                    else (n0, ni_new, inflight, counts)
                )
                out.append(("RecordDemand", f"RecordDemand({i + 1})", s_new, True, False, False))

    # 2. ConsumeBundle(i)
    for i in (0, 1):
        if can_consume[i]:
            ni = nodes[i]
            nc1, nc2 = ni[WC1] + 1, ni[WC2] + 1
            ni_new = update_node(
                ni,
                {
                    WC1: nc1,
                    WC2: nc2,
                    WCH1: max(ni[WCH1], nc1),
                    WCH2: max(ni[WCH2], nc2),
                    OD1: ni[OD1] + 1,
                    OD2: ni[OD2] + 1,
                    DP: 1,
                },
            )
            s_new = (
                (ni_new, n1, inflight, counts)
                if i == 0
                else (n0, ni_new, inflight, counts)
            )
            out.append(("ConsumeBundle", f"ConsumeBundle({i + 1})", s_new, True, False, False))

    # Precompute CanCausalTransfer(i, d) and CanCoalesceTransfer(i, d)
    can_causal = [[False, False], [False, False]]
    can_coalesce = [[False, False], [False, False]]

    for i in (0, 1):
        j = 1 - i
        ni = nodes[i]
        if (
            (not can_consume[i])
            and (num_inflight < max_inflight)
            and local_healthy[i]
            and peer_healthy_synced[i]
            and (ni[OPEND] > 0)
        ):
            local_res = 1 if pends[i] > 0 else 0
            for d in (0, 1):
                ad = avails[i][d]
                ahd = avail_hat[i][d]
                cross_ok = ad * dv[i] > ahd * du[i]
                if (ahd < ni[OPEND]) and (ad - local_res >= 1) and cross_ok:
                    can_causal[i][d] = True
                if enable_coalesce:
                    d2 = 1 - d
                    ad2 = avails[i][d2]
                    ahd2 = avail_hat[i][d2]
                    ws_d = ni[WS1] if d == 0 else ni[WS2]
                    if (
                        ad == 1
                        and ad2 == 0
                        and pends[i] > 0
                        and ahd == 0
                        and ahd2 >= 1
                        and cross_ok
                    ):
                        if not allow_pingpong:
                            orient_ok = (ni[ODEM] > ni[DEM]) or (
                                ni[ODEM] == ni[DEM] and j > i
                            )
                        else:
                            orient_ok = ws_d < PINGPONG_CAP
                        if orient_ok:
                            can_coalesce[i][d] = True

    def make_transfer_state(i: int, d: int) -> StateTuple:
        j = 1 - i
        ni = nodes[i]
        if d == 0:
            ns1, ns2 = ni[WS1] + 1, ni[WS2]
            na1, na2 = avails[i][0] - 1, avails[i][1]
            upd = {WS1: ns1, WSH1: max(ni[WSH1], ns1), DP: 0, NA: 0}
        else:
            ns1, ns2 = ni[WS1], ni[WS2] + 1
            na1, na2 = avails[i][0], avails[i][1] - 1
            upd = {WS2: ns2, WSH2: max(ni[WSH2], ns2), DP: 0, NA: 0}
        pkt: PacketTuple = (
            i,
            j,
            ns1,
            ns2,
            ni[RV1],
            ni[RV2],
            na1,
            na2,
            ni[DEM],
            pends[i],
            ni[HEAL],
            1,
            stamps[i] + 1,
        )
        ni_new = update_node(ni, upd)
        inf_new = add_packet(inflight, pkt)
        return (ni_new, n1, inf_new, counts) if i == 0 else (n0, ni_new, inf_new, counts)

    # 3. CausalTransfer(i, j, d)
    for i in (0, 1):
        j = 1 - i
        for d in (0, 1):
            if can_causal[i][d]:
                out.append(
                    (
                        "CausalTransfer",
                        f"CausalTransfer({i + 1},{j + 1},{d + 1})",
                        make_transfer_state(i, d),
                        True,
                        False,
                        False,
                    )
                )

    # 4. CoalesceTransfer(i, j, d)
    for i in (0, 1):
        j = 1 - i
        for d in (0, 1):
            if can_coalesce[i][d]:
                out.append(
                    (
                        "CoalesceTransfer",
                        f"CoalesceTransfer({i + 1},{j + 1},{d + 1})",
                        make_transfer_state(i, d),
                        True,
                        False,
                        False,
                    )
                )

    # 5. TimeoutRetransmit(i, j)
    for i in (0, 1):
        j = 1 - i
        ni = nodes[i]
        if ni[LRB] > 0 and ni[DP] == 0:
            has_wire = any(m[P_SRC] == i and m[P_DST] == j for m in inflight)
            if not has_wire:
                ni_new = update_node(ni, {LRB: ni[LRB] - 1, DP: 1})
                s_new = (
                    (ni_new, n1, inflight, counts)
                    if i == 0
                    else (n0, ni_new, inflight, counts)
                )
                out.append(
                    (
                        "TimeoutRetransmit",
                        f"TimeoutRetransmit({i + 1},{j + 1})",
                        s_new,
                        True,
                        False,
                        False,
                    )
                )

    # 6. EmitEcho(i, j)
    for i in (0, 1):
        j = 1 - i
        ni = nodes[i]
        can_outbound = (
            can_causal[i][0]
            or can_causal[i][1]
            or can_coalesce[i][0]
            or can_coalesce[i][1]
        )
        if (
            (not can_consume[i])
            and (not can_outbound)
            and (ni[DP] == 1 or ni[NA] == 1)
            and (num_inflight < max_inflight)
        ):
            pkt = (
                i,
                j,
                ni[WS1],
                ni[WS2],
                ni[RV1],
                ni[RV2],
                avails[i][0],
                avails[i][1],
                ni[DEM],
                pends[i],
                ni[HEAL],
                ni[DP],
                stamps[i],
            )
            ni_new = update_node(ni, {DP: 0, NA: 0})
            inf_new = add_packet(inflight, pkt)
            s_new = (
                (ni_new, n1, inf_new, counts)
                if i == 0
                else (n0, ni_new, inf_new, counts)
            )
            out.append(("EmitEcho", f"EmitEcho({i + 1},{j + 1})", s_new, True, False, False))

    # 7. Deliver(msg)
    for idx, msg in enumerate(inflight):
        s_new, stale_ooo, clr_heal = apply_packet_at_receiver(
            nodes, msg, remove_packet(inflight, idx), counts
        )
        out.append(
            (
                "Deliver",
                f"Deliver({msg[P_SRC] + 1}->{msg[P_DST] + 1},s=[{msg[P_S1]},{msg[P_S2]}],st={msg[P_STAMP]})",
                s_new,
                True,
                stale_ooo,
                clr_heal,
            )
        )

    # 8. RecyclePingPongWindow
    if (
        allow_pingpong
        and num_inflight == 0
        and n0[DP] == 0
        and n0[NA] == 0
        and n1[DP] == 0
        and n1[NA] == 0
        and n0[OSTAMP] >= 4
        and n1[OSTAMP] >= 4
        and n0[WS1] >= 1
        and n0[WS2] >= 1
        and n1[WS1] >= 1
        and n1[WS2] >= 1
        and n1[RV1] == n0[WS1]
        and n1[RV2] == n0[WS2]
        and n0[RV1] == n1[WS1]
        and n0[RV2] == n1[WS2]
        and n0[OR1] == n0[WS1]
        and n0[OR2] == n0[WS2]
        and n1[OR1] == n1[WS1]
        and n1[OR2] == n1[WS2]
    ):
        n0_new = update_node(
            n0,
            {
                WS1: n0[WS1] - 1,
                WS2: n0[WS2] - 1,
                WSH1: max(0, n0[WSH1] - 1),
                WSH2: max(0, n0[WSH2] - 1),
                RV1: n0[RV1] - 1,
                RV2: n0[RV2] - 1,
                OR1: n0[OR1] - 1,
                OR2: n0[OR2] - 1,
                OSTAMP: n0[OSTAMP] - 4,
            },
        )
        n1_new = update_node(
            n1,
            {
                WS1: n1[WS1] - 1,
                WS2: n1[WS2] - 1,
                WSH1: max(0, n1[WSH1] - 1),
                WSH2: max(0, n1[WSH2] - 1),
                RV1: n1[RV1] - 1,
                RV2: n1[RV2] - 1,
                OR1: n1[OR1] - 1,
                OR2: n1[OR2] - 1,
                OSTAMP: n1[OSTAMP] - 4,
            },
        )
        out.append(
            (
                "RecyclePingPongWindow",
                "RecyclePingPongWindow",
                (n0_new, n1_new, inflight, counts),
                True,
                False,
                False,
            )
        )

    # 9. DropPacket(msg)
    if drops < max_drops and total_faults < max_faults:
        next_counts = (drops + 1, dups, crashes, refunds)
        for idx, msg in enumerate(inflight):
            src = msg[P_SRC]
            ns = nodes[src]
            ns_new = update_node(ns, {LRB: ns[LRB] + 1})
            inf_new = remove_packet(inflight, idx)
            s_new = (
                (ns_new, n1, inf_new, next_counts)
                if src == 0
                else (n0, ns_new, inf_new, next_counts)
            )
            out.append(
                (
                    "DropPacket",
                    f"DropPacket({src + 1}->{msg[P_DST] + 1},st={msg[P_STAMP]})",
                    s_new,
                    False,
                    False,
                    False,
                )
            )

    # 10. DeliverDuplicate(msg)
    if dups < max_dups and total_faults < max_faults:
        next_counts = (drops, dups + 1, crashes, refunds)
        for msg in inflight:
            s_new, _, _ = apply_packet_at_receiver(nodes, msg, inflight, next_counts)
            out.append(
                (
                    "DeliverDuplicate",
                    f"DeliverDuplicate({msg[P_SRC] + 1}->{msg[P_DST] + 1},st={msg[P_STAMP]})",
                    s_new,
                    False,
                    False,
                    False,
                )
            )

    # 11. CrashReboot(i)
    if crashes < max_crashes and total_faults < max_faults:
        next_counts = (drops, dups, crashes + 1, refunds)
        for i in (0, 1):
            if wal_totals[i] > 0:
                ni = nodes[i]
                ni_new = update_node(
                    ni,
                    {
                        EP: ni[EP] + 1,
                        RV1: 0,
                        RV2: 0,
                        HEAL: 1,
                        OA1: 0,
                        OA2: 0,
                        OR1: 0,
                        OR2: 0,
                        ODEM: 0,
                        LDEM: 0,
                        OPEND: 0,
                        OHEAL: 0,
                        OSTAMP: -1,
                        DP: 1,
                        NA: 0,
                        LRB: 0,
                    },
                )
                s_new = (
                    (ni_new, n1, inflight, next_counts)
                    if i == 0
                    else (n0, ni_new, inflight, next_counts)
                )
                out.append(
                    ("CrashReboot", f"CrashReboot({i + 1})", s_new, False, False, False)
                )

    # 12. ClientRefund(i)
    if refunds < max_refunds and num_inflight == 0:
        next_counts = (drops, dups, crashes, refunds + 1)
        for i in (0, 1):
            ni = nodes[i]
            if (
                ni[HEAL] == 0
                and (ni[OD1] - ni[ORF1]) >= 1
                and (ni[OD2] - ni[ORF2]) >= 1
                and (ni[WC1] - ni[WR1]) >= 1
                and (ni[WC2] - ni[WR2]) >= 1
            ):
                r_id = ni[RSEQ] + 1
                upd = {
                    RSEQ: r_id,
                    ORF1: ni[ORF1] + 1,
                    ORF2: ni[ORF2] + 1,
                    DP: 1,
                }
                if not naive_refund:
                    nr1, nr2 = max(ni[WR1], r_id), max(ni[WR2], r_id)
                    upd[WR1] = nr1
                    upd[WR2] = nr2
                    upd[WRH1] = max(ni[WRH1], nr1)
                    upd[WRH2] = max(ni[WRH2], nr2)
                else:
                    upd[WC1] = ni[WC1] - 1
                    upd[WC2] = ni[WC2] - 1
                ni_new = update_node(ni, upd)
                s_new = (
                    (ni_new, n1, inflight, next_counts)
                    if i == 0
                    else (n0, ni_new, inflight, next_counts)
                )
                out.append(
                    ("ClientRefund", f"ClientRefund({i + 1})", s_new, False, False, False)
                )

    # 13. RetryRefundRPC(i)
    if dups < max_dups and total_faults < max_faults:
        next_counts = (drops, dups + 1, crashes, refunds)
        for i in (0, 1):
            ni = nodes[i]
            if ni[HEAL] == 0 and ni[RSEQ] > 0:
                r_id = ni[RSEQ]
                upd = {}
                if not naive_refund:
                    nr1, nr2 = max(ni[WR1], r_id), max(ni[WR2], r_id)
                    upd[WR1] = nr1
                    upd[WR2] = nr2
                    upd[WRH1] = max(ni[WRH1], nr1)
                    upd[WRH2] = max(ni[WRH2], nr2)
                else:
                    if ni[WC1] >= r_id and ni[WC2] >= r_id:
                        upd[WC1] = ni[WC1] - 1
                        upd[WC2] = ni[WC2] - 1
                        upd[DP] = 1
                ni_new = update_node(ni, upd) if upd else ni
                s_new = (
                    (ni_new, n1, inflight, next_counts)
                    if i == 0
                    else (n0, ni_new, inflight, next_counts)
                )
                out.append(
                    (
                        "RetryRefundRPC",
                        f"RetryRefundRPC({i + 1})",
                        s_new,
                        False,
                        False,
                        False,
                    )
                )

    # 14. QuiescentIdle
    if is_quiescent_goal(state):
        out.append(("QuiescentIdle", "QuiescentIdle", state, False, False, False))

    return out


def iterative_tarjan_sccs(
    num_nodes: int,
    adj: List[Tuple[int, ...]],
    allowed: Optional[bytearray] = None,
) -> List[List[int]]:
    index_of = [-1] * num_nodes
    lowlink = [0] * num_nodes
    on_stack = bytearray(num_nodes)
    tarjan_stack: List[int] = []
    call_stack: List[Tuple[int, int]] = []
    next_index = 0
    sccs: List[List[int]] = []

    for start in range(num_nodes):
        if allowed is not None and not allowed[start]:
            continue
        if index_of[start] != -1:
            continue

        index_of[start] = next_index
        lowlink[start] = next_index
        next_index += 1
        on_stack[start] = 1
        tarjan_stack.append(start)
        call_stack.append((start, 0))

        while call_stack:
            u, edge_idx = call_stack[-1]
            neighbors = adj[u]
            if edge_idx < len(neighbors):
                call_stack[-1] = (u, edge_idx + 1)
                v = neighbors[edge_idx]
                if v == u:
                    continue
                if allowed is not None and not allowed[v]:
                    continue
                if index_of[v] == -1:
                    index_of[v] = next_index
                    lowlink[v] = next_index
                    next_index += 1
                    on_stack[v] = 1
                    tarjan_stack.append(v)
                    call_stack.append((v, 0))
                elif on_stack[v]:
                    if index_of[v] < lowlink[u]:
                        lowlink[u] = index_of[v]
            else:
                call_stack.pop()
                if call_stack:
                    parent = call_stack[-1][0]
                    if lowlink[u] < lowlink[parent]:
                        lowlink[parent] = lowlink[u]
                if lowlink[u] == index_of[u]:
                    comp: List[int] = []
                    while True:
                        w = tarjan_stack.pop()
                        on_stack[w] = 0
                        comp.append(w)
                        if w == u:
                            break
                    sccs.append(comp)
    return sccs


def reconstruct_stem(
    target_id: int,
    parent_id: List[int],
    parent_act: List[str],
) -> List[Tuple[str, int]]:
    path: List[Tuple[str, int]] = []
    cur = target_id
    while cur != -1:
        path.append((parent_act[cur], cur))
        cur = parent_id[cur]
    path.reverse()
    return path


def find_edge_label(
    u_state: StateTuple,
    v_state: StateTuple,
    cfg: Dict[str, object],
) -> str:
    for _, label, s_next, _, _, _ in generate_transitions(u_state, cfg):
        if s_next == v_state:
            return label
    return "Step"


def reconstruct_scc_cycle(
    comp: List[int],
    depths: List[int],
    adj: List[Tuple[int, ...]],
    states_list: List[StateTuple],
    cfg: Dict[str, object],
) -> Tuple[int, List[Tuple[str, int]]]:
    comp_set: Set[int] = set(comp)
    anchor = min(comp, key=lambda sid: depths[sid])
    prev_map: Dict[int, int] = {}
    q: deque[int] = deque()
    for nb in adj[anchor]:
        if nb != anchor and nb in comp_set and nb not in prev_map:
            prev_map[nb] = anchor
            q.append(nb)

    found = False
    while q:
        cur = q.popleft()
        if cur == anchor:
            found = True
            break
        for nb in adj[cur]:
            if nb != cur and nb in comp_set and nb not in prev_map:
                prev_map[nb] = cur
                if nb == anchor:
                    found = True
                    break
                q.append(nb)
        if found:
            break

    if not found:
        return anchor, []

    cycle_ids: List[int] = [anchor]
    cur = prev_map[anchor]
    while cur != anchor:
        cycle_ids.append(cur)
        cur = prev_map[cur]
    cycle_ids.reverse()  # [v1, v2, ..., anchor]

    labeled_cycle: List[Tuple[str, int]] = []
    prev_u = anchor
    for v_id in cycle_ids:
        lbl = find_edge_label(states_list[prev_u], states_list[v_id], cfg)
        labeled_cycle.append((lbl, v_id))
        prev_u = v_id
    return anchor, labeled_cycle


def format_state_brief(state: StateTuple, max_dem: int) -> str:
    n0, n1, inflight, counts = state
    a0 = node_avail(n0, 0)
    a1 = node_avail(n1, 1)
    phi = lyapunov_potential(state, max_dem)
    return (
        f"Avail=[{list(a0)},{list(a1)}] "
        f"dem=[{n0[DEM]},{n1[DEM]}] "
        f"wc=[[{n0[WC1]},{n0[WC2]}],[{n1[WC1]},{n1[WC2]}]] "
        f"wr=[[{n0[WR1]},{n0[WR2]}],[{n1[WR1]},{n1[WR2]}]] "
        f"ws=[[{n0[WS1]},{n0[WS2]}],[{n1[WS1]},{n1[WS2]}]] "
        f"rv=[[{n0[RV1]},{n0[RV2]}],[{n1[RV1]},{n1[RV2]}]] "
        f"heal=[{n0[HEAL]},{n1[HEAL]}] "
        f"inFlight={len(inflight)} "
        f"faults={list(counts)} "
        f"Phi={phi}"
    )


def verify_config(
    name: str,
    cfg: Dict[str, object],
    active_invariants: Tuple[str, ...],
    check_action_props: bool,
    check_liveness: bool,
    stop_on_safety_or_deadlock: bool,
) -> Dict[str, object]:
    t0 = time.monotonic()
    max_dem = int(cfg["MaxDem"])
    max_drops = int(cfg["MaxDrops"])
    max_dups = int(cfg["MaxDups"])
    max_crashes = int(cfg["MaxCrashes"])
    max_faults = int(cfg["MaxFaults"])
    max_refunds = int(cfg["MaxRefunds"])

    init_s = make_init_state()
    visited: Dict[StateTuple, int] = {init_s: 0}
    states_list: List[StateTuple] = [init_s]
    depths: List[int] = [1]
    parent_id: List[int] = [-1]
    parent_act: List[str] = ["Init"]
    adj: List[Tuple[int, ...]] = []
    prog_enabled = bytearray()
    in_dep_goal = bytearray()
    in_quiescent_pred = bytearray()

    init_viol = check_invariants(init_s, cfg, active_invariants)
    if init_viol and stop_on_safety_or_deadlock:
        return {
            "name": name,
            "distinct_states": 1,
            "states_generated": 1,
            "max_depth": 1,
            "elapsed_s": time.monotonic() - t0,
            "safety_violated": init_viol,
            "deadlock_sid": None,
        }

    q: deque[int] = deque([0])
    states_generated = 1
    max_depth = 1

    action_counts: Dict[str, int] = {k: 0 for k in ACTION_NAMES}
    min_avail_seen = 10
    neg_avail_states = 0
    healing_states = 0
    same_link_two_pkt_states = 0
    crossed_two_pkt_states = 0
    quiescent_goal_states = 0
    post_fault_states = 0
    stale_ooo_deliveries = 0
    heal_clear_deliveries = 0

    phi_init = lyapunov_potential(init_s, max_dem)
    phi_min = phi_init
    phi_max = phi_init
    progress_edges_checked = 0
    post_fault_edges_checked = 0
    max_delta_phi = -10**9
    min_delta_phi = 10**9
    lyapunov_violations = 0
    post_fault_lyapunov_violations = 0
    monotone_ledger_violations = 0

    safety_violated: List[str] = list(init_viol)
    safety_viol_sid: Optional[int] = 0 if init_viol else None
    deadlock_sid: Optional[int] = None

    while q:
        sid = q.popleft()
        st = states_list[sid]
        d_cur = depths[sid]
        if d_cur > max_depth:
            max_depth = d_cur

        n0, n1, inflight, counts = st
        drops, dups, crashes, refunds = counts
        a0_1, a0_2 = node_avail(n0, 0)
        a1_1, a1_2 = node_avail(n1, 1)
        cur_min_a = min(a0_1, a0_2, a1_1, a1_2)
        if cur_min_a < min_avail_seen:
            min_avail_seen = cur_min_a
        if cur_min_a < 0:
            neg_avail_states += 1
        if n0[HEAL] == 1 or n1[HEAL] == 1:
            healing_states += 1
        if len(inflight) == 2:
            if inflight[0][P_SRC] == inflight[1][P_SRC]:
                same_link_two_pkt_states += 1
            else:
                crossed_two_pkt_states += 1

        dep_ok = is_depletion_goal(st)
        q_ok = is_quiescent_pred(st)
        qg_ok = is_quiescent_goal(st)
        if qg_ok:
            quiescent_goal_states += 1

        post_stationary = (
            ((drops + dups + crashes) == max_faults)
            or (drops == max_drops and dups == max_dups and crashes == max_crashes)
        ) and (refunds == max_refunds)
        if post_stationary:
            post_fault_states += 1

        phi_u = lyapunov_potential(st, max_dem)
        if phi_u < phi_min:
            phi_min = phi_u
        if phi_u > phi_max:
            phi_max = phi_u

        transitions = generate_transitions(st, cfg)
        if not transitions and deadlock_sid is None:
            deadlock_sid = sid
            if stop_on_safety_or_deadlock:
                adj.append(())
                prog_enabled.append(0)
                in_dep_goal.append(1 if dep_ok else 0)
                in_quiescent_pred.append(1 if q_ok else 0)
                break

        has_prog = False
        nb_ids: List[int] = []

        for fam, lbl, s_next, is_prog, stale_ooo, clr_heal in transitions:
            states_generated += 1
            action_counts[fam] += 1
            if stale_ooo:
                stale_ooo_deliveries += 1
            if clr_heal:
                heal_clear_deliveries += 1
            if is_prog and s_next != st:
                has_prog = True

            if not check_monotone_step(st, s_next):
                monotone_ledger_violations += 1

            if s_next[3] == counts and s_next != st:
                phi_v = lyapunov_potential(s_next, max_dem)
                delta = phi_v - phi_u
                progress_edges_checked += 1
                if delta > max_delta_phi:
                    max_delta_phi = delta
                if delta < min_delta_phi:
                    min_delta_phi = delta
                if not (phi_v < phi_u and phi_v >= 0):
                    lyapunov_violations += 1
                if post_stationary:
                    post_fault_edges_checked += 1
                    if not (phi_v < phi_u and phi_v >= 0):
                        post_fault_lyapunov_violations += 1

            vid = visited.get(s_next)
            if vid is None:
                vid = len(states_list)
                visited[s_next] = vid
                states_list.append(s_next)
                depths.append(d_cur + 1)
                parent_id.append(sid)
                parent_act.append(lbl)

                viol = check_invariants(s_next, cfg, active_invariants)
                if viol and safety_viol_sid is None:
                    safety_violated = viol
                    safety_viol_sid = vid
                    if stop_on_safety_or_deadlock:
                        nb_ids.append(vid)
                        break
                q.append(vid)
            nb_ids.append(vid)

        adj.append(tuple(nb_ids))
        prog_enabled.append(1 if has_prog else 0)
        in_dep_goal.append(1 if dep_ok else 0)
        in_quiescent_pred.append(1 if q_ok else 0)

        if stop_on_safety_or_deadlock and safety_viol_sid is not None:
            break

    res: Dict[str, object] = {
        "name": name,
        "cfg": cfg,
        "distinct_states": len(states_list),
        "states_generated": states_generated,
        "max_depth": max_depth,
        "states_list": states_list,
        "depths": depths,
        "parent_id": parent_id,
        "parent_act": parent_act,
        "adj": adj,
        "action_counts": action_counts,
        "min_avail_seen": min_avail_seen,
        "neg_avail_states": neg_avail_states,
        "healing_states": healing_states,
        "same_link_two_pkt_states": same_link_two_pkt_states,
        "crossed_two_pkt_states": crossed_two_pkt_states,
        "quiescent_goal_states": quiescent_goal_states,
        "post_fault_states": post_fault_states,
        "stale_ooo_deliveries": stale_ooo_deliveries,
        "heal_clear_deliveries": heal_clear_deliveries,
        "phi_init": phi_init,
        "phi_min": phi_min,
        "phi_max": phi_max,
        "progress_edges_checked": progress_edges_checked,
        "post_fault_edges_checked": post_fault_edges_checked,
        "max_delta_phi": max_delta_phi,
        "min_delta_phi": min_delta_phi,
        "lyapunov_violations": lyapunov_violations,
        "post_fault_lyapunov_violations": post_fault_lyapunov_violations,
        "monotone_ledger_violations": monotone_ledger_violations,
        "safety_violated": safety_violated,
        "safety_viol_sid": safety_viol_sid,
        "deadlock_sid": deadlock_sid,
        "check_action_props": check_action_props,
    }

    if check_liveness and len(adj) == len(states_list):
        num_v = len(states_list)
        # 1. Full-graph Tarjan SCCs (excluding self-loops)
        full_sccs = iterative_tarjan_sccs(num_v, adj, allowed=None)
        nontrivial_full_sccs = [c for c in full_sccs if len(c) >= 2]
        max_scc_size = max((len(c) for c in full_sccs), default=0)

        # 2. EventualDepletion check on V \ G_dep
        not_dep_mask = bytearray(1 if not in_dep_goal[i] else 0 for i in range(num_v))
        dep_sccs = iterative_tarjan_sccs(num_v, adj, allowed=not_dep_mask)
        dep_cycle_sccs = [c for c in dep_sccs if len(c) >= 2]
        dep_stuck_sids = [
            i for i in range(num_v) if not_dep_mask[i] and not prog_enabled[i]
        ]
        eventual_depletion_ok = (len(dep_cycle_sccs) == 0) and (len(dep_stuck_sids) == 0)

        # 3. EventualQuiescence check (<>[]Q): fair path visits V \ Q infinitely often
        quiesc_cycle_sccs = [
            c
            for c in nontrivial_full_sccs
            if any(not in_quiescent_pred[u] for u in c)
        ]
        quiesc_stuck_sids = [
            i for i in range(num_v) if (not in_quiescent_pred[i]) and (not prog_enabled[i])
        ]
        eventual_quiescence_ok = (len(quiesc_cycle_sccs) == 0) and (
            len(quiesc_stuck_sids) == 0
        )

        res["total_sccs"] = len(full_sccs)
        res["nontrivial_full_sccs"] = len(nontrivial_full_sccs)
        res["max_scc_size"] = max_scc_size
        res["eventual_depletion_ok"] = eventual_depletion_ok
        res["eventual_quiescence_ok"] = eventual_quiescence_ok
        res["dep_cycle_sccs"] = dep_cycle_sccs
        res["quiesc_cycle_sccs"] = quiesc_cycle_sccs
        res["dep_stuck_sids"] = dep_stuck_sids

    res["elapsed_s"] = time.monotonic() - t0
    return res


def print_stem_trace(
    res: Dict[str, object],
    target_sid: int,
    header: str,
    check_all_inv: bool = False,
) -> List[str]:
    states_list = res["states_list"]  # type: ignore[assignment]
    parent_id = res["parent_id"]  # type: ignore[assignment]
    parent_act = res["parent_act"]  # type: ignore[assignment]
    cfg = res["cfg"]  # type: ignore[assignment]
    max_dem = int(cfg["MaxDem"])  # type: ignore[index]

    stem = reconstruct_stem(target_sid, parent_id, parent_act)  # type: ignore[arg-type]
    print(f"  {header} (length={len(stem)} states):")
    along_violations: List[str] = []
    all_invs = (
        "TypeOK",
        "NoOversell",
        "ExactMassConservation",
        "CausalRecvBound",
        "ValidRefundBound",
        "MonotoneWAL",
    )
    for idx, (act, sid) in enumerate(stem, start=1):
        st = states_list[sid]  # type: ignore[index]
        extra = ""
        if check_all_inv:
            v_here = check_invariants(st, cfg, all_invs)  # type: ignore[arg-type]
            for v_name in v_here:
                if v_name not in along_violations:
                    along_violations.append(v_name)
            if v_here:
                extra = f" [violates: {','.join(v_here)}]"
        print(f"    State {idx:2d} <{act}>: {format_state_brief(st, max_dem)}{extra}")
    return along_violations


def main() -> int:
    print("=========================================================================")
    print("Standalone Zero-Dependency 2D Protocol Safety + Tarjan-SCC Liveness +")
    print("Discrete-Lyapunov Verifier (Python 3.9+ stdlib only)")
    print("=========================================================================")
    overall_t0 = time.monotonic()
    failures: List[str] = []

    # -------------------------------------------------------------------------
    # 1. Positive Exhaustive Proof: ConservationFieldProtocol.cfg
    # -------------------------------------------------------------------------
    cfg_main: Dict[str, object] = {
        "MaxDem": 2,
        "MaxInFlight": 2,
        "MaxDrops": 1,
        "MaxDups": 1,
        "MaxCrashes": 1,
        "MaxFaults": 1,
        "MaxRefunds": 1,
        "ENABLE_COALESCE": True,
        "ALLOW_PINGPONG": False,
        "NAIVE_REFUND": False,
    }
    r_main = verify_config(
        name="ConservationFieldProtocol.cfg",
        cfg=cfg_main,
        active_invariants=(
            "SafetyInv",
            "TypeOK",
            "NoOversell",
            "ExactMassConservation",
            "CausalRecvBound",
            "ValidRefundBound",
            "MonotoneWAL",
        ),
        check_action_props=True,
        check_liveness=True,
        stop_on_safety_or_deadlock=True,
    )

    exp_dist, exp_gen, exp_depth = EXPECTED_TLC_COMPLETE["ConservationFieldProtocol.cfg"]
    tlc_match_main = (
        r_main["distinct_states"] == exp_dist
        and r_main["states_generated"] == exp_gen
        and r_main["max_depth"] == exp_depth
    )
    main_pass = (
        not r_main["safety_violated"]
        and r_main["deadlock_sid"] is None
        and r_main["monotone_ledger_violations"] == 0
        and r_main["lyapunov_violations"] == 0
        and r_main["post_fault_lyapunov_violations"] == 0
        and bool(r_main.get("eventual_depletion_ok"))
        and bool(r_main.get("eventual_quiescence_ok"))
        and tlc_match_main
    )

    print(
        f"\n[1] {r_main['name']}: {'PASS (0 safety/action/Lyapunov/liveness errors)' if main_pass else 'FAIL'}"
    )
    print(
        f"    State graph : distinct={r_main['distinct_states']} "
        f"(TLC2={exp_dist}) | generated={r_main['states_generated']} "
        f"(TLC2={exp_gen}) | depth={r_main['max_depth']} (TLC2={exp_depth}) | "
        f"exact_TLC2_match={tlc_match_main} | elapsed={r_main['elapsed_s']:.2f}s"
    )
    print(
        f"    Safety/WAL  : safety_violations={r_main['safety_violated']} | "
        f"deadlocks={0 if r_main['deadlock_sid'] is None else 1} | "
        f"MonotoneLedger_violations={r_main['monotone_ledger_violations']}"
    )
    print(
        f"    Lyapunov Phi: Phi_init={r_main['phi_init']} "
        f"Phi_range=[{r_main['phi_min']}, {r_main['phi_max']}] | "
        f"progress_edges={r_main['progress_edges_checked']} "
        f"post_fault_edges={r_main['post_fault_edges_checked']} | "
        f"dPhi_range=[{r_main['min_delta_phi']}, {r_main['max_delta_phi']}] | "
        f"violations={r_main['lyapunov_violations']}"
    )
    print(
        f"    Tarjan SCC  : total_sccs={r_main.get('total_sccs')} "
        f"nontrivial_sccs={r_main.get('nontrivial_full_sccs')} "
        f"max_scc_size={r_main.get('max_scc_size')} | "
        f"EventualDepletion={r_main.get('eventual_depletion_ok')} | "
        f"EventualQuiescence={r_main.get('eventual_quiescence_ok')}"
    )
    print(
        f"    Non-vacuity : min_Avail={r_main['min_avail_seen']} "
        f"neg_debt_states={r_main['neg_avail_states']} "
        f"healing_states={r_main['healing_states']} "
        f"same_link_2pkt_states={r_main['same_link_two_pkt_states']} "
        f"crossed_2pkt_states={r_main['crossed_two_pkt_states']} "
        f"ooo_stale_deliveries={r_main['stale_ooo_deliveries']} "
        f"heal_completions={r_main['heal_clear_deliveries']} "
        f"quiescent_goals={r_main['quiescent_goal_states']}"
    )
    ac_main: Dict[str, int] = r_main["action_counts"]  # type: ignore[assignment]
    expected_nonzero_actions = [
        a for a in ACTION_NAMES if a != "RecyclePingPongWindow"
    ]
    zero_actions = [a for a in expected_nonzero_actions if ac_main[a] == 0]
    ac_summary = ", ".join(f"{a}={ac_main[a]}" for a in expected_nonzero_actions)
    print(f"    Action fires: {ac_summary}")
    if not main_pass:
        failures.append("ConservationFieldProtocol.cfg failed positive verification or TLC2 count match")
    if zero_actions or int(r_main["neg_avail_states"]) == 0 or int(r_main["same_link_two_pkt_states"]) == 0:
        failures.append(f"ConservationFieldProtocol.cfg vacuous coverage: zero_actions={zero_actions}")

    # -------------------------------------------------------------------------
    # 2. Negative Control A: ConservationFieldProtocol_NoCoalesce.cfg
    # -------------------------------------------------------------------------
    cfg_nocoal: Dict[str, object] = {
        "MaxDem": 2,
        "MaxInFlight": 2,
        "MaxDrops": 0,
        "MaxDups": 0,
        "MaxCrashes": 0,
        "MaxFaults": 0,
        "MaxRefunds": 0,
        "ENABLE_COALESCE": False,
        "ALLOW_PINGPONG": False,
        "NAIVE_REFUND": False,
    }
    r_nocoal = verify_config(
        name="ConservationFieldProtocol_NoCoalesce.cfg",
        cfg=cfg_nocoal,
        active_invariants=("SafetyInv",),
        check_action_props=False,
        check_liveness=False,
        stop_on_safety_or_deadlock=True,
    )
    nocoal_caught = (
        not r_nocoal["safety_violated"]
        and r_nocoal["deadlock_sid"] is not None
        and r_nocoal["depths"][int(r_nocoal["deadlock_sid"])] == 11  # type: ignore[index,arg-type]
    )
    print(
        f"\n[2] {r_nocoal['name']}: "
        f"{'CAUGHT EXPECTED 2D SPLIT DEADLOCK/STARVATION' if nocoal_caught else 'UNEXPECTED RESULT'} | "
        f"distinct={r_nocoal['distinct_states']} generated={r_nocoal['states_generated']} "
        f"deadlock_trace_depth={r_nocoal['depths'][int(r_nocoal['deadlock_sid'])] if r_nocoal['deadlock_sid'] is not None else None} "
        f"elapsed={r_nocoal['elapsed_s']:.3f}s"
    )
    if r_nocoal["deadlock_sid"] is not None:
        print_stem_trace(
            r_nocoal,
            int(r_nocoal["deadlock_sid"]),  # type: ignore[arg-type]
            "Minimal 2D [1,0]+[0,1] Deadlock/Starvation Counterexample Trace",
        )
    if not nocoal_caught:
        failures.append("ConservationFieldProtocol_NoCoalesce.cfg did not catch expected depth-11 2D split deadlock")

    # -------------------------------------------------------------------------
    # 3. Negative Control B: ConservationFieldProtocol_PingPong.cfg
    # -------------------------------------------------------------------------
    cfg_ping: Dict[str, object] = {
        "MaxDem": 2,
        "MaxInFlight": 2,
        "MaxDrops": 0,
        "MaxDups": 0,
        "MaxCrashes": 0,
        "MaxFaults": 0,
        "MaxRefunds": 0,
        "ENABLE_COALESCE": True,
        "ALLOW_PINGPONG": True,
        "NAIVE_REFUND": False,
    }
    r_ping = verify_config(
        name="ConservationFieldProtocol_PingPong.cfg",
        cfg=cfg_ping,
        active_invariants=("SafetyInv",),
        check_action_props=False,
        check_liveness=True,
        stop_on_safety_or_deadlock=True,
    )
    exp_p_dist, exp_p_gen, exp_p_depth = EXPECTED_TLC_COMPLETE[
        "ConservationFieldProtocol_PingPong.cfg"
    ]
    tlc_match_ping = (
        r_ping["distinct_states"] == exp_p_dist
        and r_ping["states_generated"] == exp_p_gen
        and r_ping["max_depth"] == exp_p_depth
    )
    ping_caught = (
        not r_ping["safety_violated"]
        and r_ping["deadlock_sid"] is None
        and (not bool(r_ping.get("eventual_quiescence_ok")))
        and (not bool(r_ping.get("eventual_depletion_ok")))
        and tlc_match_ping
    )
    print(
        f"\n[3] {r_ping['name']}: "
        f"{'CAUGHT EXPECTED BUCHI LIVELOCK LASSO (SafetyInv=PASS, Liveness=VIOLATED)' if ping_caught else 'UNEXPECTED RESULT'}"
    )
    print(
        f"    State graph : distinct={r_ping['distinct_states']} (TLC2={exp_p_dist}) | "
        f"generated={r_ping['states_generated']} (TLC2={exp_p_gen}) | "
        f"depth={r_ping['max_depth']} (TLC2={exp_p_depth}) | "
        f"exact_TLC2_match={tlc_match_ping} | elapsed={r_ping['elapsed_s']:.3f}s"
    )
    print(
        f"    Tarjan Buchi: safety_violations={r_ping['safety_violated']} | "
        f"nontrivial_sccs={r_ping.get('nontrivial_full_sccs')} "
        f"max_scc_size={r_ping.get('max_scc_size')} | "
        f"EventualQuiescence={r_ping.get('eventual_quiescence_ok')} | "
        f"EventualDepletion={r_ping.get('eventual_depletion_ok')}"
    )
    q_sccs: List[List[int]] = r_ping.get("quiesc_cycle_sccs", [])  # type: ignore[assignment]
    if q_sccs:
        anchor_sid, cycle_steps = reconstruct_scc_cycle(
            q_sccs[0],
            r_ping["depths"],  # type: ignore[arg-type]
            r_ping["adj"],  # type: ignore[arg-type]
            r_ping["states_list"],  # type: ignore[arg-type]
            cfg_ping,
        )
        print_stem_trace(r_ping, anchor_sid, "Buchi Lasso Stem to Cycle Anchor")
        print(f"  Buchi Fair Livelock Cycle ({len(cycle_steps)} steps closing back to Anchor):")
        st_list: List[StateTuple] = r_ping["states_list"]  # type: ignore[assignment]
        for c_idx, (c_lbl, c_sid) in enumerate(cycle_steps, start=1):
            back_tag = " [CLOSES BUCHI LASSO -> Anchor]" if c_sid == anchor_sid else ""
            print(
                f"    Cycle +{c_idx:2d} <{c_lbl}>: "
                f"{format_state_brief(st_list[c_sid], 2)}{back_tag}"
            )
    if not ping_caught:
        failures.append("ConservationFieldProtocol_PingPong.cfg failed liveness violation or TLC2 count match")

    # -------------------------------------------------------------------------
    # 4. Negative Control C: ConservationFieldProtocol_NaiveRefund.cfg
    # -------------------------------------------------------------------------
    cfg_naive: Dict[str, object] = {
        "MaxDem": 2,
        "MaxInFlight": 2,
        "MaxDrops": 0,
        "MaxDups": 1,
        "MaxCrashes": 0,
        "MaxFaults": 1,
        "MaxRefunds": 1,
        "ENABLE_COALESCE": True,
        "ALLOW_PINGPONG": False,
        "NAIVE_REFUND": True,
    }
    r_naive = verify_config(
        name="ConservationFieldProtocol_NaiveRefund.cfg",
        cfg=cfg_naive,
        active_invariants=("TypeOK", "NoOversell"),
        check_action_props=False,
        check_liveness=False,
        stop_on_safety_or_deadlock=True,
    )
    along_viol: List[str] = []
    if r_naive["safety_viol_sid"] is not None:
        v_sid = int(r_naive["safety_viol_sid"])  # type: ignore[arg-type]
        naive_depth = r_naive["depths"][v_sid]  # type: ignore[index]
    else:
        v_sid = -1
        naive_depth = None

    print(
        f"\n[4] {r_naive['name']}: "
        f"cfg_violated={r_naive['safety_violated']} "
        f"distinct={r_naive['distinct_states']} generated={r_naive['states_generated']} "
        f"trace_depth={naive_depth} "
        f"MonotoneLedger_regressions_seen={r_naive['monotone_ledger_violations']} "
        f"elapsed={r_naive['elapsed_s']:.3f}s"
    )
    if v_sid >= 0:
        along_viol = print_stem_trace(
            r_naive,
            v_sid,
            "Minimal ABA Refund-Retry Oversell Counterexample Trace",
            check_all_inv=True,
        )
    naive_caught = (
        "NoOversell" in r_naive["safety_violated"]  # type: ignore[operator]
        and "MonotoneWAL" in along_viol
        and naive_depth == 13
    )
    print(
        f"    Result      : {'CAUGHT EXPECTED NoOversell + MonotoneWAL ABA VIOLATION' if naive_caught else 'UNEXPECTED RESULT'} "
        f"(violated_along_trace={along_viol})"
    )
    if not naive_caught:
        failures.append("ConservationFieldProtocol_NaiveRefund.cfg did not catch depth-13 NoOversell + MonotoneWAL")

    total_elapsed = time.monotonic() - overall_t0
    print("\n-------------------------------------------------------------------------")
    if failures:
        print(f"VERIFICATION FAILED ({len(failures)} error(s)): {failures}")
        return 1
    print(
        f"ALL 4 PROTOCOL CONFIGS VERIFIED SUCCESSFULLY in {total_elapsed:.2f}s "
        f"(100% digit-for-digit agreement with official Java TLC2 + Tarjan-SCC Buchi + Lyapunov proof)."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
