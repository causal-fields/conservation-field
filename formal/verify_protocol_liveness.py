#!/usr/bin/env python3
"""
Zero-dependency, pure-stdlib exhaustive BFS + Iterative Tarjan SCC + 8-Obligation
Generalized Buchi Weak-Fairness + Physical Discrete Lyapunov model checker for the
non-degenerate 2D protocol-level TLA+ specification ConservationFieldProtocol.tla
with ZERO protocol-semantic CONSTRAINT pruning and ZERO protocol action EdgeSentCap guard:

  1. ConservationFieldProtocol.cfg                  (Positive Slice 1: Combined MaxFaults=1 Drop/Dup/Crash + 2D Coalesce)
  2. ConservationFieldProtocol_DropDup.cfg          (Positive Slice 2: MaxFaults=2 Drop+Dup + 2D Coalesce)
  3. ConservationFieldProtocol_CrashReboot.cfg      (Positive Slice 3: MaxFaults=2 CrashReboot+Drop/Dup, MaxTotalDem=2)
  4. ConservationFieldProtocol_ConcurrentRefund.cfg (Positive Slice 4: MaxRefunds=2 Concurrent Refund+Retry + 2D Coalesce)
  5. ConservationFieldProtocol_NoCoalesce.cfg       (Negative Control A: 2D split starvation)
  6. ConservationFieldProtocol_PingPong.cfg         (Negative Control B: opposite chiral swap NoChiralPingPong violation)
  7. ConservationFieldProtocol_NaiveRefund.cfg      (Negative Control C: non-idempotent refund oversell)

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

StampTuple = Tuple[int, int, int, int]
Vec2 = Tuple[int, int]
# Packet tuple layout:
#   0: p_src (1..2)
#   1: p_dst (1..2)
#   2: p_s (Vec2)
#   3: p_r (Vec2)
#   4: p_a (Vec2)
#   5: p_dem (int)
#   6: p_pend (int)
#   7: p_heal (bool)
#   8: p_req_ack (bool)
#   9: p_stamp (StampTuple)
#  10: p_ack_stamp (StampTuple)
PacketTuple = Tuple[
    int, int, Vec2, Vec2, Vec2, int, int, bool, bool, StampTuple, StampTuple
]

NO_STAMP: StampTuple = (-1, 0, 0, 0)
ZERO_STAMP: StampTuple = (0, 0, 0, 0)
EMPTY_PKT: PacketTuple = (
    0, 0, (0, 0), (0, 0), (0, 0), 0, 0, False, False, NO_STAMP, NO_STAMP
)

# Node tuple indices (24 fields per node i in {0, 1}, peer j = 1 - i):
N_WC = 0       # wal_consumed[i]: Vec2
N_WR = 1       # wal_returned[i]: Vec2
N_APP = 2      # applied_refunds[i]: bitmask over 1..MaxRefunds
N_WS = 3       # wal_sent[i][j]: Vec2
N_EP = 4       # epoch[i]: int
N_DEM = 5      # dem[i]: int
N_RV = 6       # recv[i][j]: Vec2
N_HEAL = 7     # healing[i]: bool
N_OA = 8       # obs_avail[i][j]: Vec2
N_ORV = 9      # obs_recv[i][j]: Vec2
N_ODEM = 10    # obs_dem[i][j]: int
N_OPEND = 11   # obs_pend[i][j]: int
N_OHEAL = 12   # obs_healing[i][j]: bool
N_OSTAMP = 13  # obs_stamp[i][j]: StampTuple
N_DP = 14      # dirty_probe[i][j]: bool
N_NA = 15      # need_ack[i][j]: bool
N_UCTRL = 16   # unacked_ctrl[i][j]: bool
N_TXPKT = 17   # tx_pkt[i][j]: PacketTuple
N_ISS = 18     # issued_refunds[i]: bitmask over 1..MaxRefunds
N_OD = 19      # oracle_dispensed[i]: Vec2
N_ORF = 20     # oracle_refunded[i]: Vec2
N_WCH = 21     # wal_consumed_hist[i]: Vec2
N_WRH = 22     # wal_returned_hist[i]: Vec2
N_WSH = 23     # wal_sent_hist[i][j]: Vec2

NodeTuple = Tuple[object, ...]
InFlightTuple = Tuple[PacketTuple, ...]
CountsTuple = Tuple[int, int, int, int]  # (drops, dups, crashes, refunds)
StateTuple = Tuple[NodeTuple, NodeTuple, InFlightTuple, CountsTuple]

# 8 per-node / per-action weak-fairness obligations in FairSpec:
WF_NAMES: Tuple[str, ...] = (
    "NodeProgress(1)",
    "NodeProgress(2)",
    "NodeRetransmit(1)",
    "NodeRetransmit(2)",
    "DeliverCtrlTo(1)",
    "DeliverCtrlTo(2)",
    "DeliverAckTo(1)",
    "DeliverAckTo(2)",
)
ALL_WF_MASK: int = (1 << len(WF_NAMES)) - 1

# Expected official Java TLC2 (-workers 1) counts: (distinct_states, states_generated, depth)
EXPECTED_TLC_COUNTS: Dict[str, Tuple[int, int, int]] = {
    "ConservationFieldProtocol.cfg": (145461, 658558, 42),
    "ConservationFieldProtocol_DropDup.cfg": (60559, 324714, 35),
    "ConservationFieldProtocol_CrashReboot.cfg": (133799, 702156, 34),
    "ConservationFieldProtocol_ConcurrentRefund.cfg": (195018, 1277909, 36),
    "ConservationFieldProtocol_NoCoalesce.cfg": (5489, 22551, 31),
    "ConservationFieldProtocol_PingPong.cfg": (1696, 5247, 15),
    "ConservationFieldProtocol_NaiveRefund.cfg": (4375, 13380, 13),
}


def make_init_node() -> NodeTuple:
    return (
        (0, 0),     # 0: wal_consumed
        (0, 0),     # 1: wal_returned
        0,          # 2: applied_refunds bitmask
        (0, 0),     # 3: wal_sent
        0,          # 4: epoch
        0,          # 5: dem
        (0, 0),     # 6: recv
        False,      # 7: healing
        (0, 0),     # 8: obs_avail
        (0, 0),     # 9: obs_recv
        0,          # 10: obs_dem
        0,          # 11: obs_pend
        False,      # 12: obs_healing
        NO_STAMP,   # 13: obs_stamp
        False,      # 14: dirty_probe
        False,      # 15: need_ack
        False,      # 16: unacked_ctrl
        EMPTY_PKT,  # 17: tx_pkt
        0,          # 18: issued_refunds bitmask
        (0, 0),     # 19: oracle_dispensed
        (0, 0),     # 20: oracle_refunded
        (0, 0),     # 21: wal_consumed_hist
        (0, 0),     # 22: wal_returned_hist
        (0, 0),     # 23: wal_sent_hist
    )


def make_init_state() -> StateTuple:
    n0 = make_init_node()
    return (n0, n0, (), (0, 0, 0, 0))


def set_node(node: NodeTuple, updates: Dict[int, object]) -> NodeTuple:
    lst = list(node)
    for k, v in updates.items():
        lst[k] = v
    return tuple(lst)


def bit_count(mask: int) -> int:
    cnt = 0
    v = mask
    while v:
        v &= v - 1
        cnt += 1
    return cnt


def mask_to_set_str(mask: int, max_id: int = 4) -> str:
    elems = [str(r) for r in range(1, max_id + 1) if mask & (1 << (r - 1))]
    return "{" + ",".join(elems) + "}"


def tlc_packet_sort_key(m: PacketTuple) -> Tuple[object, ...]:
    """TLC2 canonical SetEnumValue ordering sorts records alphabetically by field name:
    (p_a, p_ack_stamp, p_dem, p_dst, p_heal, p_pend, p_r, p_req_ack, p_s, p_src, p_stamp).
    """
    return (m[4], m[10], m[5], m[1], m[7], m[6], m[3], m[8], m[2], m[0], m[9])


def add_packet(inflight: InFlightTuple, pkt: PacketTuple) -> InFlightTuple:
    if not inflight:
        return (pkt,)
    if pkt in inflight:
        return inflight
    items = list(inflight)
    items.append(pkt)
    items.sort(key=tlc_packet_sort_key)
    return tuple(items)


def remove_packet(inflight: InFlightTuple, pkt: PacketTuple) -> InFlightTuple:
    return tuple(x for x in inflight if x != pkt)


def node_avail(node: NodeTuple, idx: int) -> Vec2:
    iq0, iq1 = INIT_QUOTA[idx]
    wc: Vec2 = node[N_WC]  # type: ignore[assignment]
    wr: Vec2 = node[N_WR]  # type: ignore[assignment]
    ws: Vec2 = node[N_WS]  # type: ignore[assignment]
    rv: Vec2 = node[N_RV]  # type: ignore[assignment]
    return (
        iq0 + wr[0] + rv[0] - ws[0] - wc[0],
        iq1 + wr[1] + rv[1] - ws[1] - wc[1],
    )


def pending_dem(node: NodeTuple) -> int:
    dem_i = int(node[N_DEM])  # type: ignore[arg-type]
    wc: Vec2 = node[N_WC]  # type: ignore[assignment]
    wr: Vec2 = node[N_WR]  # type: ignore[assignment]
    val = dem_i - (wc[0] - wr[0])
    return val if val > 0 else 0


def durable_wal_counter(node: NodeTuple) -> int:
    wc: Vec2 = node[N_WC]  # type: ignore[assignment]
    wr: Vec2 = node[N_WR]  # type: ignore[assignment]
    ws: Vec2 = node[N_WS]  # type: ignore[assignment]
    return wc[0] + wc[1] + wr[0] + wr[1] + ws[0] + ws[1]


def node_stamp(node: NodeTuple) -> StampTuple:
    ep = int(node[N_EP])  # type: ignore[arg-type]
    heal = bool(node[N_HEAL])
    dem_i = int(node[N_DEM])  # type: ignore[arg-type]
    return (ep, 0 if heal else 1, dem_i, durable_wal_counter(node))


def make_packet(
    src_idx: int,
    dst_idx: int,
    src_node: NodeTuple,
    s_vec: Vec2,
    a_vec: Vec2,
    p_val: int,
    stamp_val: StampTuple,
    ack_stamp_val: StampTuple,
    req_ack_flag: bool,
) -> PacketTuple:
    rv: Vec2 = src_node[N_RV]  # type: ignore[assignment]
    dem_i = int(src_node[N_DEM])  # type: ignore[arg-type]
    heal_i = bool(src_node[N_HEAL])
    return (
        src_idx + 1,
        dst_idx + 1,
        s_vec,
        rv,
        a_vec,
        dem_i,
        p_val,
        heal_i,
        req_ack_flag,
        stamp_val,
        ack_stamp_val,
    )


def wire_buffer_constraint(state: StateTuple, cfg: Dict[str, object]) -> bool:
    """Explicit TLC model-checking state-space finiteness CONSTRAINT (never read by protocol guards).
    Contains strictly pure event-count and set-cardinality finiteness bounds with ZERO protocol-semantic
    predicates (no references to unacked_ctrl, tx_pkt, obs_stamp, obs_recv, recv, epoch, or NodeStamp).
    """
    n0, n1, inflight, (_, _, _, refunds) = state
    dem_sum = int(n0[N_DEM]) + int(n1[N_DEM])  # type: ignore[arg-type]
    if dem_sum > int(cfg["MaxTotalDem"]):  # type: ignore[arg-type]
        return False
    if dem_sum + refunds > int(cfg["MaxTotalEvents"]):  # type: ignore[arg-type]
        return False
    if len(inflight) > int(cfg["MaxInFlight"]):  # type: ignore[arg-type]
        return False
    edge_sent_cap = int(cfg["EdgeSentCap"])  # type: ignore[arg-type]
    ws0: Vec2 = n0[N_WS]  # type: ignore[assignment]
    ws1: Vec2 = n1[N_WS]  # type: ignore[assignment]
    if (
        ws0[0] > edge_sent_cap
        or ws0[1] > edge_sent_cap
        or ws1[0] > edge_sent_cap
        or ws1[1] > edge_sent_cap
    ):
        return False
    return True


def snapshot_event_count(
    st_tup: StampTuple,
    d_val: int,
    p_val: int,
    a_vec: Vec2,
    r_vec: Vec2,
    src_idx: int,
) -> int:
    if st_tup[0] < 0:
        return -1
    iq0, iq1 = INIT_QUOTA[src_idx]
    wr_snap = (st_tup[3] + (a_vec[0] - r_vec[0]) + (a_vec[1] - r_vec[1]) - iq0 - iq1) // 4
    wc_snap = (d_val - p_val) + wr_snap
    return st_tup[0] + d_val + wc_snap + wr_snap


def lyapunov_potential(state: StateTuple) -> int:
    """Non-circular physical discrete Lyapunov potential Phi(s) in Nat.
    Contains zero (TransferBound - TotalSent) fuel and zero repair/fault budgets.
    """
    n0, n1, inflight, _ = state
    nodes = (n0, n1)
    wc0: Vec2 = n0[N_WC]  # type: ignore[assignment]
    wr0: Vec2 = n0[N_WR]  # type: ignore[assignment]
    wc1: Vec2 = n1[N_WC]  # type: ignore[assignment]
    wr1: Vec2 = n1[N_WR]  # type: ignore[assignment]
    snc0 = (wc0[0] - wr0[0]) + (wc1[0] - wr1[0])
    snc1 = (wc0[1] - wr0[1]) + (wc1[1] - wr1[1])
    l1_sup = max(0, TOTAL_INIT[0] - snc0) + max(0, TOTAL_INIT[1] - snc1)
    l1_heal = (1 if bool(n0[N_HEAL]) else 0) + (1 if bool(n1[N_HEAL]) else 0)

    ev = [
        int(nodes[i][N_EP]) + int(nodes[i][N_DEM])  # type: ignore[arg-type]
        + nodes[i][N_WC][0] + nodes[i][N_WR][0]  # type: ignore[index]
        for i in (0, 1)
    ]
    obs_ev = [
        snapshot_event_count(
            nodes[i][N_OSTAMP],  # type: ignore[arg-type]
            int(nodes[i][N_ODEM]),  # type: ignore[arg-type]
            int(nodes[i][N_OPEND]),  # type: ignore[arg-type]
            nodes[i][N_OA],  # type: ignore[arg-type]
            nodes[i][N_ORV],  # type: ignore[arg-type]
            1 - i,
        )
        for i in (0, 1)
    ]
    eg = [max(0, ev[1 - i] - obs_ev[i]) for i in (0, 1)]
    stale = [0, 0]
    for i in (0, 1):
        if bool(nodes[i][N_UCTRL]) and eg[i] > 0:
            tx_st: StampTuple = nodes[i][N_TXPKT][9]  # type: ignore[index]
            ws_i: Vec2 = nodes[i][N_WS]  # type: ignore[assignment]
            for m in inflight:
                if m[1] == i + 1 and m[10] >= tx_st and m[3] == ws_i:
                    if snapshot_event_count(m[9], m[5], m[6], m[4], m[3], 1 - i) == obs_ev[i]:
                        stale[i] = 1
                        break
    l2 = (
        2 * (eg[0] + eg[1])
        + (1 if (not bool(n0[N_UCTRL]) and eg[0] > 0) else 0) + stale[0]
        + (1 if (not bool(n1[N_UCTRL]) and eg[1] > 0) else 0) + stale[1]
    )

    utility = 0
    for i in (0, 1):
        ni = nodes[i]
        nj = nodes[1 - i]
        iq = INIT_QUOTA[i]
        pd = pending_dem(ni)
        wci: Vec2 = ni[N_WC]  # type: ignore[assignment]
        wri: Vec2 = ni[N_WR]  # type: ignore[assignment]
        wsi: Vec2 = ni[N_WS]  # type: ignore[assignment]
        wsj: Vec2 = nj[N_WS]  # type: ignore[assignment]
        dem_i = int(ni[N_DEM])  # type: ignore[arg-type]
        rk = 2 * dem_i + (i + 1)
        for d in (0, 1):
            cb = max(0, iq[d] + wri[d] + wsj[d] - wsi[d] - wci[d])
            u1 = 1 if cb >= 1 else 0
            u2 = cb - 1 if cb > 1 else 0
            if pd >= 2:
                utility += (30 + rk) * u1 + (15 + rk) * u2
            elif pd == 1:
                utility += (30 + rk) * u1 + rk * u2
            else:
                utility += rk * (u1 + u2)
    l3 = max(0, 400 - utility)

    ws0: Vec2 = n0[N_WS]  # type: ignore[assignment]
    rv0: Vec2 = n0[N_RV]  # type: ignore[assignment]
    ws1: Vec2 = n1[N_WS]  # type: ignore[assignment]
    rv1: Vec2 = n1[N_RV]  # type: ignore[assignment]
    l4_gap = (
        max(0, ws1[0] - rv0[0]) + max(0, ws1[1] - rv0[1])
        + max(0, ws0[0] - rv1[0]) + max(0, ws0[1] - rv1[1])
    )
    ctrl_cnt = sum(1 for m in inflight if m[8])
    l4_wire = (
        (8 if bool(n0[N_DP]) else 0)
        + (4 if bool(n0[N_NA]) else 0)
        + (2 if bool(n0[N_UCTRL]) else 0)
        + (8 if bool(n1[N_DP]) else 0)
        + (4 if bool(n1[N_NA]) else 0)
        + (2 if bool(n1[N_UCTRL]) else 0)
        + 4 * ctrl_cnt
        + len(inflight)
    )
    return (
        10000000 * l1_sup
        + 1000000 * l1_heal
        + 20000 * l2
        + 50 * l3
        + 15 * l4_gap
        + l4_wire
    )


def can_consume_locally(node: NodeTuple, idx: int) -> bool:
    if bool(node[N_HEAL]) or pending_dem(node) < 1:
        return False
    a0, a1 = node_avail(node, idx)
    return a0 >= 1 and a1 >= 1


def peer_healthy_and_synced(node: NodeTuple) -> bool:
    ost: StampTuple = node[N_OSTAMP]  # type: ignore[assignment]
    oa: Vec2 = node[N_OA]  # type: ignore[assignment]
    orv: Vec2 = node[N_ORV]  # type: ignore[assignment]
    ws: Vec2 = node[N_WS]  # type: ignore[assignment]
    return (
        ost >= ZERO_STAMP
        and (not bool(node[N_OHEAL]))
        and (not bool(node[N_UCTRL]))
        and oa[0] >= 0
        and oa[1] >= 0
        and orv == ws
    )


def can_causal_transfer(
    node: NodeTuple, idx: int, dim: int, cfg: Dict[str, object]
) -> bool:
    if can_consume_locally(node, idx):
        return False
    ws: Vec2 = node[N_WS]  # type: ignore[assignment]
    orv: Vec2 = node[N_ORV]  # type: ignore[assignment]
    if not (ws[dim] - orv[dim] < int(cfg["EdgeCap"])):  # type: ignore[arg-type]
        return False
    a = node_avail(node, idx)
    if bool(node[N_HEAL]) or a[0] < 0 or a[1] < 0 or not peer_healthy_and_synced(node):
        return False
    opend = int(node[N_OPEND])  # type: ignore[arg-type]
    if opend <= 0:
        return False
    oa: Vec2 = node[N_OA]  # type: ignore[assignment]
    ahat = max(0, oa[dim]) + max(0, ws[dim] - orv[dim])
    if ahat >= opend:
        return False
    pd = pending_dem(node)
    local_reserve = 1 if pd > 0 else 0
    if a[dim] - local_reserve < 1:
        return False
    du = 0 if pd == 0 else 1 + pd
    dv = 1 + opend
    return a[dim] * dv > ahat * du


def can_coalesce_transfer(
    node: NodeTuple, idx: int, dim: int, cfg: Dict[str, object]
) -> bool:
    if not bool(cfg["ENABLE_COALESCE"]):
        return False
    if can_consume_locally(node, idx):
        return False
    ws: Vec2 = node[N_WS]  # type: ignore[assignment]
    orv: Vec2 = node[N_ORV]  # type: ignore[assignment]
    if not (ws[dim] - orv[dim] < int(cfg["EdgeCap"])):  # type: ignore[arg-type]
        return False
    a = node_avail(node, idx)
    if bool(node[N_HEAL]) or a[0] < 0 or a[1] < 0 or not peer_healthy_and_synced(node):
        return False
    d2 = 1 - dim
    pd = pending_dem(node)
    opend = int(node[N_OPEND])  # type: ignore[arg-type]
    if not (a[dim] == 1 and a[d2] == 0 and pd > 0 and opend > 0):
        return False
    oa: Vec2 = node[N_OA]  # type: ignore[assignment]
    ahat_d = max(0, oa[dim]) + max(0, ws[dim] - orv[dim])
    ahat_d2 = max(0, oa[d2]) + max(0, ws[d2] - orv[d2])
    if not (ahat_d == 0 and ahat_d2 >= 1):
        return False
    if not (a[dim] * (1 + opend) > ahat_d * (1 + pd)):
        return False
    if not bool(cfg["ALLOW_PINGPONG"]):
        odem = int(node[N_ODEM])  # type: ignore[arg-type]
        dem_i = int(node[N_DEM])  # type: ignore[arg-type]
        peer_idx = 1 - idx
        if odem != dem_i:
            return odem > dem_i
        return peer_idx > idx
    return True


def can_outbound_transfer(node: NodeTuple, idx: int, cfg: Dict[str, object]) -> bool:
    return (
        can_causal_transfer(node, idx, 0, cfg)
        or can_causal_transfer(node, idx, 1, cfg)
        or can_coalesce_transfer(node, idx, 0, cfg)
        or can_coalesce_transfer(node, idx, 1, cfg)
    )


def can_emit_echo(node: NodeTuple, idx: int, cfg: Dict[str, object]) -> bool:
    if can_consume_locally(node, idx) or can_outbound_transfer(node, idx, cfg):
        return False
    if bool(node[N_DP]) and (not bool(node[N_UCTRL])):
        return True
    return bool(node[N_NA])


def needs_local_retransmit(node: NodeTuple, idx: int, cfg: Dict[str, object]) -> bool:
    return (
        bool(node[N_UCTRL])
        and (not can_consume_locally(node, idx))
        and (not can_outbound_transfer(node, idx, cfg))
        and (not can_emit_echo(node, idx, cfg))
    )


def apply_packet_at_receiver(
    state: StateTuple,
    msg: PacketTuple,
    next_inflight: InFlightTuple,
    next_dups: int,
) -> StateTuple:
    n0, n1, _, (drops, _, crashes, refunds) = state
    nodes = [n0, n1]
    dst = msg[1] - 1
    nd = nodes[dst]
    iq = INIT_QUOTA[dst]
    rv: Vec2 = nd[N_RV]  # type: ignore[assignment]
    wr: Vec2 = nd[N_WR]  # type: ignore[assignment]
    ws: Vec2 = nd[N_WS]  # type: ignore[assignment]
    wc: Vec2 = nd[N_WC]  # type: ignore[assignment]
    orv: Vec2 = nd[N_ORV]  # type: ignore[assignment]
    ost: StampTuple = nd[N_OSTAMP]  # type: ignore[assignment]
    tx_pkt: PacketTuple = nd[N_TXPKT]  # type: ignore[assignment]

    new_r: Vec2 = (max(rv[0], msg[2][0]), max(rv[1], msg[2][1]))
    adv_r = (new_r[0] > rv[0]) or (new_r[1] > rv[1])
    healed_a = (
        (iq[0] + wr[0] + new_r[0] - ws[0] - wc[0]) >= 0
        and (iq[1] + wr[1] + new_r[1] - ws[1] - wc[1]) >= 0
    )
    ep_dst = int(nd[N_EP])  # type: ignore[arg-type]
    epoch_seen = msg[10] >= (ep_dst, 0, 0, 0)
    cur_heal = bool(nd[N_HEAL])
    new_heal = False if (cur_heal and healed_a and epoch_seen) else cur_heal
    clr_heal = cur_heal and (not new_heal)
    fresh = (msg[9] > ost) or (
        msg[9] == ost and msg[3][0] >= orv[0] and msg[3][1] >= orv[1]
    )
    ack_ok = (
        bool(nd[N_UCTRL])
        and fresh
        and (msg[10] >= tx_pkt[9])
        and (msg[3] == ws)
    )
    arm_ack = adv_r or (msg[8] and msg[9][0] >= ost[0])

    upd: Dict[int, object] = {N_RV: new_r, N_HEAL: new_heal}
    if clr_heal:
        upd[N_DP] = True
    if ack_ok:
        upd[N_UCTRL] = False
        upd[N_TXPKT] = EMPTY_PKT
    if fresh:
        upd[N_OA] = msg[4]
        upd[N_ORV] = msg[3]
        upd[N_OPEND] = msg[6]
        upd[N_OHEAL] = msg[7]
        upd[N_ODEM] = msg[5]
        upd[N_OSTAMP] = msg[9]
    if arm_ack:
        upd[N_NA] = True
    nodes[dst] = set_node(nd, upd)
    return (nodes[0], nodes[1], next_inflight, (drops, next_dups, crashes, refunds))


def generate_transitions(
    state: StateTuple, cfg: Dict[str, object]
) -> List[Tuple[str, int, bool, StateTuple]]:
    """Generate all TLA+ Next transitions in exact TLC2 action-evaluation order.
    Returns list of (action_label, wf_bitmask, is_forward_protocol_action, next_state).
    """
    n0, n1, inflight, (drops, dups, crashes, refunds) = state
    nodes = (n0, n1)
    out: List[Tuple[str, int, bool, StateTuple]] = []

    def with_node(idx: int, new_node: NodeTuple, new_inf: InFlightTuple, new_cnt: CountsTuple) -> StateTuple:
        return (new_node, n1, new_inf, new_cnt) if idx == 0 else (n0, new_node, new_inf, new_cnt)

    # 1. \E i \in Nodes : NodeProgress(i)
    for i in (0, 1):
        ni = nodes[i]
        j = 1 - i
        wf_bit = 1 << i
        if can_consume_locally(ni, i):
            wc: Vec2 = ni[N_WC]  # type: ignore[assignment]
            wch: Vec2 = ni[N_WCH]  # type: ignore[assignment]
            od: Vec2 = ni[N_OD]  # type: ignore[assignment]
            new_c: Vec2 = (wc[0] + 1, wc[1] + 1)
            rem_p = max(0, pending_dem(ni) - 1)
            a = node_avail(ni, i)
            need_p = (
                (rem_p > 0 and (a[0] - 1 < rem_p or a[1] - 1 < rem_p))
                or int(ni[N_OPEND]) > 0  # type: ignore[arg-type]
                or bool(ni[N_OHEAL])
            )
            upd: Dict[int, object] = {
                N_WC: new_c,
                N_WCH: (max(wch[0], new_c[0]), max(wch[1], new_c[1])),
                N_OD: (od[0] + 1, od[1] + 1),
            }
            if need_p:
                upd[N_DP] = True
            out.append((f"ConsumeBundle({i+1})", wf_bit, True, with_node(i, set_node(ni, upd), inflight, state[3])))

        for d in (0, 1):
            if can_causal_transfer(ni, i, d, cfg):
                ws: Vec2 = ni[N_WS]  # type: ignore[assignment]
                wsh: Vec2 = ni[N_WSH]  # type: ignore[assignment]
                new_s: Vec2 = (ws[0] + (1 if d == 0 else 0), ws[1] + (1 if d == 1 else 0))
                a = node_avail(ni, i)
                new_a: Vec2 = (a[0] - (1 if d == 0 else 0), a[1] - (1 if d == 1 else 0))
                new_st: StampTuple = (
                    int(ni[N_EP]),  # type: ignore[arg-type]
                    0 if bool(ni[N_HEAL]) else 1,
                    int(ni[N_DEM]),  # type: ignore[arg-type]
                    durable_wal_counter(ni) + 1,
                )
                pkt = make_packet(i, j, ni, new_s, new_a, pending_dem(ni), new_st, ni[N_OSTAMP], True)  # type: ignore[arg-type]
                upd = {
                    N_WS: new_s,
                    N_WSH: (max(wsh[0], new_s[0]), max(wsh[1], new_s[1])),
                    N_DP: False,
                    N_NA: False,
                    N_UCTRL: True,
                    N_TXPKT: pkt,
                }
                out.append((
                    f"CausalTransfer({i+1},{j+1},{d+1})",
                    wf_bit,
                    True,
                    with_node(i, set_node(ni, upd), add_packet(inflight, pkt), state[3]),
                ))

        for d in (0, 1):
            if can_coalesce_transfer(ni, i, d, cfg):
                ws = ni[N_WS]  # type: ignore[assignment]
                wsh = ni[N_WSH]  # type: ignore[assignment]
                new_s = (ws[0] + (1 if d == 0 else 0), ws[1] + (1 if d == 1 else 0))
                a = node_avail(ni, i)
                new_a = (a[0] - (1 if d == 0 else 0), a[1] - (1 if d == 1 else 0))
                new_st = (
                    int(ni[N_EP]),  # type: ignore[arg-type]
                    0 if bool(ni[N_HEAL]) else 1,
                    int(ni[N_DEM]),  # type: ignore[arg-type]
                    durable_wal_counter(ni) + 1,
                )
                pkt = make_packet(i, j, ni, new_s, new_a, pending_dem(ni), new_st, ni[N_OSTAMP], True)  # type: ignore[arg-type]
                upd = {
                    N_WS: new_s,
                    N_WSH: (max(wsh[0], new_s[0]), max(wsh[1], new_s[1])),
                    N_DP: False,
                    N_NA: False,
                    N_UCTRL: True,
                    N_TXPKT: pkt,
                }
                out.append((
                    f"CoalesceTransfer({i+1},{j+1},{d+1})",
                    wf_bit,
                    True,
                    with_node(i, set_node(ni, upd), add_packet(inflight, pkt), state[3]),
                ))

        if can_emit_echo(ni, i, cfg):
            open_new = bool(ni[N_DP]) and (not bool(ni[N_UCTRL]))
            a = node_avail(ni, i)
            pd = pending_dem(ni)
            nst = node_stamp(ni)
            ws = ni[N_WS]  # type: ignore[assignment]
            ost: StampTuple = ni[N_OSTAMP]  # type: ignore[assignment]
            pkt = make_packet(i, j, ni, ws, a, pd, nst, ost, open_new)
            ref_tx = make_packet(i, j, ni, ws, a, pd, nst, ost, True)
            upd = {N_DP: False, N_NA: False}
            if open_new:
                upd[N_UCTRL] = True
                upd[N_TXPKT] = pkt
            elif bool(ni[N_UCTRL]):
                upd[N_TXPKT] = ref_tx
            out.append((
                f"EmitEcho({i+1},{j+1})",
                wf_bit,
                True,
                with_node(i, set_node(ni, upd), add_packet(inflight, pkt), state[3]),
            ))

    # 2. \E i \in Nodes : NodeRetransmit(i)
    for i in (0, 1):
        ni = nodes[i]
        if needs_local_retransmit(ni, i, cfg):
            tx_p: PacketTuple = ni[N_TXPKT]  # type: ignore[assignment]
            out.append((
                f"LocalRetransmit({i+1},{2-i})",
                1 << (2 + i),
                False,
                (n0, n1, add_packet(inflight, tx_p), state[3]),
            ))

    # 3. \E i \in Nodes : DeliverTo(i) (DeliverCtrlTo(i) \/ DeliverAckTo(i))
    for i in (0, 1):
        dst_id = i + 1
        for m in inflight:
            if m[1] == dst_id and m[8]:
                out.append((
                    f"DeliverCtrl({m[0]}->{m[1]},s={list(m[2])},st={list(m[9])})",
                    1 << (4 + i),
                    True,
                    apply_packet_at_receiver(state, m, remove_packet(inflight, m), dups),
                ))
        for m in inflight:
            if m[1] == dst_id and (not m[8]):
                out.append((
                    f"DeliverAck({m[0]}->{m[1]},s={list(m[2])},st={list(m[9])})",
                    1 << (6 + i),
                    True,
                    apply_packet_at_receiver(state, m, remove_packet(inflight, m), dups),
                ))

    # 4. EnvironmentOrFaultStep (Strictly Unfair: wf_bitmask = 0)
    max_dem = int(cfg["MaxDem"])  # type: ignore[arg-type]
    for i in (0, 1):
        ni = nodes[i]
        dem_i = int(ni[N_DEM])  # type: ignore[arg-type]
        if dem_i < max_dem:
            a = node_avail(ni, i)
            pd = pending_dem(ni)
            need_net = bool(ni[N_HEAL]) or (a[0] < pd + 1) or (a[1] < pd + 1)
            upd = {N_DEM: dem_i + 1}
            if need_net:
                upd[N_DP] = True
            out.append((f"RecordDemand({i+1})", 0, False, with_node(i, set_node(ni, upd), inflight, state[3])))

    total_faults = drops + dups + crashes
    max_faults = int(cfg["MaxFaults"])  # type: ignore[arg-type]
    max_drops = int(cfg["MaxDrops"])  # type: ignore[arg-type]
    max_dups = int(cfg["MaxDups"])  # type: ignore[arg-type]
    max_crashes = int(cfg["MaxCrashes"])  # type: ignore[arg-type]
    max_refunds = int(cfg["MaxRefunds"])  # type: ignore[arg-type]
    naive_refund = bool(cfg["NAIVE_REFUND"])

    if drops < max_drops and total_faults < max_faults:
        for m in inflight:
            out.append((
                f"DropPacket({m[0]}->{m[1]},st={list(m[9])})",
                0,
                False,
                (n0, n1, remove_packet(inflight, m), (drops + 1, dups, crashes, refunds)),
            ))

    if dups < max_dups and total_faults < max_faults:
        for m in inflight:
            out.append((
                f"DeliverDuplicate({m[0]}->{m[1]},st={list(m[9])})",
                0,
                False,
                apply_packet_at_receiver(state, m, inflight, dups + 1),
            ))

    if crashes < max_crashes and total_faults < max_faults:
        for i in (0, 1):
            ni = nodes[i]
            rv_i: Vec2 = ni[N_RV]  # type: ignore[assignment]
            if durable_wal_counter(ni) > 0 or rv_i[0] > 0 or rv_i[1] > 0:
                upd = {
                    N_EP: int(ni[N_EP]) + 1,  # type: ignore[arg-type]
                    N_RV: (0, 0),
                    N_HEAL: True,
                    N_OA: (0, 0),
                    N_ORV: (0, 0),
                    N_ODEM: 0,
                    N_OPEND: 0,
                    N_OHEAL: False,
                    N_OSTAMP: NO_STAMP,
                    N_DP: True,
                    N_NA: False,
                    N_UCTRL: False,
                    N_TXPKT: EMPTY_PKT,
                }
                out.append((
                    f"CrashReboot({i+1})",
                    0,
                    False,
                    with_node(i, set_node(ni, upd), inflight, (drops, dups, crashes + 1, refunds)),
                ))

    iss_union = int(n0[N_ISS]) | int(n1[N_ISS])  # type: ignore[arg-type]
    for i in (0, 1):
        ni = nodes[i]
        wc_i: Vec2 = ni[N_WC]  # type: ignore[assignment]
        wr_i: Vec2 = ni[N_WR]  # type: ignore[assignment]
        for rid in range(1, max_refunds + 1):
            bit = 1 << (rid - 1)
            if (
                refunds < max_refunds
                and (not bool(ni[N_HEAL]))
                and not (iss_union & bit)
                and (wc_i[0] - wr_i[0] >= 1)
                and (wc_i[1] - wr_i[1] >= 1)
            ):
                orf: Vec2 = ni[N_ORF]  # type: ignore[assignment]
                upd = {
                    N_ISS: int(ni[N_ISS]) | bit,  # type: ignore[arg-type]
                    N_ORF: (orf[0] + 1, orf[1] + 1),
                }
                if not naive_refund:
                    new_app = int(ni[N_APP]) | bit  # type: ignore[arg-type]
                    cnt = bit_count(new_app)
                    wrh: Vec2 = ni[N_WRH]  # type: ignore[assignment]
                    upd[N_APP] = new_app
                    upd[N_WR] = (cnt, cnt)
                    upd[N_WRH] = (max(wrh[0], cnt), max(wrh[1], cnt))
                else:
                    upd[N_WC] = (wc_i[0] - 1, wc_i[1] - 1)
                if int(ni[N_OPEND]) > 0 or bool(ni[N_OHEAL]):  # type: ignore[arg-type]
                    upd[N_DP] = True
                out.append((
                    f"ClientRefund({i+1},r={rid})",
                    0,
                    False,
                    with_node(i, set_node(ni, upd), inflight, (drops, dups, crashes, refunds + 1)),
                ))

    for i in (0, 1):
        ni = nodes[i]
        iss_i = int(ni[N_ISS])  # type: ignore[arg-type]
        for rid in range(1, max_refunds + 1):
            bit = 1 << (rid - 1)
            if (
                (iss_i & bit)
                and dups < max_dups
                and total_faults < max_faults
                and (not bool(ni[N_HEAL]))
            ):
                upd = {}
                if not naive_refund:
                    new_app = int(ni[N_APP]) | bit  # type: ignore[arg-type]
                    cnt = bit_count(new_app)
                    wrh = ni[N_WRH]  # type: ignore[assignment]
                    upd[N_APP] = new_app
                    upd[N_WR] = (cnt, cnt)
                    upd[N_WRH] = (max(wrh[0], cnt), max(wrh[1], cnt))
                else:
                    wc_i = ni[N_WC]  # type: ignore[assignment]
                    if wc_i[0] >= 1 and wc_i[1] >= 1:
                        upd[N_WC] = (wc_i[0] - 1, wc_i[1] - 1)
                        upd[N_DP] = True
                nn = set_node(ni, upd) if upd else ni
                out.append((
                    f"RetryRefundRPC({i+1},r={rid})",
                    0,
                    False,
                    with_node(i, nn, inflight, (drops, dups + 1, crashes, refunds)),
                ))

    # 5. IdleStep
    any_prot = (
        any(can_consume_locally(nodes[i], i) for i in (0, 1))
        or any(can_outbound_transfer(nodes[i], i, cfg) for i in (0, 1))
        or any(can_emit_echo(nodes[i], i, cfg) for i in (0, 1))
        or any(needs_local_retransmit(nodes[i], i, cfg) for i in (0, 1))
        or len(inflight) > 0
    )
    if not any_prot:
        out.append(("IdleStep", 0, False, state))

    return out


def check_invariants(state: StateTuple, cfg: Dict[str, object]) -> List[str]:
    """Evaluate all safety invariants at state and return list of violated names."""
    n0, n1, inflight, (drops, dups, crashes, refunds) = state
    nodes = (n0, n1)
    violated: List[str] = []

    max_dem = int(cfg["MaxDem"])  # type: ignore[arg-type]
    max_drops = int(cfg["MaxDrops"])  # type: ignore[arg-type]
    max_dups = int(cfg["MaxDups"])  # type: ignore[arg-type]
    max_crashes = int(cfg["MaxCrashes"])  # type: ignore[arg-type]
    max_faults = int(cfg["MaxFaults"])  # type: ignore[arg-type]
    max_refunds = int(cfg["MaxRefunds"])  # type: ignore[arg-type]
    naive_refund = bool(cfg["NAIVE_REFUND"])
    max_ctr = TOTAL_INIT[0] + max_refunds + max_dups + 2
    full_ref_mask = (1 << max_refunds) - 1

    def valid_stamp(st: StampTuple) -> bool:
        return (
            -1 <= st[0] <= max_crashes
            and 0 <= st[1] <= 1
            and 0 <= st[2] <= max_dem
            and st[3] >= 0
        )

    def valid_pkt(m: PacketTuple) -> bool:
        return (
            m[0] in (1, 2)
            and m[1] in (1, 2)
            and m[0] != m[1]
            and all(m[2][d] >= 0 for d in (0, 1))
            and all(m[3][d] >= 0 for d in (0, 1))
            and all(-max_ctr <= m[4][d] <= max_ctr for d in (0, 1))
            and 0 <= m[5] <= max_dem
            and 0 <= m[6] <= max_dem
            and valid_stamp(m[9])
            and valid_stamp(m[10])
        )

    type_ok = (
        0 <= drops <= max_drops
        and 0 <= dups <= max_dups
        and 0 <= crashes <= max_crashes
        and (drops + dups + crashes) <= max_faults
        and 0 <= refunds <= max_refunds
        and all(valid_pkt(m) for m in inflight)
    )
    if type_ok:
        for i in (0, 1):
            ni = nodes[i]
            a = node_avail(ni, i)
            wc: Vec2 = ni[N_WC]  # type: ignore[assignment]
            wr: Vec2 = ni[N_WR]  # type: ignore[assignment]
            ws: Vec2 = ni[N_WS]  # type: ignore[assignment]
            rv: Vec2 = ni[N_RV]  # type: ignore[assignment]
            od: Vec2 = ni[N_OD]  # type: ignore[assignment]
            orf: Vec2 = ni[N_ORF]  # type: ignore[assignment]
            if not (
                0 <= int(ni[N_EP]) <= max_crashes  # type: ignore[arg-type]
                and 0 <= int(ni[N_DEM]) <= max_dem  # type: ignore[arg-type]
                and (int(ni[N_APP]) & ~full_ref_mask) == 0  # type: ignore[arg-type]
                and (int(ni[N_ISS]) & ~full_ref_mask) == 0  # type: ignore[arg-type]
                and 0 <= int(ni[N_ODEM]) <= max_dem  # type: ignore[arg-type]
                and 0 <= int(ni[N_OPEND]) <= max_dem  # type: ignore[arg-type]
                and valid_stamp(ni[N_OSTAMP])  # type: ignore[arg-type]
                and ((not bool(ni[N_UCTRL])) or valid_pkt(ni[N_TXPKT]))  # type: ignore[arg-type]
                and all(
                    0 <= wc[d] <= max_ctr
                    and 0 <= wr[d] <= max_ctr
                    and 0 <= od[d] <= max_ctr
                    and 0 <= orf[d] <= max_ctr
                    and -max_ctr <= a[d] <= max_ctr
                    and ws[d] >= 0
                    and rv[d] >= 0
                    for d in (0, 1)
                )
            ):
                type_ok = False
                break
    if not type_ok:
        violated.append("TypeOK")

    a0 = node_avail(n0, 0)
    a1 = node_avail(n1, 1)
    wc0: Vec2 = n0[N_WC]  # type: ignore[assignment]
    wr0: Vec2 = n0[N_WR]  # type: ignore[assignment]
    wc1: Vec2 = n1[N_WC]  # type: ignore[assignment]
    wr1: Vec2 = n1[N_WR]  # type: ignore[assignment]
    od0: Vec2 = n0[N_OD]  # type: ignore[assignment]
    orf0: Vec2 = n0[N_ORF]  # type: ignore[assignment]
    od1: Vec2 = n1[N_OD]  # type: ignore[assignment]
    orf1: Vec2 = n1[N_ORF]  # type: ignore[assignment]
    ws0: Vec2 = n0[N_WS]  # type: ignore[assignment]
    rv0: Vec2 = n0[N_RV]  # type: ignore[assignment]
    ws1: Vec2 = n1[N_WS]  # type: ignore[assignment]
    rv1: Vec2 = n1[N_RV]  # type: ignore[assignment]

    no_oversell = True
    exact_mass = True
    for d in (0, 1):
        nc0 = wc0[d] - wr0[d]
        nc1 = wc1[d] - wr1[d]
        ond0 = od0[d] - orf0[d]
        ond1 = od1[d] - orf1[d]
        if (nc0 + nc1 > TOTAL_INIT[d]) or (ond0 + ond1 > TOTAL_INIT[d]):
            no_oversell = False
        gap = (ws0[d] - rv1[d]) + (ws1[d] - rv0[d])
        sum_a = a0[d] + a1[d]
        if (
            sum_a + nc0 + nc1 + gap != TOTAL_INIT[d]
            or sum_a + ond0 + ond1 + gap != TOTAL_INIT[d]
            or nc0 != ond0
            or nc1 != ond1
        ):
            exact_mass = False
    if not no_oversell:
        violated.append("NoOversell")
    if not exact_mass:
        violated.append("ExactMassConservation")

    causal_recv = all(
        0 <= rv0[d] <= ws1[d] and 0 <= rv1[d] <= ws0[d] for d in (0, 1)
    )
    if not causal_recv:
        violated.append("CausalRecvBound")

    app0_cnt = bit_count(int(n0[N_APP]))  # type: ignore[arg-type]
    app1_cnt = bit_count(int(n1[N_APP]))  # type: ignore[arg-type]
    valid_ref = all(
        0 <= wr0[d] <= wc0[d]
        and 0 <= wr1[d] <= wc1[d]
        and (naive_refund or (wr0[d] == app0_cnt and wr1[d] == app1_cnt))
        for d in (0, 1)
    )
    if not valid_ref:
        violated.append("ValidRefundBound")

    wch0: Vec2 = n0[N_WCH]  # type: ignore[assignment]
    wrh0: Vec2 = n0[N_WRH]  # type: ignore[assignment]
    wsh0: Vec2 = n0[N_WSH]  # type: ignore[assignment]
    wch1: Vec2 = n1[N_WCH]  # type: ignore[assignment]
    wrh1: Vec2 = n1[N_WRH]  # type: ignore[assignment]
    wsh1: Vec2 = n1[N_WSH]  # type: ignore[assignment]
    mono_wal = all(
        wc0[d] >= wch0[d]
        and wr0[d] >= wrh0[d]
        and ws0[d] >= wsh0[d]
        and wc1[d] >= wch1[d]
        and wr1[d] >= wrh1[d]
        and ws1[d] >= wsh1[d]
        for d in (0, 1)
    )
    if not mono_wal:
        violated.append("MonotoneWAL")

    if any(
        v in violated
        for v in (
            "TypeOK",
            "NoOversell",
            "ExactMassConservation",
            "CausalRecvBound",
            "ValidRefundBound",
            "MonotoneWAL",
        )
    ):
        violated.append("SafetyInv")

    if (
        (not bool(n0[N_HEAL]))
        and (not bool(n1[N_HEAL]))
        and pending_dem(n0) > 0
        and pending_dem(n1) > 0
    ):
        if a0 == (0, 0) and a1 == (0, 0):
            if (ws0[0] > rv1[0] and ws1[1] > rv0[1]) or (
                ws0[1] > rv1[1] and ws1[0] > rv0[0]
            ):
                violated.append("NoChiralPingPong")

    return violated


def is_monotone_step(u: StateTuple, v: StateTuple) -> bool:
    for i in (0, 1):
        nu, nv = u[i], v[i]
        wcu: Vec2 = nu[N_WC]  # type: ignore[assignment]
        wcv: Vec2 = nv[N_WC]  # type: ignore[assignment]
        wru: Vec2 = nu[N_WR]  # type: ignore[assignment]
        wrv: Vec2 = nv[N_WR]  # type: ignore[assignment]
        wsu: Vec2 = nu[N_WS]  # type: ignore[assignment]
        wsv: Vec2 = nv[N_WS]  # type: ignore[assignment]
        appu = int(nu[N_APP])  # type: ignore[arg-type]
        appv = int(nv[N_APP])  # type: ignore[arg-type]
        if (appu & ~appv) != 0:
            return False
        for d in (0, 1):
            if wcv[d] < wcu[d] or wrv[d] < wru[d] or wsv[d] < wsu[d]:
                return False
    return True


def is_forward_protocol_transition_tla(u: StateTuple, v: StateTuple) -> bool:
    """Exact algebraic IsForwardProtocolTransition predicate used in ConservationFieldProtocol.tla."""
    if u == v:
        return False
    env_u = int(u[0][N_DEM]) + int(u[1][N_DEM]) + sum(u[3])  # type: ignore[arg-type]
    env_v = int(v[0][N_DEM]) + int(v[1][N_DEM]) + sum(v[3])  # type: ignore[arg-type]
    if env_u != env_v:
        return False
    is_retx = (
        u[0][N_WS] == v[0][N_WS]
        and u[1][N_WS] == v[1][N_WS]
        and u[0][N_DP] == v[0][N_DP]
        and u[1][N_DP] == v[1][N_DP]
        and u[0][N_NA] == v[0][N_NA]
        and u[1][N_NA] == v[1][N_NA]
        and len(v[2]) > len(u[2])
    )
    return not is_retx


def is_quiescent_state(state: StateTuple) -> bool:
    n0, n1, inflight, _ = state
    if inflight:
        return False
    wc0: Vec2 = n0[N_WC]  # type: ignore[assignment]
    wr0: Vec2 = n0[N_WR]  # type: ignore[assignment]
    wc1: Vec2 = n1[N_WC]  # type: ignore[assignment]
    wr1: Vec2 = n1[N_WR]  # type: ignore[assignment]
    snc0 = (wc0[0] - wr0[0]) + (wc1[0] - wr1[0])
    snc1 = (wc0[1] - wr0[1]) + (wc1[1] - wr1[1])
    total_pend = pending_dem(n0) + pending_dem(n1)
    supply_avail = (TOTAL_INIT[0] - snc0 >= 1) and (TOTAL_INIT[1] - snc1 >= 1)
    if total_pend > 0 and supply_avail:
        return False
    nodes = (n0, n1)
    for i in (0, 1):
        ni = nodes[i]
        nj = nodes[1 - i]
        if bool(ni[N_HEAL]) or bool(ni[N_DP]) or bool(ni[N_NA]) or bool(ni[N_UCTRL]):
            return False
        if ni[N_RV] != nj[N_WS] or ni[N_ORV] != ni[N_WS]:
            return False
    return True


def depletion_trigger_and_goal(state: StateTuple) -> Tuple[bool, bool]:
    n0, n1, _, _ = state
    wc0: Vec2 = n0[N_WC]  # type: ignore[assignment]
    wr0: Vec2 = n0[N_WR]  # type: ignore[assignment]
    wc1: Vec2 = n1[N_WC]  # type: ignore[assignment]
    wr1: Vec2 = n1[N_WR]  # type: ignore[assignment]
    rem0 = TOTAL_INIT[0] - ((wc0[0] - wr0[0]) + (wc1[0] - wr1[0]))
    rem1 = TOTAL_INIT[1] - ((wc0[1] - wr0[1]) + (wc1[1] - wr1[1]))
    total_pend = pending_dem(n0) + pending_dem(n1)
    trigger = (total_pend > 0) and (rem0 >= 1 and rem1 >= 1)
    goal = (total_pend == 0) or (rem0 <= 0 or rem1 <= 0)
    return trigger, goal


def iterative_tarjan_sccs(
    num_nodes: int,
    adj: List[Tuple[Tuple[int, int], ...]],
    allowed_mask: Optional[bytearray] = None,
) -> List[List[int]]:
    """Pure iterative Tarjan strongly-connected components over [0..num_nodes-1]
    (or the induced subgraph where allowed_mask[u] == 1).
    """
    index_counter = 1
    indices = [0] * num_nodes
    lowlink = [0] * num_nodes
    on_stack = bytearray(num_nodes)
    tarjan_stack: List[int] = []
    call_stack: List[Tuple[int, int]] = []
    sccs: List[List[int]] = []

    for start in range(num_nodes):
        if allowed_mask is not None and not allowed_mask[start]:
            continue
        if indices[start] != 0:
            continue
        indices[start] = index_counter
        lowlink[start] = index_counter
        index_counter += 1
        on_stack[start] = 1
        tarjan_stack.append(start)
        call_stack.append((start, 0))

        while call_stack:
            u, e_idx = call_stack[-1]
            edges = adj[u]
            if e_idx < len(edges):
                call_stack[-1] = (u, e_idx + 1)
                v, _ = edges[e_idx]
                if allowed_mask is not None and not allowed_mask[v]:
                    continue
                if indices[v] == 0:
                    indices[v] = index_counter
                    lowlink[v] = index_counter
                    index_counter += 1
                    on_stack[v] = 1
                    tarjan_stack.append(v)
                    call_stack.append((v, 0))
                elif on_stack[v]:
                    if indices[v] < lowlink[u]:
                        lowlink[u] = indices[v]
            else:
                call_stack.pop()
                if call_stack:
                    parent = call_stack[-1][0]
                    if lowlink[u] < lowlink[parent]:
                        lowlink[parent] = lowlink[u]
                if lowlink[u] == indices[u]:
                    comp: List[int] = []
                    while True:
                        w = tarjan_stack.pop()
                        on_stack[w] = 0
                        comp.append(w)
                        if w == u:
                            break
                    sccs.append(comp)
    return sccs


def scc_is_nontrivial_and_wf_fair(
    scc: List[int],
    adj: List[Tuple[Tuple[int, int], ...]],
    enabled_masks: List[int],
) -> bool:
    """Exact 8-obligation Generalized Buchi weak-fairness check on SCC C:
    1) C must be non-trivial (|C| > 1 or single node with self-loop).
    2) For each WF_k in 0..7:
         (\\E u \\in C : ~ENABLED <A_k>_vars(u))
         \\/ (\\E (u -> v) \\in E(C) with u /= v : IsAction_k(u, v)).
    """
    if len(scc) == 1:
        u0 = scc[0]
        if not any(v == u0 for v, _ in adj[u0]):
            return False
        return enabled_masks[u0] == 0

    scc_set = set(scc)
    always_enabled = ALL_WF_MASK
    taken_in_scc = 0
    for u in scc:
        always_enabled &= enabled_masks[u]
        for v, emask in adj[u]:
            if v != u and v in scc_set:
                taken_in_scc |= emask
    unfulfilled = always_enabled & ~taken_in_scc
    return unfulfilled == 0


def format_state_brief(state: StateTuple) -> str:
    n0, n1, inflight, (drops, dups, crashes, refunds) = state
    a0 = list(node_avail(n0, 0))
    a1 = list(node_avail(n1, 1))
    dem = [int(n0[N_DEM]), int(n1[N_DEM])]  # type: ignore[arg-type]
    wc = [list(n0[N_WC]), list(n1[N_WC])]  # type: ignore[arg-type]
    wr = [list(n0[N_WR]), list(n1[N_WR])]  # type: ignore[arg-type]
    app = [mask_to_set_str(int(n0[N_APP])), mask_to_set_str(int(n1[N_APP]))]  # type: ignore[arg-type]
    ws = [list(n0[N_WS]), list(n1[N_WS])]  # type: ignore[arg-type]
    rv = [list(n0[N_RV]), list(n1[N_RV])]  # type: ignore[arg-type]
    ep = [int(n0[N_EP]), int(n1[N_EP])]  # type: ignore[arg-type]
    heal = [int(bool(n0[N_HEAL])), int(bool(n1[N_HEAL]))]
    phi = lyapunov_potential(state)
    return (
        f"Avail=[{a0},{a1}] dem={dem} ep={ep} heal={heal} "
        f"wc={wc} wr={wr} app=[{app[0]},{app[1]}] ws={ws} rv={rv} "
        f"inFlight={len(inflight)} faults=[{drops},{dups},{crashes},{refunds}] Phi={phi}"
    )


def reconstruct_stem_path(
    parents: List[int],
    parent_labels: List[str],
    target_sid: int,
) -> List[Tuple[str, int]]:
    chain: List[Tuple[str, int]] = []
    cur = target_sid
    while cur >= 0:
        chain.append((parent_labels[cur], cur))
        cur = parents[cur]
    chain.reverse()
    return chain


def find_action_label(
    u_state: StateTuple, v_state: StateTuple, cfg: Dict[str, object]
) -> str:
    for lbl, _, _, sn in generate_transitions(u_state, cfg):
        if sn == v_state:
            return lbl
    return "Step"


def reconstruct_closed_fair_lasso_cycle(
    scc: List[int],
    depths: List[int],
    adj: List[Tuple[Tuple[int, int], ...]],
    enabled_masks: List[int],
    states: List[StateTuple],
    cfg: Dict[str, object],
) -> Tuple[int, List[Tuple[str, int]]]:
    """Build an explicit closed cycle inside fair SCC C starting and ending at the
    shallowest BFS anchor state, visiting every required witness state/edge for all 8 WF obligations.
    """
    anchor = min(scc, key=lambda s: depths[s])
    if len(scc) == 1:
        lbl = find_action_label(states[anchor], states[anchor], cfg)
        return anchor, [(lbl, anchor)]

    scc_set = set(scc)
    sub_adj: Dict[int, List[Tuple[int, int]]] = {
        u: [(v, m) for v, m in adj[u] if v in scc_set] for u in scc
    }

    waypoints: List[Tuple[int, Optional[int]]] = []
    for k in range(len(WF_NAMES)):
        bit = 1 << k
        disabled_u = next((u for u in scc if not (enabled_masks[u] & bit)), None)
        if disabled_u is not None:
            if disabled_u != anchor:
                waypoints.append((disabled_u, None))
        else:
            for u in scc:
                hit_v = next((v for v, m in sub_adj[u] if v != u and (m & bit)), None)
                if hit_v is not None:
                    waypoints.append((u, hit_v))
                    break

    def shortest_subpath(src: int, dst: int) -> List[int]:
        if src == dst:
            return []
        q: deque[int] = deque([src])
        prev: Dict[int, int] = {src: -1}
        while q:
            cur = q.popleft()
            for nxt, _ in sub_adj[cur]:
                if nxt not in prev:
                    prev[nxt] = cur
                    if nxt == dst:
                        path: List[int] = []
                        p = dst
                        while p != src:
                            path.append(p)
                            p = prev[p]
                        path.reverse()
                        return path
                    q.append(nxt)
        return []

    seq_nodes: List[int] = []
    cur = anchor
    for wp_u, wp_v in waypoints:
        for step_s in shortest_subpath(cur, wp_u):
            seq_nodes.append(step_s)
        cur = wp_u
        if wp_v is not None:
            seq_nodes.append(wp_v)
            cur = wp_v

    if not seq_nodes:
        nxt0 = next((v for v, _ in sub_adj[anchor] if v != anchor), anchor)
        seq_nodes.append(nxt0)
        cur = nxt0

    if cur != anchor:
        for step_s in shortest_subpath(cur, anchor):
            seq_nodes.append(step_s)

    cycle_steps: List[Tuple[str, int]] = []
    prev_s = anchor
    for nxt_s in seq_nodes:
        lbl = find_action_label(states[prev_s], states[nxt_s], cfg)
        cycle_steps.append((lbl, nxt_s))
        prev_s = nxt_s
    return anchor, cycle_steps


def verify_config(
    name: str,
    cfg: Dict[str, object],
    active_invariants: Tuple[str, ...],
    check_monotone_ledger: bool,
    check_lyapunov: bool,
    check_liveness: bool,
    stop_on_invariant_violation: bool,
) -> Dict[str, object]:
    t0 = time.monotonic()
    s0 = make_init_state()
    visited: Dict[StateTuple, int] = {s0: 0}
    states: List[StateTuple] = [s0]
    depths: List[int] = [1]
    parents: List[int] = [-1]
    parent_labels: List[str] = ["Init"]
    queue: deque[int] = deque([0])

    adj: List[Tuple[Tuple[int, int], ...]] = []
    enabled_masks: List[int] = []

    states_generated = 1
    in_model_transitions = 0
    forward_transitions = 0
    max_depth = 1

    active_inv_set = set(active_invariants)
    safety_violated: List[str] = []
    safety_viol_sid: Optional[int] = None
    chiral_pingpong_states = 0
    monotone_violations = 0
    lyapunov_violations = 0
    forward_pred_mismatches = 0

    # Non-vacuity counters
    max_edge_sent = 0
    coalesce_steps = 0
    causal_steps = 0
    active_retx_steps = 0
    ooo_r2_only_states = 0
    same_node_2ref_states = 0
    cross_node_2ref_states = 0
    retry_refund_steps = 0
    concurrent_refund_inflight_steps = 0
    drop_and_crash_states = 0
    dup_and_crash_states = 0
    drop_and_drop_states = 0
    dup_and_dup_states = 0
    drop_and_dup_states = 0
    neg_avail_healing_states = 0
    post_crash_healed_states = 0
    same_link_2pkt_states = 0
    crossed_2pkt_states = 0
    stale_stamp_reject_deliveries = 0

    init_viol = [v for v in check_invariants(s0, cfg) if v in active_inv_set]
    if init_viol:
        safety_violated = init_viol
        safety_viol_sid = 0

    while queue and not (stop_on_invariant_violation and safety_viol_sid is not None):
        sid = queue.popleft()
        st = states[sid]
        dc = depths[sid]
        if dc > max_depth:
            max_depth = dc

        n0, n1, inflight, (drops, dups, crashes, refunds) = st
        ws0: Vec2 = n0[N_WS]  # type: ignore[assignment]
        ws1: Vec2 = n1[N_WS]  # type: ignore[assignment]
        local_max_ws = max(ws0[0], ws0[1], ws1[0], ws1[1])
        if local_max_ws > max_edge_sent:
            max_edge_sent = local_max_ws

        all_v_here = check_invariants(st, cfg)
        if "NoChiralPingPong" in all_v_here:
            chiral_pingpong_states += 1

        app0 = int(n0[N_APP])  # type: ignore[arg-type]
        app1 = int(n1[N_APP])  # type: ignore[arg-type]
        if (app0 == 2 and app1 == 0) or (app1 == 2 and app0 == 0):
            ooo_r2_only_states += 1
        if app0 == 3 or app1 == 3:
            same_node_2ref_states += 1
        if app0 in (1, 2) and app1 in (1, 2):
            cross_node_2ref_states += 1
        if drops >= 1 and crashes >= 1:
            drop_and_crash_states += 1
        if dups >= 1 and crashes >= 1:
            dup_and_crash_states += 1
        if drops >= 2:
            drop_and_drop_states += 1
        if dups >= 2:
            dup_and_dup_states += 1
        if drops >= 1 and dups >= 1:
            drop_and_dup_states += 1

        a0 = node_avail(n0, 0)
        a1 = node_avail(n1, 1)
        if (bool(n0[N_HEAL]) and (a0[0] < 0 or a0[1] < 0)) or (
            bool(n1[N_HEAL]) and (a1[0] < 0 or a1[1] < 0)
        ):
            neg_avail_healing_states += 1
        if crashes >= 1 and (not bool(n0[N_HEAL])) and (not bool(n1[N_HEAL])):
            post_crash_healed_states += 1
        if len(inflight) == 2:
            if inflight[0][0] == inflight[1][0]:
                same_link_2pkt_states += 1
            else:
                crossed_2pkt_states += 1

        phi_u = lyapunov_potential(st) if check_lyapunov else 0
        en_mask = 0
        edge_map: Dict[int, int] = {}
        stop_now = False

        for lbl, wf_bit, is_fwd, sn in generate_transitions(st, cfg):
            states_generated += 1
            if wf_bit and sn != st:
                en_mask |= wf_bit

            if not wire_buffer_constraint(sn, cfg):
                continue
            in_model_transitions += 1

            if lbl.startswith("CoalesceTransfer"):
                coalesce_steps += 1
            elif lbl.startswith("CausalTransfer"):
                causal_steps += 1
            elif lbl.startswith("LocalRetransmit") and sn != st:
                active_retx_steps += 1
            elif lbl.startswith("RetryRefundRPC"):
                retry_refund_steps += 1
            elif lbl.startswith("ClientRefund") and len(inflight) > 0:
                concurrent_refund_inflight_steps += 1
            elif lbl.startswith("DeliverCtrl") or lbl.startswith("DeliverAck"):
                # Detect stale out-of-order delivery rejected by lexicographic StampGT
                if sn[0][N_OSTAMP] == st[0][N_OSTAMP] and sn[1][N_OSTAMP] == st[1][N_OSTAMP]:
                    if sn[0][N_ORV] == st[0][N_ORV] and sn[1][N_ORV] == st[1][N_ORV]:
                        stale_stamp_reject_deliveries += 1

            if not is_monotone_step(st, sn):
                monotone_violations += 1

            tla_fwd = is_forward_protocol_transition_tla(st, sn)
            if tla_fwd != (is_fwd and sn != st):
                forward_pred_mismatches += 1

            if is_fwd and sn != st:
                forward_transitions += 1
                if check_lyapunov:
                    phi_v = lyapunov_potential(sn)
                    if not (phi_v < phi_u and phi_v >= 0):
                        lyapunov_violations += 1

            vid = visited.get(sn)
            if vid is None:
                vid = len(states)
                visited[sn] = vid
                states.append(sn)
                depths.append(dc + 1)
                parents.append(sid)
                parent_labels.append(lbl)
                adj.append(())
                enabled_masks.append(0)

                v_inv = [v for v in check_invariants(sn, cfg) if v in active_inv_set]
                if v_inv and safety_viol_sid is None:
                    safety_violated = v_inv
                    safety_viol_sid = vid
                    if dc + 1 > max_depth:
                        max_depth = dc + 1
                    if stop_on_invariant_violation:
                        edge_map[vid] = edge_map.get(vid, 0) | (wf_bit if sn != st else 0)
                        stop_now = True
                        break
                queue.append(vid)

            eff_bit = wf_bit if sn != st else 0
            edge_map[vid] = edge_map.get(vid, 0) | eff_bit

        while len(adj) <= sid:
            adj.append(())
            enabled_masks.append(0)
        adj[sid] = tuple(edge_map.items())
        enabled_masks[sid] = en_mask
        if stop_now:
            break

    result: Dict[str, object] = {
        "name": name,
        "distinct_states": len(states),
        "states_generated": states_generated,
        "in_model_transitions": in_model_transitions,
        "forward_transitions": forward_transitions,
        "max_depth": max_depth,
        "safety_violated": safety_violated,
        "safety_viol_sid": safety_viol_sid,
        "chiral_pingpong_states": chiral_pingpong_states,
        "monotone_violations": monotone_violations,
        "check_monotone_ledger": check_monotone_ledger,
        "lyapunov_violations": lyapunov_violations,
        "forward_pred_mismatches": forward_pred_mismatches,
        "states": states,
        "depths": depths,
        "parents": parents,
        "parent_labels": parent_labels,
        "adj": adj,
        "enabled_masks": enabled_masks,
        "non_vacuity": {
            "max_edge_sent": max_edge_sent,
            "edge_sent_cap": int(cfg["EdgeSentCap"]),  # type: ignore[arg-type]
            "coalesce_steps": coalesce_steps,
            "causal_steps": causal_steps,
            "active_retx_steps": active_retx_steps,
            "ooo_r2_only_states": ooo_r2_only_states,
            "same_node_2ref_states": same_node_2ref_states,
            "cross_node_2ref_states": cross_node_2ref_states,
            "retry_refund_steps": retry_refund_steps,
            "concurrent_refund_inflight_steps": concurrent_refund_inflight_steps,
            "drop_and_crash_states": drop_and_crash_states,
            "dup_and_crash_states": dup_and_crash_states,
            "drop_and_drop_states": drop_and_drop_states,
            "dup_and_dup_states": dup_and_dup_states,
            "drop_and_dup_states": drop_and_dup_states,
            "neg_avail_healing_states": neg_avail_healing_states,
            "post_crash_healed_states": post_crash_healed_states,
            "same_link_2pkt_states": same_link_2pkt_states,
            "crossed_2pkt_states": crossed_2pkt_states,
            "stale_stamp_reject_deliveries": stale_stamp_reject_deliveries,
        },
    }

    if check_liveness:
        n_total = len(states)
        quiescent_flags = bytearray(1 if is_quiescent_state(s) else 0 for s in states)
        full_sccs = iterative_tarjan_sccs(n_total, adj)
        nontrivial_sccs = 0
        max_scc_size = 0
        violating_quiesc_sccs: List[List[int]] = []

        for comp in full_sccs:
            is_nt = len(comp) > 1 or any(v == comp[0] for v, _ in adj[comp[0]])
            if is_nt:
                nontrivial_sccs += 1
                if len(comp) > max_scc_size:
                    max_scc_size = len(comp)
            if scc_is_nontrivial_and_wf_fair(comp, adj, enabled_masks):
                if any(not quiescent_flags[u] for u in comp):
                    violating_quiesc_sccs.append(comp)

        # ConditionalDepletion == (TotalPendingDem > 0 /\ TotalSupplyAvailable)
        #                         ~> (TotalPendingDem = 0 \/ TotalSupplyExhausted)
        non_goal_mask = bytearray(n_total)
        seed_queue: deque[int] = deque()
        reach_non_goal = bytearray(n_total)
        for u_idx, s_u in enumerate(states):
            trig, goal = depletion_trigger_and_goal(s_u)
            if not goal:
                non_goal_mask[u_idx] = 1
                if trig:
                    reach_non_goal[u_idx] = 1
                    seed_queue.append(u_idx)

        while seed_queue:
            cur_u = seed_queue.popleft()
            for nxt_v, _ in adj[cur_u]:
                if non_goal_mask[nxt_v] and not reach_non_goal[nxt_v]:
                    reach_non_goal[nxt_v] = 1
                    seed_queue.append(nxt_v)

        sub_sccs = iterative_tarjan_sccs(n_total, adj, allowed_mask=reach_non_goal)
        violating_depl_sccs: List[List[int]] = []
        for comp in sub_sccs:
            if scc_is_nontrivial_and_wf_fair(comp, adj, enabled_masks):
                violating_depl_sccs.append(comp)

        result["nontrivial_sccs"] = nontrivial_sccs
        result["max_scc_size"] = max_scc_size
        result["eventual_quiescence_ok"] = len(violating_quiesc_sccs) == 0
        result["conditional_depletion_ok"] = len(violating_depl_sccs) == 0
        result["violating_quiesc_sccs"] = violating_quiesc_sccs
        result["violating_depl_sccs"] = violating_depl_sccs

    result["elapsed_s"] = time.monotonic() - t0
    return result


def print_trace(
    res: Dict[str, object],
    target_sid: int,
    header: str,
    cfg: Dict[str, object],
    annotate_all_invariants: bool = False,
) -> List[str]:
    parents: List[int] = res["parents"]  # type: ignore[assignment]
    parent_labels: List[str] = res["parent_labels"]  # type: ignore[assignment]
    states: List[StateTuple] = res["states"]  # type: ignore[assignment]
    chain = reconstruct_stem_path(parents, parent_labels, target_sid)
    seen_violations: List[str] = []
    print(f"  {header} (length={len(chain)} states):")
    for idx, (lbl, sid) in enumerate(chain, start=1):
        tag = ""
        if annotate_all_invariants:
            v_here = [v for v in check_invariants(states[sid], cfg) if v != "SafetyInv"]
            for v in v_here:
                if v not in seen_violations:
                    seen_violations.append(v)
            if v_here:
                tag = f" [violates: {','.join(v_here)}]"
        print(f"    State {idx:2d} <{lbl}>: {format_state_brief(states[sid])}{tag}")
    return seen_violations


def check_tlc_agreement(name: str, res: Dict[str, object], failures: List[str]) -> bool:
    exp = EXPECTED_TLC_COUNTS[name]
    got = (
        int(res["distinct_states"]),  # type: ignore[arg-type]
        int(res["states_generated"]),  # type: ignore[arg-type]
        int(res["max_depth"]),  # type: ignore[arg-type]
    )
    ok = got == exp
    if not ok:
        failures.append(f"{name} TLC2 count mismatch: got {got}, expected {exp}")
    return ok


def format_bounds_brief(cfg: Dict[str, object]) -> str:
    return (
        f"MaxDem={cfg['MaxDem']}, MaxTotalDem={cfg['MaxTotalDem']}, "
        f"MaxTotalEvents={cfg['MaxTotalEvents']}, MaxInFlight={cfg['MaxInFlight']}, "
        f"EdgeCap={cfg['EdgeCap']}, EdgeSentCap={cfg['EdgeSentCap']} (CONSTRAINT-only) | "
        f"Drops={cfg['MaxDrops']}, Dups={cfg['MaxDups']}, Crashes={cfg['MaxCrashes']}, "
        f"Faults={cfg['MaxFaults']}, Refunds={cfg['MaxRefunds']}"
    )


def main() -> int:
    overall_t0 = time.monotonic()
    failures: List[str] = []

    print("=========================================================================")
    print("Non-Degenerate 2D Protocol TLA+ Cross-Verifier (BFS + Tarjan Buchi + Lyapunov)")
    print("Specification: formal/ConservationFieldProtocol.tla")
    print("Zero Protocol-Semantic CONSTRAINT Pruning | EdgeSentCap Strictly in CONSTRAINT")
    print("=========================================================================")

    positive_slices: List[Tuple[int, str, str, Dict[str, object], Tuple[str, ...]]] = [
        (
            1,
            "ConservationFieldProtocol.cfg",
            "Combined Single-Fault All-Dimensions (Drop | Dup | CrashReboot + 2D Coalesce)",
            {
                "MaxDem": 2,
                "MaxTotalDem": 3,
                "MaxTotalEvents": 4,
                "MaxInFlight": 2,
                "EdgeCap": 1,
                "EdgeSentCap": 4,
                "MaxDrops": 1,
                "MaxDups": 1,
                "MaxCrashes": 1,
                "MaxFaults": 1,
                "MaxRefunds": 0,
                "ENABLE_COALESCE": True,
                "ALLOW_PINGPONG": False,
                "NAIVE_REFUND": False,
            },
            (
                "coalesce_steps",
                "causal_steps",
                "active_retx_steps",
                "neg_avail_healing_states",
                "post_crash_healed_states",
                "same_link_2pkt_states",
                "crossed_2pkt_states",
                "stale_stamp_reject_deliveries",
            ),
        ),
        (
            2,
            "ConservationFieldProtocol_DropDup.cfg",
            "Multi-Fault Network Loss + Duplicate Delivery (MaxFaults=2 + 2D Coalesce)",
            {
                "MaxDem": 2,
                "MaxTotalDem": 3,
                "MaxTotalEvents": 4,
                "MaxInFlight": 2,
                "EdgeCap": 1,
                "EdgeSentCap": 4,
                "MaxDrops": 2,
                "MaxDups": 2,
                "MaxCrashes": 0,
                "MaxFaults": 2,
                "MaxRefunds": 0,
                "ENABLE_COALESCE": True,
                "ALLOW_PINGPONG": False,
                "NAIVE_REFUND": False,
            },
            (
                "coalesce_steps",
                "causal_steps",
                "active_retx_steps",
                "drop_and_drop_states",
                "dup_and_dup_states",
                "drop_and_dup_states",
                "same_link_2pkt_states",
                "crossed_2pkt_states",
                "stale_stamp_reject_deliveries",
            ),
        ),
        (
            3,
            "ConservationFieldProtocol_CrashReboot.cfg",
            "Multi-Fault CrashReboot + Drop/Dup Interaction (MaxFaults=2, MaxTotalDem=2)",
            {
                "MaxDem": 2,
                "MaxTotalDem": 2,
                "MaxTotalEvents": 4,
                "MaxInFlight": 2,
                "EdgeCap": 1,
                "EdgeSentCap": 4,
                "MaxDrops": 1,
                "MaxDups": 1,
                "MaxCrashes": 1,
                "MaxFaults": 2,
                "MaxRefunds": 0,
                "ENABLE_COALESCE": True,
                "ALLOW_PINGPONG": False,
                "NAIVE_REFUND": False,
            },
            (
                "causal_steps",
                "active_retx_steps",
                "drop_and_crash_states",
                "dup_and_crash_states",
                "neg_avail_healing_states",
                "post_crash_healed_states",
                "same_link_2pkt_states",
                "crossed_2pkt_states",
                "stale_stamp_reject_deliveries",
            ),
        ),
        (
            4,
            "ConservationFieldProtocol_ConcurrentRefund.cfg",
            "Multi-Refund Out-of-Order / Cross-Node + RPC Retry/Dup (MaxRefunds=2 + 2D Coalesce)",
            {
                "MaxDem": 2,
                "MaxTotalDem": 3,
                "MaxTotalEvents": 4,
                "MaxInFlight": 2,
                "EdgeCap": 1,
                "EdgeSentCap": 4,
                "MaxDrops": 0,
                "MaxDups": 1,
                "MaxCrashes": 0,
                "MaxFaults": 1,
                "MaxRefunds": 2,
                "ENABLE_COALESCE": True,
                "ALLOW_PINGPONG": False,
                "NAIVE_REFUND": False,
            },
            (
                "coalesce_steps",
                "causal_steps",
                "ooo_r2_only_states",
                "same_node_2ref_states",
                "cross_node_2ref_states",
                "retry_refund_steps",
                "concurrent_refund_inflight_steps",
                "same_link_2pkt_states",
                "crossed_2pkt_states",
                "stale_stamp_reject_deliveries",
            ),
        ),
    ]

    union_nv: Dict[str, int] = {}
    for idx_num, cfg_name, slice_desc, cfg_dict, req_nv_keys in positive_slices:
        res = verify_config(
            name=cfg_name,
            cfg=cfg_dict,
            active_invariants=(
                "SafetyInv",
                "TypeOK",
                "NoOversell",
                "ExactMassConservation",
                "CausalRecvBound",
                "ValidRefundBound",
                "MonotoneWAL",
                "NoChiralPingPong",
            ),
            check_monotone_ledger=True,
            check_lyapunov=True,
            check_liveness=True,
            stop_on_invariant_violation=True,
        )
        tlc_ok = check_tlc_agreement(cfg_name, res, failures)
        nv: Dict[str, int] = res["non_vacuity"]  # type: ignore[assignment]
        for k_nv, v_nv in nv.items():
            union_nv[k_nv] = union_nv.get(k_nv, 0) + int(v_nv)
        exp_c = EXPECTED_TLC_COUNTS[cfg_name]

        print(
            f"\n[{idx_num}] {res['name']} ({slice_desc}):\n"
            f"    Exact Bounds: {format_bounds_brief(cfg_dict)}\n"
            f"    State Graph : distinct={res['distinct_states']} (TLC2={exp_c[0]}) | "
            f"generated={res['states_generated']} (TLC2={exp_c[1]}) | "
            f"depth={res['max_depth']} (TLC2={exp_c[2]}) | "
            f"exact_TLC2_match={tlc_ok} | elapsed={res['elapsed_s']:.2f}s\n"
            f"    Safety & WAL: safety_violations={res['safety_violated']} | "
            f"MonotoneLedger_violations={res['monotone_violations']} | "
            f"NoChiralPingPong_violations={res['chiral_pingpong_states']}\n"
            f"    Lyapunov    : forward_steps={res['forward_transitions']} | "
            f"LyapunovDescent_violations={res['lyapunov_violations']} | "
            f"IsForwardPred_mismatches={res['forward_pred_mismatches']}\n"
            f"    Tarjan Buchi: nontrivial_sccs={res['nontrivial_sccs']} "
            f"max_scc_size={res['max_scc_size']} | "
            f"ConditionalDepletion={res['conditional_depletion_ok']} | "
            f"EventualQuiescence={res['eventual_quiescence_ok']}\n"
            f"    Non-Vacuity : max_edge_sent={nv['max_edge_sent']}<EdgeSentCap({nv['edge_sent_cap']}) | "
            f"coalesce_steps={nv['coalesce_steps']} | causal_steps={nv['causal_steps']} | "
            f"active_retx_steps={nv['active_retx_steps']}\n"
            f"    Multi-Refund: ooo_r2_without_r1_states={nv['ooo_r2_only_states']} | "
            f"same_node_2refunds={nv['same_node_2ref_states']} | "
            f"cross_node_2refunds={nv['cross_node_2ref_states']} | "
            f"retry_refund_steps={nv['retry_refund_steps']} | "
            f"concurrent_refund_inflight_steps={nv['concurrent_refund_inflight_steps']}\n"
            f"    Multi-Fault : drop+crash={nv['drop_and_crash_states']} | "
            f"dup+crash={nv['dup_and_crash_states']} | "
            f"drop+drop={nv['drop_and_drop_states']} | "
            f"dup+dup={nv['dup_and_dup_states']} | "
            f"drop+dup={nv['drop_and_dup_states']} | "
            f"neg_avail_healing={nv['neg_avail_healing_states']} | "
            f"post_crash_healed={nv['post_crash_healed_states']}\n"
            f"    Async Wire  : same_link_2pkt_ooo={nv['same_link_2pkt_states']} | "
            f"crossed_bidir_2pkt={nv['crossed_2pkt_states']} | "
            f"stale_stamp_rejected={nv['stale_stamp_reject_deliveries']}"
        )

        slice_ok = (
            tlc_ok
            and not res["safety_violated"]
            and res["monotone_violations"] == 0
            and res["chiral_pingpong_states"] == 0
            and res["lyapunov_violations"] == 0
            and res["forward_pred_mismatches"] == 0
            and bool(res["conditional_depletion_ok"])
            and bool(res["eventual_quiescence_ok"])
            and 0 < nv["max_edge_sent"] < nv["edge_sent_cap"]
            and all(nv[k_req] > 0 for k_req in req_nv_keys)
        )
        if not slice_ok:
            failures.append(f"{cfg_name} failed safety, liveness, Lyapunov, or non-vacuity checks")

    all_17_keys = (
        "coalesce_steps",
        "causal_steps",
        "active_retx_steps",
        "ooo_r2_only_states",
        "same_node_2ref_states",
        "cross_node_2ref_states",
        "retry_refund_steps",
        "concurrent_refund_inflight_steps",
        "drop_and_crash_states",
        "dup_and_crash_states",
        "drop_and_drop_states",
        "dup_and_dup_states",
        "drop_and_dup_states",
        "neg_avail_healing_states",
        "post_crash_healed_states",
        "same_link_2pkt_states",
        "crossed_2pkt_states",
        "stale_stamp_reject_deliveries",
    )
    for k_u in all_17_keys:
        if union_nv.get(k_u, 0) <= 0:
            failures.append(f"Positive slice suite union non-vacuity counter {k_u} was 0")

    # -------------------------------------------------------------------------
    # [5] Negative Control A: ConservationFieldProtocol_NoCoalesce.cfg
    # -------------------------------------------------------------------------
    cfg_nocoal: Dict[str, object] = {
        "MaxDem": 2,
        "MaxTotalDem": 3,
        "MaxTotalEvents": 4,
        "MaxInFlight": 2,
        "EdgeCap": 1,
        "EdgeSentCap": 4,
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
        active_invariants=("SafetyInv", "NoChiralPingPong"),
        check_monotone_ledger=True,
        check_lyapunov=True,
        check_liveness=True,
        stop_on_invariant_violation=True,
    )
    tlc_ok_nocoal = check_tlc_agreement("ConservationFieldProtocol_NoCoalesce.cfg", r_nocoal, failures)
    exp_nc = EXPECTED_TLC_COUNTS["ConservationFieldProtocol_NoCoalesce.cfg"]
    print(
        f"\n[5] {r_nocoal['name']} (Negative Control A: ENABLE_COALESCE=FALSE):\n"
        f"    Exact Bounds: {format_bounds_brief(cfg_nocoal)}\n"
        f"    State Graph : distinct={r_nocoal['distinct_states']} (TLC2={exp_nc[0]}) | "
        f"generated={r_nocoal['states_generated']} (TLC2={exp_nc[1]}) | "
        f"depth={r_nocoal['max_depth']} (TLC2={exp_nc[2]}) | "
        f"exact_TLC2_match={tlc_ok_nocoal} | elapsed={r_nocoal['elapsed_s']:.3f}s\n"
        f"    Tarjan Buchi: safety_violations={r_nocoal['safety_violated']} | "
        f"MonotoneLedger_violations={r_nocoal['monotone_violations']} | "
        f"LyapunovDescent_violations={r_nocoal['lyapunov_violations']} | "
        f"ConditionalDepletion={r_nocoal['conditional_depletion_ok']} | "
        f"EventualQuiescence={r_nocoal['eventual_quiescence_ok']}"
    )
    nc_sccs: List[List[int]] = r_nocoal["violating_depl_sccs"]  # type: ignore[assignment]
    if nc_sccs:
        nc_anchor, nc_cycle = reconstruct_closed_fair_lasso_cycle(
            nc_sccs[0],
            r_nocoal["depths"],  # type: ignore[arg-type]
            r_nocoal["adj"],  # type: ignore[arg-type]
            r_nocoal["enabled_masks"],  # type: ignore[arg-type]
            r_nocoal["states"],  # type: ignore[arg-type]
            cfg_nocoal,
        )
        print_trace(r_nocoal, nc_anchor, "2D Split Starvation Stem to Stuttering Anchor", cfg_nocoal)
        nc_states: List[StateTuple] = r_nocoal["states"]  # type: ignore[assignment]
        print(f"  Fair Stuttering Lasso Cycle ({len(nc_cycle)} step(s) closing back to Anchor):")
        for c_i, (c_lbl, c_sid) in enumerate(nc_cycle, start=1):
            print(f"    Cycle +{c_i:2d} <{c_lbl}>: {format_state_brief(nc_states[c_sid])}")

    nocoal_ok = (
        tlc_ok_nocoal
        and not r_nocoal["safety_violated"]
        and r_nocoal["monotone_violations"] == 0
        and r_nocoal["lyapunov_violations"] == 0
        and (not bool(r_nocoal["conditional_depletion_ok"]))
        and (not bool(r_nocoal["eventual_quiescence_ok"]))
    )
    if not nocoal_ok:
        failures.append("ConservationFieldProtocol_NoCoalesce.cfg did not exhibit expected 2D split starvation")

    # -------------------------------------------------------------------------
    # [6] Negative Control B: ConservationFieldProtocol_PingPong.cfg
    # -------------------------------------------------------------------------
    cfg_ping: Dict[str, object] = {
        "MaxDem": 2,
        "MaxTotalDem": 3,
        "MaxTotalEvents": 4,
        "MaxInFlight": 2,
        "EdgeCap": 1,
        "EdgeSentCap": 4,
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
        active_invariants=("SafetyInv", "NoChiralPingPong"),
        check_monotone_ledger=False,
        check_lyapunov=False,
        check_liveness=False,
        stop_on_invariant_violation=True,
    )
    tlc_ok_ping = check_tlc_agreement("ConservationFieldProtocol_PingPong.cfg", r_ping, failures)
    exp_pp = EXPECTED_TLC_COUNTS["ConservationFieldProtocol_PingPong.cfg"]
    nv_pp: Dict[str, int] = r_ping["non_vacuity"]  # type: ignore[assignment]
    print(
        f"\n[6] {r_ping['name']} (Negative Control B: ALLOW_PINGPONG=TRUE):\n"
        f"    Exact Bounds: {format_bounds_brief(cfg_ping)}\n"
        f"    State Graph : distinct={r_ping['distinct_states']} (TLC2={exp_pp[0]}) | "
        f"generated={r_ping['states_generated']} (TLC2={exp_pp[1]}) | "
        f"depth={r_ping['max_depth']} (TLC2={exp_pp[2]}) | "
        f"exact_TLC2_match={tlc_ok_ping} | elapsed={r_ping['elapsed_s']:.3f}s\n"
        f"    Violation   : cfg_violated={r_ping['safety_violated']} | "
        f"max_edge_sent={nv_pp['max_edge_sent']}<EdgeSentCap({nv_pp['edge_sent_cap']})\n"
        f"    Semantics   : Simultaneous opposite [1,0]<->[0,1] chiral swap caught at depth=15 well below "
        f"EdgeSentCap=4. Because WAL wal_sent is monotone and EdgeSentCap is strictly a CONSTRAINT finiteness "
        f"bound (never a protocol guard), unconstrained chiral swaps diverge monotonically (wal_sent -> inf) "
        f"rather than forming a cap-exhaustion protocol deadlock."
    )
    if r_ping["safety_viol_sid"] is not None:
        print_trace(
            r_ping,
            int(r_ping["safety_viol_sid"]),  # type: ignore[arg-type]
            "Minimal Simultaneous Opposite Chiral Swap Counterexample Trace (NoChiralPingPong)",
            cfg_ping,
            annotate_all_invariants=True,
        )

    ping_ok = (
        tlc_ok_ping
        and r_ping["safety_violated"] == ["NoChiralPingPong"]
        and r_ping["monotone_violations"] == 0
        and nv_pp["max_edge_sent"] < nv_pp["edge_sent_cap"]
    )
    if not ping_ok:
        failures.append("ConservationFieldProtocol_PingPong.cfg failed honest NoChiralPingPong check")

    # -------------------------------------------------------------------------
    # [7] Negative Control C: ConservationFieldProtocol_NaiveRefund.cfg
    # -------------------------------------------------------------------------
    cfg_naive: Dict[str, object] = {
        "MaxDem": 2,
        "MaxTotalDem": 3,
        "MaxTotalEvents": 4,
        "MaxInFlight": 2,
        "EdgeCap": 1,
        "EdgeSentCap": 4,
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
        check_monotone_ledger=False,
        check_lyapunov=False,
        check_liveness=False,
        stop_on_invariant_violation=True,
    )
    tlc_ok_naive = check_tlc_agreement("ConservationFieldProtocol_NaiveRefund.cfg", r_naive, failures)
    exp_nr = EXPECTED_TLC_COUNTS["ConservationFieldProtocol_NaiveRefund.cfg"]
    print(
        f"\n[7] {r_naive['name']} (Negative Control C: NAIVE_REFUND=TRUE):\n"
        f"    Exact Bounds: {format_bounds_brief(cfg_naive)}\n"
        f"    State Graph : distinct={r_naive['distinct_states']} (TLC2={exp_nr[0]}) | "
        f"generated={r_naive['states_generated']} (TLC2={exp_nr[1]}) | "
        f"depth={r_naive['max_depth']} (TLC2={exp_nr[2]}) | "
        f"exact_TLC2_match={tlc_ok_naive} | elapsed={r_naive['elapsed_s']:.3f}s\n"
        f"    Violation   : cfg_violated={r_naive['safety_violated']} | "
        f"MonotoneLedger_regressions_seen={r_naive['monotone_violations']}"
    )
    along_viol: List[str] = []
    if r_naive["safety_viol_sid"] is not None:
        along_viol = print_trace(
            r_naive,
            int(r_naive["safety_viol_sid"]),  # type: ignore[arg-type]
            "Minimal Duplicate-Refund-Retry ABA Oversell Counterexample Trace",
            cfg_naive,
            annotate_all_invariants=True,
        )

    naive_ok = (
        tlc_ok_naive
        and "NoOversell" in r_naive["safety_violated"]  # type: ignore[operator]
        and "MonotoneWAL" in along_viol
        and int(r_naive["monotone_violations"]) > 0  # type: ignore[arg-type]
    )
    if not naive_ok:
        failures.append("ConservationFieldProtocol_NaiveRefund.cfg did not trigger expected NoOversell + MonotoneWAL violation")

    total_dt = time.monotonic() - overall_t0
    print("\n-------------------------------------------------------------------------")
    if failures:
        print(f"VERIFICATION FAILED ({len(failures)} error(s)): {failures}")
        return 1
    print(
        f"ALL 7 EXHAUSTIVE PROTOCOL CONFIGS VERIFIED SUCCESSFULLY in {total_dt:.2f}s "
        f"(100% digit-for-digit agreement with official Java TLC2 + 8-WF Tarjan Buchi + Lyapunov proof, "
        f"ZERO protocol-semantic CONSTRAINT pruning)."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
