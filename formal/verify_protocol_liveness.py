#!/usr/bin/env python3
"""
Zero-dependency, pure-stdlib exhaustive BFS + Iterative Tarjan (Pure 8-WF FairSpec)
+ Generalized 2x2 Discrete Lyapunov model checker for the protocol-level TLA+
specification formal/ConservationFieldProtocol.tla.

Parses TLC .cfg files directly from formal/ with ZERO external TLC CONSTRAINT
pruning (all finiteness bounds are self-contained inside Next and verified in TypeOK):
  1. ConservationFieldProtocol.cfg                  (Positive Slice 1: MaxFaults=1 Drop|Dup|Crash + 2D Coalesce)
  2. ConservationFieldProtocol_DropDup.cfg          (Positive Slice 2: MaxFaults=2 Drop+Dup + 2D Coalesce)
  3. ConservationFieldProtocol_CrashReboot.cfg      (Positive Slice 3: MaxFaults=2 Crash+Drop/Dup, MaxTotalDem=3 + 2D Coalesce)
  4. ConservationFieldProtocol_ConcurrentRefund.cfg (Positive Slice 4: MaxRefunds=2 Concurrent Refund+Retry + 2D Coalesce)
  5. ConservationFieldProtocol_FaultRefund.cfg      (Positive Slice 5: Crash/Active-Healing + Drop + Refund/Retry, InitQuota=<<1,0>>|<<0,1>>, MaxTotalDem=2 + 2D Coalesce)
  6. ConservationFieldProtocol_HighSupply.cfg       (Positive Slice 6: Parametric Supply=<<4,1>> >= 3, Round-2 <<2,1>>|<<2,0>> & <<1,0>>|<<2,0>> @ PendingDem=2 + 2D Coalesce)
  7. ConservationFieldProtocol_NoCoalesce.cfg       (Negative Control A: ENABLE_COALESCE=FALSE -> 2D split starvation)
  8. ConservationFieldProtocol_PingPong.cfg         (Negative Control B: ALLOW_PINGPONG=TRUE -> simultaneous chiral swap)
  9. ConservationFieldProtocol_NonMonotoneRefund.cfg(Negative Control C1: DECREMENT_WAL_ON_REFUND=TRUE, OMIT_REFUND_DEDUP=FALSE)
 10. ConservationFieldProtocol_NaiveRefund.cfg      (Negative Control C2: DECREMENT_WAL_ON_REFUND=FALSE, OMIT_REFUND_DEDUP=TRUE)
  + Syntax/bounds/equivalence check on ConservationFieldProtocol_FullMultiFault.cfg (simulation config).

Scope note:
  This script is an independent pure-Python model checker for the finite TLA+
  specification ConservationFieldProtocol.tla under self-contained WireBufferBoundsOK
  finiteness guards (with discrete Lyapunov weights calibrated for parametric finite
  2x2 instances and conditional pure-WF_vars FairSpec liveness under finite disturbance
  budgets). It is not a deductive arbitrary-(N, D) proof and not a code-level
  refinement proof of the Go/Python runtime implementations.

Run in isolated stdlib mode (Python 3.9+):
    python3 -I -B formal/verify_protocol_liveness.py
"""
from __future__ import annotations

from array import array
from collections import deque
import gc
from pathlib import Path
import sys
import time
from typing import Dict, List, Optional, Tuple

FORMAL_DIR = Path(__file__).resolve().parent

def init_quota_from_cfg(cfg: Dict[str, object]) -> Tuple[Tuple[int, int], Tuple[int, int]]:
    return (
        (int(cfg["InitQuota1_d1"]), int(cfg["InitQuota1_d2"])),  # type: ignore[arg-type]
        (int(cfg["InitQuota2_d1"]), int(cfg["InitQuota2_d2"])),  # type: ignore[arg-type]
    )


def total_init_from_cfg(cfg: Dict[str, object]) -> Tuple[int, int]:
    iq = init_quota_from_cfg(cfg)
    return (iq[0][0] + iq[1][0], iq[0][1] + iq[1][1])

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

# Lightweight action-kind tags for fast BFS transition counting without f-string allocation:
ACT_CONSUME = 1
ACT_CAUSAL = 2
ACT_COALESCE = 3
ACT_ECHO = 4
ACT_RETX = 5
ACT_DELIVER_CTRL = 6
ACT_DELIVER_ACK = 7
ACT_DEMAND = 8
ACT_DROP = 9
ACT_DUP = 10
ACT_CRASH = 11
ACT_REFUND_NORMAL = 12
ACT_REFUND_HEALING = 13
ACT_RETRY_REFUND_NORMAL = 14
ACT_RETRY_REFUND_HEALING = 15
ACT_IDLE = 16

# 8 per-node / per-action weak fairness obligations in FairSpec (zero SF_vars):
#   Bits 0..3: WF_vars(NodeProgress(1..2)), WF_vars(NodeRetransmit(1..2))
#   Bits 4..7: WF_vars(DeliverCtrlTo(1..2)), WF_vars(DeliverAckTo(1..2))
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
SF_OBLIGATION_MASK: int = 0b00000000
WF_OBLIGATION_MASK: int = 0b11111111
ALL_WF_MASK: int = (1 << len(WF_NAMES)) - 1


def parse_tlc_cfg(cfg_path: Path) -> Dict[str, object]:
    """Parse SPECIFICATION, CONSTANTS, CONSTRAINT(S), INVARIANT(S), and PROPERTY/PROPERTIES from a TLC .cfg file."""
    spec_name = ""
    constants: Dict[str, object] = {}
    constraints: List[str] = []
    invariants: List[str] = []
    properties: List[str] = []
    mode = ""

    for raw_line in cfg_path.read_text(encoding="utf-8").splitlines():
        line = raw_line.split("\\*", 1)[0].strip()
        if not line:
            continue
        if line.startswith("SPECIFICATION "):
            spec_name = line.split(None, 1)[1].strip()
            mode = ""
            continue
        if line == "SPECIFICATION":
            mode = "SPECIFICATION"
            continue
        if line in ("CONSTANT", "CONSTANTS"):
            mode = "CONSTANTS"
            continue
        if line in ("CONSTRAINT", "CONSTRAINTS"):
            mode = "CONSTRAINTS"
            continue
        if line.startswith("CONSTRAINT "):
            constraints.append(line.split(None, 1)[1].strip())
            mode = ""
            continue
        if line in ("INVARIANT", "INVARIANTS"):
            mode = "INVARIANTS"
            continue
        if line.startswith("INVARIANT "):
            invariants.append(line.split(None, 1)[1].strip())
            mode = ""
            continue
        if line in ("PROPERTY", "PROPERTIES"):
            mode = "PROPERTIES"
            continue
        if line.startswith("PROPERTY "):
            properties.append(line.split(None, 1)[1].strip())
            mode = ""
            continue

        if mode == "SPECIFICATION":
            spec_name = line
            mode = ""
        elif mode == "CONSTANTS" and "=" in line:
            k, v = [p.strip() for p in line.split("=", 1)]
            if v == "TRUE":
                constants[k] = True
            elif v == "FALSE":
                constants[k] = False
            else:
                constants[k] = int(v)
        elif mode == "CONSTRAINTS":
            constraints.append(line)
        elif mode == "INVARIANTS":
            invariants.append(line)
        elif mode == "PROPERTIES":
            properties.append(line)

    return {
        "spec": spec_name,
        "constants": constants,
        "constraints": tuple(constraints),
        "invariants": tuple(invariants),
        "properties": tuple(properties),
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
    """Canonical alphabetical field order for deterministic set representation:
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


def node_avail(node: NodeTuple, idx: int, init_quota: Tuple[Vec2, Vec2]) -> Vec2:
    iq0, iq1 = init_quota[idx]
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
    val = dem_i - wc[0]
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
    ack_st: StampTuple,
    req_ack: bool,
) -> PacketTuple:
    rv: Vec2 = src_node[N_RV]  # type: ignore[assignment]
    dem_i = int(src_node[N_DEM])  # type: ignore[arg-type]
    heal = bool(src_node[N_HEAL])
    return (
        src_idx + 1,
        dst_idx + 1,
        s_vec,
        rv,
        a_vec,
        dem_i,
        p_val,
        heal,
        req_ack,
        stamp_val,
        ack_st,
    )


def check_wire_buffer_constraint_reason(state: StateTuple, cfg: Dict[str, object]) -> int:
    """Explicit TLC model-checking state-space finiteness CONSTRAINT (never read by protocol guards).
    Returns 0 if inside WireBufferConstraint, else integer reason code:
      1: MaxTotalDem exceeded
      2: MaxTotalEvents exceeded
      3: MaxInFlight exceeded
      4: EdgeSentCap exceeded
    """
    n0, n1, inflight, (_, _, _, refunds) = state
    dem_sum = int(n0[N_DEM]) + int(n1[N_DEM])  # type: ignore[arg-type]
    if dem_sum > int(cfg["MaxTotalDem"]):  # type: ignore[arg-type]
        return 1
    if dem_sum + refunds > int(cfg["MaxTotalEvents"]):  # type: ignore[arg-type]
        return 2
    if len(inflight) > int(cfg["MaxInFlight"]):  # type: ignore[arg-type]
        return 3
    edge_sent_cap = int(cfg["EdgeSentCap"])  # type: ignore[arg-type]
    ws0: Vec2 = n0[N_WS]  # type: ignore[assignment]
    ws1: Vec2 = n1[N_WS]  # type: ignore[assignment]
    if (
        ws0[0] > edge_sent_cap
        or ws0[1] > edge_sent_cap
        or ws1[0] > edge_sent_cap
        or ws1[1] > edge_sent_cap
    ):
        return 4
    return 0


def wire_buffer_constraint(state: StateTuple, cfg: Dict[str, object]) -> bool:
    return check_wire_buffer_constraint_reason(state, cfg) == 0


def snapshot_event_count(
    st_tup: StampTuple,
    d_val: int,
    p_val: int,
    a_vec: Vec2,
    r_vec: Vec2,
    s_vec: Vec2,
    iq0: int,
) -> int:
    if st_tup[0] < 0:
        return -1
    wc_snap = d_val - p_val
    wr_snap = a_vec[0] - r_vec[0] + s_vec[0] + wc_snap - iq0
    return st_tup[0] + d_val + wc_snap + wr_snap


def lyapunov_potential(state: StateTuple, cfg: Dict[str, object]) -> int:
    """Discrete Lyapunov potential Phi(s) in Nat generalized for parametric finite 2D supply and multi-bundle demand.
    Contains zero (TransferBound - TotalSent) fuel and zero repair/fault budgets.
    """
    n0, n1, inflight, _ = state
    nodes = (n0, n1)
    init_quota = init_quota_from_cfg(cfg)
    total_init = (init_quota[0][0] + init_quota[1][0], init_quota[0][1] + init_quota[1][1])
    max_dem = int(cfg["MaxDem"])  # type: ignore[arg-type]

    wc0: Vec2 = n0[N_WC]  # type: ignore[assignment]
    wr0: Vec2 = n0[N_WR]  # type: ignore[assignment]
    wc1: Vec2 = n1[N_WC]  # type: ignore[assignment]
    wr1: Vec2 = n1[N_WR]  # type: ignore[assignment]
    snc0 = (wc0[0] - wr0[0]) + (wc1[0] - wr1[0])
    snc1 = (wc0[1] - wr0[1]) + (wc1[1] - wr1[1])
    l1_sup = max(0, total_init[0] - snc0) + max(0, total_init[1] - snc1)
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
            nodes[i][N_RV],  # type: ignore[arg-type]
            init_quota[1 - i][0],
        )
        for i in (0, 1)
    ]
    eg = [max(0, ev[1 - i] - obs_ev[i]) for i in (0, 1)]
    stale = [0, 0]
    for i in (0, 1):
        if bool(nodes[i][N_UCTRL]) and eg[i] > 0:
            tx_st: StampTuple = nodes[i][N_TXPKT][9]  # type: ignore[index]
            ws_i: Vec2 = nodes[i][N_WS]  # type: ignore[assignment]
            iq_peer0 = init_quota[1 - i][0]
            for m in inflight:
                if m[1] == i + 1 and m[10] >= tx_st and m[3] == ws_i:
                    if snapshot_event_count(m[9], m[5], m[6], m[4], m[3], m[2], iq_peer0) == obs_ev[i]:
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
        iq = init_quota[i]
        pd = pending_dem(ni)
        wci: Vec2 = ni[N_WC]  # type: ignore[assignment]
        wri: Vec2 = ni[N_WR]  # type: ignore[assignment]
        wsi: Vec2 = ni[N_WS]  # type: ignore[assignment]
        wsj: Vec2 = nj[N_WS]  # type: ignore[assignment]
        dem_i = int(ni[N_DEM])  # type: ignore[arg-type]
        rk = 2 * dem_i + (i + 1)
        for d in (0, 1):
            cb = max(0, iq[d] + wri[d] + wsj[d] - wsi[d] - wci[d])
            utility += (100 + rk) * (cb if cb <= pd else pd)
    ceiling = 4 * max_dem * (105 + 2 * max_dem)
    l3 = max(0, ceiling - utility)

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


def can_consume_locally(node: NodeTuple, idx: int, init_quota: Tuple[Vec2, Vec2]) -> bool:
    if bool(node[N_HEAL]) or pending_dem(node) < 1:
        return False
    a0, a1 = node_avail(node, idx, init_quota)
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
    node: NodeTuple,
    idx: int,
    dim: int,
    cfg: Dict[str, object],
    init_quota: Optional[Tuple[Vec2, Vec2]] = None,
) -> bool:
    iq = init_quota if init_quota is not None else init_quota_from_cfg(cfg)
    if can_consume_locally(node, idx, iq):
        return False
    ws: Vec2 = node[N_WS]  # type: ignore[assignment]
    orv: Vec2 = node[N_ORV]  # type: ignore[assignment]
    if not (ws[dim] - orv[dim] < int(cfg["EdgeCap"]) and ws[dim] < int(cfg["EdgeSentCap"])):  # type: ignore[arg-type]
        return False
    a = node_avail(node, idx, iq)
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
    local_reserve = pd
    if a[dim] - local_reserve < 1:
        return False
    du = 0 if pd == 0 else 1 + pd
    dv = 1 + opend
    return a[dim] * dv > ahat * du


def can_coalesce_transfer(
    node: NodeTuple,
    idx: int,
    dim: int,
    cfg: Dict[str, object],
    init_quota: Optional[Tuple[Vec2, Vec2]] = None,
) -> bool:
    if not bool(cfg["ENABLE_COALESCE"]):
        return False
    iq = init_quota if init_quota is not None else init_quota_from_cfg(cfg)
    if can_consume_locally(node, idx, iq):
        return False
    ws: Vec2 = node[N_WS]  # type: ignore[assignment]
    orv: Vec2 = node[N_ORV]  # type: ignore[assignment]
    if not (ws[dim] - orv[dim] < int(cfg["EdgeCap"]) and ws[dim] < int(cfg["EdgeSentCap"])):  # type: ignore[arg-type]
        return False
    a = node_avail(node, idx, iq)
    if bool(node[N_HEAL]) or a[0] < 0 or a[1] < 0 or not peer_healthy_and_synced(node):
        return False
    d2 = 1 - dim
    pd = pending_dem(node)
    opend = int(node[N_OPEND])  # type: ignore[arg-type]
    if not (1 <= a[dim] <= pd and a[d2] == 0 and pd > 0 and opend > 0):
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


def can_outbound_transfer(
    node: NodeTuple,
    idx: int,
    cfg: Dict[str, object],
    init_quota: Optional[Tuple[Vec2, Vec2]] = None,
) -> bool:
    iq = init_quota if init_quota is not None else init_quota_from_cfg(cfg)
    return (
        can_causal_transfer(node, idx, 0, cfg, iq)
        or can_causal_transfer(node, idx, 1, cfg, iq)
        or can_coalesce_transfer(node, idx, 0, cfg, iq)
        or can_coalesce_transfer(node, idx, 1, cfg, iq)
    )


def can_emit_echo(
    node: NodeTuple,
    idx: int,
    cfg: Dict[str, object],
    init_quota: Optional[Tuple[Vec2, Vec2]] = None,
) -> bool:
    iq = init_quota if init_quota is not None else init_quota_from_cfg(cfg)
    if can_consume_locally(node, idx, iq) or can_outbound_transfer(node, idx, cfg, iq):
        return False
    if bool(node[N_DP]) and (not bool(node[N_UCTRL])):
        return True
    return bool(node[N_NA])


def needs_local_retransmit(
    node: NodeTuple,
    idx: int,
    cfg: Dict[str, object],
    init_quota: Optional[Tuple[Vec2, Vec2]] = None,
) -> bool:
    iq = init_quota if init_quota is not None else init_quota_from_cfg(cfg)
    return (
        bool(node[N_UCTRL])
        and (not can_consume_locally(node, idx, iq))
        and (not can_outbound_transfer(node, idx, cfg, iq))
        and (not can_emit_echo(node, idx, cfg, iq))
    )


def apply_packet_on_node(
    dst: int, nd: NodeTuple, msg: PacketTuple, init_quota: Tuple[Vec2, Vec2]
) -> NodeTuple:
    iq = init_quota[dst]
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
    return set_node(nd, upd)


def apply_packet_at_receiver(
    state: StateTuple,
    msg: PacketTuple,
    next_inflight: InFlightTuple,
    next_dups: int,
    init_quota: Tuple[Vec2, Vec2],
) -> StateTuple:
    n0, n1, _, (drops, _, crashes, refunds) = state
    dst = msg[1] - 1
    if dst == 0:
        return (
            apply_packet_on_node(0, n0, msg, init_quota),
            n1,
            next_inflight,
            (drops, next_dups, crashes, refunds),
        )
    return (
        n0,
        apply_packet_on_node(1, n1, msg, init_quota),
        next_inflight,
        (drops, next_dups, crashes, refunds),
    )


NodePlanTuple = Tuple[
    Tuple[Tuple[int, int, NodeTuple, Optional[PacketTuple]], ...],  # prog_steps
    Optional[PacketTuple],                                          # retx_pkt
    Optional[NodeTuple],                                            # demand_node
    Optional[NodeTuple],                                            # crash_node
    Tuple[Tuple[int, int, NodeTuple], ...],                         # refund_candidates: (bit, act_kind, new_node)
    Tuple[Tuple[int, NodeTuple], ...],                              # retry_steps: (act_kind, new_node)
    bool,                                                           # has_prot
]
NodeInvInfoTuple = Tuple[bool, Vec2, bool, int]  # (type_ok_node, avail_vec, mono_wal_node, app_cnt)


class ConfigEvalCache:
    """Lossless per-config memoization of purely local single-node transitions, packet multiset ops,
    and per-node/per-packet invariant predicates. Zero state-space approximation.
    """

    def __init__(self, cfg: Dict[str, object]) -> None:
        self.cfg = cfg
        self.max_dem = int(cfg["MaxDem"])  # type: ignore[arg-type]
        self.max_total_dem = int(cfg["MaxTotalDem"])  # type: ignore[arg-type]
        self.max_total_events = int(cfg["MaxTotalEvents"])  # type: ignore[arg-type]
        self.max_inflight = int(cfg["MaxInFlight"])  # type: ignore[arg-type]
        self.edge_sent_cap = int(cfg["EdgeSentCap"])  # type: ignore[arg-type]
        self.max_drops = int(cfg["MaxDrops"])  # type: ignore[arg-type]
        self.max_dups = int(cfg["MaxDups"])  # type: ignore[arg-type]
        self.max_crashes = int(cfg["MaxCrashes"])  # type: ignore[arg-type]
        self.max_faults = int(cfg["MaxFaults"])  # type: ignore[arg-type]
        self.max_refunds = int(cfg["MaxRefunds"])  # type: ignore[arg-type]
        self.dec_wal = bool(cfg["DECREMENT_WAL_ON_REFUND"])
        self.omit_dedup = bool(cfg["OMIT_REFUND_DEDUP"])
        self.init_quota = init_quota_from_cfg(cfg)
        self.total_init = total_init_from_cfg(cfg)
        self.max_ctr = max(self.max_dem, self.total_init[0], self.total_init[1]) + self.max_refunds + self.max_dups + 2
        self.full_ref_mask = (1 << self.max_refunds) - 1

        self.node_plans: Dict[Tuple[int, NodeTuple], NodePlanTuple] = {}
        self.recv_cache: Dict[Tuple[int, NodeTuple, PacketTuple], NodeTuple] = {}
        self.add_pkt_cache: Dict[Tuple[InFlightTuple, PacketTuple], InFlightTuple] = {}
        self.rem_pkt_cache: Dict[Tuple[InFlightTuple, PacketTuple], InFlightTuple] = {}
        self.pkt_valid_cache: Dict[PacketTuple, bool] = {}
        self.inf_valid_cache: Dict[InFlightTuple, bool] = {}
        self.node_inv_cache: Dict[Tuple[int, NodeTuple], NodeInvInfoTuple] = {}

    def add_pkt(self, inflight: InFlightTuple, pkt: PacketTuple) -> InFlightTuple:
        key = (inflight, pkt)
        res = self.add_pkt_cache.get(key)
        if res is None:
            res = add_packet(inflight, pkt)
            self.add_pkt_cache[key] = res
        return res

    def rem_pkt(self, inflight: InFlightTuple, pkt: PacketTuple) -> InFlightTuple:
        key = (inflight, pkt)
        res = self.rem_pkt_cache.get(key)
        if res is None:
            res = remove_packet(inflight, pkt)
            self.rem_pkt_cache[key] = res
        return res

    def recv_on_node(self, dst: int, nd: NodeTuple, msg: PacketTuple) -> NodeTuple:
        key = (dst, nd, msg)
        res = self.recv_cache.get(key)
        if res is None:
            res = apply_packet_on_node(dst, nd, msg, self.init_quota)
            self.recv_cache[key] = res
        return res

    def valid_stamp(self, st: StampTuple) -> bool:
        return (
            -1 <= st[0] <= self.max_crashes
            and 0 <= st[1] <= 1
            and 0 <= st[2] <= self.max_dem
            and st[3] >= 0
        )

    def valid_pkt(self, m: PacketTuple) -> bool:
        res = self.pkt_valid_cache.get(m)
        if res is None:
            mc = self.max_ctr
            res = (
                m[0] in (1, 2)
                and m[1] in (1, 2)
                and m[0] != m[1]
                and m[2][0] >= 0 and m[2][1] >= 0
                and m[3][0] >= 0 and m[3][1] >= 0
                and -mc <= m[4][0] <= mc and -mc <= m[4][1] <= mc
                and 0 <= m[5] <= self.max_dem
                and 0 <= m[6] <= mc
                and self.valid_stamp(m[9])
                and self.valid_stamp(m[10])
            )
            self.pkt_valid_cache[m] = res
        return res

    def valid_inflight(self, inflight: InFlightTuple) -> bool:
        res = self.inf_valid_cache.get(inflight)
        if res is None:
            res = all(self.valid_pkt(m) for m in inflight)
            self.inf_valid_cache[inflight] = res
        return res

    def get_node_inv_info(self, idx: int, ni: NodeTuple) -> NodeInvInfoTuple:
        key = (idx, ni)
        res = self.node_inv_cache.get(key)
        if res is not None:
            return res
        a = node_avail(ni, idx, self.init_quota)
        wc: Vec2 = ni[N_WC]  # type: ignore[assignment]
        wr: Vec2 = ni[N_WR]  # type: ignore[assignment]
        ws: Vec2 = ni[N_WS]  # type: ignore[assignment]
        rv: Vec2 = ni[N_RV]  # type: ignore[assignment]
        od: Vec2 = ni[N_OD]  # type: ignore[assignment]
        orf: Vec2 = ni[N_ORF]  # type: ignore[assignment]
        mc = self.max_ctr
        type_ok_node = (
            0 <= int(ni[N_EP]) <= self.max_crashes  # type: ignore[arg-type]
            and 0 <= int(ni[N_DEM]) <= self.max_dem  # type: ignore[arg-type]
            and (int(ni[N_APP]) & ~self.full_ref_mask) == 0  # type: ignore[arg-type]
            and (int(ni[N_ISS]) & ~self.full_ref_mask) == 0  # type: ignore[arg-type]
            and 0 <= int(ni[N_ODEM]) <= self.max_dem  # type: ignore[arg-type]
            and 0 <= int(ni[N_OPEND]) <= mc  # type: ignore[arg-type]
            and self.valid_stamp(ni[N_OSTAMP])  # type: ignore[arg-type]
            and ((not bool(ni[N_UCTRL])) or self.valid_pkt(ni[N_TXPKT]))  # type: ignore[arg-type]
            and 0 <= wc[0] <= mc and 0 <= wc[1] <= mc
            and 0 <= wr[0] <= mc and 0 <= wr[1] <= mc
            and 0 <= od[0] <= mc and 0 <= od[1] <= mc
            and 0 <= orf[0] <= mc and 0 <= orf[1] <= mc
            and -mc <= a[0] <= mc and -mc <= a[1] <= mc
            and 0 <= ws[0] <= self.edge_sent_cap and 0 <= ws[1] <= self.edge_sent_cap
            and rv[0] >= 0 and rv[1] >= 0
        )
        wch: Vec2 = ni[N_WCH]  # type: ignore[assignment]
        wrh: Vec2 = ni[N_WRH]  # type: ignore[assignment]
        wsh: Vec2 = ni[N_WSH]  # type: ignore[assignment]
        mono_node = (
            wc[0] >= wch[0] and wc[1] >= wch[1]
            and wr[0] >= wrh[0] and wr[1] >= wrh[1]
            and ws[0] >= wsh[0] and ws[1] >= wsh[1]
        )
        app_cnt = bit_count(int(ni[N_APP]))  # type: ignore[arg-type]
        res = (type_ok_node, a, mono_node, app_cnt)
        self.node_inv_cache[key] = res
        return res

    def get_node_plan(self, i: int, ni: NodeTuple) -> NodePlanTuple:
        key = (i, ni)
        plan = self.node_plans.get(key)
        if plan is not None:
            return plan

        cfg = self.cfg
        iq = self.init_quota
        j = 1 - i
        wf_bit = 1 << i
        prog: List[Tuple[int, int, NodeTuple, Optional[PacketTuple]]] = []

        if can_consume_locally(ni, i, iq):
            wc: Vec2 = ni[N_WC]  # type: ignore[assignment]
            wch: Vec2 = ni[N_WCH]  # type: ignore[assignment]
            od: Vec2 = ni[N_OD]  # type: ignore[assignment]
            new_c: Vec2 = (wc[0] + 1, wc[1] + 1)
            rem_p = max(0, pending_dem(ni) - 1)
            a = node_avail(ni, i, iq)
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
            prog.append((ACT_CONSUME, wf_bit, set_node(ni, upd), None))

        for d in (0, 1):
            if can_causal_transfer(ni, i, d, cfg, iq):
                ws: Vec2 = ni[N_WS]  # type: ignore[assignment]
                wsh: Vec2 = ni[N_WSH]  # type: ignore[assignment]
                new_s: Vec2 = (ws[0] + (1 if d == 0 else 0), ws[1] + (1 if d == 1 else 0))
                a = node_avail(ni, i, iq)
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
                prog.append((ACT_CAUSAL, wf_bit, set_node(ni, upd), pkt))

        for d in (0, 1):
            if can_coalesce_transfer(ni, i, d, cfg, iq):
                ws = ni[N_WS]  # type: ignore[assignment]
                wsh = ni[N_WSH]  # type: ignore[assignment]
                new_s = (ws[0] + (1 if d == 0 else 0), ws[1] + (1 if d == 1 else 0))
                a = node_avail(ni, i, iq)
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
                prog.append((ACT_COALESCE, wf_bit, set_node(ni, upd), pkt))

        if can_emit_echo(ni, i, cfg, iq):
            open_new = bool(ni[N_DP]) and (not bool(ni[N_UCTRL]))
            a = node_avail(ni, i, iq)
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
            prog.append((ACT_ECHO, wf_bit, set_node(ni, upd), pkt))

        retx_pkt: Optional[PacketTuple] = (
            ni[N_TXPKT] if needs_local_retransmit(ni, i, cfg, iq) else None  # type: ignore[assignment]
        )

        dem_i = int(ni[N_DEM])  # type: ignore[arg-type]
        demand_node: Optional[NodeTuple] = None
        if dem_i < self.max_dem:
            a = node_avail(ni, i, iq)
            pd = pending_dem(ni)
            need_net = bool(ni[N_HEAL]) or (a[0] < pd + 1) or (a[1] < pd + 1)
            upd = {N_DEM: dem_i + 1}
            if need_net:
                upd[N_DP] = True
            demand_node = set_node(ni, upd)

        rv_i: Vec2 = ni[N_RV]  # type: ignore[assignment]
        crash_node: Optional[NodeTuple] = None
        if self.max_crashes > 0 and (durable_wal_counter(ni) > 0 or rv_i[0] > 0 or rv_i[1] > 0):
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
            crash_node = set_node(ni, upd)

        refund_cands: List[Tuple[int, int, NodeTuple]] = []
        wc_i: Vec2 = ni[N_WC]  # type: ignore[assignment]
        wr_i: Vec2 = ni[N_WR]  # type: ignore[assignment]
        is_healing = bool(ni[N_HEAL])
        if self.max_refunds > 0 and (wc_i[0] - wr_i[0] >= 1) and (wc_i[1] - wr_i[1] >= 1):
            iss_i = int(ni[N_ISS])  # type: ignore[arg-type]
            ref_act = ACT_REFUND_HEALING if is_healing else ACT_REFUND_NORMAL
            for rid in range(1, self.max_refunds + 1):
                bit = 1 << (rid - 1)
                if not (iss_i & bit):
                    orf: Vec2 = ni[N_ORF]  # type: ignore[assignment]
                    upd = {
                        N_ISS: iss_i | bit,
                        N_ORF: (orf[0] + 1, orf[1] + 1),
                    }
                    if not self.dec_wal:
                        if not self.omit_dedup:
                            new_app = int(ni[N_APP]) | bit  # type: ignore[arg-type]
                            cnt = bit_count(new_app)
                            wrh: Vec2 = ni[N_WRH]  # type: ignore[assignment]
                            upd[N_APP] = new_app
                            upd[N_WR] = (cnt, cnt)
                            upd[N_WRH] = (max(wrh[0], cnt), max(wrh[1], cnt))
                        else:
                            new_ret: Vec2 = (wr_i[0] + 1, wr_i[1] + 1)
                            wrh = ni[N_WRH]  # type: ignore[assignment]
                            upd[N_WR] = new_ret
                            upd[N_WRH] = (max(wrh[0], new_ret[0]), max(wrh[1], new_ret[1]))
                    else:
                        if not self.omit_dedup:
                            upd[N_APP] = int(ni[N_APP]) | bit  # type: ignore[arg-type]
                        upd[N_WC] = (wc_i[0] - 1, wc_i[1] - 1)
                    if int(ni[N_OPEND]) > 0 or bool(ni[N_OHEAL]):  # type: ignore[arg-type]
                        upd[N_DP] = True
                    refund_cands.append((bit, ref_act, set_node(ni, upd)))

        retry_list: List[Tuple[int, NodeTuple]] = []
        iss_i = int(ni[N_ISS])  # type: ignore[arg-type]
        if self.max_refunds > 0 and iss_i != 0:
            retry_act = ACT_RETRY_REFUND_HEALING if is_healing else ACT_RETRY_REFUND_NORMAL
            for rid in range(1, self.max_refunds + 1):
                bit = 1 << (rid - 1)
                if iss_i & bit:
                    upd = {}
                    if not self.omit_dedup:
                        if not self.dec_wal:
                            new_app = int(ni[N_APP]) | bit  # type: ignore[arg-type]
                            cnt = bit_count(new_app)
                            wrh = ni[N_WRH]  # type: ignore[assignment]
                            upd[N_APP] = new_app
                            upd[N_WR] = (cnt, cnt)
                            upd[N_WRH] = (max(wrh[0], cnt), max(wrh[1], cnt))
                    else:
                        if not self.dec_wal:
                            wr_cur: Vec2 = ni[N_WR]  # type: ignore[assignment]
                            wrh = ni[N_WRH]  # type: ignore[assignment]
                            new_ret = (wr_cur[0] + 1, wr_cur[1] + 1)
                            upd[N_WR] = new_ret
                            upd[N_WRH] = (max(wrh[0], new_ret[0]), max(wrh[1], new_ret[1]))
                            if int(ni[N_OPEND]) > 0 or bool(ni[N_OHEAL]):  # type: ignore[arg-type]
                                upd[N_DP] = True
                        else:
                            wc_cur: Vec2 = ni[N_WC]  # type: ignore[assignment]
                            if wc_cur[0] >= 1 and wc_cur[1] >= 1:
                                upd[N_WC] = (wc_cur[0] - 1, wc_cur[1] - 1)
                                upd[N_DP] = True
                    nn = set_node(ni, upd) if upd else ni
                    retry_list.append((retry_act, nn))

        prog_tup = tuple(prog)
        has_prot = bool(prog_tup) or (retx_pkt is not None)
        plan = (
            prog_tup,
            retx_pkt,
            demand_node,
            crash_node,
            tuple(refund_cands),
            tuple(retry_list),
            has_prot,
        )
        self.node_plans[key] = plan
        return plan


def generate_transitions_cached(
    state: StateTuple, cache: ConfigEvalCache
) -> List[Tuple[int, int, bool, StateTuple]]:
    """Generate all TLA+ Next transitions in exact action-evaluation order using memoized local node plans."""
    n0, n1, inflight, cnt = state
    drops, dups, crashes, refunds = cnt
    inf_len = len(inflight)
    max_inf = cache.max_inflight
    dem_sum = int(n0[N_DEM]) + int(n1[N_DEM])  # type: ignore[arg-type]
    p0 = cache.get_node_plan(0, n0)
    p1 = cache.get_node_plan(1, n1)
    out: List[Tuple[int, int, bool, StateTuple]] = []

    # 1. \E i \in Nodes : NodeProgress(i)
    for act_k, wf_b, nn0, pkt in p0[0]:
        if pkt is None:
            out.append((act_k, wf_b, True, (nn0, n1, inflight, cnt)))
        elif inf_len < max_inf or pkt in inflight:
            out.append((act_k, wf_b, True, (nn0, n1, cache.add_pkt(inflight, pkt), cnt)))
    for act_k, wf_b, nn1, pkt in p1[0]:
        if pkt is None:
            out.append((act_k, wf_b, True, (n0, nn1, inflight, cnt)))
        elif inf_len < max_inf or pkt in inflight:
            out.append((act_k, wf_b, True, (n0, nn1, cache.add_pkt(inflight, pkt), cnt)))

    # 2. \E i \in Nodes : NodeRetransmit(i)
    if inf_len + 1 < max_inf:
        if p0[1] is not None and p0[1] not in inflight:
            out.append((ACT_RETX, 1 << 2, False, (n0, n1, cache.add_pkt(inflight, p0[1]), cnt)))
        if p1[1] is not None and p1[1] not in inflight:
            out.append((ACT_RETX, 1 << 3, False, (n0, n1, cache.add_pkt(inflight, p1[1]), cnt)))

    # 3. \E i \in Nodes : DeliverTo(i) (DeliverCtrlTo(i) \/ DeliverAckTo(i))
    if inflight:
        for m in inflight:
            if m[1] == 1 and m[8]:
                out.append((
                    ACT_DELIVER_CTRL,
                    1 << 4,
                    True,
                    (cache.recv_on_node(0, n0, m), n1, cache.rem_pkt(inflight, m), cnt),
                ))
        for m in inflight:
            if m[1] == 1 and (not m[8]):
                out.append((
                    ACT_DELIVER_ACK,
                    1 << 6,
                    True,
                    (cache.recv_on_node(0, n0, m), n1, cache.rem_pkt(inflight, m), cnt),
                ))
        for m in inflight:
            if m[1] == 2 and m[8]:
                out.append((
                    ACT_DELIVER_CTRL,
                    1 << 5,
                    True,
                    (n0, cache.recv_on_node(1, n1, m), cache.rem_pkt(inflight, m), cnt),
                ))
        for m in inflight:
            if m[1] == 2 and (not m[8]):
                out.append((
                    ACT_DELIVER_ACK,
                    1 << 7,
                    True,
                    (n0, cache.recv_on_node(1, n1, m), cache.rem_pkt(inflight, m), cnt),
                ))

    # 4. EnvironmentOrFaultStep (Strictly Unfair: wf_bitmask = 0)
    if dem_sum < cache.max_total_dem and (dem_sum + refunds) < cache.max_total_events:
        if p0[2] is not None:
            out.append((ACT_DEMAND, 0, False, (p0[2], n1, inflight, cnt)))
        if p1[2] is not None:
            out.append((ACT_DEMAND, 0, False, (n0, p1[2], inflight, cnt)))

    total_faults = drops + dups + crashes
    if total_faults < cache.max_faults:
        if drops < cache.max_drops and inflight:
            next_cnt_drop = (drops + 1, dups, crashes, refunds)
            for m in inflight:
                out.append((ACT_DROP, 0, False, (n0, n1, cache.rem_pkt(inflight, m), next_cnt_drop)))

        if dups < cache.max_dups and inflight:
            next_cnt_dup = (drops, dups + 1, crashes, refunds)
            for m in inflight:
                if m[1] == 1:
                    out.append((ACT_DUP, 0, False, (cache.recv_on_node(0, n0, m), n1, inflight, next_cnt_dup)))
                else:
                    out.append((ACT_DUP, 0, False, (n0, cache.recv_on_node(1, n1, m), inflight, next_cnt_dup)))

        if crashes < cache.max_crashes:
            next_cnt_crash = (drops, dups, crashes + 1, refunds)
            if p0[3] is not None:
                out.append((ACT_CRASH, 0, False, (p0[3], n1, inflight, next_cnt_crash)))
            if p1[3] is not None:
                out.append((ACT_CRASH, 0, False, (n0, p1[3], inflight, next_cnt_crash)))

    if refunds < cache.max_refunds and (dem_sum + refunds) < cache.max_total_events and (p0[4] or p1[4]):
        iss_union = int(n0[N_ISS]) | int(n1[N_ISS])  # type: ignore[arg-type]
        next_cnt_ref = (drops, dups, crashes, refunds + 1)
        for bit, act_k, nn0 in p0[4]:
            if not (iss_union & bit):
                out.append((act_k, 0, False, (nn0, n1, inflight, next_cnt_ref)))
        for bit, act_k, nn1 in p1[4]:
            if not (iss_union & bit):
                out.append((act_k, 0, False, (n0, nn1, inflight, next_cnt_ref)))

    if dups < cache.max_dups and total_faults < cache.max_faults and (p0[5] or p1[5]):
        next_cnt_retry = (drops, dups + 1, crashes, refunds)
        for act_k, nn0 in p0[5]:
            out.append((act_k, 0, False, (nn0, n1, inflight, next_cnt_retry)))
        for act_k, nn1 in p1[5]:
            out.append((act_k, 0, False, (n0, nn1, inflight, next_cnt_retry)))

    # 5. IdleStep
    if not (p0[6] or p1[6] or inflight):
        out.append((ACT_IDLE, 0, False, state))

    return out


def generate_transitions_fast(
    state: StateTuple, cfg: Dict[str, object]
) -> List[Tuple[int, int, bool, StateTuple]]:
    return generate_transitions_cached(state, ConfigEvalCache(cfg))


def generate_transitions_labeled(
    state: StateTuple, cfg: Dict[str, object]
) -> List[Tuple[str, int, bool, StateTuple]]:
    """Reference human-readable labeled transition generator for trace reconstruction and self-checking."""
    n0, n1, inflight, (drops, dups, crashes, refunds) = state
    nodes = (n0, n1)
    iq = init_quota_from_cfg(cfg)
    max_inf = int(cfg["MaxInFlight"])  # type: ignore[arg-type]
    max_total_dem = int(cfg["MaxTotalDem"])  # type: ignore[arg-type]
    max_total_events = int(cfg["MaxTotalEvents"])  # type: ignore[arg-type]
    inf_len = len(inflight)
    dem_sum = int(n0[N_DEM]) + int(n1[N_DEM])  # type: ignore[arg-type]
    out: List[Tuple[str, int, bool, StateTuple]] = []

    def with_node(idx: int, new_node: NodeTuple, new_inf: InFlightTuple, new_cnt: CountsTuple) -> StateTuple:
        return (new_node, n1, new_inf, new_cnt) if idx == 0 else (n0, new_node, new_inf, new_cnt)

    for i in (0, 1):
        ni = nodes[i]
        j = 1 - i
        wf_bit = 1 << i
        if can_consume_locally(ni, i, iq):
            wc: Vec2 = ni[N_WC]  # type: ignore[assignment]
            wch: Vec2 = ni[N_WCH]  # type: ignore[assignment]
            od: Vec2 = ni[N_OD]  # type: ignore[assignment]
            new_c: Vec2 = (wc[0] + 1, wc[1] + 1)
            rem_p = max(0, pending_dem(ni) - 1)
            a = node_avail(ni, i, iq)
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
            if can_causal_transfer(ni, i, d, cfg, iq):
                ws: Vec2 = ni[N_WS]  # type: ignore[assignment]
                wsh: Vec2 = ni[N_WSH]  # type: ignore[assignment]
                new_s: Vec2 = (ws[0] + (1 if d == 0 else 0), ws[1] + (1 if d == 1 else 0))
                a = node_avail(ni, i, iq)
                new_a: Vec2 = (a[0] - (1 if d == 0 else 0), a[1] - (1 if d == 1 else 0))
                new_st: StampTuple = (
                    int(ni[N_EP]),  # type: ignore[arg-type]
                    0 if bool(ni[N_HEAL]) else 1,
                    int(ni[N_DEM]),  # type: ignore[arg-type]
                    durable_wal_counter(ni) + 1,
                )
                pkt = make_packet(i, j, ni, new_s, new_a, pending_dem(ni), new_st, ni[N_OSTAMP], True)  # type: ignore[arg-type]
                if inf_len < max_inf or pkt in inflight:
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
            if can_coalesce_transfer(ni, i, d, cfg, iq):
                ws = ni[N_WS]  # type: ignore[assignment]
                wsh = ni[N_WSH]  # type: ignore[assignment]
                new_s = (ws[0] + (1 if d == 0 else 0), ws[1] + (1 if d == 1 else 0))
                a = node_avail(ni, i, iq)
                new_a = (a[0] - (1 if d == 0 else 0), a[1] - (1 if d == 1 else 0))
                new_st = (
                    int(ni[N_EP]),  # type: ignore[arg-type]
                    0 if bool(ni[N_HEAL]) else 1,
                    int(ni[N_DEM]),  # type: ignore[arg-type]
                    durable_wal_counter(ni) + 1,
                )
                pkt = make_packet(i, j, ni, new_s, new_a, pending_dem(ni), new_st, ni[N_OSTAMP], True)  # type: ignore[arg-type]
                if inf_len < max_inf or pkt in inflight:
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

        if can_emit_echo(ni, i, cfg, iq):
            open_new = bool(ni[N_DP]) and (not bool(ni[N_UCTRL]))
            a = node_avail(ni, i, iq)
            pd = pending_dem(ni)
            nst = node_stamp(ni)
            ws = ni[N_WS]  # type: ignore[assignment]
            ost: StampTuple = ni[N_OSTAMP]  # type: ignore[assignment]
            pkt = make_packet(i, j, ni, ws, a, pd, nst, ost, open_new)
            if inf_len < max_inf or pkt in inflight:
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

    if inf_len + 1 < max_inf:
        for i in (0, 1):
            ni = nodes[i]
            if needs_local_retransmit(ni, i, cfg, iq):
                tx_p: PacketTuple = ni[N_TXPKT]  # type: ignore[assignment]
                if tx_p not in inflight:
                    out.append((
                        f"LocalRetransmit({i+1},{2-i})",
                        1 << (2 + i),
                        False,
                        (n0, n1, add_packet(inflight, tx_p), state[3]),
                    ))

    for i in (0, 1):
        dst_id = i + 1
        for m in inflight:
            if m[1] == dst_id and m[8]:
                out.append((
                    f"DeliverCtrl({m[0]}->{m[1]},s={list(m[2])},st={list(m[9])})",
                    1 << (4 + i),
                    True,
                    apply_packet_at_receiver(state, m, remove_packet(inflight, m), dups, iq),
                ))
        for m in inflight:
            if m[1] == dst_id and (not m[8]):
                out.append((
                    f"DeliverAck({m[0]}->{m[1]},s={list(m[2])},st={list(m[9])})",
                    1 << (6 + i),
                    True,
                    apply_packet_at_receiver(state, m, remove_packet(inflight, m), dups, iq),
                ))

    max_dem = int(cfg["MaxDem"])  # type: ignore[arg-type]
    if dem_sum < max_total_dem and (dem_sum + refunds) < max_total_events:
        for i in (0, 1):
            ni = nodes[i]
            dem_i = int(ni[N_DEM])  # type: ignore[arg-type]
            if dem_i < max_dem:
                a = node_avail(ni, i, iq)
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
    dec_wal = bool(cfg["DECREMENT_WAL_ON_REFUND"])
    omit_dedup = bool(cfg["OMIT_REFUND_DEDUP"])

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
                apply_packet_at_receiver(state, m, inflight, dups + 1, iq),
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
    if (dem_sum + refunds) < max_total_events:
        for i in (0, 1):
            ni = nodes[i]
            wc_i: Vec2 = ni[N_WC]  # type: ignore[assignment]
            wr_i: Vec2 = ni[N_WR]  # type: ignore[assignment]
            for rid in range(1, max_refunds + 1):
                bit = 1 << (rid - 1)
                if (
                    refunds < max_refunds
                    and not (iss_union & bit)
                    and (wc_i[0] - wr_i[0] >= 1)
                    and (wc_i[1] - wr_i[1] >= 1)
                ):
                    orf: Vec2 = ni[N_ORF]  # type: ignore[assignment]
                    upd = {
                        N_ISS: int(ni[N_ISS]) | bit,  # type: ignore[arg-type]
                        N_ORF: (orf[0] + 1, orf[1] + 1),
                    }
                    if not dec_wal:
                        if not omit_dedup:
                            new_app = int(ni[N_APP]) | bit  # type: ignore[arg-type]
                            cnt = bit_count(new_app)
                            wrh: Vec2 = ni[N_WRH]  # type: ignore[assignment]
                            upd[N_APP] = new_app
                            upd[N_WR] = (cnt, cnt)
                            upd[N_WRH] = (max(wrh[0], cnt), max(wrh[1], cnt))
                        else:
                            new_ret: Vec2 = (wr_i[0] + 1, wr_i[1] + 1)
                            wrh = ni[N_WRH]  # type: ignore[assignment]
                            upd[N_WR] = new_ret
                            upd[N_WRH] = (max(wrh[0], new_ret[0]), max(wrh[1], new_ret[1]))
                    else:
                        if not omit_dedup:
                            upd[N_APP] = int(ni[N_APP]) | bit  # type: ignore[arg-type]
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
            ):
                upd = {}
                if not omit_dedup:
                    if not dec_wal:
                        new_app = int(ni[N_APP]) | bit  # type: ignore[arg-type]
                        cnt = bit_count(new_app)
                        wrh = ni[N_WRH]  # type: ignore[assignment]
                        upd[N_APP] = new_app
                        upd[N_WR] = (cnt, cnt)
                        upd[N_WRH] = (max(wrh[0], cnt), max(wrh[1], cnt))
                else:
                    if not dec_wal:
                        wr_i = ni[N_WR]  # type: ignore[assignment]
                        wrh = ni[N_WRH]  # type: ignore[assignment]
                        new_ret = (wr_i[0] + 1, wr_i[1] + 1)
                        upd[N_WR] = new_ret
                        upd[N_WRH] = (max(wrh[0], new_ret[0]), max(wrh[1], new_ret[1]))
                        if int(ni[N_OPEND]) > 0 or bool(ni[N_OHEAL]):  # type: ignore[arg-type]
                            upd[N_DP] = True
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

    any_prot = (
        any(can_consume_locally(nodes[i], i, iq) for i in (0, 1))
        or any(can_outbound_transfer(nodes[i], i, cfg, iq) for i in (0, 1))
        or any(can_emit_echo(nodes[i], i, cfg, iq) for i in (0, 1))
        or any(needs_local_retransmit(nodes[i], i, cfg, iq) for i in (0, 1))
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

    iq = init_quota_from_cfg(cfg)
    total_init = total_init_from_cfg(cfg)
    max_dem = int(cfg["MaxDem"])  # type: ignore[arg-type]
    max_total_dem = int(cfg["MaxTotalDem"])  # type: ignore[arg-type]
    max_total_events = int(cfg["MaxTotalEvents"])  # type: ignore[arg-type]
    max_inflight = int(cfg["MaxInFlight"])  # type: ignore[arg-type]
    edge_sent_cap = int(cfg["EdgeSentCap"])  # type: ignore[arg-type]
    max_drops = int(cfg["MaxDrops"])  # type: ignore[arg-type]
    max_dups = int(cfg["MaxDups"])  # type: ignore[arg-type]
    max_crashes = int(cfg["MaxCrashes"])  # type: ignore[arg-type]
    max_faults = int(cfg["MaxFaults"])  # type: ignore[arg-type]
    max_refunds = int(cfg["MaxRefunds"])  # type: ignore[arg-type]
    dec_wal = bool(cfg["DECREMENT_WAL_ON_REFUND"])
    omit_dedup = bool(cfg["OMIT_REFUND_DEDUP"])
    max_ctr = max(max_dem, total_init[0], total_init[1]) + max_refunds + max_dups + 2
    full_ref_mask = (1 << max_refunds) - 1
    dem_sum = int(n0[N_DEM]) + int(n1[N_DEM])  # type: ignore[arg-type]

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
            and 0 <= m[6] <= max_ctr
            and valid_stamp(m[9])
            and valid_stamp(m[10])
        )

    type_ok = (
        0 <= drops <= max_drops
        and 0 <= dups <= max_dups
        and 0 <= crashes <= max_crashes
        and (drops + dups + crashes) <= max_faults
        and 0 <= refunds <= max_refunds
        and dem_sum <= max_total_dem
        and (dem_sum + refunds) <= max_total_events
        and len(inflight) <= max_inflight
        and all(valid_pkt(m) for m in inflight)
    )
    if type_ok:
        for i in (0, 1):
            ni = nodes[i]
            a = node_avail(ni, i, iq)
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
                and 0 <= int(ni[N_OPEND]) <= max_ctr  # type: ignore[arg-type]
                and valid_stamp(ni[N_OSTAMP])  # type: ignore[arg-type]
                and ((not bool(ni[N_UCTRL])) or valid_pkt(ni[N_TXPKT]))  # type: ignore[arg-type]
                and all(
                    0 <= wc[d] <= max_ctr
                    and 0 <= wr[d] <= max_ctr
                    and 0 <= od[d] <= max_ctr
                    and 0 <= orf[d] <= max_ctr
                    and -max_ctr <= a[d] <= max_ctr
                    and 0 <= ws[d] <= edge_sent_cap
                    and rv[d] >= 0
                    for d in (0, 1)
                )
            ):
                type_ok = False
                break
    if not type_ok:
        violated.append("TypeOK")

    a0 = node_avail(n0, 0, iq)
    a1 = node_avail(n1, 1, iq)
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
        if (nc0 + nc1 > total_init[d]) or (ond0 + ond1 > total_init[d]):
            no_oversell = False
        gap = (ws0[d] - rv1[d]) + (ws1[d] - rv0[d])
        sum_a = a0[d] + a1[d]
        if (
            sum_a + nc0 + nc1 + gap != total_init[d]
            or sum_a + ond0 + ond1 + gap != total_init[d]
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
        and ((dec_wal or omit_dedup) or (wr0[d] == app0_cnt and wr1[d] == app1_cnt))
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


def check_invariants_cached(state: StateTuple, cache: ConfigEvalCache) -> Tuple[str, ...]:
    """Evaluate all safety invariants at state using memoized per-node/per-packet checks."""
    n0, n1, inflight, (drops, dups, crashes, refunds) = state
    t_ok0, a0, mono0, app0_cnt = cache.get_node_inv_info(0, n0)
    t_ok1, a1, mono1, app1_cnt = cache.get_node_inv_info(1, n1)
    ti0, ti1 = cache.total_init
    dem_sum = int(n0[N_DEM]) + int(n1[N_DEM])  # type: ignore[arg-type]

    type_ok = (
        t_ok0
        and t_ok1
        and 0 <= drops <= cache.max_drops
        and 0 <= dups <= cache.max_dups
        and 0 <= crashes <= cache.max_crashes
        and (drops + dups + crashes) <= cache.max_faults
        and 0 <= refunds <= cache.max_refunds
        and dem_sum <= cache.max_total_dem
        and (dem_sum + refunds) <= cache.max_total_events
        and len(inflight) <= cache.max_inflight
        and (not inflight or cache.valid_inflight(inflight))
    )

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

    nc0_0 = wc0[0] - wr0[0]
    nc1_0 = wc1[0] - wr1[0]
    ond0_0 = od0[0] - orf0[0]
    ond1_0 = od1[0] - orf1[0]
    nc0_1 = wc0[1] - wr0[1]
    nc1_1 = wc1[1] - wr1[1]
    ond0_1 = od0[1] - orf0[1]
    ond1_1 = od1[1] - orf1[1]

    no_oversell = (
        (nc0_0 + nc1_0 <= ti0)
        and (ond0_0 + ond1_0 <= ti0)
        and (nc0_1 + nc1_1 <= ti1)
        and (ond0_1 + ond1_1 <= ti1)
    )

    gap0 = (ws0[0] - rv1[0]) + (ws1[0] - rv0[0])
    gap1 = (ws0[1] - rv1[1]) + (ws1[1] - rv0[1])
    sum_a0 = a0[0] + a1[0]
    sum_a1 = a0[1] + a1[1]
    exact_mass = (
        (sum_a0 + nc0_0 + nc1_0 + gap0 == ti0)
        and (sum_a0 + ond0_0 + ond1_0 + gap0 == ti0)
        and (nc0_0 == ond0_0)
        and (nc1_0 == ond1_0)
        and (sum_a1 + nc0_1 + nc1_1 + gap1 == ti1)
        and (sum_a1 + ond0_1 + ond1_1 + gap1 == ti1)
        and (nc0_1 == ond0_1)
        and (nc1_1 == ond1_1)
    )

    causal_recv = (
        0 <= rv0[0] <= ws1[0]
        and 0 <= rv1[0] <= ws0[0]
        and 0 <= rv0[1] <= ws1[1]
        and 0 <= rv1[1] <= ws0[1]
    )

    relax_ref = cache.dec_wal or cache.omit_dedup
    valid_ref = (
        0 <= wr0[0] <= wc0[0]
        and 0 <= wr1[0] <= wc1[0]
        and 0 <= wr0[1] <= wc0[1]
        and 0 <= wr1[1] <= wc1[1]
        and (
            relax_ref
            or (
                wr0[0] == app0_cnt
                and wr0[1] == app0_cnt
                and wr1[0] == app1_cnt
                and wr1[1] == app1_cnt
            )
        )
    )

    mono_wal = mono0 and mono1

    pingpong_viol = False
    if (
        (not bool(n0[N_HEAL]))
        and (not bool(n1[N_HEAL]))
        and pending_dem(n0) > 0
        and pending_dem(n1) > 0
        and a0 == (0, 0)
        and a1 == (0, 0)
    ):
        if (ws0[0] > rv1[0] and ws1[1] > rv0[1]) or (
            ws0[1] > rv1[1] and ws1[0] > rv0[0]
        ):
            pingpong_viol = True

    if type_ok and no_oversell and exact_mass and causal_recv and valid_ref and mono_wal and (not pingpong_viol):
        return ()

    violated: List[str] = []
    if not type_ok:
        violated.append("TypeOK")
    if not no_oversell:
        violated.append("NoOversell")
    if not exact_mass:
        violated.append("ExactMassConservation")
    if not causal_recv:
        violated.append("CausalRecvBound")
    if not valid_ref:
        violated.append("ValidRefundBound")
    if not mono_wal:
        violated.append("MonotoneWAL")
    if violated:
        violated.append("SafetyInv")
    if pingpong_viol:
        violated.append("NoChiralPingPong")
    return tuple(violated)


def is_monotone_step(u: StateTuple, v: StateTuple) -> bool:
    for i in (0, 1):
        nu, nv = u[i], v[i]
        if nu is nv:
            continue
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
        if (
            wcv[0] < wcu[0] or wcv[1] < wcu[1]
            or wrv[0] < wru[0] or wrv[1] < wru[1]
            or wsv[0] < wsu[0] or wsv[1] < wsu[1]
        ):
            return False
    return True


def is_forward_protocol_transition_nonstutter(u: StateTuple, v: StateTuple) -> bool:
    """Exact algebraic IsForwardProtocolTransition predicate in ConservationFieldProtocol.tla for u != v."""
    env_u = int(u[0][N_DEM]) + int(u[1][N_DEM]) + u[3][0] + u[3][1] + u[3][2] + u[3][3]  # type: ignore[arg-type]
    env_v = int(v[0][N_DEM]) + int(v[1][N_DEM]) + v[3][0] + v[3][1] + v[3][2] + v[3][3]  # type: ignore[arg-type]
    if env_u != env_v:
        return False
    if len(v[2]) <= len(u[2]):
        return True
    is_retx = (
        u[0][N_WS] == v[0][N_WS]
        and u[1][N_WS] == v[1][N_WS]
        and u[0][N_DP] == v[0][N_DP]
        and u[1][N_DP] == v[1][N_DP]
        and u[0][N_NA] == v[0][N_NA]
        and u[1][N_NA] == v[1][N_NA]
    )
    return not is_retx


def is_forward_protocol_transition_tla(u: StateTuple, v: StateTuple) -> bool:
    """Exact algebraic IsForwardProtocolTransition predicate in ConservationFieldProtocol.tla."""
    if u == v:
        return False
    return is_forward_protocol_transition_nonstutter(u, v)


def is_quiescent_state(state: StateTuple, cfg: Dict[str, object]) -> bool:
    n0, n1, inflight, _ = state
    if inflight:
        return False
    ti0, ti1 = total_init_from_cfg(cfg)
    wc0: Vec2 = n0[N_WC]  # type: ignore[assignment]
    wr0: Vec2 = n0[N_WR]  # type: ignore[assignment]
    wc1: Vec2 = n1[N_WC]  # type: ignore[assignment]
    wr1: Vec2 = n1[N_WR]  # type: ignore[assignment]
    snc0 = (wc0[0] - wr0[0]) + (wc1[0] - wr1[0])
    snc1 = (wc0[1] - wr0[1]) + (wc1[1] - wr1[1])
    total_pend = pending_dem(n0) + pending_dem(n1)
    supply_avail = (ti0 - snc0 >= 1) and (ti1 - snc1 >= 1)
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


def depletion_trigger_and_goal(state: StateTuple, cfg: Dict[str, object]) -> Tuple[bool, bool]:
    n0, n1, _, _ = state
    ti0, ti1 = total_init_from_cfg(cfg)
    wc0: Vec2 = n0[N_WC]  # type: ignore[assignment]
    wr0: Vec2 = n0[N_WR]  # type: ignore[assignment]
    wc1: Vec2 = n1[N_WC]  # type: ignore[assignment]
    wr1: Vec2 = n1[N_WR]  # type: ignore[assignment]
    rem0 = ti0 - ((wc0[0] - wr0[0]) + (wc1[0] - wr1[0]))
    rem1 = ti1 - ((wc0[1] - wr0[1]) + (wc1[1] - wr1[1]))
    total_pend = pending_dem(n0) + pending_dem(n1)
    trigger = (total_pend > 0) and (rem0 >= 1 and rem1 >= 1)
    goal = (total_pend == 0) or (rem0 <= 0 or rem1 <= 0)
    return trigger, goal


class StateInterner:
    """Lossless interned state packer into 64-bit integer keys (18 + 18 + 21 + 7 = 64 bits in array('Q'))."""

    def __init__(self) -> None:
        self.node_to_id: Dict[NodeTuple, int] = {}
        self.node_pool: List[NodeTuple] = []
        self.inf_to_id: Dict[InFlightTuple, int] = {}
        self.inf_pool: List[InFlightTuple] = []
        self.cnt_to_id: Dict[CountsTuple, int] = {}
        self.cnt_pool: List[CountsTuple] = []
        self.pkt_to_id: Dict[PacketTuple, int] = {}
        self.pkt_pool: List[PacketTuple] = []

    def intern_node(self, n: NodeTuple) -> int:
        nid = self.node_to_id.get(n)
        if nid is None:
            nid = len(self.node_pool)
            if nid >= (1 << 18):
                raise OverflowError(f"Interner node pool exceeded 2^18: {nid}")
            self.node_to_id[n] = nid
            self.node_pool.append(n)
        return nid

    def intern_inf(self, inf: InFlightTuple) -> int:
        iid = self.inf_to_id.get(inf)
        if iid is None:
            iid = len(self.inf_pool)
            if iid >= (1 << 21):
                raise OverflowError(f"Interner inflight pool exceeded 2^21: {iid}")
            self.inf_to_id[inf] = iid
            self.inf_pool.append(inf)
        return iid

    def intern_cnt(self, cnt: CountsTuple) -> int:
        cid = self.cnt_to_id.get(cnt)
        if cid is None:
            cid = len(self.cnt_pool)
            if cid >= (1 << 7):
                raise OverflowError(f"Interner counts pool exceeded 128: {cid}")
            self.cnt_to_id[cnt] = cid
            self.cnt_pool.append(cnt)
        return cid

    def intern_pkt(self, pkt: PacketTuple) -> int:
        pid = self.pkt_to_id.get(pkt)
        if pid is None:
            pid = len(self.pkt_pool)
            if pid >= (1 << 18):
                raise OverflowError(f"Interner packet pool exceeded 2^18: {pid}")
            self.pkt_to_id[pkt] = pid
            self.pkt_pool.append(pkt)
        return pid

    def pack(self, st: StateTuple) -> int:
        n0, n1, inf, cnt = st
        id0 = self.intern_node(n0)
        id1 = self.intern_node(n1)
        idi = self.intern_inf(inf)
        idc = self.intern_cnt(cnt)
        return id0 | (id1 << 18) | (idi << 36) | (idc << 57)

    def unpack(self, key: int) -> StateTuple:
        return (
            self.node_pool[key & 0x3FFFF],
            self.node_pool[(key >> 18) & 0x3FFFF],
            self.inf_pool[(key >> 36) & 0x1FFFFF],
            self.cnt_pool[key >> 57],
        )


def is_monotone_node_step(nu: NodeTuple, nv: NodeTuple) -> bool:
    if nu is nv or nu == nv:
        return True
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
    return (
        wcv[0] >= wcu[0]
        and wcv[1] >= wcu[1]
        and wrv[0] >= wru[0]
        and wrv[1] >= wru[1]
        and wsv[0] >= wsu[0]
        and wsv[1] >= wsu[1]
    )


class IndexedBfsCompiler:
    """Compiles memoized single-node plans and InFlight sets into integer-ID tables
    so BFS transitions operate directly on 64-bit packed integer IDs without inner-loop
    24-tuple hashing, with 1-to-1 structural equivalence verified by self-test.
    """

    def __init__(self, cache: ConfigEvalCache, interner: StateInterner) -> None:
        self.cache = cache
        self.interner = interner
        self.max_total_dem = cache.max_total_dem
        self.max_total_events = cache.max_total_events
        self.max_inflight = cache.max_inflight
        self.edge_sent_cap = cache.edge_sent_cap
        self.max_drops = cache.max_drops
        self.max_dups = cache.max_dups
        self.max_crashes = cache.max_crashes
        self.max_faults = cache.max_faults
        self.max_refunds = cache.max_refunds

        self.node_side_cache: Tuple[Dict[int, Tuple[object, ...]], Dict[int, Tuple[object, ...]]] = ({}, {})
        self.inf_cache: Dict[int, Tuple[object, ...]] = {}
        self.inf_lens: Dict[int, int] = {}
        self.cnt_cache: Dict[int, Tuple[int, int, int, int, int, int, int, int]] = {}
        self.cnt_valid_cache: Dict[int, bool] = {}
        self.pair_eval_cache: Dict[
            int,
            Tuple[
                Tuple[str, ...],
                int,
                Optional[Tuple[StampTuple, Vec2, int]],
                Optional[Tuple[StampTuple, Vec2, int]],
                int,
            ],
        ] = {}
        self.add_pkt_map: Dict[int, int] = {}
        self.recv_map: Dict[int, Tuple[int, bool, bool]] = {}

    def get_node(self, side: int, nid: int) -> Tuple[object, ...]:
        side_dict = self.node_side_cache[side]
        entry = side_dict.get(nid)
        if entry is not None:
            return entry

        interner = self.interner
        cache = self.cache
        cap = self.edge_sent_cap
        ni = interner.node_pool[nid]
        plan = cache.get_node_plan(side, ni)
        _, a_i, _, _ = cache.get_node_inv_info(side, ni)

        ws: Vec2 = ni[N_WS]  # type: ignore[assignment]
        wc: Vec2 = ni[N_WC]  # type: ignore[assignment]
        wr: Vec2 = ni[N_WR]  # type: ignore[assignment]
        dem_i = int(ni[N_DEM])  # type: ignore[arg-type]
        ws_max = ws[0] if ws[0] >= ws[1] else ws[1]
        ws_ok = ws[0] <= cap and ws[1] <= cap
        app_i = int(ni[N_APP])  # type: ignore[arg-type]
        iss_i = int(ni[N_ISS])  # type: ignore[arg-type]
        heal_i = bool(ni[N_HEAL])
        neg_avail_heal = heal_i and (a_i[0] < 0 or a_i[1] < 0)
        pend_i = pending_dem(ni)
        net_c0 = wc[0] - wr[0]
        net_c1 = wc[1] - wr[1]
        quiesc_local_ok = (
            (not heal_i)
            and (not bool(ni[N_DP]))
            and (not bool(ni[N_NA]))
            and (not bool(ni[N_UCTRL]))
            and (ni[N_ORV] == ws)
        )

        prog_compiled: List[Tuple[int, int, int, int, bool, bool, bool]] = []
        for act_k, wf_b, nn, pkt in plan[0]:
            nn_id = interner.intern_node(nn)
            pid = -1 if pkt is None else interner.intern_pkt(pkt)
            nws: Vec2 = nn[N_WS]  # type: ignore[assignment]
            nn_ws_ok = nws[0] <= cap and nws[1] <= cap
            mono_ok = is_monotone_node_step(ni, nn)
            same_ws_dp_na = (
                ni[N_WS] == nn[N_WS]
                and ni[N_DP] == nn[N_DP]
                and ni[N_NA] == nn[N_NA]
            )
            prog_compiled.append((act_k, wf_b, nn_id, pid, nn_ws_ok, mono_ok, same_ws_dp_na))

        retx_pid = -1 if plan[1] is None else interner.intern_pkt(plan[1])

        dem_node = plan[2]
        dem_compiled: Optional[Tuple[int, int, bool]] = None
        if dem_node is not None:
            dem_compiled = (
                interner.intern_node(dem_node),
                int(dem_node[N_DEM]),  # type: ignore[arg-type]
                is_monotone_node_step(ni, dem_node),
            )

        crash_node = plan[3]
        crash_compiled: Optional[Tuple[int, bool]] = None
        if crash_node is not None:
            crash_compiled = (
                interner.intern_node(crash_node),
                is_monotone_node_step(ni, crash_node),
            )

        ref_compiled = tuple(
            (bit, act_k, interner.intern_node(nn), is_monotone_node_step(ni, nn))
            for bit, act_k, nn in plan[4]
        )
        retry_compiled = tuple(
            (act_k, interner.intern_node(nn), is_monotone_node_step(ni, nn))
            for act_k, nn in plan[5]
        )

        entry = (
            dem_i,                  # 0
            ws_max,                 # 1
            ws_ok,                  # 2
            app_i,                  # 3
            iss_i,                  # 4
            heal_i,                 # 5
            neg_avail_heal,         # 6
            pend_i,                 # 7
            net_c0,                 # 8
            net_c1,                 # 9
            quiesc_local_ok,        # 10
            ni[N_RV],               # 11
            ws,                     # 12
            tuple(prog_compiled),   # 13
            retx_pid,               # 14
            dem_compiled,           # 15
            crash_compiled,         # 16
            ref_compiled,           # 17
            retry_compiled,         # 18
            plan[6],                # 19: has_prot
            a_i,                    # 20: Avail Vec2
        )
        side_dict[nid] = entry
        return entry

    def get_inf(self, iid: int) -> Tuple[object, ...]:
        entry = self.inf_cache.get(iid)
        if entry is not None:
            return entry

        interner = self.interner
        cache = self.cache
        inf = interner.inf_pool[iid]
        n_inf = len(inf)
        self.inf_lens[iid] = n_inf

        if n_inf <= 1:
            wire_cat = 0
        elif n_inf == 2:
            wire_cat = 1 if inf[0][0] == inf[1][0] else 2
        elif n_inf == 3:
            s0 = inf[0][0]
            wire_cat = 3 if (inf[1][0] == s0 and inf[2][0] == s0) else 4
        else:
            wire_cat = 5

        dc0: List[Tuple[int, int]] = []
        da0: List[Tuple[int, int]] = []
        dc1: List[Tuple[int, int]] = []
        da1: List[Tuple[int, int]] = []
        drop_rems: List[int] = []
        dup_pkts: List[Tuple[int, int]] = []
        stale_dst0: List[Tuple[StampTuple, Vec2, int]] = []
        stale_dst1: List[Tuple[StampTuple, Vec2, int]] = []
        ctrl_cnt = 0

        for m in inf:
            pid = interner.intern_pkt(m)
            rem_iid = interner.intern_inf(cache.rem_pkt(inf, m))
            if rem_iid not in self.inf_lens:
                self.inf_lens[rem_iid] = n_inf - 1
            drop_rems.append(rem_iid)
            if m[8]:
                ctrl_cnt += 1
            if m[1] == 1:
                dup_pkts.append((0, pid))
                stale_dst0.append((m[10], m[3], snapshot_event_count(m[9], m[5], m[6], m[4], m[3], m[2], cache.init_quota[1][0])))
                if m[8]:
                    dc0.append((pid, rem_iid))
                else:
                    da0.append((pid, rem_iid))
            else:
                dup_pkts.append((1, pid))
                stale_dst1.append((m[10], m[3], snapshot_event_count(m[9], m[5], m[6], m[4], m[3], m[2], cache.init_quota[0][0])))
                if m[8]:
                    dc1.append((pid, rem_iid))
                else:
                    da1.append((pid, rem_iid))

        inf_valid = (n_inf <= self.max_inflight) and ((not inf) or cache.valid_inflight(inf))
        inf_wire_phi = 4 * ctrl_cnt + n_inf
        entry = (
            n_inf,
            wire_cat,
            tuple(dc0),
            tuple(da0),
            tuple(dc1),
            tuple(da1),
            tuple(drop_rems),
            tuple(dup_pkts),
            inf_valid,
            inf_wire_phi,
            tuple(stale_dst0),
            tuple(stale_dst1),
        )
        self.inf_cache[iid] = entry
        return entry

    def get_cnt(self, cid: int) -> Tuple[int, int, int, int, int, int, int, int]:
        entry = self.cnt_cache.get(cid)
        if entry is not None:
            return entry
        interner = self.interner
        drops, dups, crashes, refunds = interner.cnt_pool[cid]
        c_drop = interner.intern_cnt((drops + 1, dups, crashes, refunds)) if drops < self.max_drops else -1
        c_dup = interner.intern_cnt((drops, dups + 1, crashes, refunds)) if dups < self.max_dups else -1
        c_crash = interner.intern_cnt((drops, dups, crashes + 1, refunds)) if crashes < self.max_crashes else -1
        c_ref = interner.intern_cnt((drops, dups, crashes, refunds + 1)) if refunds < self.max_refunds else -1
        entry = (drops, dups, crashes, refunds, c_drop, c_dup, c_crash, c_ref)
        self.cnt_cache[cid] = entry
        self.cnt_valid_cache[cid] = (
            0 <= drops <= self.max_drops
            and 0 <= dups <= self.max_dups
            and 0 <= crashes <= self.max_crashes
            and (drops + dups + crashes) <= self.max_faults
            and 0 <= refunds <= self.max_refunds
        )
        return entry

    def get_pair_eval(
        self, id0: int, id1: int
    ) -> Tuple[
        Tuple[str, ...],
        int,
        Optional[Tuple[StampTuple, Vec2, int]],
        Optional[Tuple[StampTuple, Vec2, int]],
        int,
    ]:
        pair_key = (id0 << 18) | id1
        res = self.pair_eval_cache.get(pair_key)
        if res is not None:
            return res
        n0 = self.interner.node_pool[id0]
        n1 = self.interner.node_pool[id1]
        base_state: StateTuple = (n0, n1, (), (0, 0, 0, 0))
        base_viols = check_invariants_cached(base_state, self.cache)
        base_phi = lyapunov_potential(base_state, self.cache.cfg)
        iq = self.cache.init_quota
        dem_pair = int(n0[N_DEM]) + int(n1[N_DEM])  # type: ignore[arg-type]

        ev0 = int(n0[N_EP]) + int(n0[N_DEM]) + n0[N_WC][0] + n0[N_WR][0]  # type: ignore[arg-type,index]
        ev1 = int(n1[N_EP]) + int(n1[N_DEM]) + n1[N_WC][0] + n1[N_WR][0]  # type: ignore[arg-type,index]
        obs_ev0 = snapshot_event_count(
            n0[N_OSTAMP],  # type: ignore[arg-type]
            int(n0[N_ODEM]),  # type: ignore[arg-type]
            int(n0[N_OPEND]),  # type: ignore[arg-type]
            n0[N_OA],  # type: ignore[arg-type]
            n0[N_ORV],  # type: ignore[arg-type]
            n0[N_RV],  # type: ignore[arg-type]
            iq[1][0],
        )
        obs_ev1 = snapshot_event_count(
            n1[N_OSTAMP],  # type: ignore[arg-type]
            int(n1[N_ODEM]),  # type: ignore[arg-type]
            int(n1[N_OPEND]),  # type: ignore[arg-type]
            n1[N_OA],  # type: ignore[arg-type]
            n1[N_ORV],  # type: ignore[arg-type]
            n1[N_RV],  # type: ignore[arg-type]
            iq[0][0],
        )
        st0_q: Optional[Tuple[StampTuple, Vec2, int]] = (
            (n0[N_TXPKT][9], n0[N_WS], obs_ev0)  # type: ignore[index,assignment]
            if (bool(n0[N_UCTRL]) and ev1 > obs_ev0)
            else None
        )
        st1_q: Optional[Tuple[StampTuple, Vec2, int]] = (
            (n1[N_TXPKT][9], n1[N_WS], obs_ev1)  # type: ignore[index,assignment]
            if (bool(n1[N_UCTRL]) and ev0 > obs_ev1)
            else None
        )
        res = (base_viols, base_phi, st0_q, st1_q, dem_pair)
        self.pair_eval_cache[pair_key] = res
        return res

    def eval_state(self, kn: int, compute_phi: bool) -> Tuple[Tuple[str, ...], int]:
        id0 = kn & 0x3FFFF
        id1 = (kn >> 18) & 0x3FFFF
        idi = (kn >> 36) & 0x1FFFFF
        idc = kn >> 57

        base_viols, base_phi, st0_q, st1_q, dem_pair = self.get_pair_eval(id0, id1)
        ci = self.get_inf(idi)
        cnt_entry = self.get_cnt(idc)
        cnt_ok = self.cnt_valid_cache[idc] and (dem_pair + cnt_entry[3] <= self.max_total_events)

        if bool(ci[8]) and cnt_ok:
            all_v = base_viols
        else:
            all_v = check_invariants_cached(self.interner.unpack(kn), self.cache)

        if not compute_phi:
            return all_v, 0

        phi = base_phi + int(ci[9])  # type: ignore[arg-type]
        if st0_q is not None:
            sd0 = ci[10]
            if sd0:
                tx0, ws0, oev0 = st0_q
                for m_ack, m_pr, m_ev in sd0:  # type: ignore[attr-defined]
                    if m_ack >= tx0 and m_pr == ws0 and m_ev == oev0:
                        phi += 20000
                        break
        if st1_q is not None:
            sd1 = ci[11]
            if sd1:
                tx1, ws1, oev1 = st1_q
                for m_ack, m_pr, m_ev in sd1:  # type: ignore[attr-defined]
                    if m_ack >= tx1 and m_pr == ws1 and m_ev == oev1:
                        phi += 20000
                        break
        return all_v, phi

    def add_pkt_id(self, iid: int, pid: int) -> int:
        key = (iid << 18) | pid
        res = self.add_pkt_map.get(key)
        if res is not None:
            return res
        interner = self.interner
        inf = interner.inf_pool[iid]
        pkt = interner.pkt_pool[pid]
        if len(inf) >= self.max_inflight and pkt not in inf:
            res = -1
        else:
            n_inf = self.cache.add_pkt(inf, pkt)
            res = interner.intern_inf(n_inf)
            if res not in self.inf_lens:
                self.inf_lens[res] = len(n_inf)
        self.add_pkt_map[key] = res
        return res

    def recv_node_id(self, dst: int, nid: int, pid: int) -> Tuple[int, bool, bool]:
        key = (dst << 36) | (nid << 18) | pid
        res = self.recv_map.get(key)
        if res is not None:
            return res
        interner = self.interner
        nd = interner.node_pool[nid]
        msg = interner.pkt_pool[pid]
        nn = self.cache.recv_on_node(dst, nd, msg)
        nn_id = interner.intern_node(nn)
        mono_ok = is_monotone_node_step(nd, nn)
        stale_unch = (nn[N_OSTAMP] == nd[N_OSTAMP]) and (nn[N_ORV] == nd[N_ORV])
        res = (nn_id, mono_ok, stale_unch)
        self.recv_map[key] = res
        return res

    def step_packed(
        self,
        k_cur: int,
        out_steps: List[Tuple[int, int, bool, int, bool, bool, bool]],
    ) -> Tuple[int, int, int, int, int]:
        """Populate out_steps with surviving (act_kind, wf_bit, is_fwd, kn, mono_ok, tla_fwd_ns, stale_unch)
        and return (states_generated_delta, 0, 0, 0, 0) under self-contained Next bounds.
        """
        out_steps.clear()
        id0 = k_cur & 0x3FFFF
        id1 = (k_cur >> 18) & 0x3FFFF
        idi = (k_cur >> 36) & 0x1FFFFF
        idc = k_cur >> 57

        c0 = self.get_node(0, id0)
        c1 = self.get_node(1, id1)
        ci = self.get_inf(idi)
        drops, dups, crashes, refunds, c_drop, c_dup, c_crash, c_ref = self.get_cnt(idc)

        ci_len: int = ci[0]  # type: ignore[assignment]
        c0_dem: int = c0[0]  # type: ignore[assignment]
        c1_dem: int = c1[0]  # type: ignore[assignment]
        dem_cur = c0_dem + c1_dem

        sh_id1 = id1 << 18
        sh_idi = idi << 36
        sh_idc = idc << 57

        gen = 0

        # 1. NodeProgress(0) and NodeProgress(1)
        for act_k, wf_b, nn0_id, pid, nn0_ws_ok, mono_ok, same_ws_dp_na in c0[13]:  # type: ignore[attr-defined]
            if not nn0_ws_ok:
                continue
            if pid < 0:
                n_idi = idi
                n_len = ci_len
            else:
                n_idi = self.add_pkt_id(idi, pid)
                if n_idi < 0:
                    continue
                n_len = self.inf_lens[n_idi]
            gen += 1
            kn = nn0_id | sh_id1 | (n_idi << 36) | sh_idc
            tla_fwd_ns = True if n_len <= ci_len else (not same_ws_dp_na)
            out_steps.append((act_k, wf_b, True, kn, mono_ok, tla_fwd_ns, False))

        for act_k, wf_b, nn1_id, pid, nn1_ws_ok, mono_ok, same_ws_dp_na in c1[13]:  # type: ignore[attr-defined]
            if not nn1_ws_ok:
                continue
            if pid < 0:
                n_idi = idi
                n_len = ci_len
            else:
                n_idi = self.add_pkt_id(idi, pid)
                if n_idi < 0:
                    continue
                n_len = self.inf_lens[n_idi]
            gen += 1
            kn = id0 | (nn1_id << 18) | (n_idi << 36) | sh_idc
            tla_fwd_ns = True if n_len <= ci_len else (not same_ws_dp_na)
            out_steps.append((act_k, wf_b, True, kn, mono_ok, tla_fwd_ns, False))

        # 2. NodeRetransmit(0) and NodeRetransmit(1) (1 wire-slot reservation + absent from wire)
        if ci_len + 1 < self.max_inflight:
            retx0: int = c0[14]  # type: ignore[assignment]
            if retx0 >= 0:
                n_idi = self.add_pkt_id(idi, retx0)
                if n_idi >= 0 and n_idi != idi:
                    gen += 1
                    n_len = self.inf_lens[n_idi]
                    kn = id0 | sh_id1 | (n_idi << 36) | sh_idc
                    out_steps.append((ACT_RETX, 1 << 2, False, kn, True, n_len <= ci_len, False))

            retx1: int = c1[14]  # type: ignore[assignment]
            if retx1 >= 0:
                n_idi = self.add_pkt_id(idi, retx1)
                if n_idi >= 0 and n_idi != idi:
                    gen += 1
                    n_len = self.inf_lens[n_idi]
                    kn = id0 | sh_id1 | (n_idi << 36) | sh_idc
                    out_steps.append((ACT_RETX, 1 << 3, False, kn, True, n_len <= ci_len, False))

        # 3. DeliverTo(0..1)
        if ci_len > 0:
            for pid, rem_iid in ci[2]:  # type: ignore[attr-defined]
                gen += 1
                nn0_id, mono_ok, stale_u = self.recv_node_id(0, id0, pid)
                kn = nn0_id | sh_id1 | (rem_iid << 36) | sh_idc
                out_steps.append((ACT_DELIVER_CTRL, 1 << 4, True, kn, mono_ok, True, stale_u))
            for pid, rem_iid in ci[3]:  # type: ignore[attr-defined]
                gen += 1
                nn0_id, mono_ok, stale_u = self.recv_node_id(0, id0, pid)
                kn = nn0_id | sh_id1 | (rem_iid << 36) | sh_idc
                out_steps.append((ACT_DELIVER_ACK, 1 << 6, True, kn, mono_ok, True, stale_u))
            for pid, rem_iid in ci[4]:  # type: ignore[attr-defined]
                gen += 1
                nn1_id, mono_ok, stale_u = self.recv_node_id(1, id1, pid)
                kn = id0 | (nn1_id << 18) | (rem_iid << 36) | sh_idc
                out_steps.append((ACT_DELIVER_CTRL, 1 << 5, True, kn, mono_ok, True, stale_u))
            for pid, rem_iid in ci[5]:  # type: ignore[attr-defined]
                gen += 1
                nn1_id, mono_ok, stale_u = self.recv_node_id(1, id1, pid)
                kn = id0 | (nn1_id << 18) | (rem_iid << 36) | sh_idc
                out_steps.append((ACT_DELIVER_ACK, 1 << 7, True, kn, mono_ok, True, stale_u))

        # 4. EnvironmentOrFaultStep (Strictly Unfair: wf_bit = 0)
        if dem_cur < self.max_total_dem and (dem_cur + refunds) < self.max_total_events:
            dem0_step = c0[15]
            if dem0_step is not None:
                gen += 1
                nn0_id, _, mono_ok = dem0_step  # type: ignore[misc]
                kn = nn0_id | sh_id1 | sh_idi | sh_idc
                out_steps.append((ACT_DEMAND, 0, False, kn, mono_ok, False, False))

            dem1_step = c1[15]
            if dem1_step is not None:
                gen += 1
                nn1_id, _, mono_ok = dem1_step  # type: ignore[misc]
                kn = id0 | (nn1_id << 18) | sh_idi | sh_idc
                out_steps.append((ACT_DEMAND, 0, False, kn, mono_ok, False, False))

        total_faults = drops + dups + crashes
        if total_faults < self.max_faults:
            if drops < self.max_drops and ci_len > 0:
                sh_cdrop = c_drop << 57
                for rem_iid in ci[6]:  # type: ignore[attr-defined]
                    gen += 1
                    kn = id0 | sh_id1 | (rem_iid << 36) | sh_cdrop
                    out_steps.append((ACT_DROP, 0, False, kn, True, False, False))

            if dups < self.max_dups and ci_len > 0:
                sh_cdup = c_dup << 57
                for dst, pid in ci[7]:  # type: ignore[attr-defined]
                    gen += 1
                    if dst == 0:
                        nn0_id, mono_ok, _ = self.recv_node_id(0, id0, pid)
                        kn = nn0_id | sh_id1 | sh_idi | sh_cdup
                    else:
                        nn1_id, mono_ok, _ = self.recv_node_id(1, id1, pid)
                        kn = id0 | (nn1_id << 18) | sh_idi | sh_cdup
                    out_steps.append((ACT_DUP, 0, False, kn, mono_ok, False, False))

            if crashes < self.max_crashes:
                sh_ccrash = c_crash << 57
                cr0 = c0[16]
                if cr0 is not None:
                    gen += 1
                    nn0_id, mono_ok = cr0  # type: ignore[misc]
                    kn = nn0_id | sh_id1 | sh_idi | sh_ccrash
                    out_steps.append((ACT_CRASH, 0, False, kn, mono_ok, False, False))
                cr1 = c1[16]
                if cr1 is not None:
                    gen += 1
                    nn1_id, mono_ok = cr1  # type: ignore[misc]
                    kn = id0 | (nn1_id << 18) | sh_idi | sh_ccrash
                    out_steps.append((ACT_CRASH, 0, False, kn, mono_ok, False, False))

        c0_refs = c0[17]
        c1_refs = c1[17]
        if refunds < self.max_refunds and (dem_cur + refunds) < self.max_total_events and (c0_refs or c1_refs):
            iss_union = int(c0[4]) | int(c1[4])  # type: ignore[arg-type]
            sh_cref = c_ref << 57
            for bit, act_k, nn0_id, mono_ok in c0_refs:  # type: ignore[attr-defined]
                if not (iss_union & bit):
                    gen += 1
                    kn = nn0_id | sh_id1 | sh_idi | sh_cref
                    out_steps.append((act_k, 0, False, kn, mono_ok, False, False))
            for bit, act_k, nn1_id, mono_ok in c1_refs:  # type: ignore[attr-defined]
                if not (iss_union & bit):
                    gen += 1
                    kn = id0 | (nn1_id << 18) | sh_idi | sh_cref
                    out_steps.append((act_k, 0, False, kn, mono_ok, False, False))

        c0_ret = c0[18]
        c1_ret = c1[18]
        if dups < self.max_dups and total_faults < self.max_faults and (c0_ret or c1_ret):
            sh_cdup = c_dup << 57
            for act_k, nn0_id, mono_ok in c0_ret:  # type: ignore[attr-defined]
                gen += 1
                kn = nn0_id | sh_id1 | sh_idi | sh_cdup
                out_steps.append((act_k, 0, False, kn, mono_ok, False, False))
            for act_k, nn1_id, mono_ok in c1_ret:  # type: ignore[attr-defined]
                gen += 1
                kn = id0 | (nn1_id << 18) | sh_idi | sh_cdup
                out_steps.append((act_k, 0, False, kn, mono_ok, False, False))

        # 5. IdleStep
        if not (c0[19] or c1[19] or ci_len > 0):
            gen += 1
            out_steps.append((ACT_IDLE, 0, False, k_cur, True, False, False))

        return gen, 0, 0, 0, 0


def iterative_tarjan_sccs_csr(
    num_nodes: int,
    adj_offsets: array,
    adj_targets: array,
    allowed_mask: Optional[bytearray] = None,
) -> List[List[int]]:
    """Pure iterative Tarjan strongly-connected components over CSR graph [0..num_nodes-1]
    (or the induced subgraph where allowed_mask[u] == 1).
    """
    index_counter = 1
    indices = array("I", [0]) * num_nodes
    lowlink = array("I", [0]) * num_nodes
    on_stack = bytearray(num_nodes)
    tarjan_stack: List[int] = []
    call_u: List[int] = []
    call_pos: List[int] = []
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
        call_u.append(start)
        call_pos.append(adj_offsets[start])

        while call_u:
            u = call_u[-1]
            pos = call_pos[-1]
            end_pos = adj_offsets[u + 1]
            if pos < end_pos:
                call_pos[-1] = pos + 1
                v = adj_targets[pos]
                if allowed_mask is not None and not allowed_mask[v]:
                    continue
                if indices[v] == 0:
                    indices[v] = index_counter
                    lowlink[v] = index_counter
                    index_counter += 1
                    on_stack[v] = 1
                    tarjan_stack.append(v)
                    call_u.append(v)
                    call_pos.append(adj_offsets[v])
                elif on_stack[v]:
                    if indices[v] < lowlink[u]:
                        lowlink[u] = indices[v]
            else:
                call_u.pop()
                call_pos.pop()
                if call_u:
                    parent = call_u[-1]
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


def tarjan_on_subset_csr(
    subset: List[int],
    adj_offsets: array,
    adj_targets: array,
) -> List[List[int]]:
    """Pure iterative Tarjan SCC decomposition over the induced subgraph on `subset`
    in O(|subset| + |E(subset)|) without scanning the global state graph.
    """
    m = len(subset)
    if m == 0:
        return []
    g2l: Dict[int, int] = {u: idx for idx, u in enumerate(subset)}
    index_counter = 1
    indices = [0] * m
    lowlink = [0] * m
    on_stack = bytearray(m)
    tarjan_stack: List[int] = []
    call_li: List[int] = []
    call_pos: List[int] = []
    call_end: List[int] = []
    sccs: List[List[int]] = []

    for start_li in range(m):
        if indices[start_li] != 0:
            continue
        u0 = subset[start_li]
        indices[start_li] = index_counter
        lowlink[start_li] = index_counter
        index_counter += 1
        on_stack[start_li] = 1
        tarjan_stack.append(start_li)
        call_li.append(start_li)
        call_pos.append(adj_offsets[u0])
        call_end.append(adj_offsets[u0 + 1])

        while call_li:
            li = call_li[-1]
            pos = call_pos[-1]
            end_pos = call_end[-1]
            if pos < end_pos:
                call_pos[-1] = pos + 1
                v_global = adj_targets[pos]
                v_li = g2l.get(v_global)
                if v_li is None:
                    continue
                if indices[v_li] == 0:
                    indices[v_li] = index_counter
                    lowlink[v_li] = index_counter
                    index_counter += 1
                    on_stack[v_li] = 1
                    tarjan_stack.append(v_li)
                    call_li.append(v_li)
                    call_pos.append(adj_offsets[v_global])
                    call_end.append(adj_offsets[v_global + 1])
                elif on_stack[v_li]:
                    if indices[v_li] < lowlink[li]:
                        lowlink[li] = indices[v_li]
            else:
                call_li.pop()
                call_pos.pop()
                call_end.pop()
                if call_li:
                    parent_li = call_li[-1]
                    if lowlink[li] < lowlink[parent_li]:
                        lowlink[parent_li] = lowlink[li]
                if lowlink[li] == indices[li]:
                    comp: List[int] = []
                    while True:
                        w_li = tarjan_stack.pop()
                        on_stack[w_li] = 0
                        comp.append(subset[w_li])
                        if w_li == li:
                            break
                    sccs.append(comp)
    return sccs


def find_fair_sub_sccs_streett_csr(
    initial_scc: List[int],
    adj_offsets: array,
    adj_targets: array,
    adj_masks: bytearray,
    enabled_masks: bytearray,
    require_non_quiescent: Optional[bytearray] = None,
) -> List[List[int]]:
    """Exact Emerson-Lei / TLC LiveWorker Streett fairness check on an SCC under FairSpec:
    - Bits 0..3 (SF_OBLIGATION_MASK): Strong Fairness SF_vars(NodeProgress / NodeRetransmit)
        (\\A u \\in C : ~ENABLED <A_k>_vars(u)) \\/ (\\E (u -> v) \\in E(C), u /= v : IsAction_k(u, v))
    - Bits 4..7 (WF_OBLIGATION_MASK): Weak Fairness WF_vars(DeliverCtrlTo / DeliverAckTo)
        (\\E u \\in C : ~ENABLED <A_k>_vars(u)) \\/ (\\E (u -> v) \\in E(C), u /= v : IsAction_k(u, v))
    When require_non_quiescent is provided (bytearray where 1 == quiescent), prunes subcomponents
    whose states are all quiescent and returns only fair non-quiescent subcomponents.
    """
    fair_sccs: List[List[int]] = []
    work: List[List[int]] = [initial_scc]

    while work:
        scc = work.pop()
        if require_non_quiescent is not None:
            if all(require_non_quiescent[u] for u in scc):
                continue

        if len(scc) == 1:
            u0 = scc[0]
            if enabled_masks[u0] != 0:
                continue
            has_self = False
            for pos in range(adj_offsets[u0], adj_offsets[u0 + 1]):
                if adj_targets[pos] == u0:
                    has_self = True
                    break
            if has_self:
                fair_sccs.append(scc)
            continue

        scc_set = set(scc)
        always_en = ALL_WF_MASK
        ever_en = 0
        taken_in_scc = 0
        for u in scc:
            en_u = enabled_masks[u]
            always_en &= en_u
            ever_en |= en_u
            for pos in range(adj_offsets[u], adj_offsets[u + 1]):
                v = adj_targets[pos]
                if v != u and v in scc_set:
                    taken_in_scc |= adj_masks[pos]

        bad_wf = (always_en & WF_OBLIGATION_MASK) & ~taken_in_scc
        if bad_wf != 0:
            continue

        bad_sf = (ever_en & SF_OBLIGATION_MASK) & ~taken_in_scc
        if bad_sf == 0:
            fair_sccs.append(scc)
            continue

        rem_nodes = [u for u in scc if (enabled_masks[u] & bad_sf) == 0]
        if rem_nodes:
            for sub_comp in tarjan_on_subset_csr(rem_nodes, adj_offsets, adj_targets):
                work.append(sub_comp)

    return fair_sccs


def format_state_brief(state: StateTuple, cfg: Dict[str, object]) -> str:
    n0, n1, inflight, (drops, dups, crashes, refunds) = state
    iq = init_quota_from_cfg(cfg)
    a0 = list(node_avail(n0, 0, iq))
    a1 = list(node_avail(n1, 1, iq))
    dem = [int(n0[N_DEM]), int(n1[N_DEM])]  # type: ignore[arg-type]
    wc = [list(n0[N_WC]), list(n1[N_WC])]  # type: ignore[arg-type]
    wr = [list(n0[N_WR]), list(n1[N_WR])]  # type: ignore[arg-type]
    app = [mask_to_set_str(int(n0[N_APP])), mask_to_set_str(int(n1[N_APP]))]  # type: ignore[arg-type]
    ws = [list(n0[N_WS]), list(n1[N_WS])]  # type: ignore[arg-type]
    rv = [list(n0[N_RV]), list(n1[N_RV])]  # type: ignore[arg-type]
    ep = [int(n0[N_EP]), int(n1[N_EP])]  # type: ignore[arg-type]
    heal = [int(bool(n0[N_HEAL])), int(bool(n1[N_HEAL]))]
    phi = lyapunov_potential(state, cfg)
    return (
        f"Avail=[{a0},{a1}] dem={dem} ep={ep} heal={heal} "
        f"wc={wc} wr={wr} app=[{app[0]},{app[1]}] ws={ws} rv={rv} "
        f"inFlight={len(inflight)} faults=[{drops},{dups},{crashes},{refunds}] Phi={phi}"
    )


def find_action_label(
    u_state: StateTuple, v_state: StateTuple, cfg: Dict[str, object]
) -> str:
    for lbl, _, _, sn in generate_transitions_labeled(u_state, cfg):
        if sn == v_state:
            return lbl
    return "Step"


def reconstruct_stem_path(
    parents: array,
    states_packed: array,
    interner: StateInterner,
    target_sid: int,
    cfg: Dict[str, object],
) -> List[Tuple[str, int]]:
    sids: List[int] = []
    cur = target_sid
    while cur >= 0:
        sids.append(cur)
        cur = parents[cur]
    sids.reverse()

    chain: List[Tuple[str, int]] = []
    for idx, sid in enumerate(sids):
        if idx == 0:
            chain.append(("Init", sid))
        else:
            prev_st = interner.unpack(states_packed[sids[idx - 1]])
            cur_st = interner.unpack(states_packed[sid])
            chain.append((find_action_label(prev_st, cur_st, cfg), sid))
    return chain


def reconstruct_closed_fair_lasso_cycle_csr(
    scc: List[int],
    depths: array,
    adj_offsets: array,
    adj_targets: array,
    adj_masks: bytearray,
    enabled_masks: bytearray,
    states_packed: array,
    interner: StateInterner,
    cfg: Dict[str, object],
    extra_waypoint: Optional[int] = None,
) -> Tuple[int, List[Tuple[str, int]]]:
    """Build an explicit closed cycle inside fair SCC C starting and ending at the
    shallowest BFS anchor state, visiting every required witness state/edge for all
    4 SF_vars + 4 WF_vars obligations (and optional extra_waypoint).
    """
    anchor = min(scc, key=lambda s: depths[s])
    if len(scc) == 1:
        st0 = interner.unpack(states_packed[anchor])
        lbl = find_action_label(st0, st0, cfg)
        return anchor, [(lbl, anchor)]

    scc_set = set(scc)
    sub_adj: Dict[int, List[Tuple[int, int]]] = {
        u: [
            (adj_targets[p], adj_masks[p])
            for p in range(adj_offsets[u], adj_offsets[u + 1])
            if adj_targets[p] in scc_set
        ]
        for u in scc
    }

    waypoints: List[Tuple[int, Optional[int]]] = []
    if extra_waypoint is not None and extra_waypoint != anchor:
        waypoints.append((extra_waypoint, None))
    for k in range(len(WF_NAMES)):
        bit = 1 << k
        if bit & SF_OBLIGATION_MASK:
            if any(enabled_masks[u] & bit for u in scc):
                for u in scc:
                    hit_v = next((v for v, m in sub_adj[u] if v != u and (m & bit)), None)
                    if hit_v is not None:
                        waypoints.append((u, hit_v))
                        break
        else:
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
        lbl = find_action_label(
            interner.unpack(states_packed[prev_s]),
            interner.unpack(states_packed[nxt_s]),
            cfg,
        )
        cycle_steps.append((lbl, nxt_s))
        prev_s = nxt_s
    return anchor, cycle_steps


def run_generator_equivalence_selftest(cfg: Dict[str, object], max_states: int = 1500) -> None:
    """Verify 1-to-1 structural equivalence between IndexedBfsCompiler, cached fast generator/invariants,
    and uncached labeled reference across reachable constrained states.
    """
    cache = ConfigEvalCache(cfg)
    interner = StateInterner()
    compiler = IndexedBfsCompiler(cache, interner)
    step_buf: List[Tuple[int, int, bool, int, bool, bool, bool]] = []
    s0 = make_init_state()
    seen = {s0}
    q: deque[StateTuple] = deque([s0])
    while q and len(seen) < max_states:
        st = q.popleft()
        if tuple(check_invariants(st, cfg)) != check_invariants_cached(st, cache):
            raise AssertionError("Cached vs reference invariant check mismatch detected")
        fast_list = generate_transitions_cached(st, cache)
        lbl_list = generate_transitions_labeled(st, cfg)
        if len(fast_list) != len(lbl_list):
            raise AssertionError(f"Transition count mismatch: fast={len(fast_list)} vs labeled={len(lbl_list)}")
        expected_surviving: List[Tuple[int, bool, StateTuple, bool, bool]] = []
        for (_, wf1, fwd1, sn1), (_, wf2, fwd2, sn2) in zip(fast_list, lbl_list):
            if wf1 != wf2 or fwd1 != fwd2 or sn1 != sn2:
                raise AssertionError("Fast vs labeled transition mismatch detected")
            if not wire_buffer_constraint(sn1, cfg):
                raise AssertionError("Self-contained Next emitted out-of-bounds state violating WireBufferBoundsOK")
            expected_surviving.append((
                wf2,
                fwd2,
                sn2,
                is_monotone_step(st, sn2),
                is_forward_protocol_transition_nonstutter(st, sn2) if sn2 != st else False,
            ))
            if sn1 not in seen and len(seen) < max_states:
                seen.add(sn1)
                q.append(sn1)

        k_st = interner.pack(st)
        v_fast, phi_fast = compiler.eval_state(k_st, True)
        if v_fast != check_invariants_cached(st, cache):
            raise AssertionError(f"IndexedBfsCompiler invariant mismatch: {v_fast} vs {check_invariants_cached(st, cache)}")
        if phi_fast != lyapunov_potential(st, cfg):
            raise AssertionError(f"IndexedBfsCompiler potential mismatch: {phi_fast} vs {lyapunov_potential(st, cfg)}")
        gen_c, pd_c, pev_c, pinf_c, pws_c = compiler.step_packed(k_st, step_buf)
        if (pd_c, pev_c, pinf_c, pws_c) != (0, 0, 0, 0):
            raise AssertionError(f"Expected zero external constraint pruning, got {(pd_c, pev_c, pinf_c, pws_c)}")
        if gen_c != len(lbl_list) or len(step_buf) != len(lbl_list):
            raise AssertionError("IndexedBfsCompiler generated transition count mismatch")
        if len(step_buf) != len(expected_surviving):
            raise AssertionError(f"IndexedBfsCompiler surviving count mismatch: {len(step_buf)} vs {len(expected_surviving)}")
        for (_, wf_c, fwd_c, kn_c, mono_c, tfwd_c, _), (wf_e, fwd_e, sn_e, mono_e, tfwd_e) in zip(step_buf, expected_surviving):
            sn_c = interner.unpack(kn_c)
            ns_tfwd_c = tfwd_c if kn_c != k_st else False
            if wf_c != wf_e or fwd_c != fwd_e or sn_c != sn_e or mono_c != mono_e or ns_tfwd_c != tfwd_e:
                raise AssertionError("IndexedBfsCompiler transition semantics mismatch detected")


def verify_config(
    name: str,
    cfg: Dict[str, object],
    active_invariants: Tuple[str, ...],
    check_lyapunov: bool,
    check_liveness: bool,
    stop_on_invariant_violation: bool,
) -> Dict[str, object]:
    t0 = time.monotonic()
    cache = ConfigEvalCache(cfg)
    interner = StateInterner()
    compiler = IndexedBfsCompiler(cache, interner)
    empty_iid = interner.intern_inf(())
    s0 = make_init_state()
    k0 = interner.pack(s0)

    visited: Dict[int, int] = {k0: 0}
    states_packed = array("Q", [k0])
    depths = array("H", [1])
    parents = array("i", [-1])
    enabled_masks = bytearray([0])
    phis = array("i", [lyapunov_potential(s0, cfg) if check_lyapunov else 0])
    queue: deque[int] = deque([0])

    # Build CSR adjacency only when checking temporal liveness (saves memory on safety-only runs).
    adj_offsets = array("I", [0])
    adj_targets = array("I")
    adj_masks = bytearray()

    states_generated = 1
    in_model_transitions = 0
    forward_transitions = 0
    max_depth = 1

    active_inv_set = set(active_invariants)
    safety_violated: List[str] = []
    safety_viol_sid: Optional[int] = None
    per_inv_counts: Dict[str, int] = {
        "TypeOK": 0,
        "NoOversell": 0,
        "ExactMassConservation": 0,
        "CausalRecvBound": 0,
        "ValidRefundBound": 0,
        "MonotoneWAL": 0,
        "SafetyInv": 0,
        "NoChiralPingPong": 0,
    }
    monotone_violations = 0
    lyapunov_violations = 0
    forward_pred_mismatches = 0

    # Constraint pruning counters (transparent reporting of WireBufferConstraint finiteness bounds)
    pruned_max_total_dem = 0
    pruned_max_total_events = 0
    pruned_max_inflight = 0
    pruned_edge_sent_cap = 0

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
    healing_refund_steps = 0
    healing_retry_refund_steps = 0
    crash_and_refund_states = 0
    drop_and_refund_states = 0
    dup_and_refund_states = 0
    drop_and_crash_states = 0
    dup_and_crash_states = 0
    drop_and_drop_states = 0
    dup_and_dup_states = 0
    drop_and_dup_states = 0
    neg_avail_healing_states = 0
    post_crash_healed_states = 0
    same_link_2pkt_states = 0
    crossed_2pkt_states = 0
    inflight_3pkt_states = 0
    same_link_2pkt_plus_rev_states = 0
    same_link_3pkt_states = 0
    crash_healing_3pkt_states = 0
    stale_stamp_reject_deliveries = 0
    ce_21_20_pend2_states = 0
    ce_10_20_pend2_states = 0

    init_all_v = check_invariants_cached(s0, cache)
    for v_nm in init_all_v:
        per_inv_counts[v_nm] = per_inv_counts.get(v_nm, 0) + 1
    init_viol = [v for v in init_all_v if v in active_inv_set]
    if init_viol:
        safety_violated = init_viol
        safety_viol_sid = 0

    step_buf: List[Tuple[int, int, bool, int, bool, bool, bool]] = []
    edge_map: Dict[int, int] = {}
    get_node = compiler.get_node
    get_inf = compiler.get_inf
    get_cnt = compiler.get_cnt
    step_packed = compiler.step_packed
    eval_state = compiler.eval_state
    visited_get = visited.get

    while queue and not (stop_on_invariant_violation and safety_viol_sid is not None):
        sid = queue.popleft()
        k_cur = states_packed[sid]
        dc = depths[sid]
        if dc > max_depth:
            max_depth = dc

        id0 = k_cur & 0x3FFFF
        id1 = (k_cur >> 18) & 0x3FFFF
        idi = (k_cur >> 36) & 0x1FFFFF
        idc = k_cur >> 57

        c0 = get_node(0, id0)
        c1 = get_node(1, id1)
        ci = get_inf(idi)
        drops, dups, crashes, refunds, _, _, _, _ = get_cnt(idc)

        w0_max: int = c0[1]  # type: ignore[assignment]
        w1_max: int = c1[1]  # type: ignore[assignment]
        local_max_ws = w0_max if w0_max >= w1_max else w1_max
        if local_max_ws > max_edge_sent:
            max_edge_sent = local_max_ws

        app0: int = c0[3]  # type: ignore[assignment]
        app1: int = c1[3]  # type: ignore[assignment]
        if (app0 == 2 and app1 == 0) or (app1 == 2 and app0 == 0):
            ooo_r2_only_states += 1
        if app0 == 3 or app1 == 3:
            same_node_2ref_states += 1
        if (app0 == 1 or app0 == 2) and (app1 == 1 or app1 == 2):
            cross_node_2ref_states += 1
        if crashes >= 1:
            if refunds >= 1:
                crash_and_refund_states += 1
            if drops >= 1:
                drop_and_crash_states += 1
            if dups >= 1:
                dup_and_crash_states += 1
        if refunds >= 1:
            if drops >= 1:
                drop_and_refund_states += 1
            if dups >= 1:
                dup_and_refund_states += 1
        if drops >= 2:
            drop_and_drop_states += 1
        if dups >= 2:
            dup_and_dup_states += 1
        if drops >= 1 and dups >= 1:
            drop_and_dup_states += 1

        heal0: bool = c0[5]  # type: ignore[assignment]
        heal1: bool = c1[5]  # type: ignore[assignment]
        if c0[6] or c1[6]:
            neg_avail_healing_states += 1
        if crashes >= 1 and (not heal0) and (not heal1):
            post_crash_healed_states += 1
        if c0[7] == 2 and c1[7] == 2 and c1[20] == (2, 0):
            av0_cur = c0[20]
            if av0_cur == (2, 1):
                ce_21_20_pend2_states += 1
            elif av0_cur == (1, 0):
                ce_10_20_pend2_states += 1

        n_inf: int = ci[0]  # type: ignore[assignment]
        w_cat: int = ci[1]  # type: ignore[assignment]
        if w_cat == 1:
            same_link_2pkt_states += 1
        elif w_cat == 2:
            crossed_2pkt_states += 1
        elif w_cat == 3:
            inflight_3pkt_states += 1
            same_link_3pkt_states += 1
            if heal0 or heal1:
                crash_healing_3pkt_states += 1
        elif w_cat == 4:
            inflight_3pkt_states += 1
            same_link_2pkt_plus_rev_states += 1
            if heal0 or heal1:
                crash_healing_3pkt_states += 1

        phi_u = phis[sid] if check_lyapunov else 0
        en_mask = 0
        if check_liveness:
            edge_map.clear()
        stop_now = False

        gen_d, pd_d, pev_d, pinf_d, pws_d = step_packed(k_cur, step_buf)
        states_generated += gen_d
        pruned_max_total_dem += pd_d
        pruned_max_total_events += pev_d
        pruned_max_inflight += pinf_d
        pruned_edge_sent_cap += pws_d
        in_model_transitions += len(step_buf)

        for act_kind, wf_bit, is_fwd, kn, mono_ok, tla_fwd_ns, stale_unch in step_buf:
            not_stutter = kn != k_cur

            # Strictly mark fairness obligation enabled ONLY for transitions surviving WireBufferConstraint!
            if wf_bit and not_stutter:
                en_mask |= wf_bit

            if act_kind == ACT_COALESCE:
                coalesce_steps += 1
            elif act_kind == ACT_CAUSAL:
                causal_steps += 1
            elif act_kind == ACT_RETX and not_stutter:
                active_retx_steps += 1
            elif act_kind == ACT_RETRY_REFUND_NORMAL or act_kind == ACT_RETRY_REFUND_HEALING:
                retry_refund_steps += 1
                if act_kind == ACT_RETRY_REFUND_HEALING:
                    healing_retry_refund_steps += 1
            elif act_kind == ACT_REFUND_NORMAL or act_kind == ACT_REFUND_HEALING:
                if n_inf > 0:
                    concurrent_refund_inflight_steps += 1
                if act_kind == ACT_REFUND_HEALING:
                    healing_refund_steps += 1
            elif (act_kind == ACT_DELIVER_CTRL or act_kind == ACT_DELIVER_ACK) and stale_unch:
                stale_stamp_reject_deliveries += 1

            if not_stutter:
                if not mono_ok:
                    monotone_violations += 1
                if tla_fwd_ns != is_fwd:
                    forward_pred_mismatches += 1

            vid = visited_get(kn)
            if vid is None:
                vid = len(states_packed)
                visited[kn] = vid
                states_packed.append(kn)
                depths.append(dc + 1)
                parents.append(sid)
                enabled_masks.append(0)
                all_v, phi_new = eval_state(kn, check_lyapunov)
                if check_lyapunov:
                    phis.append(phi_new)

                for v_nm in all_v:
                    per_inv_counts[v_nm] = per_inv_counts.get(v_nm, 0) + 1
                if all_v:
                    v_act = [v for v in all_v if v in active_inv_set]
                    if v_act and safety_viol_sid is None:
                        safety_violated = v_act
                        safety_viol_sid = vid
                        if dc + 1 > max_depth:
                            max_depth = dc + 1
                        if stop_on_invariant_violation:
                            stop_now = True

                if not stop_now:
                    queue.append(vid)

            if is_fwd and not_stutter:
                forward_transitions += 1
                if check_lyapunov:
                    phi_v = phis[vid]
                    if not (phi_v < phi_u and phi_v >= 0):
                        lyapunov_violations += 1

            if check_liveness:
                edge_map[vid] = edge_map.get(vid, 0) | (wf_bit if not_stutter else 0)
            if stop_now:
                break

        enabled_masks[sid] = en_mask
        if check_liveness and not stop_now:
            for tgt_v, emask_v in edge_map.items():
                adj_targets.append(tgt_v)
                adj_masks.append(emask_v)
            adj_offsets.append(len(adj_targets))

    result: Dict[str, object] = {
        "name": name,
        "distinct_states": len(states_packed),
        "states_generated": states_generated,
        "in_model_transitions": in_model_transitions,
        "forward_transitions": forward_transitions,
        "max_depth": max_depth,
        "interned_nodes": len(interner.node_pool),
        "interned_inflights": len(interner.inf_pool),
        "safety_violated": safety_violated,
        "safety_viol_sid": safety_viol_sid,
        "per_inv_counts": per_inv_counts,
        "chiral_pingpong_states": per_inv_counts["NoChiralPingPong"],
        "monotone_violations": monotone_violations,
        "lyapunov_violations": lyapunov_violations,
        "forward_pred_mismatches": forward_pred_mismatches,
        "interner": interner,
        "states_packed": states_packed,
        "depths": depths,
        "parents": parents,
        "adj_offsets": adj_offsets,
        "adj_targets": adj_targets,
        "adj_masks": adj_masks,
        "enabled_masks": enabled_masks,
        "constraint_pruned": {
            "MaxTotalDem": pruned_max_total_dem,
            "MaxTotalEvents": pruned_max_total_events,
            "MaxInFlight": pruned_max_inflight,
            "EdgeSentCap": pruned_edge_sent_cap,
        },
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
            "healing_refund_steps": healing_refund_steps,
            "healing_retry_refund_steps": healing_retry_refund_steps,
            "crash_and_refund_states": crash_and_refund_states,
            "drop_and_refund_states": drop_and_refund_states,
            "dup_and_refund_states": dup_and_refund_states,
            "drop_and_crash_states": drop_and_crash_states,
            "dup_and_crash_states": dup_and_crash_states,
            "drop_and_drop_states": drop_and_drop_states,
            "dup_and_dup_states": dup_and_dup_states,
            "drop_and_dup_states": drop_and_dup_states,
            "neg_avail_healing_states": neg_avail_healing_states,
            "post_crash_healed_states": post_crash_healed_states,
            "same_link_2pkt_states": same_link_2pkt_states,
            "crossed_2pkt_states": crossed_2pkt_states,
            "inflight_3pkt_states": inflight_3pkt_states,
            "same_link_2pkt_plus_rev_states": same_link_2pkt_plus_rev_states,
            "same_link_3pkt_states": same_link_3pkt_states,
            "crash_healing_3pkt_states": crash_healing_3pkt_states,
            "stale_stamp_reject_deliveries": stale_stamp_reject_deliveries,
            "ce_21_20_pend2_states": ce_21_20_pend2_states,
            "ce_10_20_pend2_states": ce_10_20_pend2_states,
        },
    }

    if check_liveness:
        n_total = len(states_packed)
        if len(adj_offsets) != n_total + 1:
            raise AssertionError(f"CSR adjacency incomplete: offsets={len(adj_offsets)} vs states={n_total}")

        quiescent_flags = bytearray(n_total)
        non_goal_mask = bytearray(n_total)
        reach_non_goal = bytearray(n_total)
        seed_queue: deque[int] = deque()
        ti0, ti1 = cache.total_init

        for u_idx in range(n_total):
            ku = states_packed[u_idx]
            c0_u = get_node(0, ku & 0x3FFFF)
            c1_u = get_node(1, (ku >> 18) & 0x3FFFF)
            idi_u = (ku >> 36) & 0x1FFFFF

            total_pend = int(c0_u[7]) + int(c1_u[7])  # type: ignore[arg-type]
            rem0 = ti0 - (int(c0_u[8]) + int(c1_u[8]))  # type: ignore[arg-type]
            rem1 = ti1 - (int(c0_u[9]) + int(c1_u[9]))  # type: ignore[arg-type]
            supply_avail = (rem0 >= 1) and (rem1 >= 1)
            goal = (total_pend == 0) or (rem0 <= 0) or (rem1 <= 0)

            if (
                idi_u == empty_iid
                and (not (total_pend > 0 and supply_avail))
                and bool(c0_u[10])
                and bool(c1_u[10])
                and (c0_u[11] == c1_u[12])
                and (c1_u[11] == c0_u[12])
            ):
                quiescent_flags[u_idx] = 1

            if not goal:
                non_goal_mask[u_idx] = 1
                if total_pend > 0 and supply_avail:
                    reach_non_goal[u_idx] = 1
                    seed_queue.append(u_idx)

        full_sccs = iterative_tarjan_sccs_csr(n_total, adj_offsets, adj_targets)
        nontrivial_sccs = 0
        max_scc_size = 0
        violating_quiesc_sccs: List[List[int]] = []

        for comp in full_sccs:
            if len(comp) > 1:
                is_nt = True
            else:
                u0 = comp[0]
                is_nt = any(
                    adj_targets[p] == u0
                    for p in range(adj_offsets[u0], adj_offsets[u0 + 1])
                )
            if is_nt:
                nontrivial_sccs += 1
                if len(comp) > max_scc_size:
                    max_scc_size = len(comp)
                for fair_sub in find_fair_sub_sccs_streett_csr(
                    comp,
                    adj_offsets,
                    adj_targets,
                    adj_masks,
                    enabled_masks,
                    require_non_quiescent=quiescent_flags,
                ):
                    violating_quiesc_sccs.append(fair_sub)

        while seed_queue:
            cur_u = seed_queue.popleft()
            for p in range(adj_offsets[cur_u], adj_offsets[cur_u + 1]):
                nxt_v = adj_targets[p]
                if non_goal_mask[nxt_v] and not reach_non_goal[nxt_v]:
                    reach_non_goal[nxt_v] = 1
                    seed_queue.append(nxt_v)

        sub_sccs = iterative_tarjan_sccs_csr(n_total, adj_offsets, adj_targets, allowed_mask=reach_non_goal)
        violating_depl_sccs: List[List[int]] = []
        for comp in sub_sccs:
            for fair_sub in find_fair_sub_sccs_streett_csr(
                comp,
                adj_offsets,
                adj_targets,
                adj_masks,
                enabled_masks,
            ):
                violating_depl_sccs.append(fair_sub)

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
    parents: array = res["parents"]  # type: ignore[assignment]
    states_packed: array = res["states_packed"]  # type: ignore[assignment]
    interner: StateInterner = res["interner"]  # type: ignore[assignment]
    chain = reconstruct_stem_path(parents, states_packed, interner, target_sid, cfg)
    seen_violations: List[str] = []
    print(f"  {header} (length={len(chain)} states):")
    for idx, (lbl, sid) in enumerate(chain, start=1):
        st = interner.unpack(states_packed[sid])
        tag = ""
        if annotate_all_invariants:
            v_here = [v for v in check_invariants(st, cfg) if v != "SafetyInv"]
            for v in v_here:
                if v not in seen_violations:
                    seen_violations.append(v)
            if v_here:
                tag = f" [violates: {','.join(v_here)}]"
        print(f"    State {idx:2d} <{lbl}>: {format_state_brief(st, cfg)}{tag}")
    return seen_violations


def format_bounds_brief(cfg: Dict[str, object]) -> str:
    return (
        f"InitQuota=[[{cfg['InitQuota1_d1']},{cfg['InitQuota1_d2']}],"
        f"[{cfg['InitQuota2_d1']},{cfg['InitQuota2_d2']}]], "
        f"MaxDem={cfg['MaxDem']}, MaxTotalDem={cfg['MaxTotalDem']}, "
        f"MaxTotalEvents={cfg['MaxTotalEvents']}, MaxInFlight={cfg['MaxInFlight']}, "
        f"EdgeCap={cfg['EdgeCap']}, EdgeSentCap={cfg['EdgeSentCap']} (self-contained guard) | "
        f"Drops={cfg['MaxDrops']}, Dups={cfg['MaxDups']}, Crashes={cfg['MaxCrashes']}, "
        f"Faults={cfg['MaxFaults']}, Refunds={cfg['MaxRefunds']} | "
        f"COALESCE={cfg['ENABLE_COALESCE']}, PINGPONG={cfg['ALLOW_PINGPONG']}, "
        f"DEC_WAL={cfg['DECREMENT_WAL_ON_REFUND']}, OMIT_DEDUP={cfg['OMIT_REFUND_DEDUP']}"
    )


def main() -> int:
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(line_buffering=True)  # type: ignore[attr-defined]
    overall_t0 = time.monotonic()
    failures: List[str] = []

    print("=========================================================================")
    print("Protocol-Level 2D TLA+ Pure-Python Model Checker (BFS + Pure 8-WF Tarjan + 2x2 Lyapunov)")
    print("Specification: formal/ConservationFieldProtocol.tla (Parsed Directly from formal/*.cfg)")
    print("Zero External TLC CONSTRAINT Pruning | Parametric Supply | MaxInFlight=3 | Pure 8-WF FairSpec")
    print("=========================================================================")

    # Validate FullMultiFault simulation config + HighSupply config on disk and run fast/labeled generator equivalence self-tests.
    full_mf_parsed = parse_tlc_cfg(FORMAL_DIR / "ConservationFieldProtocol_FullMultiFault.cfg")
    full_mf_cfg: Dict[str, object] = full_mf_parsed["constants"]  # type: ignore[assignment]
    if int(full_mf_cfg["MaxInFlight"]) != 3 or len(full_mf_parsed["constraints"]) != 0:  # type: ignore[arg-type,arg-type]
        failures.append("ConservationFieldProtocol_FullMultiFault.cfg expected MaxInFlight=3 and zero external CONSTRAINT")
    run_generator_equivalence_selftest(full_mf_cfg, max_states=1500)

    hs_parsed = parse_tlc_cfg(FORMAL_DIR / "ConservationFieldProtocol_HighSupply.cfg")
    hs_cfg: Dict[str, object] = hs_parsed["constants"]  # type: ignore[assignment]
    run_generator_equivalence_selftest(hs_cfg, max_states=1500)
    print(
        f"[0] Generator Self-Test & Simulation Config Check (ConservationFieldProtocol_FullMultiFault.cfg + HighSupply.cfg):\n"
        f"    Bounds: {format_bounds_brief(full_mf_cfg)}\n"
        f"    Status: 2 x 1,500-state fast-vs-labeled differential equivalence PASS (zero external CONSTRAINT)"
    )

    positive_slices: List[Tuple[int, str, str, Tuple[str, ...]]] = [
        (
            1,
            "ConservationFieldProtocol.cfg",
            "Combined Single-Fault All-Dimensions (Drop | Dup | CrashReboot + 2D Coalesce)",
            (
                "coalesce_steps",
                "causal_steps",
                "active_retx_steps",
                "neg_avail_healing_states",
                "post_crash_healed_states",
                "same_link_2pkt_states",
                "crossed_2pkt_states",
                "inflight_3pkt_states",
                "same_link_2pkt_plus_rev_states",
                "crash_healing_3pkt_states",
                "stale_stamp_reject_deliveries",
            ),
        ),
        (
            2,
            "ConservationFieldProtocol_DropDup.cfg",
            "Multi-Fault Network Loss + Duplicate Delivery (MaxFaults=2 + 2D Coalesce)",
            (
                "coalesce_steps",
                "causal_steps",
                "active_retx_steps",
                "drop_and_drop_states",
                "dup_and_dup_states",
                "drop_and_dup_states",
                "same_link_2pkt_states",
                "crossed_2pkt_states",
                "inflight_3pkt_states",
                "same_link_2pkt_plus_rev_states",
                "stale_stamp_reject_deliveries",
            ),
        ),
        (
            3,
            "ConservationFieldProtocol_CrashReboot.cfg",
            "Multi-Fault CrashReboot + Drop/Dup + 2D Coalesce (MaxFaults=2, MaxTotalDem=3)",
            (
                "coalesce_steps",
                "causal_steps",
                "active_retx_steps",
                "drop_and_crash_states",
                "dup_and_crash_states",
                "neg_avail_healing_states",
                "post_crash_healed_states",
                "same_link_2pkt_states",
                "crossed_2pkt_states",
                "inflight_3pkt_states",
                "same_link_2pkt_plus_rev_states",
                "crash_healing_3pkt_states",
                "stale_stamp_reject_deliveries",
            ),
        ),
        (
            4,
            "ConservationFieldProtocol_ConcurrentRefund.cfg",
            "Concurrent Multi-Refunds (OOO r_id=2, Cross-Node, RPC Retry + 2D Coalesce)",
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
                "inflight_3pkt_states",
                "same_link_2pkt_plus_rev_states",
                "stale_stamp_reject_deliveries",
            ),
        ),
        (
            5,
            "ConservationFieldProtocol_FaultRefund.cfg",
            "Compound Fault + Refund (Active-Healing ClientRefund + Crash/Drop/Retry, InitQuota=<<1,0>>|<<0,1>>, MaxTotalDem=2 + 2D Coalesce)",
            (
                "coalesce_steps",
                "causal_steps",
                "active_retx_steps",
                "healing_refund_steps",
                "crash_and_refund_states",
                "drop_and_refund_states",
                "dup_and_refund_states",
                "retry_refund_steps",
                "concurrent_refund_inflight_steps",
                "neg_avail_healing_states",
                "post_crash_healed_states",
                "inflight_3pkt_states",
                "same_link_2pkt_plus_rev_states",
                "crash_healing_3pkt_states",
                "stale_stamp_reject_deliveries",
            ),
        ),
        (
            6,
            "ConservationFieldProtocol_HighSupply.cfg",
            "Parametric High Supply >= 3 & Multi-Bundle Reserve (InitQuota=<<2,1>>|<<2,0>>, Round-2 <<2,1>>|<<2,0>> & <<1,0>>|<<2,0>> @ PendingDem=2)",
            (
                "causal_steps",
                "active_retx_steps",
                "ce_21_20_pend2_states",
                "ce_10_20_pend2_states",
                "same_link_2pkt_states",
                "crossed_2pkt_states",
                "inflight_3pkt_states",
                "same_link_2pkt_plus_rev_states",
                "stale_stamp_reject_deliveries",
            ),
        ),
    ]

    union_nv: Dict[str, int] = {}
    for idx_num, cfg_name, slice_desc, req_nv_keys in positive_slices:
        parsed = parse_tlc_cfg(FORMAL_DIR / cfg_name)
        cfg_dict: Dict[str, object] = parsed["constants"]  # type: ignore[assignment]
        invs: Tuple[str, ...] = parsed["invariants"]  # type: ignore[assignment]
        props: Tuple[str, ...] = parsed["properties"]  # type: ignore[assignment]
        if int(cfg_dict["MaxInFlight"]) != 3:  # type: ignore[arg-type]
            failures.append(f"{cfg_name} expected MaxInFlight=3, got {cfg_dict['MaxInFlight']}")
        if len(parsed["constraints"]) != 0:  # type: ignore[arg-type]
            failures.append(f"{cfg_name} expected zero external CONSTRAINT, got {parsed['constraints']}")

        res = verify_config(
            name=cfg_name,
            cfg=cfg_dict,
            active_invariants=invs,
            check_lyapunov=("LyapunovDescentProp" in props),
            check_liveness=("ConditionalDepletion" in props or "EventualQuiescence" in props),
            stop_on_invariant_violation=True,
        )
        nv: Dict[str, int] = res["non_vacuity"]  # type: ignore[assignment]
        cp: Dict[str, int] = res["constraint_pruned"]  # type: ignore[assignment]
        for k_nv, v_nv in nv.items():
            union_nv[k_nv] = union_nv.get(k_nv, 0) + int(v_nv)

        missing_nv = [k_req for k_req in req_nv_keys if nv.get(k_req, 0) <= 0]
        print(
            f"\n[{idx_num}] {res['name']} ({slice_desc}):\n"
            f"    Exact Bounds: {format_bounds_brief(cfg_dict)}\n"
            f"    State Graph : distinct={res['distinct_states']:,} | "
            f"generated={res['states_generated']:,} | in_model_edges={res['in_model_transitions']:,} | "
            f"depth={res['max_depth']} | interned=(nodes:{res['interned_nodes']:,}, inf:{res['interned_inflights']:,}) | "
            f"elapsed={res['elapsed_s']:.2f}s\n"
            f"    Self-Bounds : external_CONSTRAINT=0 | "
            f"pruned=(Dem:{cp['MaxTotalDem']:,}, Events:{cp['MaxTotalEvents']:,}, "
            f"InFlight:{cp['MaxInFlight']:,}, EdgeSent:{cp['EdgeSentCap']:,})\n"
            f"    Safety & WAL: safety_violations={res['safety_violated']} | "
            f"MonotoneLedger_violations={res['monotone_violations']} | "
            f"NoChiralPingPong_violations={res['chiral_pingpong_states']}\n"
            f"    Lyapunov    : forward_steps={res['forward_transitions']:,} | "
            f"LyapunovDescent_violations={res['lyapunov_violations']} | "
            f"IsForwardPred_mismatches={res['forward_pred_mismatches']}\n"
            f"    Tarjan 8-WF : nontrivial_sccs={res['nontrivial_sccs']:,} "
            f"max_scc_size={res['max_scc_size']:,} | "
            f"ConditionalDepletion={res['conditional_depletion_ok']} | "
            f"EventualQuiescence={res['eventual_quiescence_ok']}\n"
            f"    Non-Vacuity : max_edge_sent={nv['max_edge_sent']}<EdgeSentCap({nv['edge_sent_cap']}) | "
            f"coalesce_steps={nv['coalesce_steps']:,} | causal_steps={nv['causal_steps']:,} | "
            f"active_retx_steps={nv['active_retx_steps']:,}\n"
            f"    Refunds     : ooo_r2_only={nv['ooo_r2_only_states']:,} | "
            f"same_node_2ref={nv['same_node_2ref_states']:,} | "
            f"cross_node_2ref={nv['cross_node_2ref_states']:,} | "
            f"retry_refund={nv['retry_refund_steps']:,} | "
            f"inflight_refund={nv['concurrent_refund_inflight_steps']:,} | "
            f"healing_refund_steps={nv['healing_refund_steps']:,} | "
            f"crash+refund={nv['crash_and_refund_states']:,} | "
            f"drop+refund={nv['drop_and_refund_states']:,}\n"
            f"    Multi-Fault : drop+crash={nv['drop_and_crash_states']:,} | "
            f"dup+crash={nv['dup_and_crash_states']:,} | "
            f"drop+drop={nv['drop_and_drop_states']:,} | "
            f"dup+dup={nv['dup_and_dup_states']:,} | "
            f"drop+dup={nv['drop_and_dup_states']:,} | "
            f"neg_avail_healing={nv['neg_avail_healing_states']:,} | "
            f"post_crash_healed={nv['post_crash_healed_states']:,}\n"
            f"    Async Wire  : same_link_2pkt={nv['same_link_2pkt_states']:,} | "
            f"crossed_2pkt={nv['crossed_2pkt_states']:,} | "
            f"inflight_3pkt={nv['inflight_3pkt_states']:,} "
            f"(2pkt+rev:{nv['same_link_2pkt_plus_rev_states']:,}, 3same:{nv['same_link_3pkt_states']:,}) | "
            f"crash_healing_3pkt={nv['crash_healing_3pkt_states']:,} | "
            f"stale_stamp_rejected={nv['stale_stamp_reject_deliveries']:,} | "
            f"ce_21_20_pend2={nv['ce_21_20_pend2_states']:,} | "
            f"ce_10_20_pend2={nv['ce_10_20_pend2_states']:,}"
        )
        if missing_nv:
            print(f"    MISSING REQUIRED NON-VACUITY COUNTERS: {missing_nv}")

        slice_ok = (
            not res["safety_violated"]
            and res["monotone_violations"] == 0
            and res["chiral_pingpong_states"] == 0
            and res["lyapunov_violations"] == 0
            and res["forward_pred_mismatches"] == 0
            and bool(res["conditional_depletion_ok"])
            and bool(res["eventual_quiescence_ok"])
            and 0 < nv["max_edge_sent"] < nv["edge_sent_cap"]
            and cp["MaxTotalDem"] == 0
            and cp["MaxTotalEvents"] == 0
            and cp["MaxInFlight"] == 0
            and cp["EdgeSentCap"] == 0
            and not missing_nv
        )
        if not slice_ok:
            failures.append(f"{cfg_name} failed safety, liveness, Lyapunov, or non-vacuity checks (missing_nv={missing_nv})")
        res.clear()
        gc.collect()

    required_union_keys = (
        "coalesce_steps",
        "causal_steps",
        "active_retx_steps",
        "ce_21_20_pend2_states",
        "ce_10_20_pend2_states",
        "ooo_r2_only_states",
        "same_node_2ref_states",
        "cross_node_2ref_states",
        "retry_refund_steps",
        "concurrent_refund_inflight_steps",
        "healing_refund_steps",
        "crash_and_refund_states",
        "drop_and_refund_states",
        "dup_and_refund_states",
        "drop_and_crash_states",
        "dup_and_crash_states",
        "drop_and_drop_states",
        "dup_and_dup_states",
        "drop_and_dup_states",
        "neg_avail_healing_states",
        "post_crash_healed_states",
        "same_link_2pkt_states",
        "crossed_2pkt_states",
        "inflight_3pkt_states",
        "same_link_2pkt_plus_rev_states",
        "crash_healing_3pkt_states",
        "stale_stamp_reject_deliveries",
    )
    for k_u in required_union_keys:
        if union_nv.get(k_u, 0) <= 0:
            failures.append(f"Positive slice suite union non-vacuity counter {k_u} was 0")

    # -------------------------------------------------------------------------
    # [7] Negative Control A: ConservationFieldProtocol_NoCoalesce.cfg
    # -------------------------------------------------------------------------
    p_nocoal = parse_tlc_cfg(FORMAL_DIR / "ConservationFieldProtocol_NoCoalesce.cfg")
    if len(p_nocoal["constraints"]) != 0:  # type: ignore[arg-type]
        failures.append("ConservationFieldProtocol_NoCoalesce.cfg expected zero external CONSTRAINT")
    cfg_nocoal: Dict[str, object] = p_nocoal["constants"]  # type: ignore[assignment]
    r_nocoal = verify_config(
        name="ConservationFieldProtocol_NoCoalesce.cfg",
        cfg=cfg_nocoal,
        active_invariants=p_nocoal["invariants"],  # type: ignore[arg-type]
        check_lyapunov=True,
        check_liveness=True,
        stop_on_invariant_violation=True,
    )
    print(
        f"\n[7] {r_nocoal['name']} (Negative Control A: ENABLE_COALESCE=FALSE):\n"
        f"    Exact Bounds: {format_bounds_brief(cfg_nocoal)}\n"
        f"    State Graph : distinct={r_nocoal['distinct_states']:,} | "
        f"generated={r_nocoal['states_generated']:,} | depth={r_nocoal['max_depth']} | "
        f"elapsed={r_nocoal['elapsed_s']:.3f}s\n"
        f"    Tarjan 8-WF : safety_violations={r_nocoal['safety_violated']} | "
        f"MonotoneLedger_violations={r_nocoal['monotone_violations']} | "
        f"LyapunovDescent_violations={r_nocoal['lyapunov_violations']} | "
        f"ConditionalDepletion={r_nocoal['conditional_depletion_ok']} | "
        f"EventualQuiescence={r_nocoal['eventual_quiescence_ok']}"
    )
    nc_sccs: List[List[int]] = r_nocoal["violating_depl_sccs"]  # type: ignore[assignment]
    if nc_sccs:
        nc_interner: StateInterner = r_nocoal["interner"]  # type: ignore[assignment]
        nc_packed: array = r_nocoal["states_packed"]  # type: ignore[assignment]
        nc_anchor, nc_cycle = reconstruct_closed_fair_lasso_cycle_csr(
            nc_sccs[0],
            r_nocoal["depths"],  # type: ignore[arg-type]
            r_nocoal["adj_offsets"],  # type: ignore[arg-type]
            r_nocoal["adj_targets"],  # type: ignore[arg-type]
            r_nocoal["adj_masks"],  # type: ignore[arg-type]
            r_nocoal["enabled_masks"],  # type: ignore[arg-type]
            nc_packed,
            nc_interner,
            cfg_nocoal,
        )
        print_trace(r_nocoal, nc_anchor, "2D Split Starvation Stem to Stuttering Anchor", cfg_nocoal)
        print(f"  Fair Stuttering Lasso Cycle ({len(nc_cycle)} step(s) closing back to Anchor):")
        for c_i, (c_lbl, c_sid) in enumerate(nc_cycle, start=1):
            print(f"    Cycle +{c_i:2d} <{c_lbl}>: {format_state_brief(nc_interner.unpack(nc_packed[c_sid]), cfg_nocoal)}")

    nocoal_ok = (
        not r_nocoal["safety_violated"]
        and r_nocoal["monotone_violations"] == 0
        and r_nocoal["lyapunov_violations"] == 0
        and (not bool(r_nocoal["conditional_depletion_ok"]))
        and (not bool(r_nocoal["eventual_quiescence_ok"]))
    )
    if not nocoal_ok:
        failures.append("ConservationFieldProtocol_NoCoalesce.cfg did not exhibit expected 2D split starvation")
    r_nocoal.clear()
    gc.collect()

    # -------------------------------------------------------------------------
    # [8] Negative Control B: ConservationFieldProtocol_PingPong.cfg
    # -------------------------------------------------------------------------
    p_ping = parse_tlc_cfg(FORMAL_DIR / "ConservationFieldProtocol_PingPong.cfg")
    if len(p_ping["constraints"]) != 0:  # type: ignore[arg-type]
        failures.append("ConservationFieldProtocol_PingPong.cfg expected zero external CONSTRAINT")
    cfg_ping: Dict[str, object] = p_ping["constants"]  # type: ignore[assignment]
    r_ping = verify_config(
        name="ConservationFieldProtocol_PingPong.cfg",
        cfg=cfg_ping,
        active_invariants=p_ping["invariants"],  # type: ignore[arg-type]
        check_lyapunov=False,
        check_liveness=False,
        stop_on_invariant_violation=True,
    )
    nv_pp: Dict[str, int] = r_ping["non_vacuity"]  # type: ignore[assignment]
    print(
        f"\n[8] {r_ping['name']} (Negative Control B: ALLOW_PINGPONG=TRUE):\n"
        f"    Exact Bounds: {format_bounds_brief(cfg_ping)}\n"
        f"    State Graph : distinct={r_ping['distinct_states']:,} | "
        f"generated={r_ping['states_generated']:,} | depth={r_ping['max_depth']} | "
        f"elapsed={r_ping['elapsed_s']:.3f}s\n"
        f"    Violation   : cfg_violated={r_ping['safety_violated']} | "
        f"max_edge_sent={nv_pp['max_edge_sent']}<EdgeSentCap({nv_pp['edge_sent_cap']})\n"
        f"    Semantics   : Under InitQuota=<< <<2,1>>, <<0,1>> >>, serial 1-packet delivery (MaxInFlight=1) "
        f"delivers [1,0] to Node 2 where CanConsumeLocally(2) preempts CanCoalesceTransfer; the [1,0]<->[0,1] "
        f"chiral swap arises under concurrent bidirectional flight (MaxInFlight>=2), caught at wal_sent=1 "
        f"while monotone wal_sent would otherwise diverge toward the self-contained EdgeSentCap finiteness bound."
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
        r_ping["safety_violated"] == ["NoChiralPingPong"]
        and r_ping["monotone_violations"] == 0
        and nv_pp["max_edge_sent"] < nv_pp["edge_sent_cap"]
    )
    if not ping_ok:
        failures.append("ConservationFieldProtocol_PingPong.cfg failed honest NoChiralPingPong check")
    r_ping.clear()
    gc.collect()

    # -------------------------------------------------------------------------
    # [9] Negative Control C1: ConservationFieldProtocol_NonMonotoneRefund.cfg
    #     (DECREMENT_WAL_ON_REFUND=TRUE, OMIT_REFUND_DEDUP=FALSE)
    #     Full state-space scan proving MonotoneWAL/MonotoneLedger fail while
    #     idempotent applied_refunds dedup keeps NoOversell=0 across ALL states!
    # -------------------------------------------------------------------------
    p_nonmono = parse_tlc_cfg(FORMAL_DIR / "ConservationFieldProtocol_NonMonotoneRefund.cfg")
    if len(p_nonmono["constraints"]) != 0:  # type: ignore[arg-type]
        failures.append("ConservationFieldProtocol_NonMonotoneRefund.cfg expected zero external CONSTRAINT")
    cfg_nonmono: Dict[str, object] = p_nonmono["constants"]  # type: ignore[assignment]
    r_nonmono = verify_config(
        name="ConservationFieldProtocol_NonMonotoneRefund.cfg",
        cfg=cfg_nonmono,
        active_invariants=p_nonmono["invariants"],  # type: ignore[arg-type]
        check_lyapunov=False,
        check_liveness=False,
        stop_on_invariant_violation=False,
    )
    inv_nm: Dict[str, int] = r_nonmono["per_inv_counts"]  # type: ignore[assignment]
    print(
        f"\n[9] {r_nonmono['name']} (Negative Control C1: DECREMENT_WAL_ON_REFUND=TRUE, OMIT_REFUND_DEDUP=FALSE):\n"
        f"    Exact Bounds: {format_bounds_brief(cfg_nonmono)}\n"
        f"    Full Graph  : distinct={r_nonmono['distinct_states']:,} | "
        f"generated={r_nonmono['states_generated']:,} | depth={r_nonmono['max_depth']} | "
        f"elapsed={r_nonmono['elapsed_s']:.3f}s\n"
        f"    Orthogonality: MonotoneWAL_viol_states={inv_nm['MonotoneWAL']:,} (>0) | "
        f"MonotoneLedger_viol_steps={r_nonmono['monotone_violations']:,} (>0) | "
        f"NoOversell_viol_states={inv_nm['NoOversell']} (==0) | "
        f"ExactMassConservation_viol_states={inv_nm['ExactMassConservation']} (==0) | "
        f"TypeOK_viol_states={inv_nm['TypeOK']} (==0)"
    )
    if r_nonmono["safety_viol_sid"] is not None:
        print_trace(
            r_nonmono,
            int(r_nonmono["safety_viol_sid"]),  # type: ignore[arg-type]
            "Minimal Non-Monotone WAL Decrement Counterexample Trace (MonotoneWAL violated, NoOversell intact)",
            cfg_nonmono,
            annotate_all_invariants=True,
        )

    nonmono_ok = (
        inv_nm["MonotoneWAL"] > 0
        and int(r_nonmono["monotone_violations"]) > 0  # type: ignore[arg-type]
        and inv_nm["NoOversell"] == 0
        and inv_nm["ExactMassConservation"] == 0
        and inv_nm["CausalRecvBound"] == 0
        and inv_nm["TypeOK"] == 0
    )
    if not nonmono_ok:
        failures.append("ConservationFieldProtocol_NonMonotoneRefund.cfg failed orthogonal MonotoneWAL-only check")
    r_nonmono.clear()
    gc.collect()

    # -------------------------------------------------------------------------
    # [10] Negative Control C2: ConservationFieldProtocol_NaiveRefund.cfg
    #      (DECREMENT_WAL_ON_REFUND=FALSE, OMIT_REFUND_DEDUP=TRUE)
    #      Full state-space scan proving NoOversell/ExactMassConservation/ValidRefundBound
    #      fail under RetryRefundRPC while MonotoneWAL=0 and MonotoneLedger=0 everywhere!
    # -------------------------------------------------------------------------
    p_naive = parse_tlc_cfg(FORMAL_DIR / "ConservationFieldProtocol_NaiveRefund.cfg")
    if len(p_naive["constraints"]) != 0:  # type: ignore[arg-type]
        failures.append("ConservationFieldProtocol_NaiveRefund.cfg expected zero external CONSTRAINT")
    cfg_naive: Dict[str, object] = p_naive["constants"]  # type: ignore[assignment]
    r_naive = verify_config(
        name="ConservationFieldProtocol_NaiveRefund.cfg",
        cfg=cfg_naive,
        active_invariants=p_naive["invariants"],  # type: ignore[arg-type]
        check_lyapunov=False,
        check_liveness=False,
        stop_on_invariant_violation=False,
    )
    inv_nr: Dict[str, int] = r_naive["per_inv_counts"]  # type: ignore[assignment]
    print(
        f"\n[10] {r_naive['name']} (Negative Control C2: DECREMENT_WAL_ON_REFUND=FALSE, OMIT_REFUND_DEDUP=TRUE):\n"
        f"    Exact Bounds: {format_bounds_brief(cfg_naive)}\n"
        f"    Full Graph  : distinct={r_naive['distinct_states']:,} | "
        f"generated={r_naive['states_generated']:,} | depth={r_naive['max_depth']} | "
        f"elapsed={r_naive['elapsed_s']:.3f}s\n"
        f"    Orthogonality: NoOversell_viol_states={inv_nr['NoOversell']:,} (>0) | "
        f"ExactMassConservation_viol_states={inv_nr['ExactMassConservation']:,} (>0) | "
        f"ValidRefundBound_viol_states={inv_nr['ValidRefundBound']:,} (>0) | "
        f"MonotoneWAL_viol_states={inv_nr['MonotoneWAL']} (==0) | "
        f"MonotoneLedger_viol_steps={r_naive['monotone_violations']} (==0) | "
        f"TypeOK_viol_states={inv_nr['TypeOK']} (==0)"
    )
    if r_naive["safety_viol_sid"] is not None:
        print_trace(
            r_naive,
            int(r_naive["safety_viol_sid"]),  # type: ignore[arg-type]
            "Minimal Missing-Dedup Monotone Double-Refund Oversell Counterexample Trace (NoOversell)",
            cfg_naive,
            annotate_all_invariants=True,
        )

    naive_ok = (
        "NoOversell" in r_naive["safety_violated"]  # type: ignore[operator]
        and inv_nr["NoOversell"] > 0
        and inv_nr["ExactMassConservation"] > 0
        and inv_nr["ValidRefundBound"] > 0
        and inv_nr["MonotoneWAL"] == 0
        and int(r_naive["monotone_violations"]) == 0  # type: ignore[arg-type]
        and inv_nr["TypeOK"] == 0
    )
    if not naive_ok:
        failures.append("ConservationFieldProtocol_NaiveRefund.cfg failed orthogonal NoOversell-only check")

    total_dt = time.monotonic() - overall_t0
    print("\n-------------------------------------------------------------------------")
    if failures:
        print(f"VERIFICATION FAILED ({len(failures)} error(s)): {failures}")
        return 1
    print(
        f"ALL 10 EXHAUSTIVE PROTOCOL CONFIGS + 1 SIMULATION CONFIG VERIFIED SUCCESSFULLY in {total_dt:.2f}s "
        f"(6 positive MaxInFlight=3 slices incl. Supply>=3 + 4 orthogonal negative controls, "
        f"pure 8-WF Tarjan + generalized 2x2 discrete Lyapunov, ZERO external TLC CONSTRAINT pruning)."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
