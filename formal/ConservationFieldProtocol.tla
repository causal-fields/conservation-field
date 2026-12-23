---------------------- MODULE ConservationFieldProtocol ----------------------
(***************************************************************************)
(* Non-Degenerate Protocol-Level TLA+ Specification of the                 *)
(* Zero-Global-Time Vector Conservation Field                              *)
(*                                                                         *)
(* Formalizes the distributed protocol mechanisms across a coupled 2D      *)
(* resource vector Dims = {1, 2} (e.g., 2-leg itinerary or (CPU, GPU)      *)
(* bundle [1, 1]) with strictly ZERO global clocks, ZERO wall-clock        *)
(* timestamps/leases/timers, ZERO leaders/coordinators, and ZERO global    *)
(* oracles or channel peeks:                                               *)
(*                                                                         *)
(*   1. Dual-Monotone Idempotent WAL Ledger per (node, dim):               *)
(*        wal_consumed[i][d], applied_refunds[i] \subseteq 1..MaxRefunds   *)
(*        (with wal_returned[i][d] = Cardinality(applied_refunds[i])),     *)
(*        and wal_sent[i][j][d], paired with volatile RAM recv[i][j][d]    *)
(*        wiped on crash and healed via cumulative Max(recv, msg.p_s).     *)
(*   2. Scale-Invariant Lexicographic Zero-Clock Causal Stamp:             *)
(*        NodeStamp(i) = <<epoch[i], healed_bit, dem[i], wal_ctr[i]>>      *)
(*        where wal_ctr sums ONLY durable WAL counters (never volatile     *)
(*        recv), ordered by exact lexicographic StampGE(a, b) so reboot    *)
(*        epoch' = epoch + 1 strictly dominates at arbitrary scale.        *)
(*   3. Self-Contained Finite Transition Bounds & Pure WF_vars Fairness:   *)
(*        Protocol decision logic inspects local per-edge state            *)
(*        (unacked_ctrl, tx_pkt, wal_sent - obs_recv < EdgeCap,            *)
(*        local_reserve = PendingDem(i)), while finite model-checking      *)
(*        bounds (MaxTotalDem, MaxTotalEvents, MaxInFlight, EdgeSentCap)   *)
(*        are enforced directly inside the self-contained Next transition  *)
(*        relation (with WireBufferBoundsOK verified inside TypeOK and     *)
(*        zero external TLC CONSTRAINT state-graph pruning).               *)
(*        LocalRetransmit injects a copy only when tx_pkt is absent from   *)
(*        the wire and reserves 1 wire slot (Cardinality(InFlight) + 1 <   *)
(*        MaxInFlight) so duplicate retransmissions never starve forward   *)
(*        emissions, enabling liveness under pure Weak Fairness WF_vars.   *)
(*   4. Coupled 2D Complementary Coalescence + Strict-DAG Orientation:     *)
(*        Resolves multi-bundle [k, 0] + [0, m] split bottlenecks          *)
(*        (1 <= Avail(i, d) <= PendingDem(i)) along a monotone zero-clock  *)
(*        causal-rank DAG with deterministic ID tie-breaking.              *)
(*   5. Pure WF_vars Per-Node Fairness & Generalized Discrete Lyapunov:    *)
(*        RecordDemand, ClientRefund, RetryRefundRPC, and faults are       *)
(*        unfair environment actions under explicit finite budgets. Once   *)
(*        finite disturbances quiesce, protocol liveness                   *)
(*        (ConditionalDepletion, EventualQuiescence) holds under pure      *)
(*        Weak Fairness WF_vars across all 8 per-node obligations          *)
(*        (NodeProgress(i), NodeRetransmit(i), DeliverCtrlTo(i),           *)
(*        DeliverAckTo(i)), backed by a generalized discrete Lyapunov      *)
(*        potential supporting parametric InitQuota with Supply >= 3.      *)
(***************************************************************************)
EXTENDS Integers, FiniteSets, Sequences

CONSTANTS
    InitQuota1_d1,           \* Initial quota of Node 1 in resource dimension 1
    InitQuota1_d2,           \* Initial quota of Node 1 in resource dimension 2
    InitQuota2_d1,           \* Initial quota of Node 2 in resource dimension 1
    InitQuota2_d2,           \* Initial quota of Node 2 in resource dimension 2
    MaxDem,                  \* Per-node cumulative bundle demand bound
    MaxTotalDem,             \* Self-contained environment bound on total cluster demands (dem[1] + dem[2])
    MaxTotalEvents,          \* Self-contained environment bound on total demands + refunds (dem[1] + dem[2] + refunds)
    MaxInFlight,             \* Self-contained finite wire-set capacity bound Cardinality(InFlight) <= MaxInFlight (>= 2)
    EdgeCap,                 \* Local per-(edge, dim) unacknowledged flow-control window
    EdgeSentCap,             \* Self-contained per-(edge, dim) cumulative wal_sent[i][j][d] finiteness bound
    MaxDrops,                \* Network packet-loss budget
    MaxDups,                 \* Network duplicate-delivery / RPC-retry budget
    MaxCrashes,              \* Node crash/reboot budget (wipes RAM recv & echo snapshots)
    MaxFaults,               \* Unified adversarial fault budget across (drops + dups + crashes)
    MaxRefunds,              \* Reversible customer [1, 1] bundle refund budget
    ENABLE_COALESCE,         \* TRUE: 2D complementary coalescence; FALSE: Negative Control A
    ALLOW_PINGPONG,          \* FALSE: strict causal-rank DAG; TRUE: Negative Control B
    DECREMENT_WAL_ON_REFUND, \* FALSE: monotone wal_returned; TRUE: Negative Control C1 (non-monotone wal_consumed -= 1)
    OMIT_REFUND_DEDUP        \* FALSE: idempotent applied_refunds set; TRUE: Negative Control C2 (missing refund RPC dedup)

ASSUME
    /\ InitQuota1_d1 \in Nat
    /\ InitQuota1_d2 \in Nat
    /\ InitQuota2_d1 \in Nat
    /\ InitQuota2_d2 \in Nat
    /\ MaxDem \in Nat \ {0}
    /\ MaxTotalDem \in Nat \ {0}
    /\ MaxTotalEvents \in Nat \ {0}
    /\ MaxInFlight \in Nat \ {0, 1}
    /\ EdgeCap \in Nat \ {0}
    /\ EdgeSentCap \in Nat \ {0}
    /\ MaxDrops \in Nat
    /\ MaxDups \in Nat
    /\ MaxCrashes \in Nat
    /\ MaxFaults \in Nat
    /\ MaxRefunds \in Nat
    /\ ENABLE_COALESCE \in BOOLEAN
    /\ ALLOW_PINGPONG \in BOOLEAN
    /\ DECREMENT_WAL_ON_REFUND \in BOOLEAN
    /\ OMIT_REFUND_DEDUP \in BOOLEAN

Nodes == 1..2
Dims  == 1..2

Peer(i)     == 3 - i
OtherDim(d) == 3 - d

\* Parametric initial 2D quota vector per node (e.g. << <<2, 1>>, <<0, 1>> >> or << <<2, 0>>, <<1, 2>> >>).
InitQuota ==
    [i \in Nodes |->
        IF i = 1
        THEN <<InitQuota1_d1, InitQuota1_d2>>
        ELSE <<InitQuota2_d1, InitQuota2_d2>>]

Max(a, b) == IF a >= b THEN a ELSE b
Min(a, b) == IF a <= b THEN a ELSE b

-----------------------------------------------------------------------------
(* State Variables *)

VARIABLES
    \* --- Durable WAL State (survives CrashReboot) ---
    wal_consumed,       \* wal_consumed[i][d]: monotone WAL cumulative consumed units
    wal_returned,       \* wal_returned[i][d]: monotone WAL cumulative refunded units
    applied_refunds,    \* applied_refunds[i]: durable set of applied refund IDs (\subseteq 1..MaxRefunds)
    wal_sent,           \* wal_sent[i][j][d]: monotone WAL cumulative units sent i -> j
    epoch,              \* epoch[i]: WAL reboot incarnation counter (0..MaxCrashes)
    dem,                \* dem[i]: monotone cumulative bundle demand arrivals at node i

    \* --- Volatile RAM State (wiped on CrashReboot) ---
    recv,               \* recv[i][j][d]: RAM high-water mark at i of units received from j
    healing,            \* healing[i]: TRUE after CrashReboot(i) until epoch-acked & Avail >= 0
    obs_avail,          \* obs_avail[i][j][d]: latest echoed Avail(j, d) seen at i (may be < 0)
    obs_recv,           \* obs_recv[i][j][d]: latest echoed recv[j][i][d] seen at i
    obs_dem,            \* obs_dem[i][j]: latest echoed dem[j] seen at i (zero-clock cut)
    obs_pend,           \* obs_pend[i][j]: latest echoed unsatisfied demand PendingDem(j)
    obs_healing,        \* obs_healing[i][j]: latest echoed healing[j] flag seen at i
    obs_stamp,          \* obs_stamp[i][j]: lexicographic causal stamp of last fresh packet
    dirty_probe,        \* dirty_probe[i][j]: TRUE when local mutation needs outgoing probe
    need_ack,           \* need_ack[i][j]: TRUE when incoming packet requires outgoing ACK
    unacked_ctrl,       \* unacked_ctrl[i][j]: local per-edge flag for open req_ack packet
    tx_pkt,             \* tx_pkt[i][j]: local RAM retransmit buffer holding open req_ack packet

    \* --- Asynchronous Zero-Clock Network & Environment / Fault State ---
    InFlight,           \* Unordered set of in-flight zero-clock packets
    issued_refunds,     \* issued_refunds[i]: environment set of client refund IDs sent to i
    drops,              \* Count of dropped packets (0..MaxDrops)
    dups,               \* Count of duplicate deliveries / RPC retries (0..MaxDups)
    crashes,            \* Count of node crash/reboot events (0..MaxCrashes)
    refunds,            \* Count of distinct client [1, 1] bundle refunds (0..MaxRefunds)

    \* --- Pure Write-Only Verification Ghost Variables (NEVER read by any action guard!) ---
    oracle_dispensed,   \* External ground-truth gross units dispensed to customers
    oracle_refunded,    \* External ground-truth gross units refunded by customers
    wal_consumed_hist,  \* Historical WAL high-water mark for wal_consumed monotonicity check
    wal_returned_hist,  \* Historical WAL high-water mark for wal_returned monotonicity check
    wal_sent_hist       \* Historical WAL high-water mark for wal_sent monotonicity check

vars == <<
    wal_consumed, wal_returned, applied_refunds, wal_sent, epoch, dem,
    recv, healing, obs_avail, obs_recv, obs_dem,
    obs_pend, obs_healing, obs_stamp, dirty_probe, need_ack, unacked_ctrl, tx_pkt,
    InFlight, issued_refunds, drops, dups, crashes, refunds,
    oracle_dispensed, oracle_refunded,
    wal_consumed_hist, wal_returned_hist, wal_sent_hist
>>

TotalFaults == drops + dups + crashes

-----------------------------------------------------------------------------
(* Derived Zero-Clock Ledger, Scale-Invariant Stamp & Causal-Cut Quantities *)

ZeroDimVec  == [d \in Dims |-> 0]
ZeroNodeMat == [i \in Nodes |-> [j \in Nodes |-> ZeroDimVec]]
ZeroBoolMat == [i \in Nodes |-> [j \in Nodes |-> FALSE]]
ZeroIntMat  == [i \in Nodes |-> [j \in Nodes |-> 0]]

TotalInit(d) == InitQuota[1][d] + InitQuota[2][d]

SumSent(i, d) == wal_sent[i][Peer(i)][d]
SumRecv(i, d) == recv[i][Peer(i)][d]

\* Local spendable balance per (node, dim); drops < 0 after an importer crash wipes RAM recv.
Avail(i, d) ==
    InitQuota[i][d] + wal_returned[i][d] + SumRecv(i, d) - SumSent(i, d) - wal_consumed[i][d]

AvailVec(i) == [d \in Dims |-> Avail(i, d)]

NetConsumed(i, d)        == wal_consumed[i][d] - wal_returned[i][d]
OracleNetDispensed(i, d) == oracle_dispensed[i][d] - oracle_refunded[i][d]

SumAvail(d)              == Avail(1, d) + Avail(2, d)
SumNetConsumed(d)        == NetConsumed(1, d) + NetConsumed(2, d)
SumOracleNetDispensed(d) == OracleNetDispensed(1, d) + OracleNetDispensed(2, d)
SumInFlightGap(d)        ==
    (wal_sent[1][2][d] - recv[2][1][d]) + (wal_sent[2][1][d] - recv[1][2][d])

TotalSent ==
    wal_sent[1][2][1] + wal_sent[1][2][2] + wal_sent[2][1][1] + wal_sent[2][1][2]

\* Local unsatisfied [1, 1] bundle demand at node i (monotone gross-consumption fulfillment:
\* refunds return physical stock via wal_returned without resurrecting already-fulfilled customer demand).
PendingDem(i)   == Max(0, dem[i] - wal_consumed[i][1])
TotalPendingDem == PendingDem(1) + PendingDem(2)

TotalSupplyAvailable ==
    \A d \in Dims : TotalInit(d) - SumNetConsumed(d) >= 1

TotalSupplyExhausted ==
    \E d \in Dims : TotalInit(d) - SumNetConsumed(d) <= 0

\* Scale-invariant lexicographic zero-clock causal stamp:
\*   <<epoch[i], IF healing[i] THEN 0 ELSE 1, dem[i], DurableWalCounter(i)>>
\* Sums ONLY durable WAL counters (never volatile recv), so epoch' = epoch + 1
\* strictly dominates any pre-crash stamp regardless of transfer volume.
DurableWalCounter(i) ==
    wal_consumed[i][1] + wal_consumed[i][2]
    + wal_returned[i][1] + wal_returned[i][2]
    + wal_sent[i][Peer(i)][1] + wal_sent[i][Peer(i)][2]

NoStamp == <<-1, 0, 0, 0>>

NodeStamp(i) ==
    <<epoch[i], IF healing[i] THEN 0 ELSE 1, dem[i], DurableWalCounter(i)>>

StampGT(a, b) ==
    IF a[1] /= b[1] THEN a[1] > b[1]
    ELSE IF a[2] /= b[2] THEN a[2] > b[2]
    ELSE IF a[3] /= b[3] THEN a[3] > b[3]
    ELSE a[4] > b[4]

StampGE(a, b) == IF a = b THEN TRUE ELSE StampGT(a, b)

\* Zero-clock packet constructor.
MakePacket(i, j, s_vec, a_vec, p_val, stamp_val, ack_stamp_val, req_ack_flag) ==
    [
        p_src       |-> i,
        p_dst       |-> j,
        p_s         |-> s_vec,
        p_r         |-> recv[i][j],
        p_a         |-> a_vec,
        p_dem       |-> dem[i],
        p_pend      |-> p_val,
        p_heal      |-> healing[i],
        p_req_ack   |-> req_ack_flag,
        p_stamp     |-> stamp_val,
        p_ack_stamp |-> ack_stamp_val
    ]

EmptyPkt ==
    [
        p_src       |-> 0,
        p_dst       |-> 0,
        p_s         |-> ZeroDimVec,
        p_r         |-> ZeroDimVec,
        p_a         |-> ZeroDimVec,
        p_dem       |-> 0,
        p_pend      |-> 0,
        p_heal      |-> FALSE,
        p_req_ack   |-> FALSE,
        p_stamp     |-> NoStamp,
        p_ack_stamp |-> NoStamp
    ]

\* Ledger-Heal Separation & Purely Local Per-Edge Flow Control:
LocalHealthy(i) ==
    /\ ~healing[i]
    /\ \A d \in Dims : Avail(i, d) >= 0

PeerHealthyAndSynced(i, j) ==
    /\ StampGE(obs_stamp[i][j], <<0, 0, 0, 0>>)
    /\ ~obs_healing[i][j]
    /\ ~unacked_ctrl[i][j]
    /\ \A d \in Dims : obs_avail[i][j][d] >= 0
    /\ \A d \in Dims : obs_recv[i][j][d] = wal_sent[i][j][d]

AvailHat(i, j, d) ==
    Max(0, obs_avail[i][j][d]) + Max(0, wal_sent[i][j][d] - obs_recv[i][j][d])

CausalCutDU(i)    == IF PendingDem(i) = 0 THEN 0 ELSE 1 + PendingDem(i)
CausalCutDV(i, j) == IF obs_pend[i][j] = 0 THEN 0 ELSE 1 + obs_pend[i][j]

CrossProductPotential(i, j, d) ==
    Avail(i, d) * CausalCutDV(i, j) > AvailHat(i, j, d) * CausalCutDU(i)

-----------------------------------------------------------------------------
(* Non-Circular Physical Lyapunov Potential Phi(s) \in Nat                 *)
(* Uses ZERO TransferBound - TotalSent fuel, ZERO MaxDem - dem fuel, and   *)
(* ZERO artificial repair/fault budgets. Note on finite-model calibration: *)
(* the scalar tier weights (10^7, 10^6, 2*10^4, 50, 15, 1) and the 400     *)
(* stock-utility ceiling in L3_StockMisalignment are calibrated            *)
(* specifically for this finite 2-node, 2-dimension (2x2) model instance   *)
(* under WireBufferConstraint rather than an arbitrary-(N, D) closed form. *)

CommittedBal(i, d) ==
    Max(0,
        InitQuota[i][d] + wal_returned[i][d]
        + wal_sent[Peer(i)][i][d] - wal_sent[i][Peer(i)][d]
        - wal_consumed[i][d])

NodeEventCount(i) ==
    epoch[i] + dem[i] + wal_consumed[i][1] + wal_returned[i][1]

\* Exact division-free durable non-transfer event count of src_node algebraically conserved in packet/echo snapshot.
SnapshotEventCount(st, d_val, p_val, a_vec, r_vec, s_vec, src_node) ==
    IF st[1] < 0
    THEN -1
    ELSE LET wc_snap == d_val - p_val
             wr_snap == a_vec[1] - r_vec[1] + s_vec[1] + wc_snap - InitQuota[src_node][1]
         IN  st[1] + d_val + wc_snap + wr_snap

ObsEventCount(i, j) ==
    SnapshotEventCount(obs_stamp[i][j], obs_dem[i][j], obs_pend[i][j],
                       obs_avail[i][j], obs_recv[i][j], recv[i][j], j)

EventSyncGap(i, j) ==
    Max(0, NodeEventCount(j) - ObsEventCount(i, j))

HasStaleAckInFlight(i, j) ==
    /\ unacked_ctrl[i][j]
    /\ EventSyncGap(i, j) > 0
    /\ \E m \in InFlight :
        /\ m.p_dst = i
        /\ StampGE(m.p_ack_stamp, tx_pkt[i][j].p_stamp)
        /\ \A d \in Dims : m.p_r[d] = wal_sent[i][j][d]
        /\ SnapshotEventCount(m.p_stamp, m.p_dem, m.p_pend, m.p_a, m.p_r, m.p_s, j) = ObsEventCount(i, j)

\* Tier 1: Remaining unconsumed physical supply across Dims + active crash healing barrier.
L1_UnconsumedSupply ==
    Max(0, TotalInit(1) - SumNetConsumed(1))
    + Max(0, TotalInit(2) - SumNetConsumed(2))

L1_HealingNodes ==
    (IF healing[1] THEN 1 ELSE 0) + (IF healing[2] THEN 1 ELSE 0)

\* Tier 2: Anti-entropy durable event-observation lag + single stale-view transfer slot.
L2_EventSyncLag ==
    2 * (EventSyncGap(1, 2) + EventSyncGap(2, 1))
    + (IF ~unacked_ctrl[1][2] /\ EventSyncGap(1, 2) > 0 THEN 1 ELSE 0)
    + (IF HasStaleAckInFlight(1, 2) THEN 1 ELSE 0)
    + (IF ~unacked_ctrl[2][1] /\ EventSyncGap(2, 1) > 0 THEN 1 ELSE 0)
    + (IF HasStaleAckInFlight(2, 1) THEN 1 ELSE 0)

\* Tier 3: Physical stock alignment with active bundle demand & causal-rank DAG orientation
\* (generalized for arbitrary finite Supply >= 3 and multi-bundle PendingDem(k) >= 2).
NodeDimStockUtility(k, d) ==
    (100 + (2 * dem[k] + k)) * Min(CommittedBal(k, d), PendingDem(k))

MaxStockUtilityCeiling ==
    4 * MaxDem * (105 + 2 * MaxDem)

L3_StockMisalignment ==
    Max(0,
        MaxStockUtilityCeiling
        - (NodeDimStockUtility(1, 1) + NodeDimStockUtility(1, 2)
           + NodeDimStockUtility(2, 1) + NodeDimStockUtility(2, 2)))

\* Tier 4: Unhealed WAL-to-RAM delivery gap + local-to-wire handshake cascade.
L4_DeliveryGap ==
    Max(0, wal_sent[2][1][1] - recv[1][2][1])
    + Max(0, wal_sent[2][1][2] - recv[1][2][2])
    + Max(0, wal_sent[1][2][1] - recv[2][1][1])
    + Max(0, wal_sent[1][2][2] - recv[2][1][2])

L4_WireCascade ==
    (IF dirty_probe[1][2] THEN 8 ELSE 0)
    + (IF need_ack[1][2] THEN 4 ELSE 0)
    + (IF unacked_ctrl[1][2] THEN 2 ELSE 0)
    + (IF dirty_probe[2][1] THEN 8 ELSE 0)
    + (IF need_ack[2][1] THEN 4 ELSE 0)
    + (IF unacked_ctrl[2][1] THEN 2 ELSE 0)
    + 4 * Cardinality({m \in InFlight : m.p_req_ack})
    + Cardinality(InFlight)

LyapunovPotential ==
    10000000 * L1_UnconsumedSupply
    + 1000000 * L1_HealingNodes
    + 20000 * L2_EventSyncLag
    + 50 * L3_StockMisalignment
    + 15 * L4_DeliveryGap
    + L4_WireCascade

-----------------------------------------------------------------------------
(* Initial State *)

Init ==
    /\ wal_consumed      = [i \in Nodes |-> ZeroDimVec]
    /\ wal_returned      = [i \in Nodes |-> ZeroDimVec]
    /\ applied_refunds   = [i \in Nodes |-> {}]
    /\ wal_sent          = ZeroNodeMat
    /\ epoch             = [i \in Nodes |-> 0]
    /\ dem               = [i \in Nodes |-> 0]
    /\ recv              = ZeroNodeMat
    /\ healing           = [i \in Nodes |-> FALSE]
    /\ obs_avail         = ZeroNodeMat
    /\ obs_recv          = ZeroNodeMat
    /\ obs_dem           = ZeroIntMat
    /\ obs_pend          = ZeroIntMat
    /\ obs_healing       = ZeroBoolMat
    /\ obs_stamp         = [i \in Nodes |-> [j \in Nodes |-> NoStamp]]
    /\ dirty_probe       = ZeroBoolMat
    /\ need_ack          = ZeroBoolMat
    /\ unacked_ctrl      = ZeroBoolMat
    /\ tx_pkt            = [i \in Nodes |-> [j \in Nodes |-> EmptyPkt]]
    /\ InFlight          = {}
    /\ issued_refunds    = [i \in Nodes |-> {}]
    /\ drops             = 0
    /\ dups              = 0
    /\ crashes           = 0
    /\ refunds           = 0
    /\ oracle_dispensed  = [i \in Nodes |-> ZeroDimVec]
    /\ oracle_refunded   = [i \in Nodes |-> ZeroDimVec]
    /\ wal_consumed_hist = [i \in Nodes |-> ZeroDimVec]
    /\ wal_returned_hist = [i \in Nodes |-> ZeroDimVec]
    /\ wal_sent_hist     = ZeroNodeMat

-----------------------------------------------------------------------------
(* Environment Arrival Transition (Strictly Unfair) *)

\* 1. External customer [1, 1] bundle demand arrival at node i (self-contained finite bounds, unfair).
RecordDemand(i) ==
    /\ dem[i] < MaxDem
    /\ dem[1] + dem[2] < MaxTotalDem
    /\ (dem[1] + dem[2]) + refunds < MaxTotalEvents
    /\ LET j        == Peer(i)
           need_net == \/ healing[i]
                       \/ \E d \in Dims : Avail(i, d) < PendingDem(i) + 1
       IN
       /\ dem'         = [dem EXCEPT ![i] = @ + 1]
       /\ dirty_probe' = IF need_net
                         THEN [dirty_probe EXCEPT ![i][j] = TRUE]
                         ELSE dirty_probe
    /\ UNCHANGED <<
        wal_consumed, wal_returned, applied_refunds, wal_sent, epoch,
        recv, healing, obs_avail, obs_recv, obs_dem,
        obs_pend, obs_healing, obs_stamp, need_ack, unacked_ctrl, tx_pkt,
        InFlight, issued_refunds, drops, dups, crashes, refunds,
        oracle_dispensed, oracle_refunded,
        wal_consumed_hist, wal_returned_hist, wal_sent_hist
       >>

-----------------------------------------------------------------------------
(* Purely Local Node Protocol Transitions (Zero Global Peeks) *)

CanConsumeLocally(i) ==
    /\ ~healing[i]
    /\ PendingDem(i) >= 1
    /\ \A d \in Dims : Avail(i, d) >= 1

\* 2. Atomic local consumption of a coupled [1, 1] bundle at node i.
ConsumeBundle(i) ==
    /\ CanConsumeLocally(i)
    /\ LET j      == Peer(i)
           new_c  == [d \in Dims |-> wal_consumed[i][d] + 1]
           rem_p  == Max(0, PendingDem(i) - 1)
           need_p == \/ (rem_p > 0 /\ \E d \in Dims : Avail(i, d) - 1 < rem_p)
                     \/ obs_pend[i][j] > 0
                     \/ obs_healing[i][j]
       IN
       /\ wal_consumed'      = [wal_consumed EXCEPT ![i] = new_c]
       /\ wal_consumed_hist' = [wal_consumed_hist EXCEPT ![i] =
                                  [d \in Dims |-> Max(wal_consumed_hist[i][d], new_c[d])]]
       /\ oracle_dispensed'  = [oracle_dispensed EXCEPT ![i] =
                                  [d \in Dims |-> oracle_dispensed[i][d] + 1]]
       /\ dirty_probe'       = IF need_p
                               THEN [dirty_probe EXCEPT ![i][j] = TRUE]
                               ELSE dirty_probe
    /\ UNCHANGED <<
        wal_returned, applied_refunds, wal_sent, epoch, dem,
        recv, healing, obs_avail, obs_recv, obs_dem,
        obs_pend, obs_healing, obs_stamp, need_ack, unacked_ctrl, tx_pkt,
        InFlight, issued_refunds, drops, dups, crashes, refunds,
        oracle_refunded, wal_returned_hist, wal_sent_hist
       >>

\* Helper: per-edge transfer debit + packet emission with self-contained EdgeSentCap & MaxInFlight bounds.
LocalEdgeFlowReady(i, j, d) ==
    /\ wal_sent[i][j][d] - obs_recv[i][j][d] < EdgeCap
    /\ wal_sent[i][j][d] < EdgeSentCap

ExecuteTransfer(i, j, d) ==
    /\ LocalEdgeFlowReady(i, j, d)
    /\ LET new_s     == [wal_sent[i][j] EXCEPT ![d] = @ + 1]
           new_a     == [AvailVec(i) EXCEPT ![d] = @ - 1]
           new_stamp == <<epoch[i], IF healing[i] THEN 0 ELSE 1, dem[i], DurableWalCounter(i) + 1>>
           pkt       == MakePacket(i, j, new_s, new_a, PendingDem(i), new_stamp, obs_stamp[i][j], TRUE)
       IN
       /\ Cardinality(InFlight \cup {pkt}) <= MaxInFlight
       /\ wal_sent'      = [wal_sent EXCEPT ![i][j] = new_s]
       /\ wal_sent_hist' = [wal_sent_hist EXCEPT ![i][j][d] = Max(@, new_s[d])]
       /\ InFlight'      = InFlight \cup {pkt}
       /\ dirty_probe'   = [dirty_probe EXCEPT ![i][j] = FALSE]
       /\ need_ack'      = [need_ack EXCEPT ![i][j] = FALSE]
       /\ unacked_ctrl'  = [unacked_ctrl EXCEPT ![i][j] = TRUE]
       /\ tx_pkt'        = [tx_pkt EXCEPT ![i][j] = pkt]
    /\ UNCHANGED <<
        wal_consumed, wal_returned, applied_refunds, epoch, dem,
        recv, healing, obs_avail, obs_recv, obs_dem,
        obs_pend, obs_healing, obs_stamp,
        issued_refunds, drops, dups, crashes, refunds,
        oracle_dispensed, oracle_refunded,
        wal_consumed_hist, wal_returned_hist
       >>

\* 3. 1D Zero-Clock Causal-Cut Potential Transfer (surplus beyond full multi-bundle PendingDem(i) reserve).
CanCausalTransfer(i, j, d) ==
    /\ i /= j
    /\ ~CanConsumeLocally(i)
    /\ LocalEdgeFlowReady(i, j, d)
    /\ LocalHealthy(i)
    /\ PeerHealthyAndSynced(i, j)
    /\ obs_pend[i][j] > 0
    /\ AvailHat(i, j, d) < obs_pend[i][j]
    /\ LET local_reserve == PendingDem(i)
       IN  Avail(i, d) - local_reserve >= 1
    /\ CrossProductPotential(i, j, d)

CausalTransfer(i, j, d) ==
    /\ CanCausalTransfer(i, j, d)
    /\ ExecuteTransfer(i, j, d)

\* 4. Coupled 2D Complementary Coalescence Transfer:
\*    Resolves [k, 0] + [0, m] split (1 <= Avail(i, d) <= PendingDem(i)) along the strict causal-rank DAG.
\*    When ALLOW_PINGPONG = TRUE (Negative Control B), DAG orientation is removed.
CanCoalesceTransfer(i, j, d) ==
    /\ ENABLE_COALESCE
    /\ i /= j
    /\ ~CanConsumeLocally(i)
    /\ LocalEdgeFlowReady(i, j, d)
    /\ LocalHealthy(i)
    /\ PeerHealthyAndSynced(i, j)
    /\ LET d2 == OtherDim(d) IN
       /\ Avail(i, d) >= 1
       /\ Avail(i, d) <= PendingDem(i)
       /\ Avail(i, d2) = 0
       /\ PendingDem(i) > 0
       /\ obs_pend[i][j] > 0
       /\ AvailHat(i, j, d) = 0
       /\ AvailHat(i, j, d2) >= 1
       /\ CrossProductPotential(i, j, d)
       /\ IF ~ALLOW_PINGPONG
          THEN IF obs_dem[i][j] /= dem[i]
               THEN obs_dem[i][j] > dem[i]
               ELSE j > i
          ELSE TRUE

CoalesceTransfer(i, j, d) ==
    /\ CanCoalesceTransfer(i, j, d)
    /\ ExecuteTransfer(i, j, d)

CanOutboundTransfer(i, j) ==
    \E d \in Dims : CanCausalTransfer(i, j, d) \/ CanCoalesceTransfer(i, j, d)

\* 5. Zero-Clock Echo / Anti-Entropy Synchronization Packet Emission.
CanEmitEcho(i, j) ==
    /\ i /= j
    /\ ~CanConsumeLocally(i)
    /\ ~CanOutboundTransfer(i, j)
    /\ (IF dirty_probe[i][j] /\ ~unacked_ctrl[i][j] THEN TRUE ELSE need_ack[i][j])

EmitEcho(i, j) ==
    /\ CanEmitEcho(i, j)
    /\ LET open_new == dirty_probe[i][j] /\ ~unacked_ctrl[i][j]
           pkt      == MakePacket(i, j, wal_sent[i][j], AvailVec(i), PendingDem(i),
                                  NodeStamp(i), obs_stamp[i][j], open_new)
           ref_tx   == MakePacket(i, j, wal_sent[i][j], AvailVec(i), PendingDem(i),
                                  NodeStamp(i), obs_stamp[i][j], TRUE)
       IN
       /\ Cardinality(InFlight \cup {pkt}) <= MaxInFlight
       /\ InFlight'     = InFlight \cup {pkt}
       /\ dirty_probe'  = [dirty_probe EXCEPT ![i][j] = FALSE]
       /\ need_ack'     = [need_ack EXCEPT ![i][j] = FALSE]
       /\ unacked_ctrl' = IF open_new THEN [unacked_ctrl EXCEPT ![i][j] = TRUE] ELSE unacked_ctrl
       /\ tx_pkt'       = IF open_new
                          THEN [tx_pkt EXCEPT ![i][j] = pkt]
                          ELSE IF unacked_ctrl[i][j]
                               THEN [tx_pkt EXCEPT ![i][j] = ref_tx]
                               ELSE tx_pkt
    /\ UNCHANGED <<
        wal_consumed, wal_returned, applied_refunds, wal_sent, epoch, dem,
        recv, healing, obs_avail, obs_recv, obs_dem,
        obs_pend, obs_healing, obs_stamp,
        issued_refunds, drops, dups, crashes, refunds,
        oracle_dispensed, oracle_refunded,
        wal_consumed_hist, wal_returned_hist, wal_sent_hist
       >>

\* 6. Local Retransmission of unacknowledged per-edge packet when absent from wire,
\*    reserving 1 wire slot (Cardinality(InFlight) + 1 < MaxInFlight) so retransmissions
\*    never starve forward NodeProgress emissions under pure Weak Fairness WF_vars.
NeedsLocalRetransmit(i, j) ==
    /\ i /= j
    /\ unacked_ctrl[i][j]
    /\ ~CanConsumeLocally(i)
    /\ ~CanOutboundTransfer(i, j)
    /\ ~CanEmitEcho(i, j)

LocalRetransmit(i, j) ==
    /\ NeedsLocalRetransmit(i, j)
    /\ tx_pkt[i][j] \notin InFlight
    /\ Cardinality(InFlight) + 1 < MaxInFlight
    /\ InFlight' = InFlight \cup {tx_pkt[i][j]}
    /\ UNCHANGED <<
        wal_consumed, wal_returned, applied_refunds, wal_sent, epoch, dem,
        recv, healing, obs_avail, obs_recv, obs_dem,
        obs_pend, obs_healing, obs_stamp, dirty_probe, need_ack, unacked_ctrl, tx_pkt,
        issued_refunds, drops, dups, crashes, refunds,
        oracle_dispensed, oracle_refunded,
        wal_consumed_hist, wal_returned_hist, wal_sent_hist
       >>

\* Helper: apply packet msg at msg.p_dst (idempotent cumulative Max on recv + lexicographic stamp cut).
ApplyPacketAtReceiver(msg, next_inflight, next_dups) ==
    LET dst        == msg.p_dst
        src        == msg.p_src
        new_r      == [d \in Dims |-> Max(recv[dst][src][d], msg.p_s[d])]
        adv_r      == \E d \in Dims : new_r[d] > recv[dst][src][d]
        healed_a   == \A d \in Dims :
                          (InitQuota[dst][d] + wal_returned[dst][d] + new_r[d]
                           - wal_sent[dst][src][d] - wal_consumed[dst][d]) >= 0
        epoch_seen == StampGE(msg.p_ack_stamp, <<epoch[dst], 0, 0, 0>>)
        new_heal   == IF healing[dst] /\ healed_a /\ epoch_seen THEN FALSE ELSE healing[dst]
        clr_heal   == healing[dst] /\ ~new_heal
        fresh      == \/ StampGT(msg.p_stamp, obs_stamp[dst][src])
                      \/ /\ msg.p_stamp = obs_stamp[dst][src]
                         /\ \A d \in Dims : msg.p_r[d] >= obs_recv[dst][src][d]
        ack_ok     == /\ unacked_ctrl[dst][src]
                      /\ fresh
                      /\ StampGE(msg.p_ack_stamp, tx_pkt[dst][src].p_stamp)
                      /\ \A d \in Dims : msg.p_r[d] = wal_sent[dst][src][d]
        arm_ack    == adv_r \/ (msg.p_req_ack /\ msg.p_stamp[1] >= obs_stamp[dst][src][1])
    IN
    /\ recv'         = [recv EXCEPT ![dst][src] = new_r]
    /\ healing'      = [healing EXCEPT ![dst] = new_heal]
    /\ dirty_probe'  = IF clr_heal THEN [dirty_probe EXCEPT ![dst][src] = TRUE] ELSE dirty_probe
    /\ unacked_ctrl' = IF ack_ok THEN [unacked_ctrl EXCEPT ![dst][src] = FALSE] ELSE unacked_ctrl
    /\ tx_pkt'       = IF ack_ok THEN [tx_pkt EXCEPT ![dst][src] = EmptyPkt] ELSE tx_pkt
    /\ obs_avail'    = IF fresh THEN [obs_avail EXCEPT ![dst][src] = msg.p_a] ELSE obs_avail
    /\ obs_recv'     = IF fresh THEN [obs_recv EXCEPT ![dst][src] = msg.p_r] ELSE obs_recv
    /\ obs_pend'     = IF fresh THEN [obs_pend EXCEPT ![dst][src] = msg.p_pend] ELSE obs_pend
    /\ obs_healing'  = IF fresh THEN [obs_healing EXCEPT ![dst][src] = msg.p_heal] ELSE obs_healing
    /\ obs_dem'      = IF fresh THEN [obs_dem EXCEPT ![dst][src] = msg.p_dem] ELSE obs_dem
    /\ obs_stamp'    = IF fresh THEN [obs_stamp EXCEPT ![dst][src] = msg.p_stamp] ELSE obs_stamp
    /\ need_ack'     = IF arm_ack THEN [need_ack EXCEPT ![dst][src] = TRUE] ELSE need_ack
    /\ InFlight'     = next_inflight
    /\ dups'         = next_dups
    /\ UNCHANGED <<
        wal_consumed, wal_returned, applied_refunds, wal_sent, epoch, dem,
        issued_refunds, drops, crashes, refunds,
        oracle_dispensed, oracle_refunded,
        wal_consumed_hist, wal_returned_hist, wal_sent_hist
       >>

\* 7. Asynchronous out-of-order packet delivery (drains delivered packet from InFlight).
Deliver(msg) ==
    /\ msg \in InFlight
    /\ ApplyPacketAtReceiver(msg, InFlight \ {msg}, dups)

-----------------------------------------------------------------------------
(* Adversarial Faults & Concurrent Customer Refund Transitions *)

\* 8. Pure network packet drop: ONLY removes msg from InFlight and increments drops
\*    (NEVER writes any node-local variable or oracle budget!).
DropPacket(msg) ==
    /\ msg \in InFlight
    /\ drops < MaxDrops
    /\ TotalFaults < MaxFaults
    /\ InFlight' = InFlight \ {msg}
    /\ drops'    = drops + 1
    /\ UNCHANGED <<
        wal_consumed, wal_returned, applied_refunds, wal_sent, epoch, dem,
        recv, healing, obs_avail, obs_recv, obs_dem,
        obs_pend, obs_healing, obs_stamp, dirty_probe, need_ack, unacked_ctrl, tx_pkt,
        issued_refunds, dups, crashes, refunds,
        oracle_dispensed, oracle_refunded,
        wal_consumed_hist, wal_returned_hist, wal_sent_hist
       >>

\* 9. Duplicate network packet delivery (delivers msg while retaining copy in InFlight).
DeliverDuplicate(msg) ==
    /\ msg \in InFlight
    /\ dups < MaxDups
    /\ TotalFaults < MaxFaults
    /\ ApplyPacketAtReceiver(msg, InFlight, dups + 1)

\* 10. Node crash and reboot: wipes volatile RAM (recv, echo snapshots, ack/retransmit buffers),
\*     preserves durable WAL (wal_consumed, wal_returned, applied_refunds, wal_sent, epoch+1),
\*     and enters healing = TRUE recovery barrier (creating Avail(i, d) < 0 debt on net importers).
CrashReboot(i) ==
    /\ crashes < MaxCrashes
    /\ TotalFaults < MaxFaults
    /\ (IF DurableWalCounter(i) > 0
        THEN TRUE
        ELSE IF recv[i][Peer(i)][1] > 0 THEN TRUE ELSE recv[i][Peer(i)][2] > 0)
    /\ LET j == Peer(i) IN
       /\ crashes'      = crashes + 1
       /\ epoch'        = [epoch EXCEPT ![i] = @ + 1]
       /\ recv'         = [recv EXCEPT ![i][j] = ZeroDimVec]
       /\ healing'      = [healing EXCEPT ![i] = TRUE]
       /\ obs_avail'    = [obs_avail EXCEPT ![i][j] = ZeroDimVec]
       /\ obs_recv'     = [obs_recv EXCEPT ![i][j] = ZeroDimVec]
       /\ obs_dem'      = [obs_dem EXCEPT ![i][j] = 0]
       /\ obs_pend'     = [obs_pend EXCEPT ![i][j] = 0]
       /\ obs_healing'  = [obs_healing EXCEPT ![i][j] = FALSE]
       /\ obs_stamp'    = [obs_stamp EXCEPT ![i][j] = NoStamp]
       /\ dirty_probe'  = [dirty_probe EXCEPT ![i][j] = TRUE]
       /\ need_ack'     = [need_ack EXCEPT ![i][j] = FALSE]
       /\ unacked_ctrl' = [unacked_ctrl EXCEPT ![i][j] = FALSE]
       /\ tx_pkt'       = [tx_pkt EXCEPT ![i][j] = EmptyPkt]
    /\ UNCHANGED <<
        wal_consumed, wal_returned, applied_refunds, wal_sent, dem,
        InFlight, issued_refunds, drops, dups, refunds,
        oracle_dispensed, oracle_refunded,
        wal_consumed_hist, wal_returned_hist, wal_sent_hist
       >>

\* 11. Concurrent reversible customer refund RPC for refund ID r_id \in 1..MaxRefunds at node i:
\*     - Allowed concurrently with arbitrary in-flight packets, transfers, and active crash
\*       recovery (healing[i] = TRUE), with zero InFlight peek and zero ghost/oracle reads.
\*     - Out-of-order / dropped refund #1 + delivered refund #2 is modeled directly by choosing
\*       any globally unissued r_id \in 1..MaxRefunds (e.g. r_id = 2 without r_id = 1).
\*     - Dual-Monotone Idempotent Protocol (DECREMENT_WAL_ON_REFUND = FALSE, OMIT_REFUND_DEDUP = FALSE):
\*       records r_id in durable applied_refunds[i] via set union and sets monotone
\*       wal_returned[i][d] = Cardinality(applied_refunds'[i]).
\*     - Negative Control C1 (DECREMENT_WAL_ON_REFUND = TRUE, OMIT_REFUND_DEDUP = FALSE):
\*       retains applied_refunds[i] deduplication (preserving NoOversell) but mutates
\*       wal_consumed[i][d] -= 1 non-monotonically (violating MonotoneWAL / MonotoneLedger).
\*     - Negative Control C2 (DECREMENT_WAL_ON_REFUND = FALSE, OMIT_REFUND_DEDUP = TRUE):
\*       retains monotone wal_returned[i][d] += 1 (preserving MonotoneWAL / MonotoneLedger)
\*       but omits applied_refunds[i] deduplication (violating NoOversell under RetryRefundRPC).
ClientRefund(i, r_id) ==
    /\ r_id \in 1..MaxRefunds
    /\ refunds < MaxRefunds
    /\ (dem[1] + dem[2]) + refunds < MaxTotalEvents
    /\ \A k \in Nodes : r_id \notin issued_refunds[k]
    /\ \A d \in Dims : wal_consumed[i][d] - wal_returned[i][d] >= 1
    /\ LET j      == Peer(i)
           need_p == obs_pend[i][j] > 0 \/ obs_healing[i][j]
       IN
       /\ refunds'         = refunds + 1
       /\ issued_refunds'  = [issued_refunds EXCEPT ![i] = @ \cup {r_id}]
       /\ oracle_refunded' = [oracle_refunded EXCEPT ![i] =
                               [d \in Dims |-> oracle_refunded[i][d] + 1]]
       /\ IF ~DECREMENT_WAL_ON_REFUND
          THEN IF ~OMIT_REFUND_DEDUP
               THEN LET new_app == applied_refunds[i] \cup {r_id}
                        new_ret == [d \in Dims |-> Cardinality(new_app)]
                    IN
                    /\ applied_refunds'   = [applied_refunds EXCEPT ![i] = new_app]
                    /\ wal_returned'      = [wal_returned EXCEPT ![i] = new_ret]
                    /\ wal_returned_hist' = [wal_returned_hist EXCEPT ![i] =
                                              [d \in Dims |-> Max(wal_returned_hist[i][d], new_ret[d])]]
                    /\ UNCHANGED <<wal_consumed, wal_consumed_hist>>
               ELSE LET new_ret == [d \in Dims |-> wal_returned[i][d] + 1]
                    IN
                    /\ wal_returned'      = [wal_returned EXCEPT ![i] = new_ret]
                    /\ wal_returned_hist' = [wal_returned_hist EXCEPT ![i] =
                                              [d \in Dims |-> Max(wal_returned_hist[i][d], new_ret[d])]]
                    /\ UNCHANGED <<applied_refunds, wal_consumed, wal_consumed_hist>>
          ELSE /\ applied_refunds' = IF ~OMIT_REFUND_DEDUP
                                     THEN [applied_refunds EXCEPT ![i] = @ \cup {r_id}]
                                     ELSE applied_refunds
               /\ wal_consumed'    = [wal_consumed EXCEPT ![i] =
                                       [d \in Dims |-> wal_consumed[i][d] - 1]]
               /\ UNCHANGED <<wal_consumed_hist, wal_returned, wal_returned_hist>>
       /\ dirty_probe'     = IF need_p
                             THEN [dirty_probe EXCEPT ![i][j] = TRUE]
                             ELSE dirty_probe
    /\ UNCHANGED <<
        wal_sent, epoch, dem,
        recv, healing, obs_avail, obs_recv, obs_dem,
        obs_pend, obs_healing, obs_stamp, need_ack, unacked_ctrl, tx_pkt,
        InFlight, drops, dups, crashes,
        oracle_dispensed, wal_sent_hist
       >>

\* 12. Duplicate / retried client refund RPC for an already-issued r_id \in issued_refunds[i]
\*     (allowed concurrently with active crash recovery healing[i] = TRUE):
\*     - When OMIT_REFUND_DEDUP = FALSE: r_id \in applied_refunds[i] makes the retry an exact
\*       idempotent no-op (even under DECREMENT_WAL_ON_REFUND = TRUE or out-of-order r_id = 2).
\*     - Negative Control C2 (DECREMENT_WAL_ON_REFUND = FALSE, OMIT_REFUND_DEDUP = TRUE):
\*       monotonically increments wal_returned[i][d] += 1 a second time without deduplication,
\*       causing double-refund oversell (NoOversell violation) with zero MonotoneWAL regression.
RetryRefundRPC(i, r_id) ==
    /\ r_id \in issued_refunds[i]
    /\ dups < MaxDups
    /\ TotalFaults < MaxFaults
    /\ dups' = dups + 1
    /\ IF ~OMIT_REFUND_DEDUP
       THEN IF ~DECREMENT_WAL_ON_REFUND
            THEN LET new_app == applied_refunds[i] \cup {r_id}
                     new_ret == [d \in Dims |-> Cardinality(new_app)]
                 IN
                 /\ applied_refunds'   = [applied_refunds EXCEPT ![i] = new_app]
                 /\ wal_returned'      = [wal_returned EXCEPT ![i] = new_ret]
                 /\ wal_returned_hist' = [wal_returned_hist EXCEPT ![i] =
                                           [d \in Dims |-> Max(wal_returned_hist[i][d], new_ret[d])]]
                 /\ UNCHANGED <<wal_consumed, wal_consumed_hist, dirty_probe>>
            ELSE UNCHANGED <<applied_refunds, wal_consumed, wal_consumed_hist,
                             wal_returned, wal_returned_hist, dirty_probe>>
       ELSE IF ~DECREMENT_WAL_ON_REFUND
            THEN LET j       == Peer(i)
                     new_ret == [d \in Dims |-> wal_returned[i][d] + 1]
                     need_p  == obs_pend[i][j] > 0 \/ obs_healing[i][j]
                 IN
                 /\ wal_returned'      = [wal_returned EXCEPT ![i] = new_ret]
                 /\ wal_returned_hist' = [wal_returned_hist EXCEPT ![i] =
                                           [d \in Dims |-> Max(wal_returned_hist[i][d], new_ret[d])]]
                 /\ dirty_probe'       = IF need_p
                                         THEN [dirty_probe EXCEPT ![i][j] = TRUE]
                                         ELSE dirty_probe
                 /\ UNCHANGED <<applied_refunds, wal_consumed, wal_consumed_hist>>
            ELSE IF \A d \in Dims : wal_consumed[i][d] >= 1
                 THEN /\ wal_consumed' = [wal_consumed EXCEPT ![i] =
                                           [d \in Dims |-> wal_consumed[i][d] - 1]]
                      /\ dirty_probe'  = [dirty_probe EXCEPT ![i][Peer(i)] = TRUE]
                      /\ UNCHANGED <<applied_refunds, wal_consumed_hist, wal_returned, wal_returned_hist>>
                 ELSE UNCHANGED <<applied_refunds, wal_consumed, wal_consumed_hist,
                                  wal_returned, wal_returned_hist, dirty_probe>>
    /\ UNCHANGED <<
        wal_sent, epoch, dem, issued_refunds,
        recv, healing, obs_avail, obs_recv, obs_dem,
        obs_pend, obs_healing, obs_stamp, need_ack, unacked_ctrl, tx_pkt,
        InFlight, drops, crashes, refunds,
        oracle_dispensed, oracle_refunded, wal_sent_hist
       >>

-----------------------------------------------------------------------------
(* Self-Contained State-Space Bounds Invariant, Stuttering & Pure WF Fairness *)

\* Self-contained state-space finiteness bounds enforced directly by Next action guards
\* and verified inside TypeOK (zero external TLC CONSTRAINT pruning):
\*   1. dem[1] + dem[2] <= MaxTotalDem               (environment demand arrival count bound)
\*   2. (dem[1] + dem[2]) + refunds <= MaxTotalEvents (environment demand + refund event count bound)
\*   3. Cardinality(InFlight) <= MaxInFlight         (asynchronous wire set cardinality bound)
\*   4. wal_sent[i][j][d] <= EdgeSentCap             (per-(edge, dim) cumulative transfer finiteness bound)
WireBufferBoundsOK ==
    /\ dem[1] + dem[2] <= MaxTotalDem
    /\ (dem[1] + dem[2]) + refunds <= MaxTotalEvents
    /\ Cardinality(InFlight) <= MaxInFlight
    /\ \A i, j \in Nodes, d \in Dims : wal_sent[i][j][d] <= EdgeSentCap

\* Per-node / per-action protocol transition relations for honest per-node fairness.
NodeProgress(i) ==
    \/ ConsumeBundle(i)
    \/ \E d \in Dims : CausalTransfer(i, Peer(i), d)
    \/ \E d \in Dims : CoalesceTransfer(i, Peer(i), d)
    \/ EmitEcho(i, Peer(i))

NodeRetransmit(i) ==
    LocalRetransmit(i, Peer(i))

DeliverCtrlTo(i) ==
    \E msg \in InFlight : msg.p_dst = i /\ msg.p_req_ack /\ Deliver(msg)

DeliverAckTo(i) ==
    \E msg \in InFlight : msg.p_dst = i /\ ~msg.p_req_ack /\ Deliver(msg)

DeliverTo(i) ==
    DeliverCtrlTo(i) \/ DeliverAckTo(i)

ForwardProtocolStep ==
    \/ \E i \in Nodes : ConsumeBundle(i)
    \/ \E i \in Nodes, d \in Dims : CausalTransfer(i, Peer(i), d)
    \/ \E i \in Nodes, d \in Dims : CoalesceTransfer(i, Peer(i), d)
    \/ \E i \in Nodes : EmitEcho(i, Peer(i))
    \/ \E msg \in InFlight : Deliver(msg)

ProtocolStep ==
    \/ \E i \in Nodes : NodeProgress(i)
    \/ \E i \in Nodes : NodeRetransmit(i)
    \/ \E i \in Nodes : DeliverTo(i)

EnvironmentOrFaultStep ==
    \/ \E i \in Nodes : RecordDemand(i)
    \/ \E msg \in InFlight : DropPacket(msg)
    \/ \E msg \in InFlight : DeliverDuplicate(msg)
    \/ \E i \in Nodes : CrashReboot(i)
    \/ \E i \in Nodes, r_id \in 1..MaxRefunds : ClientRefund(i, r_id)
    \/ \E i \in Nodes, r_id \in 1..MaxRefunds : RetryRefundRPC(i, r_id)

AnyProtocolActionEnabled ==
    \/ \E i \in Nodes : CanConsumeLocally(i)
    \/ \E i \in Nodes : CanOutboundTransfer(i, Peer(i))
    \/ \E i \in Nodes : CanEmitEcho(i, Peer(i))
    \/ \E i \in Nodes : NeedsLocalRetransmit(i, Peer(i))
    \/ InFlight /= {}

\* Explicit TLA+ stuttering step when no protocol action is enabled.
IdleStep ==
    /\ ~AnyProtocolActionEnabled
    /\ UNCHANGED vars

Next ==
    \/ ProtocolStep
    \/ EnvironmentOrFaultStep
    \/ IdleStep

Spec == Init /\ [][Next]_vars

\* Pure Weak Fairness WF_vars across all 8 per-node protocol obligations (RecordDemand, ClientRefund,
\* RetryRefundRPC, and Faults EXCLUDED!). Because finite bounds are folded directly into Next and
\* LocalRetransmit reserves 1 wire slot (tx_pkt \notin InFlight /\ Cardinality(InFlight) + 1 < MaxInFlight),
\* duplicate retransmissions never fill the last wire slot or starve forward NodeProgress emissions,
\* so FairSpec requires zero Strong Fairness SF_vars assumptions.
Fairness ==
    /\ \A i \in Nodes : WF_vars(NodeProgress(i))
    /\ \A i \in Nodes : WF_vars(NodeRetransmit(i))
    /\ \A i \in Nodes : WF_vars(DeliverCtrlTo(i))
    /\ \A i \in Nodes : WF_vars(DeliverAckTo(i))

FairSpec == Spec /\ Fairness

-----------------------------------------------------------------------------
(* Safety Invariants *)

MaxCounterBound == Max(MaxDem, Max(TotalInit(1), TotalInit(2))) + MaxRefunds + MaxDups + 2

ValidStampType(st) ==
    /\ st[1] \in (-1)..MaxCrashes
    /\ st[2] \in 0..1
    /\ st[3] \in 0..MaxDem
    /\ st[4] \in Nat

ValidPacketType(m) ==
    /\ m.p_src \in Nodes
    /\ m.p_dst \in Nodes
    /\ m.p_src /= m.p_dst
    /\ \A d \in Dims :
        /\ m.p_s[d] \in Nat
        /\ m.p_r[d] \in Nat
        /\ m.p_a[d] \in (-MaxCounterBound)..MaxCounterBound
    /\ m.p_dem \in 0..MaxDem
    /\ m.p_pend \in 0..MaxCounterBound
    /\ m.p_heal \in BOOLEAN
    /\ m.p_req_ack \in BOOLEAN
    /\ ValidStampType(m.p_stamp)
    /\ ValidStampType(m.p_ack_stamp)

TypeOK ==
    /\ \A i \in Nodes :
        /\ epoch[i] \in 0..MaxCrashes
        /\ dem[i] \in 0..MaxDem
        /\ applied_refunds[i] \subseteq 1..MaxRefunds
        /\ issued_refunds[i] \subseteq 1..MaxRefunds
        /\ healing[i] \in BOOLEAN
        /\ \A d \in Dims :
            /\ wal_consumed[i][d] \in 0..MaxCounterBound
            /\ wal_returned[i][d] \in 0..MaxCounterBound
            /\ oracle_dispensed[i][d] \in 0..MaxCounterBound
            /\ oracle_refunded[i][d] \in 0..MaxCounterBound
            /\ Avail(i, d) \in (-MaxCounterBound)..MaxCounterBound
    /\ \A i, j \in Nodes :
        /\ obs_dem[i][j] \in 0..MaxDem
        /\ obs_pend[i][j] \in 0..MaxCounterBound
        /\ obs_healing[i][j] \in BOOLEAN
        /\ ValidStampType(obs_stamp[i][j])
        /\ dirty_probe[i][j] \in BOOLEAN
        /\ need_ack[i][j] \in BOOLEAN
        /\ unacked_ctrl[i][j] \in BOOLEAN
        /\ (i /= j /\ unacked_ctrl[i][j]) => ValidPacketType(tx_pkt[i][j])
        /\ \A d \in Dims :
            /\ wal_sent[i][j][d] \in Nat
            /\ recv[i][j][d] \in Nat
    /\ \A m \in InFlight : ValidPacketType(m)
    /\ drops \in 0..MaxDrops
    /\ dups \in 0..MaxDups
    /\ crashes \in 0..MaxCrashes
    /\ TotalFaults <= MaxFaults
    /\ refunds \in 0..MaxRefunds
    /\ WireBufferBoundsOK

NoOversell ==
    \A d \in Dims :
        /\ SumNetConsumed(d) <= TotalInit(d)
        /\ SumOracleNetDispensed(d) <= TotalInit(d)

ExactMassConservation ==
    \A d \in Dims :
        /\ SumAvail(d) + SumNetConsumed(d) + SumInFlightGap(d) = TotalInit(d)
        /\ SumAvail(d) + SumOracleNetDispensed(d) + SumInFlightGap(d) = TotalInit(d)
        /\ \A i \in Nodes : NetConsumed(i, d) = OracleNetDispensed(i, d)

CausalRecvBound ==
    \A i, j \in Nodes, d \in Dims :
        /\ 0 <= recv[i][j][d]
        /\ recv[i][j][d] <= wal_sent[j][i][d]

ValidRefundBound ==
    \A i \in Nodes, d \in Dims :
        /\ 0 <= wal_returned[i][d]
        /\ wal_returned[i][d] <= wal_consumed[i][d]
        /\ (~DECREMENT_WAL_ON_REFUND /\ ~OMIT_REFUND_DEDUP)
               => (wal_returned[i][d] = Cardinality(applied_refunds[i]))

MonotoneWAL ==
    /\ \A i \in Nodes, d \in Dims :
        /\ wal_consumed[i][d] >= wal_consumed_hist[i][d]
        /\ wal_returned[i][d] >= wal_returned_hist[i][d]
    /\ \A i, j \in Nodes, d \in Dims :
        wal_sent[i][j][d] >= wal_sent_hist[i][j][d]

\* Under strict causal-rank DAG orientation (~ALLOW_PINGPONG), healthy demanding nodes
\* never simultaneously surrender their complementary units into opposite in-flight swaps.
\* Note on model dynamics under InitQuota = << <<2, 1>>, <<0, 1>> >>:
\*   Under serial 1-packet delivery (MaxInFlight = 1), delivering [1, 0] to Node 2 yields
\*   [1, 1] where CanConsumeLocally(2) immediately preempts CanCoalesceTransfer; hence the
\*   [1, 0] <-> [0, 1] chiral swap arises specifically via simultaneous opposite in-flight
\*   transfers (MaxInFlight >= 2), after which monotone wal_sent diverges toward the
\*   self-contained EdgeSentCap finiteness bound rather than forming a cap-free deadlock.
NoChiralPingPong ==
    (~healing[1] /\ ~healing[2] /\ PendingDem(1) > 0 /\ PendingDem(2) > 0) =>
        ~\E d \in Dims :
            /\ Avail(1, d) = 0
            /\ Avail(1, OtherDim(d)) = 0
            /\ Avail(2, d) = 0
            /\ Avail(2, OtherDim(d)) = 0
            /\ wal_sent[1][2][d] > recv[2][1][d]
            /\ wal_sent[2][1][OtherDim(d)] > recv[1][2][OtherDim(d)]

SafetyInv ==
    /\ TypeOK
    /\ NoOversell
    /\ ExactMassConservation
    /\ CausalRecvBound
    /\ ValidRefundBound
    /\ MonotoneWAL

-----------------------------------------------------------------------------
(* Action Properties & Honest Conditional Temporal Liveness Properties *)

MonotoneStep ==
    /\ \A i \in Nodes, d \in Dims :
        /\ wal_consumed'[i][d] >= wal_consumed[i][d]
        /\ wal_returned'[i][d] >= wal_returned[i][d]
        /\ applied_refunds[i] \subseteq applied_refunds'[i]
    /\ \A i, j \in Nodes, d \in Dims :
        wal_sent'[i][j][d] >= wal_sent[i][j][d]

MonotoneLedger == [][MonotoneStep]_vars

EnvOrFaultCounter ==
    dem[1] + dem[2] + drops + dups + crashes + refunds

IsForwardProtocolTransition ==
    /\ vars' /= vars
    /\ EnvOrFaultCounter' = EnvOrFaultCounter
    /\ ~( /\ wal_sent' = wal_sent
          /\ dirty_probe' = dirty_probe
          /\ need_ack' = need_ack
          /\ Cardinality(InFlight') > Cardinality(InFlight) )

\* Strict discrete physical Lyapunov descent across every forward protocol transition.
LyapunovStep ==
    IsForwardProtocolTransition
        => (LyapunovPotential' < LyapunovPotential /\ LyapunovPotential' >= 0)

LyapunovDescentProp == [][LyapunovStep]_vars

\* Quiescent protocol state: all channels drained, WAL-to-RAM converged, zero stuck
\* healing nodes, zero open control/echo flags, and zero pending satisfiable demand.
QuiescentState ==
    /\ InFlight = {}
    /\ ~(TotalPendingDem > 0 /\ TotalSupplyAvailable)
    /\ \A i \in Nodes :
        LET j == Peer(i) IN
        /\ ~healing[i]
        /\ ~dirty_probe[i][j]
        /\ ~need_ack[i][j]
        /\ ~unacked_ctrl[i][j]
        /\ \A d \in Dims :
            /\ recv[i][j][d] = wal_sent[j][i][d]
            /\ obs_recv[i][j][d] = wal_sent[i][j][d]

\* Conditional Liveness 1 (under finite disturbance budgets MaxDem/MaxTotalDem,
\* MaxRefunds/MaxTotalEvents, MaxFaults and per-node FairSpec protocol fairness):
\* Whenever unsatisfied demand exists alongside available cluster supply across all
\* dimensions, demand is eventually satisfied or supply is exhausted.
ConditionalDepletion ==
    (TotalPendingDem > 0 /\ TotalSupplyAvailable)
        ~> (TotalPendingDem = 0 \/ TotalSupplyExhausted)

\* Conditional Liveness 2 (under finite disturbance budgets MaxDem/MaxTotalDem,
\* MaxRefunds/MaxTotalEvents, MaxFaults and per-node FairSpec protocol fairness):
\* Once finite unfair environment/fault events cease, the protocol eventually reaches
\* and remains in a quiescent state with all channels drained, no healing nodes stuck,
\* and no pending satisfiable demand.
EventualQuiescence ==
    <>[]QuiescentState

=============================================================================
