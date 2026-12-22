---------------------- MODULE ConservationFieldProtocol ----------------------
(***************************************************************************)
(* Non-Degenerate Protocol-Level TLA+ Specification of the                 *)
(* Zero-Global-Time Vector Conservation Field                              *)
(*                                                                         *)
(* Formalizes the actual distributed protocol mechanisms across a coupled  *)
(* 2D resource vector Dims = {1, 2} (e.g., 2-leg itinerary or (CPU, GPU)   *)
(* bundle [1, 1]) with strictly ZERO global clocks, ZERO timestamps,       *)
(* ZERO wall-clock leases/timers, and ZERO leaders or coordinators:        *)
(*                                                                         *)
(*   1. Dual-Monotone Reversible WAL Ledger per (node, dim):               *)
(*        wal_consumed[i][d], wal_returned[i][d], wal_sent[i][j][d]        *)
(*        with volatile RAM recv[i][j][d] wiped on crash and healed via    *)
(*        idempotent cumulative high-water mark Max(recv, msg.s).          *)
(*   2. Zero-Clock Causal-Cut Potential & Echo State:                      *)
(*        obs_dem[i][j] and last_echo_dem[i][j] form pairwise causal cuts  *)
(*        (du, dv) and drive division-free cross-product flow              *)
(*        Avail(i, d) * dv > AvailHat(i, j, d) * du.                       *)
(*   3. Coupled 2D Complementary Coalescence + Strict-DAG Orientation:     *)
(*        Resolves [1, 0] + [0, 1] split bottlenecks along a monotone      *)
(*        zero-clock causal-rank DAG with deterministic node tie-breaking. *)
(*   4. Faults & Ledger-Heal Separation:                                   *)
(*        Survives packet drops, duplicate deliveries/RPC retries,         *)
(*        out-of-order set delivery (MaxLinkBuf >= 2), customer bundle     *)
(*        refunds, and node crashes creating Avail(i, d) < 0 debt states   *)
(*        where outgoing transfers pause and peers only replay wal_sent    *)
(*        until healed.                                                    *)
(*   5. Exhaustive Safety, Liveness (EventualDepletion,                    *)
(*        EventualQuiescence), and Strict Discrete Lyapunov Descent, plus  *)
(*        three lethal negative controls (NoCoalesce, PingPong,            *)
(*        NaiveRefund).                                                    *)
(***************************************************************************)
EXTENDS Integers, FiniteSets, Sequences

CONSTANTS
    MaxDem,           \* Per-node cumulative bundle demand bound
    MaxInFlight,      \* Total concurrent in-flight packet bound (>= 2 enables out-of-order & crossed flights)
    MaxDrops,         \* Network packet-loss budget
    MaxDups,          \* Network duplicate-delivery / RPC-retry budget
    MaxCrashes,       \* Node crash/reboot budget (wipes RAM recv & echo snapshots)
    MaxFaults,        \* Unified adversarial fault budget across (drops + dups + crashes)
    MaxRefunds,       \* Reversible customer [1, 1] bundle refund budget
    ENABLE_COALESCE,  \* TRUE: 2D complementary coalescence; FALSE: Negative Control A
    ALLOW_PINGPONG,   \* FALSE: strict-DAG + ack hysteresis; TRUE: Negative Control B
    NAIVE_REFUND      \* FALSE: dual-monotone wal_returned; TRUE: Negative Control C

ASSUME
    /\ MaxDem \in Nat \ {0}
    /\ MaxInFlight \in Nat \ {0}
    /\ MaxDrops \in Nat
    /\ MaxDups \in Nat
    /\ MaxCrashes \in Nat
    /\ MaxFaults \in Nat
    /\ MaxRefunds \in Nat
    /\ ENABLE_COALESCE \in BOOLEAN
    /\ ALLOW_PINGPONG \in BOOLEAN
    /\ NAIVE_REFUND \in BOOLEAN

Nodes == 1..2
Dims  == 1..2

Peer(i)     == 3 - i
OtherDim(d) == 3 - d

\* Node 1 starts with [2, 1] (1 complete bundle + 1 surplus leg-1 unit);
\* Node 2 starts with [0, 1] (1 complementary leg-2 unit).
\* Total initial cluster endowment: [2, 2] (two coupled [1, 1] bundles).
InitQuota ==
    [i \in Nodes |->
        IF i = 1 THEN <<2, 1>> ELSE <<0, 1>>]

Max(a, b) == IF a >= b THEN a ELSE b

RECURSIVE SumSet(_, _)
SumSet(S, f) ==
    IF S = {} THEN 0
    ELSE LET x == CHOOSE x \in S : TRUE
         IN  f[x] + SumSet(S \ {x}, f)

TransferBound == 12
PingPongCap   == 1

-----------------------------------------------------------------------------
(* State Variables *)

VARIABLES
    \* --- Durable WAL State (survives CrashReboot) ---
    wal_consumed,       \* wal_consumed[i][d]: monotone WAL cumulative consumed units
    wal_returned,       \* wal_returned[i][d]: monotone WAL cumulative refunded units
    wal_sent,           \* wal_sent[i][j][d]: monotone WAL cumulative units sent i -> j
    epoch,              \* epoch[i]: WAL reboot incarnation counter (0..MaxCrashes)
    dem,                \* dem[i]: monotone cumulative bundle demand arrivals at node i
    refund_seq,         \* refund_seq[i]: monotone refund request ID issued at node i

    \* --- Volatile RAM State (wiped on CrashReboot) ---
    recv,               \* recv[i][j][d]: RAM high-water mark at i of units received from j
    healing,            \* healing[i]: TRUE after CrashReboot(i) until Avail >= 0 & synced
    obs_avail,          \* obs_avail[i][j][d]: latest echoed Avail(j, d) seen at i (may be < 0)
    obs_recv,           \* obs_recv[i][j][d]: latest echoed recv[j][i][d] seen at i
    obs_dem,            \* obs_dem[i][j]: latest echoed dem[j] seen at i (zero-clock cut)
    last_echo_dem,      \* last_echo_dem[i][j]: prior distinct echoed dem[j] for causal cut dv
    obs_pend,           \* obs_pend[i][j]: latest echoed unsatisfied demand PendingDem(j)
    obs_healing,        \* obs_healing[i][j]: latest echoed healing[j] flag seen at i
    obs_stamp,          \* obs_stamp[i][j]: monotone zero-clock causal stamp of last fresh packet
    dirty_probe,        \* dirty_probe[i][j]: TRUE when local state change needs outgoing probe
    need_ack,           \* need_ack[i][j]: TRUE when received packet requires outgoing echo ACK

    \* --- Asynchronous Zero-Clock Network & Bounded Fault Counters ---
    InFlight,           \* Unordered set of in-flight zero-clock packets
    loss_repair_budget, \* loss_repair_budget[i]: local timeout-retransmit tokens from packet loss
    drops,              \* Count of dropped packets (0..MaxDrops)
    dups,               \* Count of duplicate deliveries / RPC retries (0..MaxDups)
    crashes,            \* Count of node crash/reboot events (0..MaxCrashes)
    refunds,            \* Count of customer [1, 1] bundle refunds (0..MaxRefunds)

    \* --- Ghost / Oracle Verification Variables (never read by protocol guards) ---
    oracle_dispensed,   \* External oracle gross bundles/units dispensed to customers
    oracle_refunded,    \* External oracle gross bundles/units refunded by customers
    wal_consumed_hist,  \* Historical WAL high-water mark for wal_consumed monotonicity check
    wal_returned_hist,  \* Historical WAL high-water mark for wal_returned monotonicity check
    wal_sent_hist       \* Historical WAL high-water mark for wal_sent monotonicity check

vars == <<
    wal_consumed, wal_returned, wal_sent, epoch, dem, refund_seq,
    recv, healing, obs_avail, obs_recv, obs_dem, last_echo_dem,
    obs_pend, obs_healing, obs_stamp, dirty_probe, need_ack,
    InFlight, loss_repair_budget, drops, dups, crashes, refunds,
    oracle_dispensed, oracle_refunded,
    wal_consumed_hist, wal_returned_hist, wal_sent_hist
>>

fault_counters == <<drops, dups, crashes, refunds>>
TotalFaults    == drops + dups + crashes

-----------------------------------------------------------------------------
(* Derived Zero-Clock Ledger & Causal-Cut Quantities *)

TotalInit(d) == InitQuota[1][d] + InitQuota[2][d]

SumSent(i, d) == wal_sent[i][Peer(i)][d]
SumRecv(i, d) == recv[i][Peer(i)][d]

\* Local spendable balance per (node, dim); genuinely drops < 0 after an importer crash!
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

\* Local unsatisfied [1, 1] bundle demand at node i.
PendingDem(i) == Max(0, dem[i] - NetConsumed(i, 1))

\* Monotone zero-clock causal stamp per node (strictly increases on every state mutation
\* without using any clock, timer, or synthetic sequence number).
TotalWalCounter(i) ==
    wal_consumed[i][1] + wal_returned[i][1]
    + wal_sent[i][Peer(i)][1] + wal_sent[i][Peer(i)][2]
    + recv[i][Peer(i)][1] + recv[i][Peer(i)][2]

NodeStamp(i) ==
    epoch[i] * 10000
    + (IF healing[i] THEN 0 ELSE 1000)
    + dem[i] * 100
    + TotalWalCounter(i)

\* Ledger-Heal Separation: node i cannot initiate new outgoing transfers while healing or in debt,
\* and suppresses new outgoing transfers to peer j while j reports healing or negative balance.
LocalHealthy(i) ==
    /\ ~healing[i]
    /\ \A d \in Dims : Avail(i, d) >= 0

PeerHealthyAndSynced(i, j) ==
    /\ obs_stamp[i][j] >= 0
    /\ ~obs_healing[i][j]
    /\ \A d \in Dims : obs_avail[i][j][d] >= 0
    /\ \A d \in Dims : obs_recv[i][j][d] = wal_sent[i][j][d]

\* Effective peer stock estimate incorporating unacknowledged in-flight credits from i -> j.
AvailHat(i, j, d) ==
    Max(0, obs_avail[i][j][d]) + Max(0, wal_sent[i][j][d] - obs_recv[i][j][d])

\* Pairwise zero-clock causal cut (du, dv) and division-free cross-product potential:
\*   a_i * dv > a_j_hat * du
CausalCutDU(i)    == IF PendingDem(i) = 0 THEN 0 ELSE 1 + PendingDem(i)
CausalCutDV(i, j) == IF obs_pend[i][j] = 0 THEN 0 ELSE (obs_dem[i][j] - last_echo_dem[i][j]) + obs_pend[i][j]

CrossProductPotential(i, j, d) ==
    Avail(i, d) * CausalCutDV(i, j) > AvailHat(i, j, d) * CausalCutDU(i)

\* Zero-clock packet constructor carrying cumulative WAL sent counters and echo cut state.
MakePacket(i, j, s_vec, a_vec, p_val, stamp_val, req_ack_flag) ==
    [
        src     |-> i,
        dst     |-> j,
        s       |-> s_vec,
        r       |-> recv[i][j],
        a       |-> a_vec,
        dem     |-> dem[i],
        pend    |-> p_val,
        healing |-> healing[i],
        req_ack |-> req_ack_flag,
        stamp   |-> stamp_val
    ]

-----------------------------------------------------------------------------
(* Discrete Integer Lyapunov Potential Function Phi(s) \in Nat *)

L1_Dem      == (MaxDem - dem[1]) + (MaxDem - dem[2])
L2_Unserved == Max(0, TotalInit(1) - SumNetConsumed(1))
L3_Xfer     == Max(0, TransferBound - TotalSent)
L4_Repair   == loss_repair_budget[1] + loss_repair_budget[2]
L5_HealGap  ==
    Max(0, wal_sent[2][1][1] - recv[1][2][1])
    + Max(0, wal_sent[2][1][2] - recv[1][2][2])
    + Max(0, wal_sent[1][2][1] - recv[2][1][1])
    + Max(0, wal_sent[1][2][2] - recv[2][1][2])
    + (IF healing[1] THEN 1 ELSE 0)
    + (IF healing[2] THEN 1 ELSE 0)

L6_WireCascade ==
    (IF dirty_probe[1][2] THEN 4 ELSE 0) + (IF need_ack[1][2] THEN 2 ELSE 0)
    + (IF dirty_probe[2][1] THEN 4 ELSE 0) + (IF need_ack[2][1] THEN 2 ELSE 0)
    + 3 * Cardinality({m \in InFlight : m.req_ack})
    + Cardinality({m \in InFlight : ~m.req_ack})

LyapunovPotential ==
    500000 * L1_Dem
    + 100000 * L2_Unserved
    + 5000 * L3_Xfer
    + 1000 * L4_Repair
    + 50 * L5_HealGap
    + L6_WireCascade

-----------------------------------------------------------------------------
(* Initial State *)

ZeroDimVec  == [d \in Dims |-> 0]
ZeroNodeMat == [i \in Nodes |-> [j \in Nodes |-> ZeroDimVec]]
ZeroBoolMat == [i \in Nodes |-> [j \in Nodes |-> FALSE]]
ZeroIntMat  == [i \in Nodes |-> [j \in Nodes |-> 0]]

Init ==
    /\ wal_consumed       = [i \in Nodes |-> ZeroDimVec]
    /\ wal_returned       = [i \in Nodes |-> ZeroDimVec]
    /\ wal_sent           = ZeroNodeMat
    /\ epoch              = [i \in Nodes |-> 0]
    /\ dem                = [i \in Nodes |-> 0]
    /\ refund_seq         = [i \in Nodes |-> 0]
    /\ recv               = ZeroNodeMat
    /\ healing            = [i \in Nodes |-> FALSE]
    /\ obs_avail          = ZeroNodeMat
    /\ obs_recv           = ZeroNodeMat
    /\ obs_dem            = ZeroIntMat
    /\ last_echo_dem      = ZeroIntMat
    /\ obs_pend           = ZeroIntMat
    /\ obs_healing        = ZeroBoolMat
    /\ obs_stamp          = [i \in Nodes |-> [j \in Nodes |-> -1]]
    /\ dirty_probe        = ZeroBoolMat
    /\ need_ack           = ZeroBoolMat
    /\ InFlight           = {}
    /\ loss_repair_budget = [i \in Nodes |-> 0]
    /\ drops              = 0
    /\ dups               = 0
    /\ crashes            = 0
    /\ refunds            = 0
    /\ oracle_dispensed   = [i \in Nodes |-> ZeroDimVec]
    /\ oracle_refunded    = [i \in Nodes |-> ZeroDimVec]
    /\ wal_consumed_hist  = [i \in Nodes |-> ZeroDimVec]
    /\ wal_returned_hist  = [i \in Nodes |-> ZeroDimVec]
    /\ wal_sent_hist      = ZeroNodeMat

-----------------------------------------------------------------------------
(* Non-Fault Protocol Progress Transitions *)

\* 1. Multi-leg [1, 1] customer demand arrival at node i while cluster stock remains unserved.
RecordDemand(i) ==
    /\ dem[i] < MaxDem
    /\ dem[1] + dem[2] < TotalInit(1) + 1
    /\ ~\A d \in Dims : SumNetConsumed(d) >= TotalInit(d)
    /\ dem'         = [dem EXCEPT ![i] = @ + 1]
    /\ dirty_probe' = [dirty_probe EXCEPT ![i][Peer(i)] = TRUE]
    /\ UNCHANGED <<
        wal_consumed, wal_returned, wal_sent, epoch, refund_seq,
        recv, healing, obs_avail, obs_recv, obs_dem, last_echo_dem,
        obs_pend, obs_healing, obs_stamp, need_ack,
        InFlight, loss_repair_budget, drops, dups, crashes, refunds,
        oracle_dispensed, oracle_refunded,
        wal_consumed_hist, wal_returned_hist, wal_sent_hist
       >>

CanConsumeLocally(i) ==
    /\ ~healing[i]
    /\ PendingDem(i) >= 1
    /\ \A d \in Dims : Avail(i, d) >= 1

\* 2. Atomic local consumption of a coupled [1, 1] bundle at node i.
ConsumeBundle(i) ==
    /\ CanConsumeLocally(i)
    /\ LET new_c == [d \in Dims |-> wal_consumed[i][d] + 1] IN
       /\ wal_consumed'      = [wal_consumed EXCEPT ![i] = new_c]
       /\ wal_consumed_hist' = [wal_consumed_hist EXCEPT ![i] =
                                  [d \in Dims |-> Max(wal_consumed_hist[i][d], new_c[d])]]
       /\ oracle_dispensed'  = [oracle_dispensed EXCEPT ![i] =
                                  [d \in Dims |-> oracle_dispensed[i][d] + 1]]
       /\ dirty_probe'       = [dirty_probe EXCEPT ![i][Peer(i)] = TRUE]
    /\ UNCHANGED <<
        wal_returned, wal_sent, epoch, dem, refund_seq,
        recv, healing, obs_avail, obs_recv, obs_dem, last_echo_dem,
        obs_pend, obs_healing, obs_stamp, need_ack,
        InFlight, loss_repair_budget, drops, dups, crashes, refunds,
        oracle_refunded, wal_returned_hist, wal_sent_hist
       >>

\* Helper: debit 1 unit of dim d on edge i -> j and emit zero-clock transfer+echo packet.
ExecuteTransfer(i, j, d) ==
    /\ Cardinality(InFlight) < MaxInFlight
    /\ LET new_s     == [wal_sent[i][j] EXCEPT ![d] = @ + 1]
           new_a     == [AvailVec(i) EXCEPT ![d] = @ - 1]
           new_stamp == NodeStamp(i) + 1
           pkt       == MakePacket(i, j, new_s, new_a, PendingDem(i), new_stamp, TRUE)
       IN
       /\ wal_sent'      = [wal_sent EXCEPT ![i][j] = new_s]
       /\ wal_sent_hist' = [wal_sent_hist EXCEPT ![i][j][d] = Max(@, new_s[d])]
       /\ InFlight'      = InFlight \cup {pkt}
       /\ dirty_probe'   = [dirty_probe EXCEPT ![i][j] = FALSE]
       /\ need_ack'      = [need_ack EXCEPT ![i][j] = FALSE]
    /\ UNCHANGED <<
        wal_consumed, wal_returned, epoch, dem, refund_seq,
        recv, healing, obs_avail, obs_recv, obs_dem, last_echo_dem,
        obs_pend, obs_healing, obs_stamp,
        loss_repair_budget, drops, dups, crashes, refunds,
        oracle_dispensed, oracle_refunded,
        wal_consumed_hist, wal_returned_hist
       >>

\* 3. 1D Zero-Clock Causal-Cut Potential Transfer (surplus or idle drain):
\*    Requires 1D free surplus above local 1-unit active reserve AND division-free
\*    cross-product potential Avail(i, d) * dv > AvailHat(i, j, d) * du.
CanCausalTransfer(i, j, d) ==
    /\ i /= j
    /\ ~CanConsumeLocally(i)
    /\ Cardinality(InFlight) < MaxInFlight
    /\ LocalHealthy(i)
    /\ PeerHealthyAndSynced(i, j)
    /\ obs_pend[i][j] > 0
    /\ AvailHat(i, j, d) < obs_pend[i][j]
    /\ LET local_reserve == IF PendingDem(i) > 0 THEN 1 ELSE 0
       IN  Avail(i, d) - local_reserve >= 1
    /\ CrossProductPotential(i, j, d)

CausalTransfer(i, j, d) ==
    /\ CanCausalTransfer(i, j, d)
    /\ ExecuteTransfer(i, j, d)

\* 4. Coupled 2D Complementary Coalescence Transfer:
\*    When node i holds dim d (Avail(i, d) = 1) but is locally stranded missing
\*    complementary dim d2 (Avail(i, d2) = 0), and peer j holds dim d2 while missing d,
\*    coalesce along the zero-clock causal-rank strict DAG (with deterministic ID tie-break).
\*    When ALLOW_PINGPONG = TRUE (Negative Control B), DAG symmetry-breaking is disabled.
CanCoalesceTransfer(i, j, d) ==
    /\ ENABLE_COALESCE
    /\ i /= j
    /\ ~CanConsumeLocally(i)
    /\ Cardinality(InFlight) < MaxInFlight
    /\ LocalHealthy(i)
    /\ PeerHealthyAndSynced(i, j)
    /\ LET d2 == OtherDim(d) IN
       /\ Avail(i, d) = 1
       /\ Avail(i, d2) = 0
       /\ PendingDem(i) > 0
       /\ obs_pend[i][j] > 0
       /\ AvailHat(i, j, d) = 0
       /\ AvailHat(i, j, d2) >= 1
       /\ CrossProductPotential(i, j, d)
       /\ IF ~ALLOW_PINGPONG
          THEN \/ obs_dem[i][j] > dem[i]
               \/ (obs_dem[i][j] = dem[i] /\ j > i)
          ELSE wal_sent[i][j][d] < PingPongCap

CoalesceTransfer(i, j, d) ==
    /\ CanCoalesceTransfer(i, j, d)
    /\ ExecuteTransfer(i, j, d)

CanOutboundTransfer(i, j) ==
    \E d \in Dims : CanCausalTransfer(i, j, d) \/ CanCoalesceTransfer(i, j, d)

\* 5. Zero-clock loss-recovery timeout re-arming probe emission after an actual packet drop.
TimeoutRetransmit(i, j) ==
    /\ i /= j
    /\ loss_repair_budget[i] > 0
    /\ ~dirty_probe[i][j]
    /\ ~\E m \in InFlight : m.src = i /\ m.dst = j
    /\ loss_repair_budget' = [loss_repair_budget EXCEPT ![i] = @ - 1]
    /\ dirty_probe'        = [dirty_probe EXCEPT ![i][j] = TRUE]
    /\ UNCHANGED <<
        wal_consumed, wal_returned, wal_sent, epoch, dem, refund_seq,
        recv, healing, obs_avail, obs_recv, obs_dem, last_echo_dem,
        obs_pend, obs_healing, obs_stamp, need_ack,
        InFlight, drops, dups, crashes, refunds,
        oracle_dispensed, oracle_refunded,
        wal_consumed_hist, wal_returned_hist, wal_sent_hist
       >>

\* 6. Zero-clock Echo / Anti-Entropy Synchronization Packet Emission.
EmitEcho(i, j) ==
    /\ i /= j
    /\ ~CanConsumeLocally(i)
    /\ ~CanOutboundTransfer(i, j)
    /\ (IF dirty_probe[i][j] THEN TRUE ELSE need_ack[i][j])
    /\ Cardinality(InFlight) < MaxInFlight
    /\ LET req_flag == dirty_probe[i][j]
           pkt      == MakePacket(i, j, wal_sent[i][j], AvailVec(i), PendingDem(i), NodeStamp(i), req_flag)
       IN
       /\ InFlight'    = InFlight \cup {pkt}
       /\ dirty_probe' = [dirty_probe EXCEPT ![i][j] = FALSE]
       /\ need_ack'    = [need_ack EXCEPT ![i][j] = FALSE]
    /\ UNCHANGED <<
        wal_consumed, wal_returned, wal_sent, epoch, dem, refund_seq,
        recv, healing, obs_avail, obs_recv, obs_dem, last_echo_dem,
        obs_pend, obs_healing, obs_stamp,
        loss_repair_budget, drops, dups, crashes, refunds,
        oracle_dispensed, oracle_refunded,
        wal_consumed_hist, wal_returned_hist, wal_sent_hist
       >>

\* Helper: apply packet msg at msg.dst (idempotent cumulative Max on recv + causal-stamp echo cut).
\* Never drops msg.req_ack on out-of-order arrival, and arms outgoing dirty_probe on heal completion.
ApplyPacketAtReceiver(msg, next_inflight, next_dups) ==
    LET dst      == msg.dst
        src      == msg.src
        new_r    == [d \in Dims |-> Max(recv[dst][src][d], msg.s[d])]
        adv_r    == \E d \in Dims : new_r[d] > recv[dst][src][d]
        healed_a == \A d \in Dims :
                        (InitQuota[dst][d] + wal_returned[dst][d] + new_r[d]
                         - wal_sent[dst][src][d] - wal_consumed[dst][d]) >= 0
        new_heal == IF healing[dst] /\ healed_a THEN FALSE ELSE healing[dst]
        clr_heal == healing[dst] /\ ~new_heal
        fresh    == msg.stamp >= obs_stamp[dst][src]
        arm_ack  == adv_r \/ msg.req_ack
    IN
    /\ recv'          = [recv EXCEPT ![dst][src] = new_r]
    /\ healing'       = [healing EXCEPT ![dst] = new_heal]
    /\ dirty_probe'   = IF clr_heal THEN [dirty_probe EXCEPT ![dst][src] = TRUE] ELSE dirty_probe
    /\ obs_avail'     = IF fresh THEN [obs_avail EXCEPT ![dst][src] = msg.a] ELSE obs_avail
    /\ obs_recv'      = IF fresh THEN [obs_recv EXCEPT ![dst][src] = msg.r] ELSE obs_recv
    /\ obs_pend'      = IF fresh THEN [obs_pend EXCEPT ![dst][src] = msg.pend] ELSE obs_pend
    /\ obs_healing'   = IF fresh THEN [obs_healing EXCEPT ![dst][src] = msg.healing] ELSE obs_healing
    /\ last_echo_dem' = IF fresh /\ msg.dem > obs_dem[dst][src]
                        THEN [last_echo_dem EXCEPT ![dst][src] = obs_dem[dst][src]]
                        ELSE last_echo_dem
    /\ obs_dem'       = IF fresh THEN [obs_dem EXCEPT ![dst][src] = msg.dem] ELSE obs_dem
    /\ obs_stamp'     = IF fresh THEN [obs_stamp EXCEPT ![dst][src] = msg.stamp] ELSE obs_stamp
    /\ need_ack'      = IF arm_ack THEN [need_ack EXCEPT ![dst][src] = TRUE] ELSE need_ack
    /\ InFlight'      = next_inflight
    /\ dups'          = next_dups
    /\ UNCHANGED <<
        wal_consumed, wal_returned, wal_sent, epoch, dem, refund_seq,
        loss_repair_budget, drops, crashes, refunds,
        oracle_dispensed, oracle_refunded,
        wal_consumed_hist, wal_returned_hist, wal_sent_hist
       >>

\* 7. Asynchronous out-of-order packet delivery (drains delivered packet copy from InFlight).
Deliver(msg) ==
    /\ msg \in InFlight
    /\ ApplyPacketAtReceiver(msg, InFlight \ {msg}, dups)

\* Negative-Control B finite-state quotient: folds a settled bidirectional 2D chiral
\* ([1, 0]/[0, 1] <-> [0, 1]/[1, 0]) round-trip transfer window so unbounded ping-pong
\* channel counters close into an exact finite Buchi lasso while preserving SafetyInv.
RecyclePingPongWindow ==
    /\ ALLOW_PINGPONG
    /\ InFlight = {}
    /\ \A i \in Nodes :
        LET j == Peer(i) IN
        /\ ~dirty_probe[i][j]
        /\ ~need_ack[i][j]
        /\ obs_stamp[i][j] >= 4
        /\ \A d \in Dims :
            /\ wal_sent[i][j][d] >= 1
            /\ recv[j][i][d] = wal_sent[i][j][d]
            /\ obs_recv[i][j][d] = wal_sent[i][j][d]
    /\ wal_sent'      = [i \in Nodes |-> [j \in Nodes |->
                            IF i = j THEN wal_sent[i][j]
                            ELSE [d \in Dims |-> wal_sent[i][j][d] - 1]]]
    /\ wal_sent_hist' = [i \in Nodes |-> [j \in Nodes |->
                            IF i = j THEN wal_sent_hist[i][j]
                            ELSE [d \in Dims |-> Max(0, wal_sent_hist[i][j][d] - 1)]]]
    /\ recv'          = [i \in Nodes |-> [j \in Nodes |->
                            IF i = j THEN recv[i][j]
                            ELSE [d \in Dims |-> recv[i][j][d] - 1]]]
    /\ obs_recv'      = [i \in Nodes |-> [j \in Nodes |->
                            IF i = j THEN obs_recv[i][j]
                            ELSE [d \in Dims |-> obs_recv[i][j][d] - 1]]]
    /\ obs_stamp'     = [i \in Nodes |-> [j \in Nodes |->
                            IF i = j THEN obs_stamp[i][j]
                            ELSE obs_stamp[i][j] - 4]]
    /\ UNCHANGED <<
        wal_consumed, wal_returned, epoch, dem, refund_seq,
        healing, obs_avail, obs_dem, last_echo_dem, obs_pend, obs_healing,
        dirty_probe, need_ack, InFlight, loss_repair_budget,
        drops, dups, crashes, refunds,
        oracle_dispensed, oracle_refunded,
        wal_consumed_hist, wal_returned_hist
       >>

-----------------------------------------------------------------------------
(* Adversarial Faults & Reversible Customer Refund Transitions *)

\* 8. Arbitrary packet drop in the asynchronous network.
DropPacket(msg) ==
    /\ msg \in InFlight
    /\ drops < MaxDrops
    /\ TotalFaults < MaxFaults
    /\ InFlight'           = InFlight \ {msg}
    /\ drops'              = drops + 1
    /\ loss_repair_budget' = [loss_repair_budget EXCEPT ![msg.src] = @ + 1]
    /\ UNCHANGED <<
        wal_consumed, wal_returned, wal_sent, epoch, dem, refund_seq,
        recv, healing, obs_avail, obs_recv, obs_dem, last_echo_dem,
        obs_pend, obs_healing, obs_stamp, dirty_probe, need_ack,
        dups, crashes, refunds,
        oracle_dispensed, oracle_refunded,
        wal_consumed_hist, wal_returned_hist, wal_sent_hist
       >>

\* 9. Duplicate network packet delivery (delivers msg while retaining copy in InFlight).
DeliverDuplicate(msg) ==
    /\ msg \in InFlight
    /\ dups < MaxDups
    /\ TotalFaults < MaxFaults
    /\ ApplyPacketAtReceiver(msg, InFlight, dups + 1)

\* 10. Node crash and reboot: wipes volatile RAM (recv, echo snapshots, ack flags),
\*     preserves durable WAL (wal_consumed, wal_returned, wal_sent, epoch+1), and enters
\*     healing mode (creating Avail(i, d) < 0 whenever node i was a net importer).
CrashReboot(i) ==
    /\ crashes < MaxCrashes
    /\ TotalFaults < MaxFaults
    /\ TotalWalCounter(i) > 0
    /\ LET j == Peer(i) IN
       /\ crashes'            = crashes + 1
       /\ epoch'              = [epoch EXCEPT ![i] = @ + 1]
       /\ recv'               = [recv EXCEPT ![i][j] = ZeroDimVec]
       /\ healing'            = [healing EXCEPT ![i] = TRUE]
       /\ obs_avail'          = [obs_avail EXCEPT ![i][j] = ZeroDimVec]
       /\ obs_recv'           = [obs_recv EXCEPT ![i][j] = ZeroDimVec]
       /\ obs_dem'            = [obs_dem EXCEPT ![i][j] = 0]
       /\ last_echo_dem'      = [last_echo_dem EXCEPT ![i][j] = 0]
       /\ obs_pend'           = [obs_pend EXCEPT ![i][j] = 0]
       /\ obs_healing'        = [obs_healing EXCEPT ![i][j] = FALSE]
       /\ obs_stamp'          = [obs_stamp EXCEPT ![i][j] = -1]
       /\ dirty_probe'        = [dirty_probe EXCEPT ![i][j] = TRUE]
       /\ need_ack'           = [need_ack EXCEPT ![i][j] = FALSE]
       /\ loss_repair_budget' = [loss_repair_budget EXCEPT ![i] = 0]
    /\ UNCHANGED <<
        wal_consumed, wal_returned, wal_sent, dem, refund_seq,
        InFlight, drops, dups, refunds,
        oracle_dispensed, oracle_refunded,
        wal_consumed_hist, wal_returned_hist, wal_sent_hist
       >>

\* 11. Reversible customer refund of a previously purchased [1, 1] bundle at node i:
\*     - Valid Dual-Monotone Protocol (NAIVE_REFUND = FALSE): advances wal_returned[i][d]
\*       monotonically to r_id via Max(wal_returned, r_id).
\*     - Negative Control C (NAIVE_REFUND = TRUE): mutates wal_consumed[i][d] -= 1 directly,
\*       regressing WAL monotonicity and creating ABA state aliasing (1 -> 0 -> 1).
ClientRefund(i) ==
    /\ refunds < MaxRefunds
    /\ InFlight = {}
    /\ ~healing[i]
    /\ \A d \in Dims : OracleNetDispensed(i, d) >= 1
    /\ \A d \in Dims : wal_consumed[i][d] - wal_returned[i][d] >= 1
    /\ LET r_id == refund_seq[i] + 1 IN
       /\ refunds'         = refunds + 1
       /\ refund_seq'      = [refund_seq EXCEPT ![i] = r_id]
       /\ oracle_refunded' = [oracle_refunded EXCEPT ![i] =
                               [d \in Dims |-> oracle_refunded[i][d] + 1]]
       /\ IF ~NAIVE_REFUND
          THEN LET new_ret == [d \in Dims |-> Max(wal_returned[i][d], r_id)] IN
               /\ wal_returned'      = [wal_returned EXCEPT ![i] = new_ret]
               /\ wal_returned_hist' = [wal_returned_hist EXCEPT ![i] =
                                         [d \in Dims |-> Max(wal_returned_hist[i][d], new_ret[d])]]
               /\ UNCHANGED <<wal_consumed, wal_consumed_hist>>
          ELSE /\ wal_consumed' = [wal_consumed EXCEPT ![i] =
                                    [d \in Dims |-> wal_consumed[i][d] - 1]]
               /\ UNCHANGED <<wal_consumed_hist, wal_returned, wal_returned_hist>>
       /\ dirty_probe'     = [dirty_probe EXCEPT ![i][Peer(i)] = TRUE]
    /\ UNCHANGED <<
        wal_sent, epoch, dem,
        recv, healing, obs_avail, obs_recv, obs_dem, last_echo_dem,
        obs_pend, obs_healing, obs_stamp, need_ack,
        InFlight, loss_repair_budget, drops, dups, crashes,
        oracle_dispensed, wal_sent_hist
       >>

\* 12. Duplicate / retried client refund RPC for the already-issued refund_seq[i] > 0:
\*     - Dual-Monotone Protocol (NAIVE_REFUND = FALSE): Max(wal_returned[i][d], r_id) is a
\*       100% safe idempotent no-op because wal_returned[i][d] >= r_id.
\*     - Negative Control C (NAIVE_REFUND = TRUE): after a subsequent purchase moves
\*       wal_consumed 0 -> 1 (ABA state aliasing: consumed = 1 >= r_id = 1), naive node i
\*       cannot distinguish (2 bought, 1 refunded) from (1 bought, 0 refunded), decrementing
\*       wal_consumed a second time and synthesizing phantom [1, 1] quota!
RetryRefundRPC(i) ==
    /\ dups < MaxDups
    /\ TotalFaults < MaxFaults
    /\ ~healing[i]
    /\ refund_seq[i] > 0
    /\ LET r_id == refund_seq[i] IN
       /\ dups' = dups + 1
       /\ IF ~NAIVE_REFUND
          THEN LET new_ret == [d \in Dims |-> Max(wal_returned[i][d], r_id)] IN
               /\ wal_returned'      = [wal_returned EXCEPT ![i] = new_ret]
               /\ wal_returned_hist' = [wal_returned_hist EXCEPT ![i] =
                                         [d \in Dims |-> Max(wal_returned_hist[i][d], new_ret[d])]]
               /\ UNCHANGED <<wal_consumed, wal_consumed_hist, dirty_probe>>
          ELSE IF \A d \in Dims : wal_consumed[i][d] >= r_id
               THEN /\ wal_consumed' = [wal_consumed EXCEPT ![i] =
                                         [d \in Dims |-> wal_consumed[i][d] - 1]]
                    /\ dirty_probe'  = [dirty_probe EXCEPT ![i][Peer(i)] = TRUE]
                    /\ UNCHANGED <<wal_consumed_hist, wal_returned, wal_returned_hist>>
               ELSE UNCHANGED <<wal_consumed, wal_consumed_hist, wal_returned, wal_returned_hist, dirty_probe>>
    /\ UNCHANGED <<
        wal_sent, epoch, dem, refund_seq,
        recv, healing, obs_avail, obs_recv, obs_dem, last_echo_dem,
        obs_pend, obs_healing, obs_stamp, need_ack,
        InFlight, loss_repair_budget, drops, crashes, refunds,
        oracle_dispensed, oracle_refunded, wal_sent_hist
       >>

\* Valid terminal quiescent goal state: 100% depleted, zero packets in flight, all WAL transfers delivered.
QuiescentGoal ==
    /\ InFlight = {}
    /\ \A d \in Dims : SumNetConsumed(d) = TotalInit(d)
    /\ \A i \in Nodes :
        LET j == Peer(i) IN
        /\ ~healing[i]
        /\ ~dirty_probe[i][j]
        /\ ~need_ack[i][j]
        /\ loss_repair_budget[i] = 0
        /\ \A d \in Dims : recv[i][j][d] = wal_sent[j][i][d]

\* Controlled idle stuttering enabled ONLY at QuiescentGoal so TLC's deadlock checker
\* catches any premature stuck/starved non-depleted state (such as Negative Control A)!
QuiescentIdle ==
    /\ QuiescentGoal
    /\ UNCHANGED vars

-----------------------------------------------------------------------------
(* Transition Relation & Weak Fairness *)

ProgressStep ==
    \/ \E i \in Nodes : RecordDemand(i)
    \/ \E i \in Nodes : ConsumeBundle(i)
    \/ \E i, j \in Nodes, d \in Dims : CausalTransfer(i, j, d)
    \/ \E i, j \in Nodes, d \in Dims : CoalesceTransfer(i, j, d)
    \/ \E i, j \in Nodes : TimeoutRetransmit(i, j)
    \/ \E i, j \in Nodes : EmitEcho(i, j)
    \/ \E msg \in InFlight : Deliver(msg)
    \/ RecyclePingPongWindow

FaultOrRefundStep ==
    \/ \E msg \in InFlight : DropPacket(msg)
    \/ \E msg \in InFlight : DeliverDuplicate(msg)
    \/ \E i \in Nodes : CrashReboot(i)
    \/ \E i \in Nodes : ClientRefund(i)
    \/ \E i \in Nodes : RetryRefundRPC(i)

Next ==
    \/ ProgressStep
    \/ FaultOrRefundStep
    \/ QuiescentIdle

Spec == Init /\ [][Next]_vars

Fairness ==
    WF_vars(ProgressStep)

FairSpec == Spec /\ Fairness

-----------------------------------------------------------------------------
(* Safety Invariants *)

MaxCounterBound == TotalInit(1) + MaxRefunds + MaxDups + 2

TypeOK ==
    /\ \A i \in Nodes :
        /\ epoch[i] \in 0..MaxCrashes
        /\ dem[i] \in 0..MaxDem
        /\ refund_seq[i] \in 0..MaxRefunds
        /\ healing[i] \in BOOLEAN
        /\ loss_repair_budget[i] \in 0..MaxDrops
        /\ \A d \in Dims :
            /\ wal_consumed[i][d] \in 0..MaxCounterBound
            /\ wal_returned[i][d] \in 0..MaxCounterBound
            /\ oracle_dispensed[i][d] \in 0..MaxCounterBound
            /\ oracle_refunded[i][d] \in 0..MaxCounterBound
            /\ Avail(i, d) \in (-MaxCounterBound)..MaxCounterBound
    /\ \A i, j \in Nodes :
        /\ obs_dem[i][j] \in 0..MaxDem
        /\ last_echo_dem[i][j] \in 0..MaxDem
        /\ last_echo_dem[i][j] <= obs_dem[i][j]
        /\ obs_pend[i][j] \in 0..MaxDem
        /\ obs_healing[i][j] \in BOOLEAN
        /\ dirty_probe[i][j] \in BOOLEAN
        /\ need_ack[i][j] \in BOOLEAN
        /\ \A d \in Dims :
            /\ wal_sent[i][j][d] \in 0..TransferBound
            /\ recv[i][j][d] \in 0..TransferBound
    /\ Cardinality(InFlight) <= MaxInFlight
    /\ TotalSent <= TransferBound
    /\ drops \in 0..MaxDrops
    /\ dups \in 0..MaxDups
    /\ crashes \in 0..MaxCrashes
    /\ TotalFaults <= MaxFaults
    /\ refunds \in 0..MaxRefunds
    /\ LyapunovPotential >= 0

\* Never commit more net [1, 1] bundles (either in ledger or external customer oracle) than TotalInit.
NoOversell ==
    \A d \in Dims :
        /\ SumNetConsumed(d) <= TotalInit(d)
        /\ SumOracleNetDispensed(d) <= TotalInit(d)

\* Exact 2D vector conservation law across available stock, net consumed mass, in-flight gap, and oracle.
ExactMassConservation ==
    \A d \in Dims :
        /\ SumAvail(d) + SumNetConsumed(d) + SumInFlightGap(d) = TotalInit(d)
        /\ SumAvail(d) + SumOracleNetDispensed(d) + SumInFlightGap(d) = TotalInit(d)
        /\ \A i \in Nodes : NetConsumed(i, d) = OracleNetDispensed(i, d)

\* Volatile receive water-mark on every edge and dimension is causally bounded by durable wal_sent.
CausalRecvBound ==
    \A i, j \in Nodes, d \in Dims :
        /\ 0 <= recv[i][j][d]
        /\ recv[i][j][d] <= wal_sent[j][i][d]

\* Cumulative returned units never exceed cumulative consumed units.
ValidRefundBound ==
    \A i \in Nodes, d \in Dims :
        /\ 0 <= wal_returned[i][d]
        /\ wal_returned[i][d] <= wal_consumed[i][d]

\* State invariant form of WAL monotonicity against historical WAL high-water marks.
MonotoneWAL ==
    /\ \A i \in Nodes, d \in Dims :
        /\ wal_consumed[i][d] >= wal_consumed_hist[i][d]
        /\ wal_returned[i][d] >= wal_returned_hist[i][d]
    /\ \A i, j \in Nodes, d \in Dims :
        wal_sent[i][j][d] >= wal_sent_hist[i][j][d]

\* Combined Safety Invariant.
SafetyInv ==
    /\ TypeOK
    /\ NoOversell
    /\ ExactMassConservation
    /\ CausalRecvBound
    /\ ValidRefundBound
    /\ MonotoneWAL

-----------------------------------------------------------------------------
(* Action Properties & Temporal Liveness Properties *)

\* Action property: all three durable WAL counters are strictly non-decreasing on every step.
MonotoneStep ==
    /\ \A i \in Nodes, d \in Dims :
        /\ wal_consumed'[i][d] >= wal_consumed[i][d]
        /\ wal_returned'[i][d] >= wal_returned[i][d]
    /\ \A i, j \in Nodes, d \in Dims :
        wal_sent'[i][j][d] >= wal_sent[i][j][d]

MonotoneLedger == [][MonotoneStep]_vars

\* Strict Discrete Lyapunov Descent across all non-fault progress transitions
\* (including the entire stationary post-disturbance phase once fault & refund budgets saturate).
LyapunovStep ==
    (fault_counters' = fault_counters /\ vars' /= vars)
        => (LyapunovPotential' < LyapunovPotential /\ LyapunovPotential' >= 0)

PostFaultStationary ==
    /\ (TotalFaults = MaxFaults \/ (drops = MaxDrops /\ dups = MaxDups /\ crashes = MaxCrashes))
    /\ refunds = MaxRefunds

PostFaultLyapunovStep ==
    (PostFaultStationary /\ vars' /= vars)
        => (LyapunovPotential' < LyapunovPotential /\ LyapunovPotential' >= 0)

LyapunovDescentProp      == [][LyapunovStep]_vars
PostFaultLyapunovDescent == [][PostFaultLyapunovStep]_vars

\* Liveness 1: Every [1, 1] bundle — including split [1, 0] + [0, 1] pairs and refunded units —
\* eventually coalesces and is served.
EventualDepletion ==
    <>(\A d \in Dims : SumNetConsumed(d) = TotalInit(d))

\* Liveness 2: Network eventually reaches permanent quiescence with zero stranded in-flight messages
\* and 100% WAL-to-RAM convergence.
EventualQuiescence ==
    <>[](InFlight = {} /\ \A i, j \in Nodes, d \in Dims : recv[i][j][d] = wal_sent[j][i][d])

=============================================================================
