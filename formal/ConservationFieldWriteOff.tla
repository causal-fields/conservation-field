--------------------- MODULE ConservationFieldWriteOff ---------------------
(***************************************************************************)
(* Zero-Global-Time Conservation Field: Permanent Disk-Burn / "Dark Matter"*)
(* Write-Off and Compensable Reissue Specification                         *)
(*                                                                         *)
(* Extends the clockless conservation ledger with permanent node death     *)
(* (BurnDisk) under two formal write-off contracts:                        *)
(*                                                                         *)
(* 1. Irreversible Fence (FencedWriteOff):                                 *)
(*    Once node d is fenced (fenced[d] = TRUE, permanently disabling       *)
(*    Consume(d) and Transfer(d, j)), reissuing up to ProvablyUnspent(d)   *)
(*    to surviving nodes preserves strict zero-oversell:                   *)
(*        TotalConsumed <= TotalInit  (100% INVARIANT)                     *)
(*                                                                         *)
(* 2. Unfenced Compensable Reissue (CompensableReissue):                   *)
(*    When burned/dark node d is NOT fenced (fenced[d] = FALSE) and may    *)
(*    resurrect as a zombie continuing local Consume(d), reissuing         *)
(*    k <= ExposureLimit(d) (bounded globally by ExposureBound) preserves: *)
(*      - BoundedZombieExposure:                                           *)
(*            Max(0, TotalConsumed - TotalInit) <= ExposureBound           *)
(*      - DeterministicReconciliation:                                     *)
(*            Exact excess consumption is always deterministically         *)
(*            recoverable from durable WAL counters alone (surviving       *)
(*            volatile RAM crashes) and bounded by per-node zombie overlap,*)
(*            equaling exact zombie overlap whenever non-zombie slack      *)
(*            drains to zero.                                              *)
(*                                                                         *)
(* Contains ZERO clocks, ZERO timestamps, ZERO timers, and ZERO leaders.   *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS
    N,              \* Number of nodes (Nodes == 1..N)
    Q,              \* Total initial cluster quota
    MaxTotalSent,   \* Finite model-checking bound on cumulative transfers
    ExposureLimit,  \* Per-node unfenced compensable reissue limit
    ExposureBound   \* Cluster-wide cap on unfenced compensable reissue exposure

ASSUME
    /\ N \in Nat \ {0}
    /\ Q \in Nat
    /\ MaxTotalSent \in Nat
    /\ ExposureLimit \in Nat
    /\ ExposureBound \in Nat

Nodes == 1..N

InitQuota ==
    [i \in Nodes |->
        IF i = 1 THEN (Q \div N) + (Q % N) ELSE (Q \div N)]

Messages ==
    { [src |-> i, dst |-> j, s |-> s_val] :
        i \in Nodes, j \in Nodes, s_val \in 1..MaxTotalSent }

Max(a, b) == IF a >= b THEN a ELSE b

RECURSIVE SumSet(_, _)
SumSet(S, f) ==
    IF S = {} THEN 0
    ELSE LET x == CHOOSE x \in S : TRUE
         IN  f[x] + SumSet(S \ {x}, f)

SumVec(f) == SumSet(Nodes, f)
SumMat(m) == SumSet(Nodes, [i \in Nodes |-> SumSet(Nodes, m[i])])

-----------------------------------------------------------------------------
(* State Variables *)

VARIABLES
    consumed,    \* consumed[i]: WAL-durable monotone local consumption count
    sent,        \* sent[i][j]: WAL-durable monotone cumulative units sent i -> j
    recv,        \* recv[i][j]: volatile RAM high-water mark at i from j (wiped on crash)
    max_recv,    \* max_recv[i][j]: historical max cumulative units actually delivered to i from j
    net,         \* Asynchronous lossy, duplicating, reordering network message pool
    burned,      \* burned[d]: TRUE once node d has suffered BurnDisk(d)
    fenced,      \* fenced[d]: TRUE iff burned node d is under an irreversible fence
    reissued,    \* reissued[d]: cumulative quota written off / reissued from burned node d
    reissued_to  \* reissued_to[r]: cumulative reissued quota credited to surviving node r

vars == <<consumed, sent, recv, max_recv, net, burned, fenced, reissued, reissued_to>>

-----------------------------------------------------------------------------
(* Derived Quantities *)

TotalInit     == SumVec(InitQuota)
SumSent(i)    == SumVec(sent[i])
SumRecv(i)    == SumVec(recv[i])
SumMaxRecv(i) == SumVec(max_recv[i])
InboundSent(i) == SumSet(Nodes, [j \in Nodes |-> sent[j][i]])

\* Local spendable balance including any reissued quota credited to node i
Avail(i) ==
    InitQuota[i] + reissued_to[i] + SumRecv(i) - SumSent(i) - consumed[i]

\* WAL-only unspent mass attributable to node i (Avail(i) + inbound in-flight to i;
\* volatile recv[i][*] cancels out identically, so WalUnspent survives arbitrary crashes).
WalUnspent(i) ==
    InitQuota[i] + reissued_to[i] + InboundSent(i) - SumSent(i) - consumed[i]

\* Provably unspent dark matter at a fenced node d (non-negative in every reachable state).
ProvablyUnspent(d) == WalUnspent(d)

\* Per-node exposure limit for unfenced compensable reissue.
NodeExposureLimit(d) == ExposureLimit

TotalAvail     == SumSet(Nodes, [i \in Nodes |-> Avail(i)])
TotalInFlight  == SumSet(Nodes, [i \in Nodes |-> SumSet(Nodes, [j \in Nodes |-> sent[i][j] - recv[j][i]])])
TotalConsumed  == SumVec(consumed)
TotalSent      == SumMat(sent)
TotalReissued  == SumVec(reissued)

LiveNodes == { i \in Nodes : ~burned[i] }

TotalFencedReissued ==
    SumSet(Nodes, [d \in Nodes |-> IF fenced[d] THEN reissued[d] ELSE 0])

TotalUnfencedReissued ==
    SumSet(Nodes, [d \in Nodes |-> IF burned[d] /\ ~fenced[d] THEN reissued[d] ELSE 0])

\* Realized excess consumption beyond initial endowment.
ExcessConsumption == Max(0, TotalConsumed - TotalInit)

\* Per-node credit overlap where reissued[d] exceeds d's remaining unspent WAL mass
\* because unfenced zombie d also consumed/exported from the same pool.
NodeZombieOverlap(d) == Max(0, reissued[d] - WalUnspent(d))
TotalZombieOverlap   == SumSet(Nodes, [d \in Nodes |-> NodeZombieOverlap(d)])

\* Deterministic reconciliation quantity computed solely from durable WAL counters.
TotalWalUnspent     == SumSet(Nodes, [i \in Nodes |-> WalUnspent(i)])
ReconciledLiability == Max(0, TotalReissued - TotalWalUnspent)

\* Remaining unspent slack held outside unfenced zombies (live nodes + un-reissued fenced slack).
NonZombieSlack ==
    SumSet(Nodes, [i \in Nodes |->
        IF ~burned[i] THEN WalUnspent(i)
        ELSE IF fenced[i] THEN WalUnspent(i) - reissued[i]
        ELSE 0])

-----------------------------------------------------------------------------
(* Initial State *)

Init ==
    /\ consumed    = [i \in Nodes |-> 0]
    /\ sent        = [i \in Nodes |-> [j \in Nodes |-> 0]]
    /\ recv        = [i \in Nodes |-> [j \in Nodes |-> 0]]
    /\ max_recv    = [i \in Nodes |-> [j \in Nodes |-> 0]]
    /\ net         = {}
    /\ burned      = [i \in Nodes |-> FALSE]
    /\ fenced      = [i \in Nodes |-> FALSE]
    /\ reissued    = [i \in Nodes |-> 0]
    /\ reissued_to = [i \in Nodes |-> 0]

-----------------------------------------------------------------------------
(* Ledger & Network Transitions *)

\* Consume(i): disabled when fenced[i] = TRUE; remains enabled for an unfenced
\* burned node (burned[i] /\ ~fenced[i]) to model zombie resurrection & local consumption!
Consume(i) ==
    /\ ~fenced[i]
    /\ Avail(i) >= 1
    /\ consumed' = [consumed EXCEPT ![i] = @ + 1]
    /\ UNCHANGED <<sent, recv, max_recv, net, burned, fenced, reissued, reissued_to>>

\* Transfer(i, j): disabled when sender i is fenced; healthy nodes do not initiate
\* new transfers toward an already-burned destination j.
Transfer(i, j) ==
    /\ i /= j
    /\ ~fenced[i]
    /\ ~burned[j]
    /\ Avail(i) >= 1
    /\ TotalSent < MaxTotalSent
    /\ LET s_val == sent[i][j] + 1 IN
       /\ sent' = [sent EXCEPT ![i][j] = s_val]
       /\ net'  = net \cup {[src |-> i, dst |-> j, s |-> s_val]}
    /\ UNCHANGED <<consumed, recv, max_recv, burned, fenced, reissued, reissued_to>>

Deliver(msg) ==
    /\ msg \in net
    /\ LET r_val == Max(recv[msg.dst][msg.src], msg.s) IN
       /\ recv'     = [recv EXCEPT ![msg.dst][msg.src] = r_val]
       /\ max_recv' = [max_recv EXCEPT ![msg.dst][msg.src] = Max(@, r_val)]
    /\ UNCHANGED <<consumed, sent, net, burned, fenced, reissued, reissued_to>>

Drop(msg) ==
    /\ msg \in net
    /\ net' = net \ {msg}
    /\ UNCHANGED <<consumed, sent, recv, max_recv, burned, fenced, reissued, reissued_to>>

Retransmit(i, j) ==
    /\ i /= j
    /\ sent[i][j] > 0
    /\ net' = net \cup {[src |-> i, dst |-> j, s |-> sent[i][j]]}
    /\ UNCHANGED <<consumed, sent, recv, max_recv, burned, fenced, reissued, reissued_to>>

CrashReboot(i) ==
    /\ recv' = [recv EXCEPT ![i] = [j \in Nodes |-> 0]]
    /\ UNCHANGED <<consumed, sent, max_recv, net, burned, fenced, reissued, reissued_to>>

-----------------------------------------------------------------------------
(* Permanent Disk-Burn & Write-Off Contract Transitions *)

\* Permanent disk burn with an irreversible fence (disables Consume(d) and Transfer(d, *)).
\* Requires at least one surviving live node in the cluster after d burns.
BurnDiskFenced(d) ==
    /\ ~burned[d]
    /\ Cardinality(LiveNodes) > 1
    /\ burned' = [burned EXCEPT ![d] = TRUE]
    /\ fenced' = [fenced EXCEPT ![d] = TRUE]
    /\ recv'   = [recv EXCEPT ![d] = [j \in Nodes |-> 0]]
    /\ UNCHANGED <<consumed, sent, max_recv, net, reissued, reissued_to>>

\* Suspected disk burn / dark-matter partition WITHOUT a fence: d retains its state
\* and may continue executing Consume(d) (and even Transfer(d, j)) as an unfenced zombie!
BurnDiskUnfenced(d) ==
    /\ ~burned[d]
    /\ Cardinality(LiveNodes) > 1
    /\ burned' = [burned EXCEPT ![d] = TRUE]
    /\ UNCHANGED <<consumed, sent, recv, max_recv, net, fenced, reissued, reissued_to>>

BurnDisk(d) == BurnDiskFenced(d) \/ BurnDiskUnfenced(d)

\* Contract 1 — Irreversible Fence Write-Off:
\* Once fenced[d] = TRUE, reissue k units up to remaining ProvablyUnspent(d) - reissued[d]
\* to a surviving live node r.
FencedWriteOff(d, r, k) ==
    /\ burned[d]
    /\ fenced[d]
    /\ ~burned[r]
    /\ ProvablyUnspent(d) > reissued[d]
    /\ k \in 1..(ProvablyUnspent(d) - reissued[d])
    /\ reissued'    = [reissued EXCEPT ![d] = @ + k]
    /\ reissued_to' = [reissued_to EXCEPT ![r] = @ + k]
    /\ UNCHANGED <<consumed, sent, recv, max_recv, net, burned, fenced>>

\* Contract 2 — Unfenced Compensable Reissue:
\* When burned[d] /\ ~fenced[d], reissue k units up to NodeExposureLimit(d) - reissued[d]
\* (and globally within ExposureBound) to a surviving live node r.
CompensableReissue(d, r, k) ==
    /\ burned[d]
    /\ ~fenced[d]
    /\ ~burned[r]
    /\ NodeExposureLimit(d) > reissued[d]
    /\ k \in 1..(NodeExposureLimit(d) - reissued[d])
    /\ TotalUnfencedReissued + k <= ExposureBound
    /\ reissued'    = [reissued EXCEPT ![d] = @ + k]
    /\ reissued_to' = [reissued_to EXCEPT ![r] = @ + k]
    /\ UNCHANGED <<consumed, sent, recv, max_recv, net, burned, fenced>>

Next ==
    \/ \E i \in Nodes : Consume(i)
    \/ \E i, j \in Nodes : Transfer(i, j)
    \/ \E msg \in net : Deliver(msg)
    \/ \E msg \in net : Drop(msg)
    \/ \E i, j \in Nodes : Retransmit(i, j)
    \/ \E i \in Nodes : CrashReboot(i)
    \/ \E d \in Nodes : BurnDisk(d)
    \/ \E d, r \in Nodes : \E k \in 1..(Q + ExposureBound) : FencedWriteOff(d, r, k)
    \/ \E d, r \in Nodes : \E k \in 1..ExposureBound : CompensableReissue(d, r, k)

Spec == Init /\ [][Next]_vars

-----------------------------------------------------------------------------
(* Safety & Contract Invariants *)

MaxVal == 2 * Q + ExposureBound + MaxTotalSent + 1

TypeOK ==
    /\ DOMAIN consumed = Nodes
    /\ DOMAIN burned = Nodes
    /\ DOMAIN fenced = Nodes
    /\ DOMAIN reissued = Nodes
    /\ DOMAIN reissued_to = Nodes
    /\ \A i \in Nodes :
        /\ consumed[i] \in 0..MaxVal
        /\ burned[i] \in BOOLEAN
        /\ fenced[i] \in BOOLEAN
        /\ (fenced[i] => burned[i])
        /\ (~burned[i] => reissued[i] = 0)
        /\ reissued[i] \in 0..MaxVal
        /\ reissued_to[i] \in 0..MaxVal
    /\ DOMAIN sent = Nodes
    /\ DOMAIN recv = Nodes
    /\ DOMAIN max_recv = Nodes
    /\ \A i \in Nodes :
        /\ DOMAIN sent[i] = Nodes
        /\ DOMAIN recv[i] = Nodes
        /\ DOMAIN max_recv[i] = Nodes
        /\ sent[i][i] = 0 /\ recv[i][i] = 0 /\ max_recv[i][i] = 0
        /\ \A j \in Nodes :
            /\ sent[i][j] \in 0..MaxTotalSent
            /\ recv[i][j] \in 0..MaxTotalSent
            /\ max_recv[i][j] \in 0..MaxTotalSent
    /\ net \subseteq Messages
    /\ \A m \in net : m.src /= m.dst

CausalRecvBound ==
    \A i, j \in Nodes :
        /\ 0 <= recv[i][j]
        /\ recv[i][j] <= sent[j][i]

RealizedLocalSupplyBound ==
    \A i \in Nodes :
        consumed[i] + SumSent(i) <= InitQuota[i] + reissued_to[i] + SumMaxRecv(i)

\* Generalized mass conservation with write-offs and reissues.
WriteOffMassConservation ==
    /\ TotalReissued = SumVec(reissued_to)
    /\ TotalAvail + TotalInFlight + TotalConsumed = TotalInit + TotalReissued
    /\ \A i \in Nodes : WalUnspent(i) >= 0

\* Contract 1 Invariant — Irreversible Fence Zero-Oversell:
\* Whenever no unfenced reissue has occurred (regardless of how many single or cascading
\* fenced disk burns and FencedWriteOff reissues happen!), NoOversell is 100% preserved,
\* and fenced nodes ALWAYS have zero credit overlap.
FencedNoOversell ==
    /\ (TotalUnfencedReissued = 0) => (TotalConsumed <= TotalInit)
    /\ \A d \in Nodes : fenced[d] => (reissued[d] <= ProvablyUnspent(d) /\ NodeZombieOverlap(d) = 0)

\* Contract 2 Invariant A — Bounded Zombie Exposure:
\* Even if unfenced burned nodes resurrect as zombies and consume/transfer all local credit,
\* excess consumption never exceeds total zombie overlap, unfenced reissued amount, or ExposureBound.
BoundedZombieExposure ==
    /\ ExcessConsumption <= TotalZombieOverlap
    /\ TotalZombieOverlap <= TotalUnfencedReissued
    /\ TotalUnfencedReissued <= ExposureBound
    /\ \A d \in Nodes : (burned[d] /\ ~fenced[d]) => (NodeZombieOverlap(d) <= NodeExposureLimit(d))

\* Contract 2 Invariant B — Deterministic Reconciliation:
\* 1. Excess consumption is ALWAYS deterministically equal to ReconciledLiability computed purely
\*    from durable WAL state (init, reissued, sent, consumed), independent of volatile RAM recv.
\* 2. Whenever non-zombie slack drains to 0 and no non-overlapped zombie reserve remains,
\*    per-node zombie overlap equals exact excess consumption.
DeterministicReconciliation ==
    /\ ReconciledLiability = ExcessConsumption
    /\ (NonZombieSlack = 0 /\ \A d \in Nodes : (burned[d] /\ ~fenced[d]) => reissued[d] >= WalUnspent(d))
       => (TotalZombieOverlap = ExcessConsumption)

=============================================================================
