--------------------- MODULE ConservationFieldWriteOff ---------------------
(***************************************************************************)
(* Zero-Global-Time Conservation Field: Zero-Oracle 2-Phase Survivor-Freeze*)
(* Permanent Disk-Burn Write-Off & Contingent Reissue Specification        *)
(*                                                                         *)
(* Formalizes permanent node death (BurnDisk) WITHOUT any omniscient       *)
(* disk-peeking oracle (survivor actions NEVER read a burned node d's lost *)
(* consumed[d], sent[d][*], recv[d][*], or max_recv[d][*], and normal      *)
(* Transfer(i, j) checks ONLY sender i's local WAL freeze bit              *)
(* ~peer_fenced[i][j], never omniscient ~burned[j]):                       *)
(*                                                                         *)
(* 1. Contract 1 — 2-Phase Survivor-Frozen Write-Off (FencedWriteOff):     *)
(*    - Phase 1 (SurvivorFreezePeer(i, d)): Each surviving node i locally  *)
(*      persists peer_fenced[i][d] = TRUE and frozen_recv[i][d] = recv[i][d]*)
(*      to i's own WAL, permanently halting outbound Transfer(i, d) and    *)
(*      (when TWO_PHASE_FREEZE = TRUE) rejecting any late in-flight        *)
(*      Deliver(msg) from d to i.                                          *)
(*    - Phase 2 (FencedWriteOff(r, k)): Once the complete live survivor    *)
(*      complement L = Nodes \ B of fenced-dead nodes B forms a strict     *)
(*      cluster majority (2 * |L| > N) and has frozen B,                   *)
(*      survivors compute SurvivorProvablePool purely from:                *)
(*        * Public InitQuota[d] and prior cluster grants reissued_to[d],   *)
(*        * External witness consumption attestation attested_consumed[d]  *)
(*          plus conservative unattested local window MaxUnattested,       *)
(*        * Survivors' own durable sent[i][d], frozen_recv[i][d], and      *)
(*          survivors' own WAL-implied historical receipts from B          *)
(*          (protecting against pre-freeze survivor RAM recv crashes).     *)
(*      Reissuing up to SurvivorProvablePool preserves strict 100%         *)
(*      zero-oversell across single/cascading burns and survivor crashes:  *)
(*          (TotalContingentReissued = 0) => (TotalConsumed <= TotalInit)  *)
(*                                                                         *)
(* 2. Contract 2 — Bounded Contingent Reissue (CompensableReissue):        *)
(*    Covers (a) unfenced dark-matter nodes (burned[d] /\ ~fenced_dead[d]) *)
(*    that may resurrect as zombies continuing Consume(d) within their     *)
(*    leased MaxUnattested window and Transfer, and (b) contingent reissue *)
(*    into a fenced node's unattested local window                         *)
(*    (<= Min(MaxUnattested, ExposureLimit)), globally capped by           *)
(*    ExposureBound:                                                       *)
(*      - BoundedZombieExposure:                                           *)
(*            ExcessConsumption <= TotalContingentReissued <= ExposureBound*)
(*      - ColdPathFreezeAndQuorumSafety:                                   *)
(*            Strict majority quorum (2 * |SurvivorComplement| > N),       *)
(*            monotone Phase-1 inbox freeze bound recv <= frozen_recv, and *)
(*            live-observable realized excess bound                        *)
(*            ExcessConsumption <= Max(0, TotalContingentReissued          *)
(*                                        - LiveSpendableAvail)            *)
(*            reading ZERO fields of any burned node's lost disk.          *)
(*                                                                         *)
(* 3. Negative Control (ConservationFieldWriteOff_NoFreeze.cfg):           *)
(*    Setting TWO_PHASE_FREEZE = FALSE omits Phase-1 survivor inbox        *)
(*    rejection of late in-flight d -> i packets after freeze, exposing    *)
(*    the exact in-flight oversell race (TotalConsumed > TotalInit).       *)
(*                                                                         *)
(* Contains ZERO clocks, ZERO timestamps, ZERO timers, and ZERO leaders.   *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS
    N,                \* Number of nodes (Nodes == 1..N)
    Q,                \* Total initial cluster quota
    MaxTotalSent,     \* Finite model-checking bound on cumulative transfers
    MaxUnattested,    \* Max local consumption units ahead of external witness attestation
    ExposureLimit,    \* Per-node contingent/compensable reissue cap
    ExposureBound,    \* Cluster-wide contingent/compensable reissue cap
    TWO_PHASE_FREEZE  \* TRUE: enforce Phase-1 survivor inbox freeze; FALSE: negative control

ASSUME
    /\ N \in Nat \ {0}
    /\ Q \in Nat
    /\ MaxTotalSent \in Nat
    /\ MaxUnattested \in Nat
    /\ ExposureLimit \in Nat
    /\ ExposureBound \in Nat
    /\ TWO_PHASE_FREEZE \in BOOLEAN

Nodes == 1..N

InitQuota ==
    [i \in Nodes |->
        IF i = 1 THEN (Q \div N) + (Q % N) ELSE (Q \div N)]

Messages ==
    { [src |-> i, dst |-> j, s |-> s_val] :
        i \in Nodes, j \in Nodes, s_val \in 1..MaxTotalSent }

Max(a, b) == IF a >= b THEN a ELSE b
Min(a, b) == IF a <= b THEN a ELSE b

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
    consumed,            \* consumed[i]: node i's local WAL-durable consumption (UNREADABLE after BurnDisk(i))
    attested_consumed,   \* attested_consumed[i]: externally witnessed monotone lower bound on consumed[i]
    sent,                \* sent[i][j]: node i's local WAL-durable cumulative units sent i -> j
    recv,                \* recv[i][j]: node i's volatile RAM high-water mark from j (wiped on crash)
    max_recv,            \* max_recv[i][j]: write-only ghost historical delivery high-water mark
    net,                 \* Asynchronous lossy, duplicating, reordering network message pool
    burned,              \* burned[d]: TRUE once node d has suffered BurnDisk(d)
    fenced_dead,         \* fenced_dead[d]: TRUE iff burned node d is under an irreversible hardware/epoch fence
    peer_fenced,         \* peer_fenced[i][d]: node i's WAL-durable Phase-1 freeze bit against peer d
    frozen_recv,         \* frozen_recv[i][d]: node i's WAL-durable snapshot of recv[i][d] at freeze time
    fenced_reissued,     \* Cumulative Contract 1 zero-oversell quota reissued from SurvivorProvablePool
    contingent_reissued, \* contingent_reissued[d]: cumulative Contract 2 contingent quota reissued against d
    reissued_to          \* reissued_to[r]: cumulative reissued quota credited to surviving node r

vars == <<
    consumed, attested_consumed, sent, recv, max_recv, net,
    burned, fenced_dead, peer_fenced, frozen_recv,
    fenced_reissued, contingent_reissued, reissued_to
>>

-----------------------------------------------------------------------------
(* Derived Local, Survivor-Observable, and Global Accounting Quantities *)

TotalInit     == SumVec(InitQuota)
SumSent(i)    == SumVec(sent[i])
SumRecv(i)    == SumVec(recv[i])
SumMaxRecv(i) == SumVec(max_recv[i])
InboundSent(i) == SumSet(Nodes, [j \in Nodes |-> sent[j][i]])

\* Local spendable balance at node i (purely local to i).
Avail(i) ==
    InitQuota[i] + reissued_to[i] + SumRecv(i) - SumSent(i) - consumed[i]

\* Ground-truth WAL unspent mass (used ONLY in global conservation/reconciliation invariants,
\* NEVER read by any protocol or write-off action guard!).
WalUnspent(i) ==
    InitQuota[i] + reissued_to[i] + InboundSent(i) - SumSent(i) - consumed[i]

TotalAvail              == SumSet(Nodes, [i \in Nodes |-> Avail(i)])
TotalInFlight           == SumSet(Nodes, [i \in Nodes |-> SumSet(Nodes, [j \in Nodes |-> sent[i][j] - recv[j][i]])])
TotalConsumed           == SumVec(consumed)
TotalSent               == SumMat(sent)
TotalContingentReissued == SumVec(contingent_reissued)
TotalReissued           == fenced_reissued + TotalContingentReissued

LiveNodes          == { i \in Nodes : ~burned[i] }
FencedDeadSet      == { d \in Nodes : fenced_dead[d] }
SurvivorComplement == Nodes \ FencedDeadSet

\* Complete majority survivor complement quorum check: SurvivorComplement forms a strict
\* cluster majority (2 * |SurvivorComplement| > N), every node outside FencedDeadSet is live,
\* and each has locally persisted Phase-1 peer_fenced[i][d] = TRUE for every d \in FencedDeadSet.
QuorumFrozen ==
    /\ FencedDeadSet /= {}
    /\ 2 * Cardinality(SurvivorComplement) > N
    /\ \A i \in SurvivorComplement :
        /\ ~burned[i]
        /\ \A d \in FencedDeadSet : peer_fenced[i][d]

\* Survivor i's own WAL-implied lower bound on historical units received from dead set B
\* (protects against the race where i received & spent units from d, crashed wiping RAM recv[i][d] = 0,
\* and then executed SurvivorFreezePeer(i, d) with frozen_recv[i][d] = 0).
\* Reads ONLY survivor i's own WAL and live peers j \in L's WAL sent[j][i] — ZERO dead-node state!
SurvivorImpliedRecvFromDead(i, B, L) ==
    consumed[i] + SumSent(i) - InitQuota[i] - reissued_to[i]
    - SumSet(L, [j \in L |-> sent[j][i]])

SurvivorEffectiveRecvFromDead(i, B, L) ==
    IF TWO_PHASE_FREEZE
    THEN Max(SumSet(B, [d \in B |-> frozen_recv[i][d]]),
             SurvivorImpliedRecvFromDead(i, B, L))
    ELSE SumSet(B, [d \in B |-> recv[i][d]])

\* Zero-Oracle Survivor-Observable Provably Unspent Pool across FencedDeadSet:
\* Computed 100% from public InitQuota, prior cluster grants reissued_to, external witness
\* attested_consumed + MaxUnattested, and live survivors' own WAL counters.
\* Reads ZERO fields of consumed[d], sent[d][*], recv[d][*], or max_recv[d][*] for d \in FencedDeadSet.
SurvivorProvablePool ==
    LET B == FencedDeadSet
        L == SurvivorComplement
    IN  Max(0,
            SumSet(B, [d \in B |->
                InitQuota[d] + reissued_to[d] - (attested_consumed[d] + MaxUnattested)])
            + SumSet(L, [i \in L |->
                SumSet(B, [d \in B |-> sent[i][d]]) - SurvivorEffectiveRecvFromDead(i, B, L)]))

AlreadyReissuedAgainstDeadSet ==
    fenced_reissued + SumSet(FencedDeadSet, [d \in FencedDeadSet |-> contingent_reissued[d]])

\* Per-node contingent exposure cap:
\* - Unfenced dark-matter node (~fenced_dead[d]): bounded by ExposureLimit.
\* - Fenced node (fenced_dead[d]): contingent reissue into its unattested local window is bounded
\*   by Min(MaxUnattested, ExposureLimit).
NodeContingentCap(d) ==
    IF fenced_dead[d] THEN Min(MaxUnattested, ExposureLimit) ELSE ExposureLimit

\* Realized excess consumption beyond initial cluster endowment and live-observable risk bound
\* (computed purely from live nodes' local spendable Avail and cluster contingent grants,
\* reading ZERO fields of any burned node's lost disk).
ExcessConsumption         == Max(0, TotalConsumed - TotalInit)
LiveSpendableAvail        == SumSet(LiveNodes, [i \in LiveNodes |-> Max(0, Avail(i))])
SurvivorRealizedRiskBound == Max(0, TotalContingentReissued - LiveSpendableAvail)

-----------------------------------------------------------------------------
(* Initial State *)

Init ==
    /\ consumed            = [i \in Nodes |-> 0]
    /\ attested_consumed   = [i \in Nodes |-> 0]
    /\ sent                = [i \in Nodes |-> [j \in Nodes |-> 0]]
    /\ recv                = [i \in Nodes |-> [j \in Nodes |-> 0]]
    /\ max_recv            = [i \in Nodes |-> [j \in Nodes |-> 0]]
    /\ net                 = {}
    /\ burned              = [i \in Nodes |-> FALSE]
    /\ fenced_dead         = [i \in Nodes |-> FALSE]
    /\ peer_fenced         = [i \in Nodes |-> [j \in Nodes |-> FALSE]]
    /\ frozen_recv         = [i \in Nodes |-> [j \in Nodes |-> 0]]
    /\ fenced_reissued     = 0
    /\ contingent_reissued = [i \in Nodes |-> 0]
    /\ reissued_to         = [i \in Nodes |-> 0]

-----------------------------------------------------------------------------
(* Ledger, Witness Attestation & Network Transitions *)

\* Consume(i): disabled once fenced_dead[i] = TRUE; remains enabled for an unfenced
\* burned node (burned[i] /\ ~fenced_dead[i]) only within its already-leased unattested
\* local window (consumed[i] - attested_consumed[i] < MaxUnattested).
\* Local consumption NEVER updates external witness attested_consumed across a partition.
Consume(i) ==
    /\ ~fenced_dead[i]
    /\ Avail(i) >= 1
    /\ consumed[i] - attested_consumed[i] < MaxUnattested
    /\ consumed' = [consumed EXCEPT ![i] = @ + 1]
    /\ UNCHANGED <<attested_consumed, sent, recv, max_recv, net, burned, fenced_dead,
                   peer_fenced, frozen_recv, fenced_reissued,
                   contingent_reissued, reissued_to>>

\* Asynchronous external witness flush advancing attested_consumed[i] up to consumed[i]
\* for connected live nodes (~burned[i] /\ ~fenced_dead[i]).
AttestConsumed(i) ==
    /\ ~burned[i]
    /\ ~fenced_dead[i]
    /\ attested_consumed[i] < consumed[i]
    /\ attested_consumed' = [attested_consumed EXCEPT ![i] = consumed[i]]
    /\ UNCHANGED <<consumed, sent, recv, max_recv, net, burned, fenced_dead,
                   peer_fenced, frozen_recv, fenced_reissued,
                   contingent_reissued, reissued_to>>

\* Transfer(i, j): checks ONLY local ~fenced_dead[i] and local WAL freeze bit ~peer_fenced[i][j].
\* Does NOT read omniscient ~burned[j]: healthy nodes may still send to burned j until freezing j!
Transfer(i, j) ==
    /\ i /= j
    /\ ~fenced_dead[i]
    /\ ~peer_fenced[i][j]
    /\ Avail(i) >= 1
    /\ TotalSent < MaxTotalSent
    /\ LET s_val == sent[i][j] + 1 IN
       /\ sent' = [sent EXCEPT ![i][j] = s_val]
       /\ net'  = net \cup {[src |-> i, dst |-> j, s |-> s_val]}
    /\ UNCHANGED <<consumed, attested_consumed, recv, max_recv, burned,
                   fenced_dead, peer_fenced, frozen_recv, fenced_reissued,
                   contingent_reissued, reissued_to>>

\* Deliver(msg): when TWO_PHASE_FREEZE = TRUE, destination msg.dst rejects late packets
\* from any peer msg.src that msg.dst has already locally frozen (peer_fenced[msg.dst][msg.src]).
Deliver(msg) ==
    /\ msg \in net
    /\ (TWO_PHASE_FREEZE => ~peer_fenced[msg.dst][msg.src])
    /\ LET r_val == Max(recv[msg.dst][msg.src], msg.s) IN
       /\ recv'     = [recv EXCEPT ![msg.dst][msg.src] = r_val]
       /\ max_recv' = [max_recv EXCEPT ![msg.dst][msg.src] = Max(@, r_val)]
    /\ UNCHANGED <<consumed, attested_consumed, sent, net, burned,
                   fenced_dead, peer_fenced, frozen_recv, fenced_reissued,
                   contingent_reissued, reissued_to>>

Drop(msg) ==
    /\ msg \in net
    /\ net' = net \ {msg}
    /\ UNCHANGED <<consumed, attested_consumed, sent, recv, max_recv, burned,
                   fenced_dead, peer_fenced, frozen_recv, fenced_reissued,
                   contingent_reissued, reissued_to>>

Retransmit(i, j) ==
    /\ i /= j
    /\ ~fenced_dead[i]
    /\ sent[i][j] > 0
    /\ net' = net \cup {[src |-> i, dst |-> j, s |-> sent[i][j]]}
    /\ UNCHANGED <<consumed, attested_consumed, sent, recv, max_recv, burned,
                   fenced_dead, peer_fenced, frozen_recv, fenced_reissued,
                   contingent_reissued, reissued_to>>

\* CrashReboot(i): wipes volatile RAM recv[i][*] to 0; durable WAL state (consumed, sent,
\* peer_fenced, frozen_recv, reissued_to) survives intact.
CrashReboot(i) ==
    /\ recv' = [recv EXCEPT ![i] = [j \in Nodes |-> 0]]
    /\ UNCHANGED <<consumed, attested_consumed, sent, max_recv, net, burned,
                   fenced_dead, peer_fenced, frozen_recv, fenced_reissued,
                   contingent_reissued, reissued_to>>

-----------------------------------------------------------------------------
(* Permanent Disk-Burn & 2-Phase Survivor-Freeze Write-Off Transitions *)

\* Permanent disk burn with an irreversible node fence (disables Consume(d), Transfer(d, *), Retransmit(d, *)).
BurnDiskFenced(d) ==
    /\ ~burned[d]
    /\ Cardinality(LiveNodes) > 1
    /\ burned'      = [burned EXCEPT ![d] = TRUE]
    /\ fenced_dead' = [fenced_dead EXCEPT ![d] = TRUE]
    /\ recv'        = [recv EXCEPT ![d] = [j \in Nodes |-> 0]]
    /\ UNCHANGED <<consumed, attested_consumed, sent, max_recv, net,
                   peer_fenced, frozen_recv, fenced_reissued,
                   contingent_reissued, reissued_to>>

\* Suspected disk burn / dark-matter partition WITHOUT a fence: d retains its state
\* and may continue executing Consume(d) and Transfer(d, j) as an unfenced zombie.
BurnDiskUnfenced(d) ==
    /\ ~burned[d]
    /\ Cardinality(LiveNodes) > 1
    /\ burned' = [burned EXCEPT ![d] = TRUE]
    /\ UNCHANGED <<consumed, attested_consumed, sent, recv, max_recv, net,
                   fenced_dead, peer_fenced, frozen_recv, fenced_reissued,
                   contingent_reissued, reissued_to>>

BurnDisk(d) == BurnDiskFenced(d) \/ BurnDiskUnfenced(d)

\* Phase 1 of Contract 1 — Survivor Local WAL Freeze:
\* Live survivor i durably marks peer d as frozen (peer_fenced[i][d] := TRUE) and
\* snapshots its current local recv[i][d] into frozen_recv[i][d].
SurvivorFreezePeer(i, d) ==
    /\ i /= d
    /\ ~burned[i]
    /\ fenced_dead[d]
    /\ ~peer_fenced[i][d]
    /\ peer_fenced' = [peer_fenced EXCEPT ![i][d] = TRUE]
    /\ frozen_recv' = [frozen_recv EXCEPT ![i][d] = recv[i][d]]
    /\ UNCHANGED <<consumed, attested_consumed, sent, recv, max_recv, net,
                   burned, fenced_dead, fenced_reissued,
                   contingent_reissued, reissued_to>>

\* Phase 2 of Contract 1 — Zero-Oracle Survivor-Frozen Write-Off:
\* Once QuorumFrozen holds, reissue k units from SurvivorProvablePool - AlreadyReissuedAgainstDeadSet
\* to live survivor r without reading ANY field of any burned node's lost disk.
FencedWriteOff(r, k) ==
    /\ QuorumFrozen
    /\ r \in SurvivorComplement
    /\ ~burned[r]
    /\ SurvivorProvablePool > AlreadyReissuedAgainstDeadSet
    /\ k \in 1..(SurvivorProvablePool - AlreadyReissuedAgainstDeadSet)
    /\ fenced_reissued' = fenced_reissued + k
    /\ reissued_to'     = [reissued_to EXCEPT ![r] = @ + k]
    /\ UNCHANGED <<consumed, attested_consumed, sent, recv, max_recv, net,
                   burned, fenced_dead, peer_fenced, frozen_recv,
                   contingent_reissued>>

\* Contract 2 — Bounded Contingent / Compensable Reissue:
\* Reissue k contingent units against burned node d (either an unfenced dark-matter node
\* or the unattested consumption window of a fenced node) within NodeContingentCap(d) and ExposureBound.
CompensableReissue(d, r, k) ==
    /\ burned[d]
    /\ ~burned[r]
    /\ NodeContingentCap(d) > contingent_reissued[d]
    /\ k \in 1..(NodeContingentCap(d) - contingent_reissued[d])
    /\ TotalContingentReissued + k <= ExposureBound
    /\ contingent_reissued' = [contingent_reissued EXCEPT ![d] = @ + k]
    /\ reissued_to'         = [reissued_to EXCEPT ![r] = @ + k]
    /\ UNCHANGED <<consumed, attested_consumed, sent, recv, max_recv, net,
                   burned, fenced_dead, peer_fenced, frozen_recv,
                   fenced_reissued>>

Next ==
    \/ \E i \in Nodes : Consume(i)
    \/ \E i \in Nodes : AttestConsumed(i)
    \/ \E i, j \in Nodes : Transfer(i, j)
    \/ \E msg \in net : Deliver(msg)
    \/ \E msg \in net : Drop(msg)
    \/ \E i, j \in Nodes : Retransmit(i, j)
    \/ \E i \in Nodes : CrashReboot(i)
    \/ \E d \in Nodes : BurnDisk(d)
    \/ \E i, d \in Nodes : SurvivorFreezePeer(i, d)
    \/ \E r \in Nodes : \E k \in 1..(Q + MaxTotalSent + ExposureBound) : FencedWriteOff(r, k)
    \/ \E d, r \in Nodes : \E k \in 1..ExposureBound : CompensableReissue(d, r, k)

Spec == Init /\ [][Next]_vars

-----------------------------------------------------------------------------
(* Safety & Contract Invariants *)

MaxVal == 2 * Q + ExposureBound + MaxTotalSent + 1

TypeOK ==
    /\ DOMAIN consumed = Nodes
    /\ DOMAIN attested_consumed = Nodes
    /\ DOMAIN burned = Nodes
    /\ DOMAIN fenced_dead = Nodes
    /\ DOMAIN contingent_reissued = Nodes
    /\ DOMAIN reissued_to = Nodes
    /\ fenced_reissued \in 0..MaxVal
    /\ \A i \in Nodes :
        /\ consumed[i] \in 0..MaxVal
        /\ attested_consumed[i] \in 0..MaxVal
        /\ attested_consumed[i] <= consumed[i]
        /\ consumed[i] <= attested_consumed[i] + MaxUnattested
        /\ burned[i] \in BOOLEAN
        /\ fenced_dead[i] \in BOOLEAN
        /\ (fenced_dead[i] => burned[i])
        /\ (~burned[i] => contingent_reissued[i] = 0)
        /\ contingent_reissued[i] \in 0..MaxVal
        /\ reissued_to[i] \in 0..MaxVal
    /\ DOMAIN sent = Nodes
    /\ DOMAIN recv = Nodes
    /\ DOMAIN max_recv = Nodes
    /\ DOMAIN peer_fenced = Nodes
    /\ DOMAIN frozen_recv = Nodes
    /\ \A i \in Nodes :
        /\ DOMAIN sent[i] = Nodes
        /\ DOMAIN recv[i] = Nodes
        /\ DOMAIN max_recv[i] = Nodes
        /\ DOMAIN peer_fenced[i] = Nodes
        /\ DOMAIN frozen_recv[i] = Nodes
        /\ sent[i][i] = 0 /\ recv[i][i] = 0 /\ max_recv[i][i] = 0
        /\ peer_fenced[i][i] = FALSE /\ frozen_recv[i][i] = 0
        /\ \A j \in Nodes :
            /\ sent[i][j] \in 0..MaxTotalSent
            /\ recv[i][j] \in 0..MaxTotalSent
            /\ max_recv[i][j] \in 0..MaxTotalSent
            /\ peer_fenced[i][j] \in BOOLEAN
            /\ frozen_recv[i][j] \in 0..MaxTotalSent
            /\ (peer_fenced[i][j] => fenced_dead[j])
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

\* Contract 1 Invariant — Zero-Oracle 2-Phase Survivor Freeze Zero-Oversell:
\* Whenever no contingent reissue has occurred (TotalContingentReissued = 0),
\* regardless of single/cascading disk burns, unattested local consumption within MaxUnattested,
\* late in-flight packets, or pre/post-freeze survivor RAM crashes, TotalConsumed <= TotalInit holds 100%.
FencedNoOversell ==
    (TotalContingentReissued = 0) => (TotalConsumed <= TotalInit)

\* Contract 2 Invariant A — Bounded Contingent / Zombie Exposure:
\* Under 2-phase freeze, realized excess consumption never exceeds TotalContingentReissued <= ExposureBound.
BoundedZombieExposure ==
    /\ (TWO_PHASE_FREEZE => ExcessConsumption <= TotalContingentReissued)
    /\ TotalContingentReissued <= ExposureBound
    /\ \A d \in Nodes : burned[d] => (contingent_reissued[d] <= NodeContingentCap(d))

\* Contract 2 Invariant B — Cold-Path Quorum, Inbox Freeze & Live-Observable Risk Safety:
\* 1. QuorumFrozen requires a strict live cluster majority (2 * |SurvivorComplement| > N).
\* 2. Under TWO_PHASE_FREEZE, once peer_fenced[i][d] holds, recv[i][d] never exceeds frozen_recv[i][d].
\* 3. Under TWO_PHASE_FREEZE, realized excess consumption never exceeds TotalContingentReissued
\*    minus live nodes' spendable balance LiveSpendableAvail (zero dead-disk reads, non-tautological).
ColdPathFreezeAndQuorumSafety ==
    /\ (QuorumFrozen =>
          /\ 2 * Cardinality(SurvivorComplement) > N
          /\ SurvivorComplement \subseteq LiveNodes)
    /\ (TWO_PHASE_FREEZE =>
          \A i, d \in Nodes :
              peer_fenced[i][d] => (recv[i][d] <= frozen_recv[i][d]))
    /\ (TWO_PHASE_FREEZE => (ExcessConsumption <= SurvivorRealizedRiskBound))

=============================================================================
