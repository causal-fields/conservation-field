------------------------- MODULE ConservationField -------------------------
(***************************************************************************)
(* Zero-Global-Time Conservation Field Ledger Specification                *)
(*                                                                         *)
(* Formalizes the clockless, leaderless distributed quota conservation     *)
(* ledger implemented in LedgerBase (experiment.py).                       *)
(*                                                                         *)
(* Structural Zero-Time Property:                                          *)
(*   This specification contains ZERO clocks, ZERO timestamps, ZERO timers,*)
(*   ZERO epochs/leases, and ZERO leaders or coordinators. Safety and mass *)
(*   conservation depend purely on local monotone WAL counters and         *)
(*   idempotent cumulative high-water-mark message delivery.               *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS
    N,                      \* Number of nodes (Nodes == 1..N)
    Q,                      \* Total initial cluster quota
    MaxTotalSent,           \* Finite model-checking bound on cumulative transfers
    DROP_CONSUMED_ON_CRASH, \* Fault-injection flag for negative control (FALSE in valid protocol)
    DROP_SENT_ON_CRASH      \* Fault-injection flag for negative control (FALSE in valid protocol)

ASSUME
    /\ N \in Nat \ {0}
    /\ Q \in Nat
    /\ MaxTotalSent \in Nat
    /\ DROP_CONSUMED_ON_CRASH \in BOOLEAN
    /\ DROP_SENT_ON_CRASH \in BOOLEAN

Nodes == 1..N

\* Matches LedgerBase.__init__ in experiment.py:
\*   init = [Q // N] * N; init[0] += Q - sum(init)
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
    consumed,          \* consumed[i]: WAL-durable monotone local consumption count
    dispensed,         \* dispensed[i]: ghost/oracle count of units irrevocably committed to clients
    sent,              \* sent[i][j]: WAL-durable monotone cumulative units sent i -> j
    recv,              \* recv[i][j]: volatile RAM high-water mark at i of units received from j (wiped to 0 on crash)
    max_recv,          \* max_recv[i][j]: ghost/oracle historical max cumulative units ever delivered to i from j
    net,               \* Asynchronous network pool supporting arbitrary loss, duplication, reordering, and partitions
    wal_consumed_hist, \* Ghost WAL high-water mark for strict consumed monotonicity check
    wal_sent_hist      \* Ghost WAL high-water mark for strict sent monotonicity check

vars == <<consumed, dispensed, sent, recv, max_recv, net, wal_consumed_hist, wal_sent_hist>>

-----------------------------------------------------------------------------
(* Derived Ledger Quantities *)

TotalInit      == SumVec(InitQuota)
SumSent(i)     == SumVec(sent[i])
SumRecv(i)     == SumVec(recv[i])
SumMaxRecv(i)  == SumVec(max_recv[i])

\* Local spendable balance (may temporarily be negative after an importer crash wipes recv[i][*])
Avail(i)       == InitQuota[i] + SumRecv(i) - SumSent(i) - consumed[i]

TotalAvail     == SumSet(Nodes, [i \in Nodes |-> Avail(i)])
TotalInFlight  == SumSet(Nodes, [i \in Nodes |-> SumSet(Nodes, [j \in Nodes |-> sent[i][j] - recv[j][i]])])
TotalConsumed  == SumVec(consumed)
TotalDispensed == SumVec(dispensed)
TotalSent      == SumMat(sent)

-----------------------------------------------------------------------------
(* Initial State *)

Init ==
    /\ consumed          = [i \in Nodes |-> 0]
    /\ dispensed         = [i \in Nodes |-> 0]
    /\ sent              = [i \in Nodes |-> [j \in Nodes |-> 0]]
    /\ recv              = [i \in Nodes |-> [j \in Nodes |-> 0]]
    /\ max_recv          = [i \in Nodes |-> [j \in Nodes |-> 0]]
    /\ net               = {}
    /\ wal_consumed_hist = [i \in Nodes |-> 0]
    /\ wal_sent_hist     = [i \in Nodes |-> [j \in Nodes |-> 0]]

-----------------------------------------------------------------------------
(* Protocol & Environment Transitions *)

\* Local unit consumption: requires strictly positive local available credit, writes WAL before commit.
Consume(i) ==
    /\ Avail(i) >= 1
    /\ LET v == consumed[i] + 1 IN
       /\ consumed'          = [consumed EXCEPT ![i] = v]
       /\ dispensed'         = [dispensed EXCEPT ![i] = @ + 1]
       /\ wal_consumed_hist' = [wal_consumed_hist EXCEPT ![i] = Max(@, v)]
    /\ UNCHANGED <<sent, recv, max_recv, net, wal_sent_hist>>

\* Asynchronous cumulative credit transfer i -> j: deducts locally via WAL, emits cumulative counter s.
Transfer(i, j) ==
    /\ i /= j
    /\ Avail(i) >= 1
    /\ TotalSent < MaxTotalSent
    /\ LET s_val == sent[i][j] + 1 IN
       /\ sent'          = [sent EXCEPT ![i][j] = s_val]
       /\ wal_sent_hist' = [wal_sent_hist EXCEPT ![i][j] = Max(@, s_val)]
       /\ net'           = net \cup {[src |-> i, dst |-> j, s |-> s_val]}
    /\ UNCHANGED <<consumed, dispensed, recv, max_recv, wal_consumed_hist>>

\* Idempotent cumulative delivery: takes high-water mark Max(recv, msg.s) and retains msg in net
\* to model unbounded packet duplication and arbitrary out-of-order replay.
Deliver(msg) ==
    /\ msg \in net
    /\ LET r_val == Max(recv[msg.dst][msg.src], msg.s) IN
       /\ recv'     = [recv EXCEPT ![msg.dst][msg.src] = r_val]
       /\ max_recv' = [max_recv EXCEPT ![msg.dst][msg.src] = Max(@, r_val)]
    /\ UNCHANGED <<consumed, dispensed, sent, net, wal_consumed_hist, wal_sent_hist>>

\* Arbitrary packet loss / network partition drop.
Drop(msg) ==
    /\ msg \in net
    /\ net' = net \ {msg}
    /\ UNCHANGED <<consumed, dispensed, sent, recv, max_recv, wal_consumed_hist, wal_sent_hist>>

\* Local anti-entropy cumulative state retransmission.
Retransmit(i, j) ==
    /\ i /= j
    /\ sent[i][j] > 0
    /\ net' = net \cup {[src |-> i, dst |-> j, s |-> sent[i][j]]}
    /\ UNCHANGED <<consumed, dispensed, sent, recv, max_recv, wal_consumed_hist, wal_sent_hist>>

\* Crash and reboot of node i: always wipes volatile RAM recv[i][*] to 0.
\* Durable WAL preserves consumed[i] and sent[i][*] unless negative-control fault flags are active.
CrashReboot(i) ==
    /\ recv'     = [recv EXCEPT ![i] = [j \in Nodes |-> 0]]
    /\ consumed' = IF DROP_CONSUMED_ON_CRASH
                   THEN [consumed EXCEPT ![i] = 0]
                   ELSE consumed
    /\ sent'     = IF DROP_SENT_ON_CRASH
                   THEN [sent EXCEPT ![i] = [j \in Nodes |-> 0]]
                   ELSE sent
    /\ UNCHANGED <<dispensed, max_recv, net, wal_consumed_hist, wal_sent_hist>>

Next ==
    \/ \E i \in Nodes : Consume(i)
    \/ \E i, j \in Nodes : Transfer(i, j)
    \/ \E msg \in net : Deliver(msg)
    \/ \E msg \in net : Drop(msg)
    \/ \E i, j \in Nodes : Retransmit(i, j)
    \/ \E i \in Nodes : CrashReboot(i)

Spec == Init /\ [][Next]_vars

-----------------------------------------------------------------------------
(* Safety Invariants *)

ValBound == Q + MaxTotalSent + 1

TypeOK ==
    /\ DOMAIN consumed = Nodes
    /\ DOMAIN dispensed = Nodes
    /\ DOMAIN wal_consumed_hist = Nodes
    /\ \A i \in Nodes :
        /\ consumed[i] \in 0..ValBound
        /\ dispensed[i] \in 0..ValBound
        /\ wal_consumed_hist[i] \in 0..ValBound
    /\ DOMAIN sent = Nodes
    /\ DOMAIN recv = Nodes
    /\ DOMAIN max_recv = Nodes
    /\ DOMAIN wal_sent_hist = Nodes
    /\ \A i \in Nodes :
        /\ DOMAIN sent[i] = Nodes
        /\ DOMAIN recv[i] = Nodes
        /\ DOMAIN max_recv[i] = Nodes
        /\ DOMAIN wal_sent_hist[i] = Nodes
        /\ sent[i][i] = 0
        /\ recv[i][i] = 0
        /\ max_recv[i][i] = 0
        /\ \A j \in Nodes :
            /\ sent[i][j] \in 0..MaxTotalSent
            /\ recv[i][j] \in 0..MaxTotalSent
            /\ max_recv[i][j] \in 0..MaxTotalSent
            /\ wal_sent_hist[i][j] \in 0..MaxTotalSent
    /\ net \subseteq Messages
    /\ \A m \in net : m.src /= m.dst

\* Never dispense or record more total consumption than initial cluster endowment.
NoOversell ==
    /\ TotalConsumed <= TotalInit
    /\ TotalDispensed <= TotalInit

\* Every edge's volatile receive water-mark is bounded by the sender's durable sent counter.
CausalRecvBound ==
    \A i, j \in Nodes :
        /\ 0 <= recv[i][j]
        /\ recv[i][j] <= sent[j][i]

\* Global conservation law: available + in-flight + consumed == initial mass, matching external oracle.
ExactMassConservation ==
    /\ TotalAvail + TotalInFlight + TotalConsumed = TotalInit
    /\ TotalAvail + TotalInFlight + TotalDispensed = TotalInit
    /\ \A i \in Nodes : consumed[i] = dispensed[i]

\* Local spending (consumed + sent) never exceeds initial quota plus cumulative quota actually delivered.
RealizedLocalSupplyBound ==
    \A i \in Nodes :
        consumed[i] + SumSent(i) <= InitQuota[i] + SumMaxRecv(i)

\* Durable WAL state never regresses across crashes/reboots.
MonotoneWAL ==
    /\ \A i \in Nodes : consumed[i] >= wal_consumed_hist[i]
    /\ \A i, j \in Nodes : sent[i][j] >= wal_sent_hist[i][j]

=============================================================================
