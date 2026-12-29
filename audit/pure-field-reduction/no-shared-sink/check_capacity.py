"""A finite abstract example. No Go bindings, network, clocks or external services."""

from collections import deque
from itertools import combinations
from typing import NamedTuple


NEW, RESERVED, ACTIVE, STOPPED, RETURNED = range(5)
OWNERS = (0, 0, 1, 1)  # Four distinct attempts of one immutable logical operation.
BASELINE = "baseline"


class State(NamedTuple):
    phase: tuple = (NEW,) * len(OWNERS)
    sent: tuple = (0, 0)     # indexed by source
    recv: tuple = (0, 0)     # indexed by destination
    peak: tuple = (0, 0)     # proof only, never used for admission
    restarted: int = -1
    lost: bool = False       # node 0 can no longer perform local actions
    extra: tuple = (0, 0)    # only negative controls create unjustified credit
    uncharged: bool = False  # only the reply-reuse control starts an unpaid attempt


def put(row, index, value):
    return row[:index] + (value,) + row[index + 1:]


def held(s, i):
    return sum(owner == i and RESERVED <= p <= STOPPED
               for owner, p in zip(OWNERS, s.phase))


def free(s, i, initial):
    return initial[i] + s.recv[i] - s.sent[i] - held(s, i) + s.extra[i]


def active(s):
    return s.phase.count(ACTIVE) + int(s.uncharged)


def require(condition, details):
    if not condition:
        raise AssertionError(details)


def actions(s, initial, policy):
    # A stop is a physical event. Only its later final evidence releases credit.
    for a, (i, p) in enumerate(zip(OWNERS, s.phase)):
        if p == ACTIVE:
            yield f"stop({a})", s._replace(phase=put(s.phase, a, STOPPED))
        if i == 0 and s.lost:
            continue
        if p == NEW and free(s, i, initial) > 0:
            yield f"reserve({a})", s._replace(phase=put(s.phase, a, RESERVED))
        if p == RESERVED:
            yield f"start_once({a})", s._replace(phase=put(s.phase, a, ACTIVE))
        if p == STOPPED:
            yield f"prove_stop({a})", s._replace(phase=put(s.phase, a, RETURNED))
        if p == RETURNED and policy == "reply_as_launch" and not s.uncharged:
            yield f"reuse_OK({a})", s._replace(uncharged=True)
        if p == RETURNED and policy == "repeat_release" and not any(s.extra):
            yield f"release_again({a})", s._replace(extra=put(s.extra, i, 1))

    for i in (0, 1):
        if i == 0 and s.lost:
            continue
        if sum(s.sent) < 2 and free(s, i, initial) > 0:
            yield f"send({i})", s._replace(sent=put(s.sent, i, s.sent[i] + 1))
        # Any previously emitted cumulative sample may arrive, even after loss.
        for v in range(1, s.sent[1-i] + 1):
            yield f"receive({i},{v})", s._replace(
                recv=put(s.recv, i, max(s.recv[i], v)),
                peak=put(s.peak, i, max(s.peak[i], v)))
        if s.restarted < 0:
            yield f"restart({i})", s._replace(recv=put(s.recv, i, 0), restarted=i)
        if policy == "send_as_release" and s.sent[i] and not any(s.extra):
            yield f"refund_sender({i})", s._replace(extra=put(s.extra, i, 1))

    # Loss is permanent. Historical state remains only for the audit and old packets.
    if not s.lost:
        yield "lose_disk(0)", s._replace(lost=True)
    if not any(s.extra):
        if policy == "timeout" and not s.lost and ACTIVE in s.phase[:2]:
            yield "timeout_reissue(1)", s._replace(extra=(0, 1))
        if policy == "replace_lost" and s.lost and s.recv[1] == 0:
            yield "replace_unknown(1)", s._replace(extra=(0, 1))


def check(s, initial):
    for i in (0, 1):
        require(0 <= s.recv[i] <= s.peak[i] <= s.sent[1-i], s)
        require(held(s, i) + s.sent[i] <= initial[i] + s.peak[i], s)
    require(active(s) <= held(s, 0) + held(s, 1) <= sum(initial), s)


def search(initial, policy=BASELINE):
    """Search to closure, or to the first real activity violation in a control."""
    origin = State()
    queue = deque([origin])
    parent = {origin: None}
    peak_active = 0
    debt = replay = two_runs = pending_stop = False
    while queue:
        s = queue.popleft()
        if policy == BASELINE:
            check(s, initial)
        if active(s) > sum(initial):
            trace = []
            end = s
            while parent[s] is not None:
                s, event = parent[s]
                trace.append(event)
            return list(reversed(trace)), active(end)
        peak_active = max(peak_active, active(s))
        debt |= any(free(s, i, initial) < 0 for i in (0, 1))
        pending_stop |= STOPPED in s.phase
        two_runs |= ACTIVE in s.phase[:2] and ACTIVE in s.phase[2:]
        for event, t in actions(s, initial, policy):
            replay |= any(s.recv[i] < s.peak[i] == t.recv[i] for i in (0, 1))
            if t not in parent:
                parent[t] = (s, event)
                queue.append(t)
    require(policy == BASELINE, ("missing counterexample", policy))
    require(debt and replay and pending_stop and peak_active == sum(initial), initial)
    require(two_runs == (sum(initial) == 2), initial)
    print(f"initial={initial} states={len(parent)} max_active={peak_active} "
          f"both_nodes_active={two_runs} debt={debt} replay={replay} stopped_held={pending_stop}")


def replay_trace(initial, policy, events):
    s = State()
    readings = []
    for event in events:
        s = dict(actions(s, initial, policy))[event]
        if policy == BASELINE:
            check(s, initial)
        readings.append((active(s), free(s, 1, initial)))
    return readings


def examples():
    # Restart leaves the already running work charged, even during a negative balance.
    positive = ("send(0)", "receive(1,1)", "reserve(2)", "start_once(2)",
                "reserve(3)", "start_once(3)", "restart(1)", "receive(1,1)",
                "stop(2)", "prove_stop(2)")
    readings = replay_trace((1, 1), BASELINE, positive)
    require(readings[-5:] == [(2, 0), (2, -1), (2, 0), (1, 0), (1, 1)], readings)
    print("restart_example (active,free_at_1) before_restart..proof:", readings[-5:])

    # No work survived the loss. A delayed legitimate packet alone defeats reissue.
    late = ("send(0)", "lose_disk(0)", "replace_unknown(1)", "receive(1,1)",
            "reserve(2)", "start_once(2)", "reserve(3)", "start_once(3)")
    readings = replay_trace((1, 0), "replace_lost", late)
    require(readings[-1] == (2, 0), readings)
    print("late_after_loss active=2 capacity=1: " + " -> ".join(late))


def reserve_floor():
    # Count only protected non-lendable capacity at idle healthy nodes.
    b = (3, 2, 2, 1)
    for f in range(3):
        outcomes = [sum(b) - sum(b[i] for i in failed)
                    for k in range(f + 1) for failed in combinations(range(len(b)), k)]
        bound = sum(b) - sum(sorted(b, reverse=True)[:f])
        require(min(outcomes) == bound, outcomes)
        print(f"protected={b} failures_at_most={f} subsets={len(outcomes)} floor={bound}")


def main():
    for initial in ((1, 1), (1, 0)):
        search(initial)
    for policy in ("timeout", "repeat_release", "reply_as_launch",
                   "send_as_release", "replace_lost"):
        trace, count = search((1, 0), policy)
        require(count == 2, trace)
        print(f"{policy} active={count} capacity=1: " + " -> ".join(trace))
    examples()
    reserve_floor()
    # A set-valued logical effect and an additive effect of the same two attempts.
    writes = [("x", "v"), ("x", "v")]
    require(len(set(writes)) == 1 and len(writes) == 2, writes)
    print(f"same_effect attempts={len(writes)} joined={len(set(writes))} additive={len(writes)}")
    print("checks=PASS")


if __name__ == "__main__":
    main()
