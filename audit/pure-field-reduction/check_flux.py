"""Enumerate one directed edge with immediate cumulative receipts or lost receipts."""

from collections import Counter
from itertools import product

SAMPLES = (3, 8, 15)
SENT = SAMPLES[-1]
EVENTS = tuple(product(SAMPLES, (False, True)))


def require(condition, context):
    if not condition:
        raise AssertionError(context)


def advance(state, event):
    received, confirmed = state
    sample, delivered = event
    received = max(received, sample)
    # Each successful receipt reports the current watermark, even for a stale sample.
    if delivered:
        confirmed = received
    return received, confirmed


def check_prefix(trace):
    state = (0, 0)
    credited = 0
    for event in trace:
        previous = state[0]
        state = advance(state, event)
        credited += state[0] - previous
        require(0 <= state[1] <= state[0] <= SENT, trace)
    received, confirmed = state
    require(received == credited == max((s for s, _ in trace), default=0), trace)
    gap = SENT - received
    estimate = SENT - confirmed
    require(estimate - gap == received - confirmed, trace)
    # A final full delivery suffices for credit, independently of its receipt.
    require(advance(state, (SENT, False)) == (SENT, confirmed), trace)
    require(advance(state, (SENT, True)) == (SENT, SENT), trace)
    return gap, estimate


def main():
    totals = Counter()
    print("samples=3,8,15 sent=15 receipts=lost|delivered")
    print("length prefixes different fully_received_but_unconfirmed incomplete")
    for length in range(5):
        row = Counter()
        for trace in product(EVENTS, repeat=length):
            gap, estimate = check_prefix(trace)
            row["prefixes"] += 1
            row["different"] += gap != estimate
            row["unconfirmed"] += gap == 0 and estimate > 0
            row["incomplete"] += gap > 0
        print(length, row["prefixes"], row["different"], row["unconfirmed"], row["incomplete"])
        totals.update(row)
    observed = tuple(totals[k] for k in ("prefixes", "different", "unconfirmed", "incomplete"))
    print("total", *observed)
    require(observed[:3] == (1555, 273, 220), observed)
    print("forced_final_15: all received=15; successful receipt also confirms 15")

    # Negative controls change just one assumption at a time.
    lost = advance((0, 0), (SENT, False))
    require(lost[1] == 0 and lost[0] == SENT, lost)
    print("lost_receipt: empty and full delivery both allow confirmed=0")
    pair = (SENT, SENT)
    require(max(pair) == SENT and sum(pair) > SENT, pair)
    print("duplicate_15: max=%d naive_sum=%d" % (max(pair), sum(pair)))
    # Receiver alone reboots. The sender still has the previous receipt.
    before = advance((0, 0), (SENT, True))
    rebooted = (0, before[1])
    require(rebooted[0] < rebooted[1], rebooted)
    print("receiver_reset_before_new_epoch_report: gap=%d estimate=%d" %
          (SENT - rebooted[0], SENT - rebooted[1]))
    print("checks=PASS")


if __name__ == "__main__":
    main()
