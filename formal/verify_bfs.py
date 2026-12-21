#!/usr/bin/env python3
"""
Zero-dependency, pure-stdlib exhaustive BFS model checker for the
Zero-Global-Time Conservation Field TLA+ specifications:
  1. ConservationField.cfg               (positive exhaustive proof)
  2. ConservationFieldWriteOff.cfg       (fenced + unfenced disk-burn write-off exhaustive proof)
  3. ConservationField_NoWAL_Consumed.cfg (negative control: missing consumed WAL -> oversell)
  4. ConservationField_NoWAL_Sent.cfg    (negative control: missing sent WAL -> causal bound breach)

Run in isolated stdlib mode:
    python3 -I formal/verify_bfs.py
"""
from collections import deque
import sys
import time


def make_init_quota(n: int, q: int) -> tuple[int, ...]:
    base = [q // n] * n
    base[0] += q - sum(base)
    return tuple(base)


def build_msg_tables(n: int, max_total_sent: int):
    msg_to_bit: dict[tuple[int, int, int], int] = {}
    bit_to_msg: dict[int, tuple[int, int, int]] = {}
    idx = 0
    for i in range(n):
        for j in range(n):
            if i != j:
                for s_val in range(1, max_total_sent + 1):
                    bit = 1 << idx
                    msg = (i, j, s_val)
                    msg_to_bit[msg] = bit
                    bit_to_msg[bit] = msg
                    idx += 1
    return msg_to_bit, bit_to_msg


def format_net(net_mask: int, bit_to_msg: dict[int, tuple[int, int, int]]) -> str:
    items = []
    m = net_mask
    while m:
        lsb = m & -m
        src, dst, s_val = bit_to_msg[lsb]
        items.append(f"[src |-> {src + 1}, dst |-> {dst + 1}, s |-> {s_val}]")
        m ^= lsb
    return "{" + ", ".join(items) + "}"


def reconstruct_trace(end_state, parents: dict) -> list[tuple[str, tuple]]:
    trace = []
    cur = end_state
    while cur is not None:
        prev, action = parents[cur]
        trace.append((action, cur))
        cur = prev
    trace.reverse()
    return trace


def check_conservation_field_invariants(
    state: tuple,
    n: int,
    q: int,
    max_total_sent: int,
    init_quota: tuple[int, ...],
    active_invariants: tuple[str, ...],
) -> list[str]:
    (
        consumed,
        dispensed,
        sent,
        recv,
        max_recv,
        net_mask,
        wal_consumed_hist,
        wal_sent_hist,
    ) = state
    val_bound = q + max_total_sent + 1
    total_init = sum(init_quota)
    violated: list[str] = []

    if "TypeOK" in active_invariants:
        ok = (
            all(0 <= x <= val_bound for x in consumed)
            and all(0 <= x <= val_bound for x in dispensed)
            and all(0 <= x <= val_bound for x in wal_consumed_hist)
            and all(0 <= x <= max_total_sent for x in sent)
            and all(0 <= x <= max_total_sent for x in recv)
            and all(0 <= x <= max_total_sent for x in max_recv)
            and all(0 <= x <= max_total_sent for x in wal_sent_hist)
            and all(
                sent[i * n + i] == 0 and recv[i * n + i] == 0 and max_recv[i * n + i] == 0
                for i in range(n)
            )
        )
        if not ok:
            violated.append("TypeOK")

    total_consumed = sum(consumed)
    total_dispensed = sum(dispensed)

    if "NoOversell" in active_invariants:
        if not (total_consumed <= total_init and total_dispensed <= total_init):
            violated.append("NoOversell")

    if "CausalRecvBound" in active_invariants:
        causal_ok = True
        for i in range(n):
            for j in range(n):
                r_ij = recv[i * n + j]
                s_ji = sent[j * n + i]
                if not (0 <= r_ij <= s_ji):
                    causal_ok = False
                    break
            if not causal_ok:
                break
        if not causal_ok:
            violated.append("CausalRecvBound")

    if "ExactMassConservation" in active_invariants:
        total_avail = 0
        total_in_flight = 0
        for i in range(n):
            row_s = sum(sent[i * n : (i + 1) * n])
            row_r = sum(recv[i * n : (i + 1) * n])
            total_avail += init_quota[i] + row_r - row_s - consumed[i]
            for j in range(n):
                total_in_flight += sent[i * n + j] - recv[j * n + i]
        if not (
            total_avail + total_in_flight + total_consumed == total_init
            and total_avail + total_in_flight + total_dispensed == total_init
            and consumed == dispensed
        ):
            violated.append("ExactMassConservation")

    if "RealizedLocalSupplyBound" in active_invariants:
        supply_ok = True
        for i in range(n):
            spent_i = consumed[i] + sum(sent[i * n : (i + 1) * n])
            supply_i = init_quota[i] + sum(max_recv[i * n : (i + 1) * n])
            if spent_i > supply_i:
                supply_ok = False
                break
        if not supply_ok:
            violated.append("RealizedLocalSupplyBound")

    if "MonotoneWAL" in active_invariants:
        mono_ok = all(consumed[i] >= wal_consumed_hist[i] for i in range(n)) and all(
            sent[idx] >= wal_sent_hist[idx] for idx in range(n * n)
        )
        if not mono_ok:
            violated.append("MonotoneWAL")

    return violated


def run_conservation_field_bfs(
    name: str,
    n: int,
    q: int,
    max_total_sent: int,
    drop_consumed_on_crash: bool,
    drop_sent_on_crash: bool,
    active_invariants: tuple[str, ...],
    record_parents: bool = False,
) -> dict:
    t0 = time.monotonic()
    init_quota = make_init_quota(n, q)
    msg_to_bit, bit_to_msg = build_msg_tables(n, max_total_sent)

    z_vec = (0,) * n
    z_mat = (0,) * (n * n)
    init_state = (z_vec, z_vec, z_mat, z_mat, z_mat, 0, z_vec, z_mat)

    visited = {init_state}
    parents = {init_state: (None, "Init")} if record_parents else None

    init_viol = check_conservation_field_invariants(
        init_state, n, q, max_total_sent, init_quota, active_invariants
    )
    if init_viol:
        return {
            "name": name,
            "distinct_states": 1,
            "states_generated": 1,
            "depth": 1,
            "elapsed_s": time.monotonic() - t0,
            "violated": init_viol,
            "trace": [("Init", init_state)],
            "bit_to_msg": bit_to_msg,
        }

    queue = deque([(init_state, 1)])
    states_generated = 1
    max_depth = 1
    min_avail_seen = min(init_quota)

    while queue:
        state, depth = queue.popleft()
        if depth > max_depth:
            max_depth = depth
        (
            consumed,
            dispensed,
            sent,
            recv,
            max_recv,
            net_mask,
            wal_consumed_hist,
            wal_sent_hist,
        ) = state

        avails = [
            init_quota[i]
            + sum(recv[i * n : (i + 1) * n])
            - sum(sent[i * n : (i + 1) * n])
            - consumed[i]
            for i in range(n)
        ]
        cur_min_avail = min(avails)
        if cur_min_avail < min_avail_seen:
            min_avail_seen = cur_min_avail
        total_sent = sum(sent)

        next_states: list[tuple[str, tuple]] = []

        # 1. Consume(i)
        for i in range(n):
            if avails[i] >= 1:
                v = consumed[i] + 1
                c2 = consumed[:i] + (v,) + consumed[i + 1 :]
                d2 = dispensed[:i] + (dispensed[i] + 1,) + dispensed[i + 1 :]
                wh_v = wal_consumed_hist[i] if wal_consumed_hist[i] >= v else v
                wc2 = wal_consumed_hist[:i] + (wh_v,) + wal_consumed_hist[i + 1 :]
                next_states.append(
                    (
                        f"Consume({i + 1})",
                        (c2, d2, sent, recv, max_recv, net_mask, wc2, wal_sent_hist),
                    )
                )

        # 2. Transfer(i, j)
        if total_sent < max_total_sent:
            for i in range(n):
                if avails[i] >= 1:
                    for j in range(n):
                        if i != j:
                            idx = i * n + j
                            s_val = sent[idx] + 1
                            s2 = sent[:idx] + (s_val,) + sent[idx + 1 :]
                            ws_v = wal_sent_hist[idx] if wal_sent_hist[idx] >= s_val else s_val
                            ws2 = wal_sent_hist[:idx] + (ws_v,) + wal_sent_hist[idx + 1 :]
                            nm2 = net_mask | msg_to_bit[(i, j, s_val)]
                            next_states.append(
                                (
                                    f"Transfer({i + 1}, {j + 1})",
                                    (
                                        consumed,
                                        dispensed,
                                        s2,
                                        recv,
                                        max_recv,
                                        nm2,
                                        wal_consumed_hist,
                                        ws2,
                                    ),
                                )
                            )

        # 3. Deliver(msg)
        m = net_mask
        while m:
            lsb = m & -m
            src, dst, s_val = bit_to_msg[lsb]
            idx = dst * n + src
            r_val = recv[idx] if recv[idx] >= s_val else s_val
            r2 = recv if r_val == recv[idx] else (recv[:idx] + (r_val,) + recv[idx + 1 :])
            mr_val = max_recv[idx] if max_recv[idx] >= r_val else r_val
            mr2 = (
                max_recv
                if mr_val == max_recv[idx]
                else (max_recv[:idx] + (mr_val,) + max_recv[idx + 1 :])
            )
            next_states.append(
                (
                    f"Deliver([src |-> {src + 1}, dst |-> {dst + 1}, s |-> {s_val}])",
                    (
                        consumed,
                        dispensed,
                        sent,
                        r2,
                        mr2,
                        net_mask,
                        wal_consumed_hist,
                        wal_sent_hist,
                    ),
                )
            )
            m ^= lsb

        # 4. Drop(msg)
        m = net_mask
        while m:
            lsb = m & -m
            src, dst, s_val = bit_to_msg[lsb]
            nm2 = net_mask & ~lsb
            next_states.append(
                (
                    f"Drop([src |-> {src + 1}, dst |-> {dst + 1}, s |-> {s_val}])",
                    (
                        consumed,
                        dispensed,
                        sent,
                        recv,
                        max_recv,
                        nm2,
                        wal_consumed_hist,
                        wal_sent_hist,
                    ),
                )
            )
            m ^= lsb

        # 5. Retransmit(i, j)
        for i in range(n):
            for j in range(n):
                if i != j:
                    s_val = sent[i * n + j]
                    if s_val > 0:
                        nm2 = net_mask | msg_to_bit[(i, j, s_val)]
                        next_states.append(
                            (
                                f"Retransmit({i + 1}, {j + 1})",
                                (
                                    consumed,
                                    dispensed,
                                    sent,
                                    recv,
                                    max_recv,
                                    nm2,
                                    wal_consumed_hist,
                                    wal_sent_hist,
                                ),
                            )
                        )

        # 6. CrashReboot(i)
        for i in range(n):
            lo, hi = i * n, (i + 1) * n
            r2 = recv[:lo] + z_vec + recv[hi:]
            c2 = (consumed[:i] + (0,) + consumed[i + 1 :]) if drop_consumed_on_crash else consumed
            s2 = (sent[:lo] + z_vec + sent[hi:]) if drop_sent_on_crash else sent
            next_states.append(
                (
                    f"CrashReboot({i + 1})",
                    (c2, dispensed, s2, r2, max_recv, net_mask, wal_consumed_hist, wal_sent_hist),
                )
            )

        for action_label, s2 in next_states:
            states_generated += 1
            if s2 not in visited:
                visited.add(s2)
                if parents is not None:
                    parents[s2] = (state, action_label)
                viol = check_conservation_field_invariants(
                    s2, n, q, max_total_sent, init_quota, active_invariants
                )
                if viol:
                    all_invs = (
                        "TypeOK",
                        "NoOversell",
                        "CausalRecvBound",
                        "ExactMassConservation",
                        "RealizedLocalSupplyBound",
                        "MonotoneWAL",
                    )
                    trace = reconstruct_trace(s2, parents) if parents is not None else []
                    trace_viol_set: list[str] = []
                    for _, st_step in trace:
                        for v_name in check_conservation_field_invariants(
                            st_step, n, q, max_total_sent, init_quota, all_invs
                        ):
                            if v_name not in trace_viol_set:
                                trace_viol_set.append(v_name)
                    return {
                        "name": name,
                        "distinct_states": len(visited),
                        "states_generated": states_generated,
                        "depth": depth + 1,
                        "elapsed_s": time.monotonic() - t0,
                        "violated": viol,
                        "violated_along_trace": trace_viol_set,
                        "trace": trace,
                        "bit_to_msg": bit_to_msg,
                    }
                queue.append((s2, depth + 1))

    return {
        "name": name,
        "distinct_states": len(visited),
        "states_generated": states_generated,
        "depth": max_depth,
        "min_avail_seen": min_avail_seen,
        "elapsed_s": time.monotonic() - t0,
        "violated": [],
        "trace": [],
        "bit_to_msg": bit_to_msg,
    }


def check_writeoff_invariants(
    state: tuple,
    n: int,
    q: int,
    max_total_sent: int,
    exposure_limit: int,
    exposure_bound: int,
    init_quota: tuple[int, ...],
) -> list[str]:
    consumed, sent, recv, max_recv, net_mask, burned, fenced, reissued, reissued_to = state
    max_val = 2 * q + exposure_bound + max_total_sent + 1
    total_init = sum(init_quota)
    violated: list[str] = []

    type_ok = (
        all(0 <= x <= max_val for x in consumed)
        and all(0 <= x <= max_val for x in reissued)
        and all(0 <= x <= max_val for x in reissued_to)
        and all((not fenced[i]) or burned[i] for i in range(n))
        and all(burned[i] or reissued[i] == 0 for i in range(n))
        and all(0 <= x <= max_total_sent for x in sent)
        and all(0 <= x <= max_total_sent for x in recv)
        and all(0 <= x <= max_total_sent for x in max_recv)
        and all(
            sent[i * n + i] == 0 and recv[i * n + i] == 0 and max_recv[i * n + i] == 0
            for i in range(n)
        )
    )
    if not type_ok:
        violated.append("TypeOK")

    causal_ok = all(
        0 <= recv[i * n + j] <= sent[j * n + i] for i in range(n) for j in range(n)
    )
    if not causal_ok:
        violated.append("CausalRecvBound")

    supply_ok = all(
        consumed[i] + sum(sent[i * n : (i + 1) * n])
        <= init_quota[i] + reissued_to[i] + sum(max_recv[i * n : (i + 1) * n])
        for i in range(n)
    )
    if not supply_ok:
        violated.append("RealizedLocalSupplyBound")

    row_sent = [sum(sent[i * n : (i + 1) * n]) for i in range(n)]
    col_sent = [sum(sent[j * n + i] for j in range(n)) for i in range(n)]
    row_recv = [sum(recv[i * n : (i + 1) * n]) for i in range(n)]

    avails = [
        init_quota[i] + reissued_to[i] + row_recv[i] - row_sent[i] - consumed[i]
        for i in range(n)
    ]
    wal_unspent = [
        init_quota[i] + reissued_to[i] + col_sent[i] - row_sent[i] - consumed[i]
        for i in range(n)
    ]

    total_avail = sum(avails)
    total_in_flight = sum(
        sent[i * n + j] - recv[j * n + i] for i in range(n) for j in range(n)
    )
    total_consumed = sum(consumed)
    total_reissued = sum(reissued)

    if not (
        total_reissued == sum(reissued_to)
        and total_avail + total_in_flight + total_consumed == total_init + total_reissued
        and all(w >= 0 for w in wal_unspent)
    ):
        violated.append("WriteOffMassConservation")

    total_unfenced_reissued = sum(
        reissued[d] for d in range(n) if burned[d] and not fenced[d]
    )
    node_overlap = [max(0, reissued[d] - wal_unspent[d]) for d in range(n)]
    total_zombie_overlap = sum(node_overlap)
    excess_consumption = max(0, total_consumed - total_init)

    fenced_ok = ((total_unfenced_reissued != 0) or (total_consumed <= total_init)) and all(
        (not fenced[d]) or (reissued[d] <= wal_unspent[d] and node_overlap[d] == 0)
        for d in range(n)
    )
    if not fenced_ok:
        violated.append("FencedNoOversell")

    bounded_ok = (
        excess_consumption <= total_zombie_overlap <= total_unfenced_reissued <= exposure_bound
        and all(
            (not (burned[d] and not fenced[d])) or (node_overlap[d] <= exposure_limit)
            for d in range(n)
        )
    )
    if not bounded_ok:
        violated.append("BoundedZombieExposure")

    total_wal_unspent = sum(wal_unspent)
    reconciled_liability = max(0, total_reissued - total_wal_unspent)
    non_zombie_slack = sum(
        wal_unspent[i]
        if not burned[i]
        else (wal_unspent[i] - reissued[i] if fenced[i] else 0)
        for i in range(n)
    )
    drained_cond = non_zombie_slack == 0 and all(
        (not (burned[d] and not fenced[d])) or (reissued[d] >= wal_unspent[d])
        for d in range(n)
    )
    reconcile_ok = (reconciled_liability == excess_consumption) and (
        (not drained_cond) or (total_zombie_overlap == excess_consumption)
    )
    if not reconcile_ok:
        violated.append("DeterministicReconciliation")

    return violated


def run_writeoff_bfs(
    name: str,
    n: int,
    q: int,
    max_total_sent: int,
    exposure_limit: int,
    exposure_bound: int,
) -> dict:
    t0 = time.monotonic()
    init_quota = make_init_quota(n, q)
    msg_to_bit, _ = build_msg_tables(n, max_total_sent)

    z_vec = (0,) * n
    f_vec = (False,) * n
    z_mat = (0,) * (n * n)
    init_state = (z_vec, z_mat, z_mat, z_mat, 0, f_vec, f_vec, z_vec, z_vec)

    visited = {init_state}
    init_viol = check_writeoff_invariants(
        init_state, n, q, max_total_sent, exposure_limit, exposure_bound, init_quota
    )
    if init_viol:
        return {
            "name": name,
            "distinct_states": 1,
            "states_generated": 1,
            "depth": 1,
            "elapsed_s": time.monotonic() - t0,
            "violated": init_viol,
        }

    queue = deque([(init_state, 1)])
    states_generated = 1
    max_depth = 1
    fenced_reissue_states = 0
    unfenced_zombie_overlap_states = 0

    # Precompute bit->msg list for fast iteration
    bits_and_msgs = [(bit, msg) for msg, bit in msg_to_bit.items()]
    bit_lookup = dict(bits_and_msgs)

    while queue:
        state, depth = queue.popleft()
        if depth > max_depth:
            max_depth = depth
        consumed, sent, recv, max_recv, net_mask, burned, fenced, reissued, reissued_to = state

        row_sent = [sum(sent[i * n : (i + 1) * n]) for i in range(n)]
        col_sent = [sum(sent[j * n + i] for j in range(n)) for i in range(n)]
        row_recv = [sum(recv[i * n : (i + 1) * n]) for i in range(n)]
        avails = [
            init_quota[i] + reissued_to[i] + row_recv[i] - row_sent[i] - consumed[i]
            for i in range(n)
        ]
        wal_unspent = [
            init_quota[i] + reissued_to[i] + col_sent[i] - row_sent[i] - consumed[i]
            for i in range(n)
        ]
        total_sent = sum(row_sent)
        live_count = sum(1 for i in range(n) if not burned[i])
        total_unfenced_reissued = sum(
            reissued[d] for d in range(n) if burned[d] and not fenced[d]
        )

        if any(fenced[d] and reissued[d] > 0 for d in range(n)):
            fenced_reissue_states += 1
        if sum(consumed) > sum(init_quota):
            unfenced_zombie_overlap_states += 1

        next_states: list[tuple] = []

        # 1. Consume(i)
        for i in range(n):
            if (not fenced[i]) and avails[i] >= 1:
                c2 = consumed[:i] + (consumed[i] + 1,) + consumed[i + 1 :]
                next_states.append(
                    (c2, sent, recv, max_recv, net_mask, burned, fenced, reissued, reissued_to)
                )

        # 2. Transfer(i, j)
        if total_sent < max_total_sent:
            for i in range(n):
                if (not fenced[i]) and avails[i] >= 1:
                    for j in range(n):
                        if i != j and (not burned[j]):
                            idx = i * n + j
                            s_val = sent[idx] + 1
                            s2 = sent[:idx] + (s_val,) + sent[idx + 1 :]
                            nm2 = net_mask | msg_to_bit[(i, j, s_val)]
                            next_states.append(
                                (
                                    consumed,
                                    s2,
                                    recv,
                                    max_recv,
                                    nm2,
                                    burned,
                                    fenced,
                                    reissued,
                                    reissued_to,
                                )
                            )

        # 3. Deliver(msg)
        m = net_mask
        while m:
            lsb = m & -m
            src, dst, s_val = bit_lookup[lsb]
            idx = dst * n + src
            r_val = recv[idx] if recv[idx] >= s_val else s_val
            r2 = recv if r_val == recv[idx] else (recv[:idx] + (r_val,) + recv[idx + 1 :])
            mr_val = max_recv[idx] if max_recv[idx] >= r_val else r_val
            mr2 = (
                max_recv
                if mr_val == max_recv[idx]
                else (max_recv[:idx] + (mr_val,) + max_recv[idx + 1 :])
            )
            next_states.append(
                (consumed, sent, r2, mr2, net_mask, burned, fenced, reissued, reissued_to)
            )
            m ^= lsb

        # 4. Drop(msg)
        m = net_mask
        while m:
            lsb = m & -m
            nm2 = net_mask & ~lsb
            next_states.append(
                (consumed, sent, recv, max_recv, nm2, burned, fenced, reissued, reissued_to)
            )
            m ^= lsb

        # 5. Retransmit(i, j)
        for i in range(n):
            for j in range(n):
                if i != j:
                    s_val = sent[i * n + j]
                    if s_val > 0:
                        nm2 = net_mask | msg_to_bit[(i, j, s_val)]
                        next_states.append(
                            (
                                consumed,
                                sent,
                                recv,
                                max_recv,
                                nm2,
                                burned,
                                fenced,
                                reissued,
                                reissued_to,
                            )
                        )

        # 6. CrashReboot(i)
        for i in range(n):
            lo, hi = i * n, (i + 1) * n
            r2 = recv[:lo] + z_vec + recv[hi:]
            next_states.append(
                (consumed, sent, r2, max_recv, net_mask, burned, fenced, reissued, reissued_to)
            )

        # 7. BurnDisk(d) == BurnDiskFenced(d) \/ BurnDiskUnfenced(d)
        if live_count > 1:
            for d in range(n):
                if not burned[d]:
                    b2 = burned[:d] + (True,) + burned[d + 1 :]
                    f2 = fenced[:d] + (True,) + fenced[d + 1 :]
                    lo, hi = d * n, (d + 1) * n
                    r2 = recv[:lo] + z_vec + recv[hi:]
                    # BurnDiskFenced(d)
                    next_states.append(
                        (consumed, sent, r2, max_recv, net_mask, b2, f2, reissued, reissued_to)
                    )
                    # BurnDiskUnfenced(d)
                    next_states.append(
                        (consumed, sent, recv, max_recv, net_mask, b2, fenced, reissued, reissued_to)
                    )

        # 8. FencedWriteOff(d, r, k)
        max_k_fenced = q + exposure_bound
        for d in range(n):
            if burned[d] and fenced[d] and wal_unspent[d] > reissued[d]:
                rem = min(wal_unspent[d] - reissued[d], max_k_fenced)
                for r in range(n):
                    if not burned[r]:
                        for k in range(1, rem + 1):
                            re2 = reissued[:d] + (reissued[d] + k,) + reissued[d + 1 :]
                            rt2 = reissued_to[:r] + (reissued_to[r] + k,) + reissued_to[r + 1 :]
                            next_states.append(
                                (consumed, sent, recv, max_recv, net_mask, burned, fenced, re2, rt2)
                            )

        # 9. CompensableReissue(d, r, k)
        for d in range(n):
            if burned[d] and (not fenced[d]) and exposure_limit > reissued[d]:
                rem = min(exposure_limit - reissued[d], exposure_bound - total_unfenced_reissued)
                if rem >= 1:
                    for r in range(n):
                        if not burned[r]:
                            for k in range(1, rem + 1):
                                re2 = reissued[:d] + (reissued[d] + k,) + reissued[d + 1 :]
                                rt2 = reissued_to[:r] + (reissued_to[r] + k,) + reissued_to[r + 1 :]
                                next_states.append(
                                    (
                                        consumed,
                                        sent,
                                        recv,
                                        max_recv,
                                        net_mask,
                                        burned,
                                        fenced,
                                        re2,
                                        rt2,
                                    )
                                )

        for s2 in next_states:
            states_generated += 1
            if s2 not in visited:
                visited.add(s2)
                viol = check_writeoff_invariants(
                    s2, n, q, max_total_sent, exposure_limit, exposure_bound, init_quota
                )
                if viol:
                    return {
                        "name": name,
                        "distinct_states": len(visited),
                        "states_generated": states_generated,
                        "depth": depth + 1,
                        "elapsed_s": time.monotonic() - t0,
                        "violated": viol,
                    }
                queue.append((s2, depth + 1))

    return {
        "name": name,
        "distinct_states": len(visited),
        "states_generated": states_generated,
        "depth": max_depth,
        "fenced_reissue_states": fenced_reissue_states,
        "unfenced_zombie_overlap_states": unfenced_zombie_overlap_states,
        "elapsed_s": time.monotonic() - t0,
        "violated": [],
    }


def print_trace(res: dict, n: int) -> None:
    bit_to_msg = res["bit_to_msg"]
    for idx, (action, st) in enumerate(res["trace"], start=1):
        consumed, dispensed, sent, recv, max_recv, net_mask, wc_hist, ws_hist = st
        sent_rows = [sent[i * n : (i + 1) * n] for i in range(n)]
        recv_rows = [recv[i * n : (i + 1) * n] for i in range(n)]
        ws_rows = [ws_hist[i * n : (i + 1) * n] for i in range(n)]
        print(
            f"    State {idx} <{action}>: "
            f"consumed={list(consumed)} dispensed={list(dispensed)} "
            f"wal_consumed_hist={list(wc_hist)} "
            f"sent={[list(r) for r in sent_rows]} "
            f"recv={[list(r) for r in recv_rows]} "
            f"wal_sent_hist={[list(r) for r in ws_rows]} "
            f"net={format_net(net_mask, bit_to_msg)}"
        )


def main() -> int:
    print("=========================================================================")
    print("Standalone Zero-Dependency Exhaustive BFS Checker (Python stdlib only)")
    print("=========================================================================")
    overall_start = time.monotonic()
    failures: list[str] = []

    # 1. Positive Proof: ConservationField.cfg
    r1 = run_conservation_field_bfs(
        name="ConservationField.cfg",
        n=3,
        q=3,
        max_total_sent=3,
        drop_consumed_on_crash=False,
        drop_sent_on_crash=False,
        active_invariants=(
            "TypeOK",
            "NoOversell",
            "CausalRecvBound",
            "ExactMassConservation",
            "RealizedLocalSupplyBound",
            "MonotoneWAL",
        ),
    )
    print(
        f"[1] {r1['name']}: "
        f"{'PASS (0 violations)' if not r1['violated'] else 'FAIL ' + str(r1['violated'])} | "
        f"distinct={r1['distinct_states']} generated={r1['states_generated']} "
        f"depth={r1['depth']} min_avail={r1.get('min_avail_seen')} "
        f"elapsed={r1['elapsed_s']:.2f}s"
    )
    if r1["violated"]:
        failures.append(f"ConservationField.cfg unexpected violation: {r1['violated']}")

    # 2. Positive Proof: ConservationFieldWriteOff.cfg
    r2 = run_writeoff_bfs(
        name="ConservationFieldWriteOff.cfg",
        n=3,
        q=3,
        max_total_sent=2,
        exposure_limit=1,
        exposure_bound=1,
    )
    print(
        f"[2] {r2['name']}: "
        f"{'PASS (0 violations)' if not r2['violated'] else 'FAIL ' + str(r2['violated'])} | "
        f"distinct={r2['distinct_states']} generated={r2['states_generated']} "
        f"depth={r2['depth']} fenced_reissue_states={r2.get('fenced_reissue_states')} "
        f"zombie_overlap_states={r2.get('unfenced_zombie_overlap_states')} "
        f"elapsed={r2['elapsed_s']:.2f}s"
    )
    if r2["violated"]:
        failures.append(f"ConservationFieldWriteOff.cfg unexpected violation: {r2['violated']}")

    # 3. Negative Control 1: ConservationField_NoWAL_Consumed.cfg
    r3 = run_conservation_field_bfs(
        name="ConservationField_NoWAL_Consumed.cfg",
        n=3,
        q=3,
        max_total_sent=3,
        drop_consumed_on_crash=True,
        drop_sent_on_crash=False,
        active_invariants=("TypeOK", "NoOversell"),
        record_parents=True,
    )
    expected_r3 = (
        "NoOversell" in r3["violated"]
        and "MonotoneWAL" in r3.get("violated_along_trace", [])
    )
    print(
        f"[3] {r3['name']}: "
        f"{'CAUGHT EXPECTED VIOLATION' if expected_r3 else 'UNEXPECTED RESULT'} | "
        f"cfg_violated={r3['violated']} "
        f"violated_along_trace={r3.get('violated_along_trace')} "
        f"distinct={r3['distinct_states']} generated={r3['states_generated']} "
        f"trace_states={r3['depth']} elapsed={r3['elapsed_s']:.3f}s"
    )
    if r3["trace"]:
        print_trace(r3, 3)
    if not expected_r3:
        failures.append("ConservationField_NoWAL_Consumed.cfg did not catch NoOversell+MonotoneWAL")

    # 4. Negative Control 2: ConservationField_NoWAL_Sent.cfg
    r4 = run_conservation_field_bfs(
        name="ConservationField_NoWAL_Sent.cfg",
        n=3,
        q=3,
        max_total_sent=3,
        drop_consumed_on_crash=False,
        drop_sent_on_crash=True,
        active_invariants=("TypeOK", "CausalRecvBound", "NoOversell"),
        record_parents=True,
    )
    expected_r4 = (
        "CausalRecvBound" in r4["violated"]
        and "MonotoneWAL" in r4.get("violated_along_trace", [])
    )
    print(
        f"[4] {r4['name']}: "
        f"{'CAUGHT EXPECTED VIOLATION' if expected_r4 else 'UNEXPECTED RESULT'} | "
        f"cfg_violated={r4['violated']} "
        f"violated_along_trace={r4.get('violated_along_trace')} "
        f"distinct={r4['distinct_states']} generated={r4['states_generated']} "
        f"trace_states={r4['depth']} elapsed={r4['elapsed_s']:.3f}s"
    )
    if r4["trace"]:
        print_trace(r4, 3)
    if not expected_r4:
        failures.append("ConservationField_NoWAL_Sent.cfg did not catch CausalRecvBound+MonotoneWAL")

    total_elapsed = time.monotonic() - overall_start
    print("-------------------------------------------------------------------------")
    if failures:
        print(f"VERIFICATION FAILED ({len(failures)} error(s)): {failures}")
        return 1
    print(
        f"ALL 4 CONFIGS VERIFIED SUCCESSFULLY in {total_elapsed:.2f}s "
        f"(2 exhaustive positive proofs + 2 WAL negative-control counterexamples)."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
