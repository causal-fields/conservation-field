#!/usr/bin/env python3
"""
Zero-dependency, pure-stdlib exhaustive BFS model checker for the
Zero-Global-Time Conservation Field ledger & write-off TLA+ specifications:
  1. ConservationField.cfg                 (positive exhaustive ledger proof)
  2. ConservationFieldWriteOff.cfg         (zero-oracle 2-phase survivor-freeze write-off exhaustive proof)
  3. ConservationFieldWriteOff_NoFreeze.cfg (negative control: missing Phase-1 inbox freeze -> in-flight oversell)
  4. ConservationField_NoWAL_Consumed.cfg  (negative control: missing consumed WAL -> oversell)
  5. ConservationField_NoWAL_Sent.cfg      (negative control: missing sent WAL -> causal bound breach)

Run in isolated stdlib mode:
    python3 -I -B formal/verify_bfs.py
"""
from array import array
from collections import deque
from pathlib import Path
import sys
import time


FORMAL_DIR = Path(__file__).resolve().parent


def parse_tlc_cfg(cfg_path: Path) -> tuple[dict[str, object], tuple[str, ...]]:
    """Parse CONSTANTS and INVARIANT/INVARIANTS from a TLC .cfg file; reject unsupported directives."""
    constants: dict[str, object] = {}
    invariants: list[str] = []
    mode = ""
    for raw_line in cfg_path.read_text(encoding="utf-8").splitlines():
        line = raw_line.split("\\*", 1)[0].strip()
        if not line:
            continue
        if line == "SPECIFICATION":
            mode = "SPECIFICATION"
            continue
        if line.startswith("SPECIFICATION "):
            mode = ""
            continue
        if line == "CONSTANTS":
            mode = "CONSTANTS"
            continue
        if line.startswith("CONSTANT "):
            rest = line.split(None, 1)[1].strip()
            if "=" not in rest:
                raise ValueError(f"{cfg_path.name}: malformed CONSTANT assignment: {line!r}")
            k, v = [p.strip() for p in rest.split("=", 1)]
            constants[k] = True if v == "TRUE" else (False if v == "FALSE" else int(v))
            continue
        if line in ("INVARIANT", "INVARIANTS"):
            mode = "INVARIANTS"
            continue
        if line.startswith("INVARIANT "):
            invariants.append(line.split(None, 1)[1].strip())
            continue
        if (
            line in ("CONSTRAINT", "CONSTRAINTS", "PROPERTY", "PROPERTIES")
            or line.startswith(("CONSTRAINT ", "CONSTRAINTS ", "PROPERTY ", "PROPERTIES ", "ACTION_CONSTRAINT"))
        ):
            raise ValueError(
                f"{cfg_path.name}: unsupported TLC directive in pure-safety BFS checker: {line!r}"
            )
        if mode == "SPECIFICATION":
            mode = ""
            continue
        if mode == "CONSTANTS" and "=" in line:
            k, v = [p.strip() for p in line.split("=", 1)]
            if v == "TRUE":
                constants[k] = True
            elif v == "FALSE":
                constants[k] = False
            else:
                constants[k] = int(v)
        elif mode == "INVARIANTS":
            invariants.append(line)
        else:
            raise ValueError(f"{cfg_path.name}: unrecognized TLC configuration line: {line!r}")
    return constants, tuple(invariants)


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


def reconstruct_trace(end_state, parents: dict) -> list[tuple[str, object]]:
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


# -----------------------------------------------------------------------------
# Zero-Oracle 2-Phase Survivor-Freeze Write-Off Exhaustive BFS Engine
# Per-node tuple layout (11 fields, interned to 16-bit IDs for N=3):
#   0: consumed_i          (int)
#   1: attested_consumed_i (int)
#   2: sent_row_i          (tuple[int, ...], len n)
#   3: recv_row_i          (tuple[int, ...], len n)
#   4: max_recv_row_i      (tuple[int, ...], len n)
#   5: burned_i            (bool)
#   6: fenced_dead_i       (bool)
#   7: peer_fenced_row_i   (tuple[bool, ...], len n)
#   8: frozen_recv_row_i   (tuple[int, ...], len n)
#   9: contingent_reiss_i  (int)
#  10: reissued_to_i       (int)
# -----------------------------------------------------------------------------


def check_writeoff_invariants_nodes(
    n0: tuple,
    n1: tuple,
    n2: tuple,
    net_mask: int,
    fenced_reissued: int,
    q: int,
    max_total_sent: int,
    max_unattested: int,
    exposure_limit: int,
    exposure_bound: int,
    two_phase_freeze: bool,
    init_quota: tuple[int, ...],
    active_inv_set: set[str],
) -> list[str]:
    nodes = (n0, n1, n2)
    n = 3
    max_val = 2 * q + exposure_bound + max_total_sent + 1
    total_init = init_quota[0] + init_quota[1] + init_quota[2]
    violated: list[str] = []

    c0, c1, c2 = n0[0], n1[0], n2[0]
    a0, a1, a2 = n0[1], n1[1], n2[1]
    s0, s1, s2 = n0[2], n1[2], n2[2]
    r0, r1, r2 = n0[3], n1[3], n2[3]
    mr0, mr1, mr2 = n0[4], n1[4], n2[4]
    b0, b1, b2 = n0[5], n1[5], n2[5]
    fd0, fd1, fd2 = n0[6], n1[6], n2[6]
    pf0, pf1, pf2 = n0[7], n1[7], n2[7]
    fr0, fr1, fr2 = n0[8], n1[8], n2[8]
    cr0, cr1, cr2 = n0[9], n1[9], n2[9]
    rt0, rt1, rt2 = n0[10], n1[10], n2[10]

    s_rows = (s0, s1, s2)
    r_rows = (r0, r1, r2)
    fd_vec = (fd0, fd1, fd2)

    if "TypeOK" in active_inv_set:
        type_ok = 0 <= fenced_reissued <= max_val
        if type_ok:
            for i in range(n):
                nd = nodes[i]
                ci, ai, si, ri, mri, bi, fdi, pfi, fri, cri, rti = nd
                if not (
                    0 <= ci <= max_val
                    and 0 <= ai <= ci <= ai + max_unattested
                    and ((not fdi) or bi)
                    and (bi or cri == 0)
                    and 0 <= cri <= max_val
                    and 0 <= rti <= max_val
                    and si[i] == 0
                    and ri[i] == 0
                    and mri[i] == 0
                    and (not pfi[i])
                    and fri[i] == 0
                ):
                    type_ok = False
                    break
                for j in range(n):
                    if not (
                        0 <= si[j] <= max_total_sent
                        and 0 <= ri[j] <= max_total_sent
                        and 0 <= mri[j] <= max_total_sent
                        and 0 <= fri[j] <= max_total_sent
                        and ((not pfi[j]) or fd_vec[j])
                    ):
                        type_ok = False
                        break
                if not type_ok:
                    break
        if not type_ok:
            violated.append("TypeOK")

    if "CausalRecvBound" in active_inv_set:
        if not (
            0 <= r0[1] <= s1[0]
            and 0 <= r0[2] <= s2[0]
            and 0 <= r1[0] <= s0[1]
            and 0 <= r1[2] <= s2[1]
            and 0 <= r2[0] <= s0[2]
            and 0 <= r2[1] <= s1[2]
        ):
            violated.append("CausalRecvBound")

    sum_s0 = s0[1] + s0[2]
    sum_s1 = s1[0] + s1[2]
    sum_s2 = s2[0] + s2[1]

    if "RealizedLocalSupplyBound" in active_inv_set:
        if not (
            c0 + sum_s0 <= init_quota[0] + rt0 + mr0[1] + mr0[2]
            and c1 + sum_s1 <= init_quota[1] + rt1 + mr1[0] + mr1[2]
            and c2 + sum_s2 <= init_quota[2] + rt2 + mr2[0] + mr2[1]
        ):
            violated.append("RealizedLocalSupplyBound")

    total_consumed = c0 + c1 + c2
    total_contingent = cr0 + cr1 + cr2
    total_reissued = fenced_reissued + total_contingent

    inb0 = s1[0] + s2[0]
    inb1 = s0[1] + s2[1]
    inb2 = s0[2] + s1[2]
    wu0 = init_quota[0] + rt0 + inb0 - sum_s0 - c0
    wu1 = init_quota[1] + rt1 + inb1 - sum_s1 - c1
    wu2 = init_quota[2] + rt2 + inb2 - sum_s2 - c2

    if "WriteOffMassConservation" in active_inv_set:
        sum_r0 = r0[1] + r0[2]
        sum_r1 = r1[0] + r1[2]
        sum_r2 = r2[0] + r2[1]
        total_avail = (
            (init_quota[0] + rt0 + sum_r0 - sum_s0 - c0)
            + (init_quota[1] + rt1 + sum_r1 - sum_s1 - c1)
            + (init_quota[2] + rt2 + sum_r2 - sum_s2 - c2)
        )
        total_in_flight = (
            (s0[1] - r1[0])
            + (s0[2] - r2[0])
            + (s1[0] - r0[1])
            + (s1[2] - r2[1])
            + (s2[0] - r0[2])
            + (s2[1] - r1[2])
        )
        if not (
            total_reissued == (rt0 + rt1 + rt2)
            and total_avail + total_in_flight + total_consumed == total_init + total_reissued
            and wu0 >= 0
            and wu1 >= 0
            and wu2 >= 0
        ):
            violated.append("WriteOffMassConservation")

    if "FencedNoOversell" in active_inv_set:
        if total_contingent == 0 and total_consumed > total_init:
            violated.append("FencedNoOversell")

    excess = total_consumed - total_init
    if excess < 0:
        excess = 0

    if "BoundedZombieExposure" in active_inv_set:
        fenced_cap = exposure_limit if exposure_limit <= max_unattested else max_unattested
        cap_ok = True
        for bi, fdi, cri in ((b0, fd0, cr0), (b1, fd1, cr1), (b2, fd2, cr2)):
            if bi and cri > (fenced_cap if fdi else exposure_limit):
                cap_ok = False
                break
        if not (
            ((not two_phase_freeze) or excess <= total_contingent)
            and total_contingent <= exposure_bound
            and cap_ok
        ):
            violated.append("BoundedZombieExposure")

    if "ColdPathFreezeAndQuorumSafety" in active_inv_set:
        dead_set = [idx for idx in range(3) if nodes[idx][6]]
        live_comp = [idx for idx in range(3) if not nodes[idx][6]]
        qf = bool(dead_set) and (2 * len(live_comp) > 3)
        if qf:
            for idx in live_comp:
                if nodes[idx][5] or any(not nodes[idx][7][d_idx] for d_idx in dead_set):
                    qf = False
                    break
        quorum_ok = (not qf) or (
            2 * len(live_comp) > 3 and all(not nodes[idx][5] for idx in live_comp)
        )
        freeze_ok = True
        risk_ok = True
        if two_phase_freeze:
            for idx in range(3):
                pfi = nodes[idx][7]
                ri = nodes[idx][3]
                fri = nodes[idx][8]
                for d_idx in range(3):
                    if pfi[d_idx] and ri[d_idx] > fri[d_idx]:
                        freeze_ok = False
                        break
                if not freeze_ok:
                    break
            live_spendable = 0
            if not b0:
                av0_chk = init_quota[0] + rt0 + r0[1] + r0[2] - sum_s0 - c0
                if av0_chk > 0:
                    live_spendable += av0_chk
            if not b1:
                av1_chk = init_quota[1] + rt1 + r1[0] + r1[2] - sum_s1 - c1
                if av1_chk > 0:
                    live_spendable += av1_chk
            if not b2:
                av2_chk = init_quota[2] + rt2 + r2[0] + r2[1] - sum_s2 - c2
                if av2_chk > 0:
                    live_spendable += av2_chk
            surv_risk_bound = total_contingent - live_spendable
            if surv_risk_bound < 0:
                surv_risk_bound = 0
            risk_ok = excess <= surv_risk_bound
        if not (quorum_ok and freeze_ok and risk_ok):
            violated.append("ColdPathFreezeAndQuorumSafety")

    return violated


def unpack_writeoff_state(
    code: int, node_list: list[tuple]
) -> tuple[tuple, tuple, tuple, int, int]:
    n0 = node_list[code & 0xFFFF]
    n1 = node_list[(code >> 16) & 0xFFFF]
    n2 = node_list[(code >> 32) & 0xFFFF]
    net_mask = (code >> 48) & 0xFFF
    fenced_reissued = code >> 60
    return n0, n1, n2, net_mask, fenced_reissued


def print_writeoff_trace(res: dict) -> None:
    bit_to_msg = res["bit_to_msg"]
    node_list = res["node_list"]
    for idx, (action, code) in enumerate(res["trace"], start=1):
        n0, n1, n2, net_mask, fenced_reissued = unpack_writeoff_state(code, node_list)
        nodes = (n0, n1, n2)
        print(
            f"    State {idx:2d} <{action}>: "
            f"consumed={[nd[0] for nd in nodes]} "
            f"attested={[nd[1] for nd in nodes]} "
            f"burned={[int(nd[5]) for nd in nodes]} "
            f"fenced_dead={[int(nd[6]) for nd in nodes]} "
            f"peer_fenced={[[int(x) for x in nd[7]] for nd in nodes]} "
            f"frozen_recv={[list(nd[8]) for nd in nodes]} "
            f"sent={[list(nd[2]) for nd in nodes]} "
            f"recv={[list(nd[3]) for nd in nodes]} "
            f"fenced_reissued={fenced_reissued} "
            f"contingent_reissued={[nd[9] for nd in nodes]} "
            f"reissued_to={[nd[10] for nd in nodes]} "
            f"net={format_net(net_mask, bit_to_msg)}"
        )


def run_writeoff_bfs(
    name: str,
    n: int,
    q: int,
    max_total_sent: int,
    max_unattested: int,
    exposure_limit: int,
    exposure_bound: int,
    two_phase_freeze: bool,
    active_invariants: tuple[str, ...],
    record_parents: bool = False,
) -> dict:
    if n != 3:
        raise ValueError("64-bit packed write-off checker expects N = 3")
    t0 = time.monotonic()
    init_quota = make_init_quota(n, q)
    msg_to_bit, bit_to_msg = build_msg_tables(n, max_total_sent)
    if len(msg_to_bit) > 12:
        raise ValueError("net_mask packing requires <= 12 message bits")

    active_inv_set = set(active_invariants)
    z_row = (0, 0, 0)
    f_row = (False, False, False)
    init_node = (0, 0, z_row, z_row, z_row, False, False, f_row, z_row, 0, 0)

    node_intern: dict[tuple, int] = {init_node: 0}
    node_list: list[tuple] = [init_node]

    def intern_node(nt: tuple) -> int:
        nid = node_intern.get(nt)
        if nid is None:
            nid = len(node_list)
            if nid >= 65536:
                raise OverflowError("Per-node state table exceeded 16-bit packing capacity")
            node_intern[nt] = nid
            node_list.append(nt)
        return nid

    def pack_state(id0: int, id1: int, id2: int, net_m: int, f_reiss: int) -> int:
        if f_reiss >= 16:
            raise OverflowError("fenced_reissued exceeded 4-bit packing capacity")
        return id0 | (id1 << 16) | (id2 << 32) | (net_m << 48) | (f_reiss << 60)

    init_code = pack_state(0, 0, 0, 0, 0)
    visited: set[int] = {init_code}
    parents: dict[int, tuple[int | None, str]] | None = (
        {init_code: (None, "Init")} if record_parents else None
    )

    init_viol = check_writeoff_invariants_nodes(
        init_node,
        init_node,
        init_node,
        0,
        0,
        q,
        max_total_sent,
        max_unattested,
        exposure_limit,
        exposure_bound,
        two_phase_freeze,
        init_quota,
        active_inv_set,
    )
    if init_viol:
        return {
            "name": name,
            "distinct_states": 1,
            "states_generated": 1,
            "depth": 1,
            "elapsed_s": time.monotonic() - t0,
            "violated": init_viol,
            "trace": [("Init", init_code)],
            "bit_to_msg": bit_to_msg,
            "node_list": node_list,
        }

    q_codes = array("Q", [init_code])
    q_depths = bytearray([1])
    q_head = 0

    states_generated = 1
    max_depth = 1
    total_init = sum(init_quota)
    max_k_fenced_bound = q + max_total_sent + exposure_bound
    fenced_contingent_cap = (
        exposure_limit if exposure_limit <= max_unattested else max_unattested
    )

    # Non-vacuity coverage counters
    fenced_reissue_states = 0
    cascading_fenced_reissue_states = 0
    forfeited_inflight_reclaim_states = 0
    survivor_crash_implied_recv_states = 0
    unattested_gap_states = 0
    unfenced_zombie_overlap_states = 0

    bit_items = tuple(bit_to_msg.items())
    bit_lookup = bit_to_msg

    while q_head < len(q_codes):
        code = q_codes[q_head]
        depth = q_depths[q_head]
        q_head += 1
        if q_head >= 262144:
            del q_codes[:q_head]
            del q_depths[:q_head]
            q_head = 0

        if depth > max_depth:
            max_depth = depth

        id0 = code & 0xFFFF
        id1 = (code >> 16) & 0xFFFF
        id2 = (code >> 32) & 0xFFFF
        net_mask = (code >> 48) & 0xFFF
        fenced_reissued = code >> 60

        n0 = node_list[id0]
        n1 = node_list[id1]
        n2 = node_list[id2]
        nodes = (n0, n1, n2)
        ids = (id0, id1, id2)

        c0, c1, c2 = n0[0], n1[0], n2[0]
        a0, a1, a2 = n0[1], n1[1], n2[1]
        s0, s1, s2 = n0[2], n1[2], n2[2]
        r0, r1, r2 = n0[3], n1[3], n2[3]
        b0, b1, b2 = n0[5], n1[5], n2[5]
        fd0, fd1, fd2 = n0[6], n1[6], n2[6]
        pf0, pf1, pf2 = n0[7], n1[7], n2[7]
        fr0, fr1, fr2 = n0[8], n1[8], n2[8]
        cr0, cr1, cr2 = n0[9], n1[9], n2[9]
        rt0, rt1, rt2 = n0[10], n1[10], n2[10]

        if fenced_reissued > 0:
            fenced_reissue_states += 1
            if (fd0 + fd1 + fd2) >= 2:
                cascading_fenced_reissue_states += 1
            forfeited_hit = False
            for i_idx in range(3):
                if not nodes[i_idx][6]:
                    pfi = nodes[i_idx][7]
                    fri = nodes[i_idx][8]
                    for d_idx in range(3):
                        if pfi[d_idx] and nodes[d_idx][2][i_idx] > fri[d_idx]:
                            forfeited_hit = True
                            break
                    if forfeited_hit:
                        break
            if forfeited_hit:
                forfeited_inflight_reclaim_states += 1

        if (fd0 and c0 > a0) or (fd1 and c1 > a1) or (fd2 and c2 > a2):
            unattested_gap_states += 1

        if (c0 + c1 + c2) > total_init:
            unfenced_zombie_overlap_states += 1

        sum_s0 = s0[1] + s0[2]
        sum_s1 = s1[0] + s1[2]
        sum_s2 = s2[0] + s2[1]
        sum_ss = (sum_s0, sum_s1, sum_s2)
        total_sent = sum_s0 + sum_s1 + sum_s2

        av0 = init_quota[0] + rt0 + r0[1] + r0[2] - sum_s0 - c0
        av1 = init_quota[1] + rt1 + r1[0] + r1[2] - sum_s1 - c1
        av2 = init_quota[2] + rt2 + r2[0] + r2[1] - sum_s2 - c2
        avails = (av0, av1, av2)

        next_transitions: list[tuple[str, int]] = []

        def emit_single(idx: int, new_nd: tuple, nm2: int, fr2: int, lbl: str) -> None:
            nid = intern_node(new_nd)
            if idx == 0:
                c_next = pack_state(nid, id1, id2, nm2, fr2)
            elif idx == 1:
                c_next = pack_state(id0, nid, id2, nm2, fr2)
            else:
                c_next = pack_state(id0, id1, nid, nm2, fr2)
            next_transitions.append((lbl, c_next))

        # 1. Consume(i): local consumption within leased unattested window; never updates witness
        for i in range(3):
            nd = nodes[i]
            if (not nd[6]) and avails[i] >= 1 and (nd[0] - nd[1] < max_unattested):
                c_new = nd[0] + 1
                new_nd = (
                    c_new,
                    nd[1],
                    nd[2],
                    nd[3],
                    nd[4],
                    nd[5],
                    nd[6],
                    nd[7],
                    nd[8],
                    nd[9],
                    nd[10],
                )
                emit_single(i, new_nd, net_mask, fenced_reissued, f"Consume({i + 1})")

        # 2. AttestConsumed(i): external witness attestation for connected live nodes (~burned /\ ~fenced_dead)
        for i in range(3):
            nd = nodes[i]
            if (not nd[5]) and (not nd[6]) and nd[1] < nd[0]:
                new_nd = (
                    nd[0],
                    nd[0],
                    nd[2],
                    nd[3],
                    nd[4],
                    nd[5],
                    nd[6],
                    nd[7],
                    nd[8],
                    nd[9],
                    nd[10],
                )
                emit_single(i, new_nd, net_mask, fenced_reissued, f"AttestConsumed({i + 1})")

        # 3. Transfer(i, j): checks ONLY ~fenced_dead[i] and ~peer_fenced[i][j] (never ~burned[j])
        if total_sent < max_total_sent:
            for i in range(3):
                nd = nodes[i]
                if (not nd[6]) and avails[i] >= 1:
                    si = nd[2]
                    pfi = nd[7]
                    for j in range(3):
                        if i != j and (not pfi[j]):
                            s_val = si[j] + 1
                            si2 = si[:j] + (s_val,) + si[j + 1 :]
                            nm2 = net_mask | msg_to_bit[(i, j, s_val)]
                            new_nd = (
                                nd[0],
                                nd[1],
                                si2,
                                nd[3],
                                nd[4],
                                nd[5],
                                nd[6],
                                pfi,
                                nd[8],
                                nd[9],
                                nd[10],
                            )
                            emit_single(
                                i,
                                new_nd,
                                nm2,
                                fenced_reissued,
                                f"Transfer({i + 1}, {j + 1})",
                            )

        # 4. Deliver(msg)
        m = net_mask
        while m:
            lsb = m & -m
            src, dst, s_val = bit_lookup[lsb]
            nd_dst = nodes[dst]
            if (not two_phase_freeze) or (not nd_dst[7][src]):
                ri = nd_dst[3]
                mri = nd_dst[4]
                r_val = ri[src] if ri[src] >= s_val else s_val
                mr_val = mri[src] if mri[src] >= r_val else r_val
                if r_val == ri[src] and mr_val == mri[src]:
                    next_transitions.append(
                        (
                            f"Deliver([src |-> {src + 1}, dst |-> {dst + 1}, s |-> {s_val}])",
                            code,
                        )
                    )
                else:
                    ri2 = ri if r_val == ri[src] else (ri[:src] + (r_val,) + ri[src + 1 :])
                    mri2 = (
                        mri
                        if mr_val == mri[src]
                        else (mri[:src] + (mr_val,) + mri[src + 1 :])
                    )
                    new_nd = (
                        nd_dst[0],
                        nd_dst[1],
                        nd_dst[2],
                        ri2,
                        mri2,
                        nd_dst[5],
                        nd_dst[6],
                        nd_dst[7],
                        nd_dst[8],
                        nd_dst[9],
                        nd_dst[10],
                    )
                    emit_single(
                        dst,
                        new_nd,
                        net_mask,
                        fenced_reissued,
                        f"Deliver([src |-> {src + 1}, dst |-> {dst + 1}, s |-> {s_val}])",
                    )
            m ^= lsb

        # 5. Drop(msg)
        m = net_mask
        while m:
            lsb = m & -m
            if record_parents:
                src, dst, s_val = bit_lookup[lsb]
                lbl_drop = f"Drop([src |-> {src + 1}, dst |-> {dst + 1}, s |-> {s_val}])"
            else:
                lbl_drop = "Drop"
            nm2 = net_mask & ~lsb
            next_transitions.append(
                (lbl_drop, pack_state(id0, id1, id2, nm2, fenced_reissued))
            )
            m ^= lsb

        # 6. Retransmit(i, j)
        for i in range(3):
            nd = nodes[i]
            if not nd[6]:
                si = nd[2]
                for j in range(3):
                    if i != j and si[j] > 0:
                        nm2 = net_mask | msg_to_bit[(i, j, si[j])]
                        next_transitions.append(
                            (
                                f"Retransmit({i + 1}, {j + 1})" if record_parents else "Retransmit",
                                pack_state(id0, id1, id2, nm2, fenced_reissued),
                            )
                        )

        # 7. CrashReboot(i)
        for i in range(3):
            nd = nodes[i]
            if nd[3] == z_row:
                next_transitions.append(
                    (f"CrashReboot({i + 1})" if record_parents else "CrashReboot", code)
                )
            else:
                new_nd = (
                    nd[0],
                    nd[1],
                    nd[2],
                    z_row,
                    nd[4],
                    nd[5],
                    nd[6],
                    nd[7],
                    nd[8],
                    nd[9],
                    nd[10],
                )
                emit_single(i, new_nd, net_mask, fenced_reissued, f"CrashReboot({i + 1})")

        # 8. BurnDisk(d) == BurnDiskFenced(d) \/ BurnDiskUnfenced(d)
        live_count = (0 if b0 else 1) + (0 if b1 else 1) + (0 if b2 else 1)
        if live_count > 1:
            for d in range(3):
                nd = nodes[d]
                if not nd[5]:
                    # BurnDiskFenced(d)
                    nd_fenced = (
                        nd[0],
                        nd[1],
                        nd[2],
                        z_row,
                        nd[4],
                        True,
                        True,
                        nd[7],
                        nd[8],
                        nd[9],
                        nd[10],
                    )
                    emit_single(
                        d,
                        nd_fenced,
                        net_mask,
                        fenced_reissued,
                        f"BurnDiskFenced({d + 1})",
                    )
                    # BurnDiskUnfenced(d)
                    nd_unfenced = (
                        nd[0],
                        nd[1],
                        nd[2],
                        nd[3],
                        nd[4],
                        True,
                        nd[6],
                        nd[7],
                        nd[8],
                        nd[9],
                        nd[10],
                    )
                    emit_single(
                        d,
                        nd_unfenced,
                        net_mask,
                        fenced_reissued,
                        f"BurnDiskUnfenced({d + 1})",
                    )

        # 9. SurvivorFreezePeer(i, d)
        for i in range(3):
            nd_i = nodes[i]
            if not nd_i[5]:
                pfi = nd_i[7]
                fri = nd_i[8]
                ri = nd_i[3]
                for d in range(3):
                    if i != d and nodes[d][6] and (not pfi[d]):
                        pfi2 = pfi[:d] + (True,) + pfi[d + 1 :]
                        fri2 = fri[:d] + (ri[d],) + fri[d + 1 :]
                        new_nd = (
                            nd_i[0],
                            nd_i[1],
                            nd_i[2],
                            ri,
                            nd_i[4],
                            nd_i[5],
                            nd_i[6],
                            pfi2,
                            fri2,
                            nd_i[9],
                            nd_i[10],
                        )
                        emit_single(
                            i,
                            new_nd,
                            net_mask,
                            fenced_reissued,
                            f"SurvivorFreezePeer({i + 1}, {d + 1})",
                        )

        # 10. FencedWriteOff(r, k) — Zero-Oracle 2-Phase SurvivorProvablePool (strict majority quorum)
        if fd0 or fd1 or fd2:
            dead_set = [d for d in range(3) if nodes[d][6]]
            live_comp = [i for i in range(3) if not nodes[i][6]]
            quorum_frozen = 2 * len(live_comp) > 3
            for i in live_comp:
                nd_i = nodes[i]
                if nd_i[5]:
                    quorum_frozen = False
                    break
                pfi = nd_i[7]
                for d in dead_set:
                    if not pfi[d]:
                        quorum_frozen = False
                        break
                if not quorum_frozen:
                    break

            if quorum_frozen:
                dead_base = 0
                already_dead = fenced_reissued
                for d in dead_set:
                    nd_d = nodes[d]
                    dead_base += init_quota[d] + nd_d[10] - (nd_d[1] + max_unattested)
                    already_dead += nd_d[9]

                net_survivor_term = 0
                implied_exceeded = False
                for i in live_comp:
                    nd_i = nodes[i]
                    si = nd_i[2]
                    sent_to_dead = sum(si[d] for d in dead_set)
                    if two_phase_freeze:
                        fri = nd_i[8]
                        frozen_from_dead = sum(fri[d] for d in dead_set)
                        inb_from_live = sum(nodes[j][2][i] for j in live_comp)
                        implied_from_dead = (
                            nd_i[0]
                            + sum_ss[i]
                            - init_quota[i]
                            - nd_i[10]
                            - inb_from_live
                        )
                        if implied_from_dead > frozen_from_dead:
                            implied_exceeded = True
                            eff_recv = implied_from_dead
                        else:
                            eff_recv = frozen_from_dead
                    else:
                        ri = nd_i[3]
                        eff_recv = sum(ri[d] for d in dead_set)
                    net_survivor_term += sent_to_dead - eff_recv

                if implied_exceeded:
                    survivor_crash_implied_recv_states += 1

                provable_pool = dead_base + net_survivor_term
                if provable_pool > already_dead:
                    rem_pool = provable_pool - already_dead
                    if rem_pool > max_k_fenced_bound:
                        rem_pool = max_k_fenced_bound
                    for r in live_comp:
                        nd_r = nodes[r]
                        for k in range(1, rem_pool + 1):
                            new_nd_r = (
                                nd_r[0],
                                nd_r[1],
                                nd_r[2],
                                nd_r[3],
                                nd_r[4],
                                nd_r[5],
                                nd_r[6],
                                nd_r[7],
                                nd_r[8],
                                nd_r[9],
                                nd_r[10] + k,
                            )
                            emit_single(
                                r,
                                new_nd_r,
                                net_mask,
                                fenced_reissued + k,
                                f"FencedWriteOff(r={r + 1}, k={k})",
                            )

        # 11. CompensableReissue(d, r, k)
        total_contingent = cr0 + cr1 + cr2
        if total_contingent < exposure_bound:
            rem_global = exposure_bound - total_contingent
            for d in range(3):
                nd_d = nodes[d]
                if nd_d[5]:
                    cap_d = fenced_contingent_cap if nd_d[6] else exposure_limit
                    if cap_d > nd_d[9]:
                        rem_d = cap_d - nd_d[9]
                        if rem_global < rem_d:
                            rem_d = rem_global
                        for r in range(3):
                            nd_r = nodes[r]
                            if not nd_r[5]:
                                for k in range(1, rem_d + 1):
                                    if d == r:
                                        continue
                                    new_nd_d = (
                                        nd_d[0],
                                        nd_d[1],
                                        nd_d[2],
                                        nd_d[3],
                                        nd_d[4],
                                        nd_d[5],
                                        nd_d[6],
                                        nd_d[7],
                                        nd_d[8],
                                        nd_d[9] + k,
                                        nd_d[10],
                                    )
                                    new_nd_r = (
                                        nd_r[0],
                                        nd_r[1],
                                        nd_r[2],
                                        nd_r[3],
                                        nd_r[4],
                                        nd_r[5],
                                        nd_r[6],
                                        nd_r[7],
                                        nd_r[8],
                                        nd_r[9],
                                        nd_r[10] + k,
                                    )
                                    nid_d = intern_node(new_nd_d)
                                    nid_r = intern_node(new_nd_r)
                                    new_ids = [id0, id1, id2]
                                    new_ids[d] = nid_d
                                    new_ids[r] = nid_r
                                    next_transitions.append(
                                        (
                                            f"CompensableReissue(d={d + 1}, r={r + 1}, k={k})",
                                            pack_state(
                                                new_ids[0],
                                                new_ids[1],
                                                new_ids[2],
                                                net_mask,
                                                fenced_reissued,
                                            ),
                                        )
                                    )

        for lbl, c_next in next_transitions:
            states_generated += 1
            if c_next not in visited:
                visited.add(c_next)
                if parents is not None:
                    parents[c_next] = (code, lbl)
                nn0, nn1, nn2, nm_next, fr_next = unpack_writeoff_state(c_next, node_list)
                viol = check_writeoff_invariants_nodes(
                    nn0,
                    nn1,
                    nn2,
                    nm_next,
                    fr_next,
                    q,
                    max_total_sent,
                    max_unattested,
                    exposure_limit,
                    exposure_bound,
                    two_phase_freeze,
                    init_quota,
                    active_inv_set,
                )
                if viol:
                    trace = reconstruct_trace(c_next, parents) if parents is not None else []
                    return {
                        "name": name,
                        "distinct_states": len(visited),
                        "states_generated": states_generated,
                        "depth": depth + 1,
                        "elapsed_s": time.monotonic() - t0,
                        "violated": viol,
                        "trace": trace,
                        "bit_to_msg": bit_to_msg,
                        "node_list": node_list,
                    }
                q_codes.append(c_next)
                q_depths.append(depth + 1)

    return {
        "name": name,
        "distinct_states": len(visited),
        "states_generated": states_generated,
        "depth": max_depth,
        "interned_node_states": len(node_list),
        "fenced_reissue_states": fenced_reissue_states,
        "cascading_fenced_reissue_states": cascading_fenced_reissue_states,
        "forfeited_inflight_reclaim_states": forfeited_inflight_reclaim_states,
        "survivor_crash_implied_recv_states": survivor_crash_implied_recv_states,
        "unattested_gap_states": unattested_gap_states,
        "unfenced_zombie_overlap_states": unfenced_zombie_overlap_states,
        "elapsed_s": time.monotonic() - t0,
        "violated": [],
        "trace": [],
        "bit_to_msg": bit_to_msg,
        "node_list": node_list,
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
    c1, inv1 = parse_tlc_cfg(FORMAL_DIR / "ConservationField.cfg")
    r1 = run_conservation_field_bfs(
        name="ConservationField.cfg",
        n=int(c1["N"]),
        q=int(c1["Q"]),
        max_total_sent=int(c1["MaxTotalSent"]),
        drop_consumed_on_crash=bool(c1["DROP_CONSUMED_ON_CRASH"]),
        drop_sent_on_crash=bool(c1["DROP_SENT_ON_CRASH"]),
        active_invariants=inv1,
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

    # 2. Positive Proof: ConservationFieldWriteOff.cfg (Zero-Oracle 2-Phase Survivor-Freeze)
    c2, inv2 = parse_tlc_cfg(FORMAL_DIR / "ConservationFieldWriteOff.cfg")
    r2 = run_writeoff_bfs(
        name="ConservationFieldWriteOff.cfg",
        n=int(c2["N"]),
        q=int(c2["Q"]),
        max_total_sent=int(c2["MaxTotalSent"]),
        max_unattested=int(c2["MaxUnattested"]),
        exposure_limit=int(c2["ExposureLimit"]),
        exposure_bound=int(c2["ExposureBound"]),
        two_phase_freeze=bool(c2["TWO_PHASE_FREEZE"]),
        active_invariants=inv2,
    )
    print(
        f"[2] {r2['name']}: "
        f"{'PASS (0 violations)' if not r2['violated'] else 'FAIL ' + str(r2['violated'])} | "
        f"distinct={r2['distinct_states']} generated={r2['states_generated']} "
        f"depth={r2['depth']} interned_nodes={r2.get('interned_node_states')} "
        f"elapsed={r2['elapsed_s']:.2f}s\n"
        f"    Non-Vacuity: fenced_reissue={r2.get('fenced_reissue_states')} "
        f"cascading_2burn_reissue={r2.get('cascading_fenced_reissue_states')} "
        f"forfeited_inflight_reclaim={r2.get('forfeited_inflight_reclaim_states')} "
        f"survivor_crash_implied_recv={r2.get('survivor_crash_implied_recv_states')} "
        f"unattested_burn_gap={r2.get('unattested_gap_states')} "
        f"zombie_contingent_overlap={r2.get('unfenced_zombie_overlap_states')}"
    )
    if r2["violated"]:
        failures.append(f"ConservationFieldWriteOff.cfg unexpected violation: {r2['violated']}")
    for nv_key in (
        "fenced_reissue_states",
        "cascading_fenced_reissue_states",
        "forfeited_inflight_reclaim_states",
        "survivor_crash_implied_recv_states",
        "unattested_gap_states",
        "unfenced_zombie_overlap_states",
    ):
        if int(r2.get(nv_key, 0)) <= 0:
            failures.append(f"ConservationFieldWriteOff.cfg non-vacuity counter {nv_key} was 0")

    # 3. Negative Control 0: ConservationFieldWriteOff_NoFreeze.cfg (TWO_PHASE_FREEZE = FALSE)
    c2_neg, inv2_neg = parse_tlc_cfg(FORMAL_DIR / "ConservationFieldWriteOff_NoFreeze.cfg")
    r2_neg = run_writeoff_bfs(
        name="ConservationFieldWriteOff_NoFreeze.cfg",
        n=int(c2_neg["N"]),
        q=int(c2_neg["Q"]),
        max_total_sent=int(c2_neg["MaxTotalSent"]),
        max_unattested=int(c2_neg["MaxUnattested"]),
        exposure_limit=int(c2_neg["ExposureLimit"]),
        exposure_bound=int(c2_neg["ExposureBound"]),
        two_phase_freeze=bool(c2_neg["TWO_PHASE_FREEZE"]),
        active_invariants=inv2_neg,
        record_parents=True,
    )
    expected_r2_neg = "FencedNoOversell" in r2_neg["violated"]
    print(
        f"[3] {r2_neg['name']}: "
        f"{'CAUGHT EXPECTED VIOLATION' if expected_r2_neg else 'UNEXPECTED RESULT'} | "
        f"cfg_violated={r2_neg['violated']} "
        f"distinct={r2_neg['distinct_states']} generated={r2_neg['states_generated']} "
        f"trace_states={r2_neg['depth']} elapsed={r2_neg['elapsed_s']:.2f}s"
    )
    if r2_neg["trace"]:
        print_writeoff_trace(r2_neg)
    if not expected_r2_neg:
        failures.append(
            "ConservationFieldWriteOff_NoFreeze.cfg did not catch FencedNoOversell in-flight race"
        )

    # 4. Negative Control 1: ConservationField_NoWAL_Consumed.cfg
    c3, inv3 = parse_tlc_cfg(FORMAL_DIR / "ConservationField_NoWAL_Consumed.cfg")
    r3 = run_conservation_field_bfs(
        name="ConservationField_NoWAL_Consumed.cfg",
        n=int(c3["N"]),
        q=int(c3["Q"]),
        max_total_sent=int(c3["MaxTotalSent"]),
        drop_consumed_on_crash=bool(c3["DROP_CONSUMED_ON_CRASH"]),
        drop_sent_on_crash=bool(c3["DROP_SENT_ON_CRASH"]),
        active_invariants=inv3,
        record_parents=True,
    )
    expected_r3 = (
        "NoOversell" in r3["violated"]
        and "MonotoneWAL" in r3.get("violated_along_trace", [])
    )
    print(
        f"[4] {r3['name']}: "
        f"{'CAUGHT EXPECTED VIOLATION' if expected_r3 else 'UNEXPECTED RESULT'} | "
        f"cfg_violated={r3['violated']} "
        f"violated_along_trace={r3.get('violated_along_trace')} "
        f"distinct={r3['distinct_states']} generated={r3['states_generated']} "
        f"trace_states={r3['depth']} elapsed={r3['elapsed_s']:.3f}s"
    )
    if r3["trace"]:
        print_trace(r3, int(c3["N"]))
    if not expected_r3:
        failures.append("ConservationField_NoWAL_Consumed.cfg did not catch NoOversell+MonotoneWAL")

    # 5. Negative Control 2: ConservationField_NoWAL_Sent.cfg
    c4, inv4 = parse_tlc_cfg(FORMAL_DIR / "ConservationField_NoWAL_Sent.cfg")
    r4 = run_conservation_field_bfs(
        name="ConservationField_NoWAL_Sent.cfg",
        n=int(c4["N"]),
        q=int(c4["Q"]),
        max_total_sent=int(c4["MaxTotalSent"]),
        drop_consumed_on_crash=bool(c4["DROP_CONSUMED_ON_CRASH"]),
        drop_sent_on_crash=bool(c4["DROP_SENT_ON_CRASH"]),
        active_invariants=inv4,
        record_parents=True,
    )
    expected_r4 = (
        "CausalRecvBound" in r4["violated"]
        and "MonotoneWAL" in r4.get("violated_along_trace", [])
    )
    print(
        f"[5] {r4['name']}: "
        f"{'CAUGHT EXPECTED VIOLATION' if expected_r4 else 'UNEXPECTED RESULT'} | "
        f"cfg_violated={r4['violated']} "
        f"violated_along_trace={r3.get('violated_along_trace') if False else r4.get('violated_along_trace')} "
        f"distinct={r4['distinct_states']} generated={r4['states_generated']} "
        f"trace_states={r4['depth']} elapsed={r4['elapsed_s']:.3f}s"
    )
    if r4["trace"]:
        print_trace(r4, int(c4["N"]))
    if not expected_r4:
        failures.append("ConservationField_NoWAL_Sent.cfg did not catch CausalRecvBound+MonotoneWAL")

    total_elapsed = time.monotonic() - overall_start
    print("-------------------------------------------------------------------------")
    if failures:
        print(f"VERIFICATION FAILED ({len(failures)} error(s)): {failures}")
        return 1
    print(
        f"ALL 5 CONFIGS VERIFIED SUCCESSFULLY in {total_elapsed:.2f}s "
        f"(2 exhaustive positive proofs + 3 negative-control counterexamples)."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
