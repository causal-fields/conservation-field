**English** | [简体中文](README.zh-CN.md)
# Conservation Field V2.2 Quota Experiment
This repository studies conservation of fungible scalar and vector quotas. `ConservationFieldV2` (V2.2) allocates locally held credit using request counts, wake-up steps and message order.
Java `TLC2` and independent Python checkers match on state-space statistics for 8 bounded models and detect all 7 negative controls. See [Formal verification](#formal) and [Honest limitations](#limits).
## Reproduction
Run each command from the repository root. Python uses the standard library. Go 1.26 needs no external dependencies and requires `-race`, local UDP and `SIGKILL`.

| Entry point | What it verifies | Reproduction command | Result record |
|---|---|---|---|
| [experiment.py](experiment.py) | S1–S10, causal replay and WAL controls | `python3 -I experiment.py` | [575 main runs, 30 negative controls](results/benchmark_output.txt) |
| [blind_eval.py](blind_eval.py) | H1–H6 regression and digest checks | `python3 -I blind_eval.py` | [350 regression runs](results/blind_eval_output.txt) |
| [vector_field.py](vector_field.py) | Vector grants, interval coloring and release | `python3 -I vector_field.py` | [480 main runs](results/vector_field_output.txt) |
| [adaptive_field.py](adaptive_field.py) + [chaos_fuzz.py](chaos_fuzz.py) | Adaptive V3, ranging, retries and 60 adversarial worlds | `python3 -I chaos_fuzz.py` | [491 regular/positive-control runs + 10 negative-control runs (501 in total)](results/chaos_fuzz_output.txt) |
| [go-proto/](go-proto/) | WAL, authenticated UDP, disk loss and 1,000 keys | `cd go-proto && go vet ./... && go test -v -race -count=1 ./...` | [30/30 tests pass](results/go_proto_output.txt) |
| [formal/](formal/) | Ledger and write-off BFS | `python3 -I formal/verify_bfs.py` | [5 configurations](results/tla_verification.txt) |
| [formal/verify_protocol_liveness.py](formal/verify_protocol_liveness.py) | Protocol safety and liveness | `python3 -I formal/verify_protocol_liveness.py` | [10 slices and Java simulation](results/tla_protocol_verification.txt) |
- Only frozen V2.1 received an independent blind evaluation. The H scenarios informed V2.2, so its [rerun](results/blind_eval_output.txt) is a regression test. `blind_eval.py` prints the SHA-256 of `experiment.py` before import and after evaluation and exits 1 on mismatch. Pinning 64 hex digits checks both values and stops before import or execution if the first check fails.
```sh
python3 -I blind_eval.py --freeze-sha256 548128c952b358cd737e3d4cffeabbc79c8856a4a0935aa914a6b3445463f91b
```
## Ledger and V2.2 control law
A node checks `avail(i) = init[i] + sum(recv[i]) - sum(sent[i]) - consumed[i]` before spending or transferring, writes the WAL, then applies the change. Temporary outages, packet loss and partitions limit local visibility. The directed flux `S_ij - R_ji` (cumulative sent minus received) remains in the global balance. With intact WALs, eventual delivery of cumulative replay restores receipts by `max` without write-off. Restart restores `consumed` and `sent`, increments `epoch` and clears volatile `recv`, probes and caches. Negative balances block spending and transfers until replay restores credit.
- **Audit.** On consumption, transfer, receipt change, crash, restart and completion, check `0 <= recv[i][j] <= sent[j][i]` and `consumed[i] + sum(sent[i]) <= init[i] + sum(max_recv[i])`. The independent `max_recv` tracks actual deliveries across crashes for audit only.
- **Conservation.** Check `sum(avail) + sum(sent - transpose(recv)) + sold == Q` and `sum(consumed) == sold` against independent commits. `wal_consumed_hist` and `wal_sent_hist` detect rollbacks these sums can miss, including loss of one undelivered transfer.
- **Scheduling.** The simulator uses `τᵢ(t) = offsetᵢ + rateᵢ × t` for local wake-ups every 20 ms by default. Nodes compute every 2 steps or earlier on low-water pulses or empty reports. Neither control nor ledger reads physical time, clock rate, global balance, the final 5% window or scenario ID. Decisions need no leader, leases, central coordination or global time barrier.
- **Wire.** V2.2 emits only `t f e q s r a c p aq g`. Audit precedes loss. `t` is `ST` or `PL`. Strict integers `f e q s r a c` encode source, epoch, sequence, cumulative sent and received, balance and request count. `c` survives restart, counts refusals and deduplicates last-unit grants. The shared validator also accepts `dq`, which V2.2 omits. Optional `p aq` are integer probe and echo IDs. No field carries time.
- **Snapshots.** Only a newer `(epoch,q)` replaces `rep_a,rep_r` together. With `infl = sent[i][j] - rep_r`, use `max(0,rep_a + infl)` (−8 plus 10 gives 2). Optional `g` stores five integers `[k,e_k,q_k,a_k,vq_k]` with demand in thousandths. Hints affect edge selection only, never snapshots, ACKs or spendable balances.
- **Ranging.** Each edge tracks one current probe and up to `MAX_OPEN_PROBES = 16` recent IDs for late echoes. Cantor-pair epoch and edge sequence, using the low bit for type. Echo even probes immediately (first 2, every 8th and on timeout). Cold starts and RTT jumps use uncapped 2× local-step backoff. A matched echo or fresh contact after a stale interval resets `retry_window`. Ignore unmatched echoes.
- **Replies.** Piggyback ordinary `pending_echo` as `aq` on the next packet, including immediate ACKs for new credit, replay for `r < sent` or a fresh `PL`. Duplicate probes alone elicit no extra echo. Combine same-edge transfers and scheduled probes, skipping empty updates while waiting.
- **Sampling.** Only completed even probes update RTT steps `W_bar`, variance, local RTT demand `rtt_ci` and the cross-edge mean. Sample counts at local receipt and peer send. Smooth adjacent differences `du,dv` and step spans together on matched echoes with gain `1 - exp(-1/6)`. Both intervals include piggyback delay. Estimate `νⱼ = v_bar × W_bar / cycle_bar`. Re-anchor on epoch change, stale reports or count regression. One-way variation biases samples.
- **Bursts.** A fresh direct `PL` exceeding six cuts (`dv > 6 × max(1,v_bar)` and `dv > 2 × du`) uses gain `dv / (dv + 6 × v_bar)` for both increments and span, sampled once even with an echo. Other pulses leave anchors intact. A pulse alone neither closes ranging nor lifts a reverse hold.
- **Fan-out.** Probe every `max(8, W_bar)` steps, allowing an immediate second probe. Of more than 2 candidates take the oldest (one-step bonus for unacknowledged credit), then the richest at low water or the largest `νⱼ / (1 + max(0, stock))` otherwise. From 4 nodes, rotate one hint at most per planned packet. Prefer newer hints only at low water, for depleted peers or after more than 8 steps. With positive effective total, low water triggers `PL` to at most 2 richer direct peers per step.
- **Recovery.** On restart, send `PL` to all peers. While negative, retry every step without probes only for missing direct reports. A negative report with `r < sent` triggers immediate unicast `ST` replay without a probe. Reset demand on epoch change. Withhold new grants to `rep_a < 0` until nonnegative. Only increased receipts freeze the reverse direction. Only closing a probe opened afterward clears it, though direct zero or a fresh `PL` allows early replenishment without a fixed wait.
### Transfer budget
1. **Reachable quota.** For positive `rep_a`, subtract `νⱼ × (age_steps / W_bar + 1/2)`, floor at zero, then add `infl`. Otherwise use `max(0,rep_a + infl)`. Sum peer estimates and local balance into `A` for control only.
2. **Weights.** Scale matched increments by RTT steps over cycle steps. The local edge mean plus peer sum gives `N_rtt`. With `R_eq = A / max(N_rtt,1)` and `α = 1 / (1 + (R_eq / 96)²)`, mix normalized per-step demand (weight `α`, no sparse-sample cap) and equal shares (weight `1-α`, vanishing quadratically near depletion) into `wᵢ`.
3. **Reserve.** If every peer estimate is positive, `Bᵢ = (1-α) × sqrt(wᵢ × (1-wᵢ) × A) + α × A × wᵢ × 0.25 × R_eq / (R_eq + 8)`, else zero. Reserve the larger of `ceil(A × wᵢ + Bᵢ - 0.5)` and rounded local demand over one-way delay for ordinary grants. The 96 and 8 RTT horizons, 0.25 friction and EWMA memory are experimental.
4. **Flow.** Shrink `u_bar,v_bar` toward their mean by `1-α` to obtain `u,v`. Multiply the lesser of `q_star = (aᵢ × v - aj × u)/(u+v)` and peer deficit by `γ = 1-exp(-Δstep/(exp(1-α) × W_eff))`. `W_eff` takes the maximum of smoothed RTT, open ranging age and unacknowledged age, excluding piggyback waits. Allow a one-unit floor for empty peers or deficit ≥ 1 with `R_eq < H_M/2`. Scale to budget and allocate in descending flow order.
5. **Limits.** Cap each edge including outstanding credit at `max(2,ceil(2.2 × νⱼ + 1))`. After `5 × (W_bar + 3 × W_std)` unacknowledged steps, only replay. For the last unit require `aj == 0`, `infl == 0`, same-cut `v_bar > 2 × u_bar` and `v_bar > 0`, direct `c > 0`, a newer `(epoch,c)` than on the last grant, empirical `νᵢ < 0.45` and no quieter reachable peer with credit. The cross-edge mean counts as silence below the EWMA gain. Record `(epoch,c)` on every grant. Later reversals remain possible.
## S1–S10 simulation
- **Baselines.** V1, ledger, network, S1–S10 requests and statistics follow `c49f320`, including original S1–S5b network parameters. `CentralLock` uses node 0, one RTT and a corrected half-duplex majority check (`not blocked(L, j) and not blocked(j, L)`) without replication costs. `StaticEscrow` splits evenly. `NaiveTransfer` sends half the balance gap up to local credit. Decisions take 0 ms, excluding CPU, queue and WAL flush latency.
- **V1.** Broadcast every 50 ms locally. Runway uses 0.5 s smoothing, a floor of 1 request/local second, 20% dead band, 0.4 damping and 1 s expiry. Below 0.25 s, pulse at most every 25 ms. `max(0, rep_a) + infl` biases negative restarts. The cap covers one snapshot pair only, so delayed observations or concurrent transfers can reverse runway order.
- **Sampling.** S7 uses seeds 1–5, the other 11 use 1–10. All 5 mechanisms share requests and initial network randomness per seed. Packet loss targets and transfer-triggered crash times can differ. Average and take extremes over nonempty per-seed windows (`n/a` if empty).
- **Metrics.** Divide client admissions and rejections with global credit still available (including downtime) by all requests to obtain success and false rejection (FR). Tail windows use remaining credit on arrival. Utilization is commits/Q. Ping-pong counts opposite transfers on the same pair within the preceding 1 s. Timing is for statistics only.
- **Traffic.** Count 28 B IPv4/UDP plus compact JSON per packet including drops and copies, split by send time into `[0, dur)` and drain. Drain stops new transfers but continues sync and audit for 3 s (H2 5 s, H3 5.5 s, also sampled at 3 s). Divide each phase by total client successes. Sender totals by type exclude copies.

| Scenario | Nodes / Q | Load and faults |
|---|---|---|
| S1 | 5 / 9500 | 20 seconds, an average of 500 requests per second; at 10 seconds the hotspot moves from node 0 to node 3; 3% packet loss |
| S2 | 2 / 5000 | Hard partition during `[6,14)` seconds; at 10 seconds 80/20 flips to 20/80 |
| S2b | 2 / 4000 | Same partition; 80/20 does not flip |
| S3 | 5 / 6000 | 15% loss, 10% duplication, 10% reordering; after 5 seconds node 1 crashes for 2 seconds after writing a transfer to the WAL but before sending it |
| S4 | 5 / 10000 | 12000 requests within 20 seconds; load flips at 10 seconds; the final 10% and final 5% are observed |
| S5 / S5b | 5 / 8000 or 7300 | RTT rises from 20 ms to 200 ms during `[5,12)` seconds; about 7200 requests on average within 18 seconds |
| S6_strand | 5 / 1000 | 1500 requests within 15 seconds; from 5 seconds, nodes 1–4 stop receiving traffic and node 0 handles all requests |
| S7_N20 | 20 / 2800 | 6-second WAN, an average of 500 requests per second; at 3 seconds an 80% hotspot moves from node 0 to node 19 |
| S8_crash_importer | 5 / 6000 | Node 0 rises from 55% to 85% at 10 seconds; after consuming more than 2160, it crashes for 0.5 seconds after receiving new credit but before acknowledging it, and remains at 85% after restart |
| S9_clock | 2 / 4000 | Physical load split evenly; clocks are `(10⁷, 2.5)` and `(0, 0.4)` respectively; hard partition during `[6,14)` seconds |
| S10_half_duplex | 2 / 4000 | 20/80 load; during `[4,12)` seconds only 0 → 1 is fully dropped while 1 → 0 stays open |
- S8 starts at 55% to create a net importer. Starting at 85% could give V1 enough credit to miss the intended crash window. Both versions check the trigger, consumption threshold, restart deficit and rebuild. S10 checks each edge cap, outage peak, breaker and ACK catch-up.
- **Main runs.** Exit 0 in 113.6 s. All 575/575 pass with zero over-deductions, audit violations, leaks, undrained credit, ledger drift or pending requests. Audited 505,892 main and 108,952 negative-control packets, rejecting 5/5 invalid samples.
- **Replay.** Two fresh instances replay 1,644 ordered arrivals, deliveries, wakes and drains without redelivering generated packets. At `1.0×/1.0×` and `2.5×/0.4×`, all serialized packets, `consumed`, `sent`, `recv` and 33 ordered transfers match byte for byte. S9 varies live scheduling separately.
- **Separate regressions.** Passed 4/4 crash points. `Q=2` with `[1,0]` transferred once, leaving 0. Checks cover 4-node hints, lost first pulses from both senders, negative replay, missing-peer retries, immediate recovery at zero, 2× backoff, epoch changes and delayed echoes. WAL corruption of consumption, transfers or both was detected 10/10 each (30/30), including 10 transfer-only runs with zero over-deduction or final drift.
### Success, traffic and transfers
S and H tables show seed means **V1 → frozen V2.1 → V2.2**. `—` marks an unreached window. Rounding to 0.00% can hide rare refusals. The earlier V2.1 `results/benchmark_output.txt` had SHA-256 `5a929ebebf25d9053726f9d921a3acb662d24f34285a05be2b37c5e3c36427c4`.

| Scenario | Success rate | Overall false-rejection rate | Final-5% false-rejection rate | Unconsumed remainder |
|---|---|---|---|---|
| S1 | 95.40% → 95.40% → 95.40% | 0.51% → 0.56% → 0.45% | 8.18% → 10.14% → 8.33% | 0.0 → 0.0 → 0.0 |
| S2 | 94.58% → 100.00% → 100.00% | 5.42% → 0.00% → 0.00% | — → — → — | 1239.5 → 1023.3 → 1023.3 |
| S2b | 99.52% → 99.54% → 99.54% | 0.08% → 0.02% → 0.02% | 1.55% → 0.44% → 0.49% | 42.6 → 41.9 → 41.9 |
| S3 | 89.42% → 89.42% → 89.42% | 0.60% → 0.71% → 0.71% | 6.03% → 8.66% → 8.81% | 0.0 → 0.0 → 0.0 |
| S4 | 83.33% → 83.33% → 83.33% | 0.15% → 0.14% → 0.19% | 3.43% → 3.23% → 4.42% | 0.0 → 0.0 → 0.0 |
| S5 | 100.00% → 100.00% → 100.00% | 0.00% → 0.00% → 0.00% | — → — → — | 842.6 → 842.6 → 842.6 |
| S5b | 100.00% → 100.00% → 100.00% | 0.00% → 0.00% → 0.00% | 0.06% → 0.03% → 0.03% | 142.8 → 142.7 → 142.7 |
| S6 | 66.40% → 66.67% → 66.67% | 33.60% → 0.27% → 0.25% | 91.64% → 7.11% → 6.67% | 4.0 → 0.0 → 0.0 |
| S7 | 93.58% → 93.62% → 93.63% | 6.29% → 3.45% → 3.87% | 52.34% → 37.79% → 41.68% | 1.4 → 0.4 → 0.0 |
| S8 | 89.42% → 89.42% → 89.42% | 3.37% → 3.80% → 3.71% | 5.83% → 12.97% → 11.80% | 0.0 → 0.0 → 0.0 |
| S9 | 76.28% → 99.54% → 99.54% | 23.72% → 0.03% → 0.03% | — → 0.68% → 0.59% | 967.0 → 41.9 → 41.9 |
| S10 | 99.51% → 99.54% → 99.54% | 0.08% → 0.04% → 0.04% | 1.66% → 0.88% → 0.87% | 43.3 → 41.9 → 41.9 |

| Scenario | Request-phase KiB | V2.2 reduction vs. V1 | Drain-phase KiB | Ping-pong count | Transfer count |
|---|---|---:|---|---|---|
| S1 | 792.9 → 590.4 → 664.3 | 16.2% | 104.9 → 40.3 → 49.3 | 69.1 → 16.3 → 21.1 | 331.2 → 1383.7 → 1455.0 |
| S2 | 78.7 → 74.4 → 72.0 | 8.5% | 10.9 → 4.5 → 4.4 | 0.0 → 2.7 → 3.4 | 19.9 → 228.0 → 228.7 |
| S2b | 74.9 → 71.0 → 73.4 | 1.9% | 10.6 → 4.4 → 4.3 | 0.5 → 0.4 → 0.2 | 14.1 → 215.7 → 217.3 |
| S3 | 667.0 → 309.9 → 353.2 | 47.0% | 115.2 → 36.2 → 49.0 | 15.2 → 13.2 → 8.7 | 155.8 → 484.6 → 414.8 |
| S4 | 911.7 → 508.2 → 565.1 | 38.0% | 104.7 → 41.2 → 50.2 | 7.7 → 24.2 → 22.7 | 170.4 → 956.3 → 929.2 |
| S5 | 653.9 → 494.4 → 527.1 | 19.4% | 106.1 → 39.7 → 49.6 | 17.5 → 0.0 → 1.1 | 129.6 → 1204.5 → 1141.5 |
| S5b | 657.0 → 496.4 → 530.2 | 19.3% | 105.1 → 38.5 → 49.1 | 19.7 → 4.8 → 11.2 | 144.7 → 1179.5 → 1093.9 |
| S6 | 590.1 → 258.1 → 300.4 | 49.1% | 100.9 → 38.8 → 47.1 | 124.9 → 4.7 → 4.2 | 282.0 → 298.7 → 298.6 |
| S7 | 4314.8 → 1813.9 → 1863.7 | 56.8% | 1918.4 → 721.7 → 744.1 | 1829.6 → 37.2 → 70.8 | 3036.8 → 1430.6 → 1443.6 |
| S8 | 588.9 → 373.5 → 425.6 | 27.7% | 103.4 → 38.7 → 47.7 | 89.3 → 3.0 → 20.6 | 231.0 → 744.0 → 780.0 |
| S9 | 148.4 → 22.8 → 19.3 | 87.0% | 15.3 → 2.9 → 4.2 | 0.8 → 2.8 → 1.7 | 16.5 → 17.2 → 16.6 |
| S10 | 75.1 → 70.2 → 69.1 | 8.0% | 10.6 → 4.3 → 4.5 | 0.0 → 1.4 → 1.3 | 16.4 → 211.0 → 212.4 |
- **Traffic and partitions.** Both phases used fewer bytes than V1 across 12 scenarios. Hints and backoff added overhead at 4–9 nodes versus V2.1. S2 and S9 partition minima were 100%. S10 `CentralLock` FR was 39.82% (partition success 0.22%). V2.2 peaked at 15 units, maximum observed cap 18, unacknowledged after recovery 0.
- **Tail.** S4 final-5% FR peaked at 6.02% versus V1's 5.48%. S6 exhausted credit with 4 coalesces per run. S7 exhausted 5/5 (maximum remainder 0.0). First-second FR after the shift fell from 0.58% to 0.00% versus V2.1, while tail FR and ping-pong rose.
- **Recovery.** All 10 crashes per scenario hit the intended window. Rebuild mean/maximum in ms from V2.1 to V2.2 rose in S3 from 50.7 / 76.2 to 86.6 / 330.4 and fell in S8 from 52.6 / 102.3 to 43.3 / 48.1 (minimum reset balance −1,383).
## H1–H6 regression
With 5 mechanisms and 10 disjoint seeds (101–110) per case, 350/350 passed in 66.03 s with the same six zero counts as S. All 344,928 packets in 70 V2.2 runs passed the time-free audit, with no credit in flight at 3 s of drain. Frozen V2.1 `results/blind_eval_output.txt` SHA-256 was `2071892a7f1d87894c9d2862f96fcef9e86ccaba7463882b4607f81fd2576ba9`.

| Scenario | Success rate | Overall false-rejection rate | Final-5% false-rejection rate | Unconsumed remainder | Request-phase KiB | Ping-pong count | Transfer count |
|---|---|---|---|---|---|---|---|
| H1 | 92.00% → 92.00% → 92.00% | 2.14% → 5.37% → 3.94% | 18.87% → 31.65% → 33.77% | 0.0 → 0.1 → 0.0 | 1043.8 → 591.2 → 672.8 | 385.3 → 82.4 → 123.0 | 964.2 → 970.4 → 938.3 |
| H2 | 85.89% → 85.89% → 85.89% | 9.59% → 4.78% → 4.75% | 27.64% → 20.77% → 20.16% | 0.0 → 0.0 → 0.0 | 3115.4 → 852.3 → 1046.2 | 432.9 → 31.2 → 37.6 | 1079.8 → 1178.4 → 1126.9 |
| H3 | 88.45% → 99.62% → 99.64% | 11.55% → 0.20% → 0.16% | — → 3.75% → 2.98% | 423.4 → 22.7 → 22.0 | 331.5 → 98.2 → 86.0 | 5.5 → 2.3 → 5.4 | 54.7 → 27.9 → 36.1 |
| H4 | 85.71% → 85.71% → 78.94% | 1.89% → 0.55% → 20.82% | 6.97% → 5.71% → 41.73% | 0.0 → 0.0 → 379.5 | 1161.2 → 504.0 → 451.2 | 105.2 → 31.2 → 15.7 | 411.2 → 827.2 → 623.0 |
| H5 | 30.50% → 30.42% → 33.33% | 69.50% → 69.58% → 5.33% | 98.77% → 99.38% → 47.62% | 3.4 → 3.5 → 0.0 | 1435.6 → 590.5 → 682.7 | 27.8 → 20.3 → 43.0 | 73.9 → 72.7 → 121.7 |
| H6a | 89.25% → 100.00% → 100.00% | 10.75% → 0.00% → 0.00% | — → 0.00% → 0.00% | 530.4 → 111.7 → 111.7 | 129.3 → 21.7 → 29.5 | 0.0 → 1.2 → 0.0 | 39.7 → 13.7 → 7.7 |
| H6b | 92.90% → 99.94% → 100.00% | 7.10% → 0.06% → 0.00% | — → — → — | 247.9 → 198.2 → 197.8 | 189.1 → 91.2 → 97.2 | 12.8 → 1.1 → 0.2 | 63.4 → 191.9 → 186.4 |
- **H1.** On a 7-node asymmetric WAN with bursts and 3 random shifts, first-second FR was 3.60% → 11.83% → 5.72%. Overall FR fell 1.43 percentage points from V2.1 but exceeded V1. Half-RTT estimates retain directional bias.
- **H2.** 9 nodes, clock rates 0.4–2.5, 12% loss, 8% duplication, 8% reordering, 6× RTT and two crashes. Slower rebuild per seed (mean/maximum ms) was 126.5 / 320.6 → 592.9 / 980.0 → 275.1 / 307.5. All 10 recovered, minimum reset −1,024.
- **H3.** With 3 equally loaded nodes and 30/300 ms RTTs, V2.2 entered partition holding 1205 / 1192 / 1202 and each node achieved 100% success. V1's fast node reached 24.78%.
- **H4.** As 6 nodes in three islands reconnect without restart, doubling `retry_window` beyond the former 128-step cap can delay first contact. Phase success was `100.00% | 80.07% | 47.40%`, FR `0.00% | 19.93% | 51.81%`, maximum remainder 643.0. [Part A](#adaptive) uses a separate 3-seed comparison.
- **H5.** 8 nodes shared 40 units over 120 requests, with 4 going quiet. All 10 seeds depleted credit. Quiet-node remainder averaged and peaked at zero. Coalesces averaged/peaked at 22.5/30.0.
- **H6a.** After 2 equally loaded nodes swapped 2.5× and 0.4× clocks, mean outbound volume was 19.8 units and maximum allocation drift 41.0.
- **H6b.** With 3 nodes and loss, traffic stopped with 14.0 units in flight on average. The restarted receiver reached −362. Rebuild mean/maximum in ms was 38.4 / 153.8 → 105.8 / 237.2 → 73.6 / 169.9. Another 0.9 transfers (1.2 units) followed. All 10 cleared before drain.
## Go prototype
[Go tests](results/go_proto_output.txt) on `go1.26.2 darwin/arm64` covered 14 `.go` files plus `go.mod`. `go vet ./...` reported no warnings and 30/30 top-level tests passed under `-race` in 45.475 s. Disk and process scheduling affect rates, latencies, transfers and packet counts.
### WAL and disk barriers
- **Commit.** With 64 goroutines and 4,096 deductions per mode excluding the initial epoch write, group commit batches up to 256 queued operations. Each flush ends with a 76 B `RecordCommit`. ACK follows a successful barrier. `syncDir` covers creation and truncation. Batching yielded 35.50× throughput and 97.36% fewer flushes. Replaying original requests after restart caused no duplicate deductions.
- **Recovery.** `TestTornTailAndCRC` and `TestWALAlignedUncommittedTail` check truncation of partial, misaligned or uncommitted tails after the last valid commit and `errCorrupt` for damaged committed frames.

| Mode | Throughput (ops/s) | fsync count | Ops per flush | P50 (ms) | P95 (ms) | P99 (ms) | Recovered ops | Over-deduction |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Per-op flush `PerOpSync` | 251.5 | 4,096 | 1.00 | 255.968 | 285.953 | 347.984 | 4,096/4,096 | 0 |
| Group commit `GroupCommit` | 8,928.9 | 108 | 37.93 | 7.857 | 9.893 | 10.007 | 4,096/4,096 | 0 |
- [wal.go](go-proto/wal.go) separates `BarrierMode` from batching. On [darwin](go-proto/wal_sync_darwin.go) the default `fcntl(F_FULLFSYNC)` fails closed on `ENOTSUP` without the `os.File.Sync` fallback. Raw `SyncFsync` leaves volatile drive cache unflushed. [Other platforms](go-proto/wal_sync_other.go) use `os.File.Sync` for both. [Barrier tests](go-proto/wal_test.go) used separate APFS files.

| Primitive (200 appends of 76 B + flush) | P50 (ms) | P99 (ms) | Mean (ms) |
|---|---:|---:|---:|
| `fsync(2)` | 0.030 | 0.076 | 0.033 |
| `os.File.Sync` | 3.960 | 4.044 | 3.706 |
| `fcntl(F_FULLFSYNC)` | 3.948 | 4.032 | 3.698 |

| Mode (2,048 ops, separate APFS files) | Concurrency | Throughput (ops/s) | Flushes | Ops per flush | P50 (ms) | P99 (ms) | Recovered | Over-deduction |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Per-op `fsync(2)` | 64 | 25,045.6 | 2,048 | 1.00 | 2.239 | 5.469 | 2,048/2,048 | 0 |
| Group commit `fsync(2)` | 64 | 380,828.4 | 60 | 34.13 | 0.150 | 0.454 | 2,048/2,048 | 0 |
| Per-op `F_FULLFSYNC` | 64 | 249.9 | 2,048 | 1.00 | 255.039 | 360.043 | 2,048/2,048 | 0 |
| Group commit `F_FULLFSYNC` | 64 | 9,318.9 | 53 | 38.64 | 7.151 | 9.907 | 2,048/2,048 | 0 |
| Group commit `F_FULLFSYNC` | 256 | 29,305.0 | 14 | 146.29 | 7.758 | 11.684 | 2,048/2,048 | 0 |
- At concurrency 64, batching raised throughput by factors of 37.3 for `F_FULLFSYNC` and 15.2 for `fsync(2)`, with a full flush count ratio of 38.6× (per-op to group). The 100.2× per-op `fsync(2)` throughput advantage carries no power-loss durability guarantee.
### Single-key UDP and disk loss
Each [single-key node](go-proto/node.go) runs in a separate process with direct routes, static X25519 ECDH and pairwise `ClusterID`-bound HMAC-SHA256. A loopback proxy injects loss, duplication, reordering and partitions. Audits compare ACKs with disk commits and check time-free packets before forwarding. `TestUDPReplayNoAmplification` checks that `field.go` responds only to advances, new even probes or urgent packets with a fresh sequence or new probe.

| Scenario | Processes | ACK/WAL | Units transferred | Conforming/emitted packets | Fault and recovery observations |
|---|---:|---:|---:|---:|---|
| Hotspot 0 → 3 | 5 | 200/200 | 196 | 761/761 | The two hotspots each deduct 55 units starting from an initial 40 units; 40 dropped, 45 duplicated, 25 reordered |
| Net importer hit by `SIGKILL` | 3 | 108/108 | 68 | 145/145 | 48 units deducted and 6 units in flight before the crash. On restart, epoch 1 → 2; deductions are rejected while the balance is −12; UDP replay restores `recv` from `[0,0,0]` to `[0,33,6]` (6 dropped, 5 duplicated, 19 reordered, 7 partitioned) |
| 2.5× and 0.4× clocks, hotspot 0 → 1 | 2 | 160/160 | 108 | 203/203 | 25 ms request interval; 32/32 succeed during the partition and 116/116 before drain (100%); 1 dropped, 0 duplicated, 1 reordered, 7 partitioned |
| Total | — | **468/468** | **372** | **1,109/1,109** | Over-deduction, loss of acknowledged requests, leaks, and in-flight amount after drain are all 0 across the three groups |
- **Ranging.** `TestWANHighRTTRangingConvergence` used backoff and an immediate second probe at 300 ms RTT (`rate=2.5`). Convergence took 1.354 s, with 48 hotspot deductions, 60/60 total and 29 units transferred. `TestSingleKeyAlreadyRangedRTTJumpReconverges` reset `ranged=false` on a 6 ms (`w=1.0/1.0`) → 300 ms jump, reconverged in 903 ms (`w=37.0/37.0`) and completed 60 hotspot deductions in 687 ms (80/80 total, 56 transferred, 225/225 compliant). Neither leaked or over-deducted.
- **Loss and skew.** `TestHeterogeneousStepRateRangingAndRTTJump` verified `8x_asymmetric_no_odd_probe_drop` (no false outage on delayed odd echoes) and `4x_asymmetric_midrun_rtt_jump` (reconvergence), without stalls, over-deductions or leaks. `TestDroppedSteadyStateAndHealingPacketsNoStall` confirmed retries after lost control and restart recovery packets.
- **Direct routes.** `TestUDPSpoofRejectionDirectRoutesAndLowWaterPulse` blocked 4 forged frames (`Epoch=999999, S=1000000`) across 3 nodes, with `minted=0, deafened=false`, 45/45 deductions and `recv0=[0,15,15]`. Low-water `PL` took 3.376 ms within a 50 ms wake interval.
- **Fencing.** Reserve offline write-off for permanent loss of all recoverable local ledger evidence. Deleting the WAL after `SIGKILL` simulates that loss. Restart cannot reclaim initial credit. `FreezeDeadPeer` persists each participant's edge counters and blocks late transfers. A checkpoint gives a lower bound on consumption. A final seal fixes consumption, while [reissue also depends on complete evidence and a unique decision](#limits).

| Evidence with permanent fencing | Node credit upper bound | Consumed checkpoint | Provably unconsumed | Unknown | Written off | Reissued | Survivor deductions | Total reconciliation | Over-deduction |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Ordinary checkpoint | 22 | 4 | 0 | 18 | 18 | 0 | 38 | 60/60 | 0 |
| Final seal | 22 | 7 | 15 | 0 | 5 | 10 | 48 | 60/60 | 0 |
- Without permanent fencing, duplicate deductions up to the exposure cap are possible. Restoring an old WAL snapshot exposed overlap against sealed details. Reconciliation resumed after an interrupted compensation write.

| Scenario | Credit upper bound | Reissue cap | Used | Zombie node cumulative deductions | Overlap and exposure | Requests pending reconciliation | Net total | Silent corruption |
|---|---:|---:|---:|---:|---:|---|---:|---:|
| No permanent fencing, old snapshot resurrected | 17 | 8 | 7 | 15 | **5 ≤ 8** | #202 compensated 2 units, #203 compensated 3 units | 60/60 | 0 |
- **Freeze and quorum.** `TestFreezePreventsInFlightOversell` checks `ErrContract` before freeze and `ErrFenced` for late UDP, `Admit` and `Transfer` afterward. `TestFreezeClearsHealingOnRebootedSurvivor` clears `Healing[dead]` on restarted survivors. `TestMajorityWriteOffRejectsMinorityAndRetiredPadding` rejects minorities and retired members counted toward quorum.
- **Cascades.** `TestContingentSalesIsolatedOnCascadingFailure` separates `ContingentSales` from `Sales` through replay and later loss. In `TestCascadingWriteOffContingentRetry` (`N=5`), `dead4` (4/5, bound 25) reissued 10. `node0` deducted 20 above `Initial − out = 15` and failed. `PriorReissued=0` was rejected. With `PriorReissued=10`, `dead0` (3/5) had bound 25, checkpoint 20 and reissue 4. A retry deducted the 4 units only once.
### Multi-key UDP
[multikey.go](go-proto/multikey.go) uses `mkVersion=2`, direct routes, canonical `int64` encoding and the same X25519/HMAC authentication. A 57 B header plus up to 21 increments of 52 B gives `1,149 B + 32 B HMAC = 1,181 B ≤ 1,200 B`. [Tests](go-proto/multikey_test.go) used 3 nodes in one process, loopback UDP with 4% loss, 2% duplication, 1 ms/4 ms delays and 0–3 ms jitter, and group `F_FULLFSYNC`. With 1,000 keys × 6 units, both modes completed 6,000/6,000 unit requests with exact WAL replay, `send_err=0`, zero over-deductions, leaks or residual transfers.

| Channel | Datagrams | Payload KiB | KiB incl. IPv4/UDP | Keepalives | Increments | Increments/frame | Max frame (B) | Drain (ms) | WAL flushes | Conforming/captured | Dropped | Duplicated |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Shared channel (1) | 1,276 | 1,411.7 | 1,446.6 | 6 | 25,615 | 20.07 | 1,181 | 226 | 57 | 1,276/1,276 | 55 | 18 |
| One per resource key (1,000) | 41,435 | 5,704.4 | 6,837.4 | 6,457 | 41,416 | 1.00 | 141 | 631 | 91 | 41,435/41,435 | 1,607 | 804 |
- **Multiplexing.** With 64-bit counters, per-key/shared ratios were 32.5× for datagrams (27.5× excluding keepalives), 4.0× for payload and 4.7× including 28 B IPv4/UDP headers.
- **Binding.** `TestCoupledVectorGroupsDualMonotone` used 2 nodes and 4 keys of 20 units each. Independent grants completed 12 of 28 bundles, stranding 32 units in 16 partial bundles. Coupled A completed 20/20 in 36 ms (0 stranded). Node 0 made 8 `ReleaseGroup` calls (`Returned` 0 → 8 per key). Node 1 cleared 8/8 in B (25 ms). C released 3 and added 3 in 34 ms. Total transferred 84, compliant 33/33, final active 20, `consumed=[23,8]`, `returned=[8,3]`, exact replay and restart.
- **Grants and intent.** `TestMultiKeyAntiStarvationAndPriorityOrder` orders `allocateGrants()` by `(rank, nodeID)`. In 3-node A1 (empty) and A2 (holding `Key0`), impossible `{0,1,2}` leaves `{0,1}` feasible (`stranded=0`). `TestMultiKeyValidationCrashRebootAndSpoofedUDP` checks `mkRecIntent`/`mkRecCancel`, `ErrEpochHash` on mismatch, 4 rejected forgeries and restart recovery to `recv=[0,2]` with durable `#104` completed at `epoch=3`.
- **Isolation.** `TestMultiKeyPerPeerHealingWithDeadPeer` checks per-peer `p.healing`. With C offline and `A.Epoch=2`, `A.Healing=[false, false, true]`, `A.Avail=[0, -2, 0]`, `plan()` skips deficit keys. Healthy transfers reach `A.Sent[B]=[3,0,0]`, `B.Sent[A]=[0,0,4]`, 45/45 compliant, no over-deductions or leaks.
- **Recovery.** `TestMultiKeyPeerRebootClearsAvailAndKnown` clears stale `avail` and `known` on epoch change. `TestMultiKeyOutOfOrderCoverDoesNotEndHealing` checks `healCoverMax` against premature completion. `TestMultiKeySilentPeerHoldNeedNoDeadlock` expires silent or partitioned peers' reservations via local-step `holdTTL()`.
- **RT6/RT7/RT8.** `TestMultiKeyRT6StaleAndHalfDuplexDoNotBalloonHoldTTL` checks stale frames and half-duplex loss cannot inflate `holdTTL`. `TestMultiKeyRT7MonotonicEchoPAndRebootReset` checks strict `echoP` monotonicity and reboot reset. `TestMultiKeyRT8DelayedOldEpochAndDoubleRebootHealing` checks healing across late old epochs and concurrent restarts.
## Coupled vector quotas
- **Allocation.** [Vector control](vector_field.py) shares one integer probe/echo channel across K dimensions. V2.2 proposes scalar transfers independently. Blocked bundles use local credit, pairwise `Avail`, `(rank, id)` priority and capped supplier grants for complementary reservations. Local steps or causal rounds expire `held`. Causal rank resolves the tested P0 ring deadlock. Control cannot see global time, the event queue or the auditor.
- **Replay and release.** Restart clears `recv`. Peer replay via `max(recv, sent)` rebuilt 2,832 units in V5. With `balance [2,-1]`, `(1,0)` remained legal before full healing. `consumed` and `returned` grow independently. Durable release deduplication rejected duplicate, cross-node and unknown requests 10/10. Stale replay exposed `NaiveMutableRefund` 10/10.
- **Derivation.** Requests occupy every segment of `[l, r)`. Interval graphs are perfect, so execution-time coloring can reuse slots at touching endpoints and add slots only on a larger clique. `seat_audit()` checked 400/400 colorings, 25,412/25,412 bundles and 101,018 segment slots with `seat_switches=0, seat_conflicts=0`. Invalid bounds, duplicates and over-capacity failed 4/4.
- **Starvation.** With 3 nodes, partial holdings and a zero-credit gateway, infeasible `(1,1,1,1)` versus feasible `(1,1,1,0)` yielded starvation `0/20` (`oversells=0, leaks=0, seat_switches=0, wire_audited=4,406/4,406`). With 2 nodes, `(1,1,1)` versus `(1,1,0)` passed 10/10 (`transfers=13, false=67/10000, oversells=0, leaks=0`). Single-grant and lost-echo expiry checks passed 10/10.
- **V8.** Both layouts use `(CPU, RAM, GPU, NVMe) = (8, 16, 3, 8)` with classes `(1,2,0,1)`, `(2,4,1,2)`, `(4,8,2,2)`, `(1,6,0,2)`, weights 1/5/3/1 and durations 6–14. V8a starts mismatched. V8b starts balanced at `[4,8,1,4]` and `[4,8,2,4]`.
- **Totals.** 12 scenarios × 4 mechanisms × seeds 1–10. Gross admissions over 10 seeds include later releases.

| Scenario | Scale | CentralLock | StaticVectorEscrow | IndependentScalarFields | VectorConservationField |
|---|---|---:|---:|---:|---:|
| `V1_complementary_trap` | N=2, K=6, C=1 | 10 | 0 | 2 | **10** |
| `V1b_complementary_bulk` | N=2, K=6, C=10 | 100 | 0 | 96 | **100** |
| `V2_12306_mixed_rush` | N=5, K=9, C=120 | 2,042 | 1,633 | 2,034 | 2,030 |
| `V3_hotspot_shift` | N=5, K=6, C=96 | 1,690 | 1,066 | 1,690 | 1,693 |
| `V4_partition_skewed_clock` | N=3, K=6, C=120 | 679 | 1,413 | 1,377 | 1,381 |
| `V5_crash_reboot` | N=4, K=6, C=96 | 1,494 | 963 | 1,486 | 1,479 |
| `V6_micro_last_seat` | N=3, K=4, C=4 | 40 | 30 | 32 | **40** |
| `V7_refund_recirculation` | N=2, K=6, C=12 | 340 | 300 | 340 | 340 |
| `V8a_mismatch_recovery` | N=2, 4-dim BOM (mismatched initial) | 739 | 285 | 594 | 617 |
| `V8b_balanced_layout` | N=2, 4-dim BOM (balanced initial) | 739 | **661** | 625 | 632 |
| `V9_nway_3leg_starvation` | N=3, K=3, C=1 | 10 | 0 | 1 | **10** |
| `V9b_nway_4leg_starvation` | N=4, K=4, C=1 | 10 | 0 | 1 | **10** |
- **Complementarity.** V1, V1b, V6, V9 and V9b tied `CentralLock`. In V9/V9b each node held only its own segment, so no pair sufficed. Scalar/vector starvation was 9/10 versus 0/10 in each (`nway_legs=16` and `nway_legs=30`). V7 tied scalar and gained 40 over static escrow (10 wins, 0 losses).
- **Layout.** V8a gained 332 over static escrow (wins/ties/losses 10/0/0), 23 over scalar (6/1/3), trailing `CentralLock` by 122. V8b favored static escrow **661 vs 632** (vector −29, 1/1/8) without migration fragmentation. Vector gained 7 over scalar (6/1/3). V2–V5 deltas versus scalar were −4, +3, +4, −7.
- **Partition and traffic.** V4 partition admissions were `CentralLock` 0/761 (0.00%) under strict majority, both fields 730/761 (95.93%), static escrow 761/761. V2 vector/scalar bytes were `4,683,746 B` / `2,947,750 B` (+58.9%). Vector used less in V1, V1b, V6 and V7.
- **Audit.** 480/480 passed, 18/18 invalid packets rejected, 63,503 ledger checks, 190,506 matched segment cuts, 132,222/132,222 compliant packets, weighted checks 80/80. Zero over-deductions, negative balances, mass errors, WAL mismatches, residual transfers or leaks. Coupled/N-way redirections 50/62, both with 0 ping-pongs. The ≥3-node detector caught 1/1 negative control, `cycle_pingpong=0` in main runs.
- **Replay.** At 1× and 2.5×/0.4×, fixed inputs matched bytewise (events/packets/transfers/releases where applicable) for V3 `2,456/1,374/176`, V7 `794/147/4/14`, V8a `1,975/651/57/51`, V8b `1,957/635/49/52`. `noWAL-consumed` and `noWAL-sent` each detected 10/10 with 6,934 packets audited each.
## Adaptive V3 and chaos tests <a name="adaptive"></a>
- **Model.** [V3](adaptive_field.py) uses binomial deviation `sqrt(w_i(1 - w_i)A)` and a right-censored Gamma–exponential posterior `(H_0 + sum(rev_flights) + active_flights_since_rev) / (1 + rev_count)` including survival since the last reversal. It guards the last unit with `aj == 0` and restores `credit_cut` during silence.
- **Heuristic.** `_edge_window()` grows from 1 cycle after reversal. Its cap clips `T_rev / e` to `[e, 2e]`, so the floor may exceed the delay heuristic. This gives no critical-damping proof.
- **Tuning.** Prior `H_0 = e^2(1 + ln N_vis)`, Poisson risk `1/e` with threshold `-ln(1 - 1/e) ≈ 0.4587`, hysteresis `1/(1 + e) ≈ 0.2689`, node window `e(1 + ln N_vis)`, `1σ` flight bound `ceil(2ν_j + sqrt(2ν_j) + 1)` and barrier `2e(w_bar + 3w_std)` are selected parameters.
- **Structure.** Both versions wake every `0.02 s`, use fan-out 2, gap 8, ranging ratio 8, `MAX_OPEN_PROBES = 16` and the same uncapped 2× backoff and reset rules.
- **Release.** [Audit](chaos_fuzz.py) rejected 7/7 timed packets. V3 and `CentralLock` rejected 14/14 invalid, cross-node and duplicate releases. Restart retries were idempotent (`oversells=0, double_credits=0`). Sticky origin WAL replay matched ledger and wire bits across `1.0×`, `2.5×/0.4×`, `0.25×/4.0×` for 2,922 events, 125 transfers, 110 released units and 36 duplicate RPCs.
- **Negative control.** In 10 crash trials, 20%–40% of release RPCs retried naturally 1–2 times. `NaiveMutableRefund` (`consumed -= 1`) applied all 411 duplicates, over-deducting 10/10 (mean 41.1 units and 1,730.9 audit violations). V3 passed 10/10 with 0 repeats applied, leaks, over-deductions or violations and 14,365 compliant packets.
- **Ranging.** 40 runs at 4×/1× (10 seeds per case and version) each depleted 20/20 units without stalling. Both versions recorded `395/6000` false rejections at 150 ms cold start and `400/6000` on a 10 ms → 150 ms RTT jump (each 0 wins, 10 ties, 0 losses).
- **Live skew.** 30 runs (`N=6, Q=900`, 150 releases, 30% duplicate retries) covered 5 profiles × 3 seeds × V2.2/V3. `0.25×/4.0×`, `4.0×/0.25×`, log-uniform skew and mid-run flip each diverged from `1.0×`. V3 FR was 2.73%–3.74%. Remainder, over-deductions, leaks and effective repeats were 0. All 62,140 / 57,415 packets conformed.

**Part A.** V3 versus frozen V2.2 across 19 scenarios (S1–S10 seeds 1–3, H1–H6b seeds 101–103), 171 runs. Audited V2.2/V3 packets totaled 291,737 / 269,587.

| Metric | Wins / Ties / Losses |
|---|---|
| False-rejection rate (±0.05pp tolerance) | 6 / 10 / 3 (exact comparison 7 / 8 / 4) |
| Unconsumed remainder (±0.05 units) | 1 / 17 / 1 |
| Active-phase KiB (±1 KiB) | 14 / 1 / 4 |
| Ping-pong count (±0.5) | 7 / 6 / 6 |
- **V2.2 → V3.** S7_N20 and H5 both left `0.0` (`[0, 0, 0]`). FR changed by `3.71% → 2.70%` (`−1.01pp`, 2σ `0.52pp` PASS) and `3.33% → 1.67%` (`−1.67pp`, 2σ `2.33pp` PASS). H4 FR was `21.93% → 9.58%` (`WIN −12.36pp`), remainder `428.3 → 8.0`. FR losses beyond tolerance were S1 `+0.18pp`, S3 `+0.31pp`, S4 `+0.09pp`.

**Part B.** 2 master seeds `20261221` and `20261222` generated 30 worlds each (60 worlds, 240 runs). N 2–14, Q 16–2,781, asymmetric RTT 4.8–163.3 ms, clocks 0.25×–3.98× with flips, peak asymmetric loss 2.2%–24.8%, black holes, partitions, crashes and restarts. Release waves of 15%–40% included 16,718 duplicate RPCs with 0 duplicate effects. `DualMonotoneLedger` added release to frozen V1 and V2.2 without changing control.

| Mechanism | False-rejection rate mean / median / worst | Unconsumed remainder mean / median / worst | Wire KiB mean / median / worst | Ping-pong mean / median / worst |
|---|---|---|---|---|
| CentralLock | 12.69% / 13.71% / 33.70% | 100.6 / 0.0 / 1683 | 238.2 / 239.0 / 596.0 | 0.0 / 0.0 / 0 |
| ConservationFieldV1 | 18.07% / 14.11% / 58.54% | 59.3 / 3.0 / 1086 | 3354.9 / 2439.6 / 8248.8 | 220.2 / 73.5 / 1676 |
| ConservationFieldV2 (V2.2) | 9.28% / 6.20% / 52.50% | 52.6 / 0.0 / 1066 | 1044.6 / 762.8 / 2479.9 | 61.3 / 30.5 / 675 |
| ConservationFieldV3 | 9.47% / 6.01% / 42.50% | 52.8 / 0.0 / 1064 | 1008.1 / 724.1 / 2373.4 | 36.0 / 14.0 / 469 |
- **V3 vs V2.2.** Wins/ties/losses for FR were 20/18/22 (exact `21 / 17 / 22`), remainder `5 / 48 / 7`, wire KiB 50/2/8 and ping-pong 42/8/10. Pooled FR passed at 4.83% vs 5.14% (2σ `0.29pp`). Aggregate remainder passed at `3,169` vs `3,156`. `CentralLock` recorded `36,548` client successes, `9,205` rejections and `orph=213` commits with lost responses.
- **`per-world=REGRESSION`.** Remainder exceeded `V2.2 + 1` in **3/60** (`20261221/W16`, `20261221/W29`, `20261222/W27`). FR exceeded V2.2 by more than `2σ` in **3/60** (`20261221/W09`, `20261221/W29`, `20261222/W21`).
- **Audit.** The 491 regular/positive runs (171 + 240 + 30 + 40 + 10) had zero over-deductions, leaks, residual transfers, ledger drift or repeated release effects. Audit totals for V2.2/V3 were `918,192` / `884,013` integer-only, time-free packets. Including 10 negative runs gives 501. SHA-256 stayed unchanged for `experiment.py` (pinned above) and `blind_eval.py` (`11c18f7f5efc522be43de90c5b4b77c41f8fd9e88ccc0e257e48f999e8ed7e43`).
## Formal verification <a name="formal"></a>
[Ledger](results/tla_verification.txt) and [protocol](results/tla_protocol_verification.txt) records use official Java `SANY2 Version 2.2` (0 errors) and `TLC2 Version 2026.12.16.022133 (rev: 7c00e6c)` on OpenJDK 23.0.1 aarch64, 10 workers. TLC2 and independent Python checkers agree on generated states, distinct states and maximum depth for all 8 positive exhaustive configurations. No state-by-state or edge-by-edge graph isomorphism proof was performed. Both detected all 7 negative controls.
### Ledger and write-off
[Python BFS](formal/verify_bfs.py) took `90.69 s` for 5 configurations. Both positive models use `N=3`, `Q=3`, with cumulative transfers capped at 3 and 2 respectively. `ConservationFieldWriteOff.tla` uses no destroyed-disk oracle. It requires `2 * Cardinality(S) > N` and `TWO_PHASE_FREEZE=TRUE`. Separate `Consume` and `AttestConsumed` allow a checkpoint gap (`MaxUnattested = 1`). Per-node and global reissue exposure are each capped at 1. Positive runs exit 0. Negative depths include the initial state.

| Positive configuration | Java TLC2 / Python BFS distinct states | States generated | Depth | Violations | Main checks and non-vacuity observations |
|---|---:|---:|---:|---:|---|
| `ConservationField.cfg` | 17,608 (TLC2 `00s` / Py `0.23s`) | 163,405 | 16 | 0 | No over-deduction, causal bound on receipts, total conservation, local supply bound, WAL monotonicity (`min_avail=-2`) |
| `ConservationFieldWriteOff.cfg` (oracle-free, strict majority + two-phase freeze) | 4,466,643 (TLC2 `02m03s` / Py `60.87s`) | 35,493,535 | 23 | 0 | Write-off conservation, no over-deduction after fencing, bounded unfenced exposure, deterministic reconciliation (triggered `fenced_reissue=867,228`, `cascading_2burn_reissue=526,560`, `forfeited_inflight_reclaim=196,512`, `survivor_crash_implied_recv=8,280`, `unattested_burn_gap=1,747,872`, `zombie_contingent_overlap=436,128`) |

| Negative configuration | Shortest trace | Violation | Java TLC2 (exit=12) / Python BFS |
|---|---|---|---|
| `ConservationFieldWriteOff_NoFreeze.cfg` (`TWO_PHASE_FREEZE=FALSE`) | Depth 14: seal and reissue complete without a prior freeze, then a late in-flight packet is absorbed, causing over-deduction | `FencedNoOversell` | Caught by TLC2 in `30s` / Py `2,415,819/15,760,086` (`29.42s`) |
| `ConservationField_NoWAL_Consumed.cfg` | Depth 6: initial → nodes 1, 2, 3 each consume 1 unit → 1 crashes and restarts → 1 consumes 1 more unit | `NoOversell`, actual deductions 4 > 3 | TLC2 `451/214` / Py `590/1,997` |
| `ConservationField_NoWAL_Sent.cfg` | Depth 4: initial → 1 transfers 1 unit to 2 → 2 receives it → 1 crashes and restarts | `CausalRecvBound`, `recv[2][1]=1 > sent[1][2]=0` | TLC2 `504/243` / Py `140/296` |
### Protocol slices
- **Model.** [TLA+](formal/ConservationFieldProtocol.tla) uses 2 nodes × 2 dimensions, `InitQuota = << <<2,1>>, <<0,1>> >>` by default and `[1,1]` bundles. It models a dual-monotone WAL, `applied_refunds` union, concurrent releases and `RetryRefundRPC`, volatile `recv` loss and cumulative replay, clock-free `NodeStamp(i)`, `unacked_ctrl`/`need_ack` retransmission, division-free cross-product transfers, DAG-directed complementary merges and `IdleStep`.
- **Channel.** All 11 configurations allow reordering and concurrent bidirectional traffic at `MaxInFlight = 3`. `Next` guards bound the model without external `CONSTRAINT`, loss oracle or extra transfer fuel. Local decisions ignore global `InFlight`. Model action `LocalRetransmit` uses `tx_pkt[i][j] \notin InFlight` and `Cardinality(InFlight) + 1 < MaxInFlight` to deduplicate retransmits and reserve 1 forward slot.
- **Budgets.** `(MaxDem, MaxTotalDem, MaxTotalEvents, EdgeCap, EdgeSentCap)` defaults to `(2,3,4,1,4)`. Exceptions are `FaultRefund` `(2,2,3,1,4)`, `HighSupply` `(3,5,5,1,5)` and `NaiveRefund` `(2,4,5,1,4)`. Unlisted drop/duplication/crash/total fault/release budgets are zero except `FaultRefund` `(1,1,1,1,1)`, `HighSupply` `(1,1,0,1,0)` and C1/C2 `(0,1,0,1,1)`. `HighSupply` tests `PendingDem` at `InitQuota = << <<2,1>>, <<2,0>> >>`, `Supply(1) = 4 >= 3`.
- **Fairness.** The 8 weak-fairness clauses are `\A i \in Nodes : WF_vars(NodeProgress(i)) /\ WF_vars(NodeRetransmit(i)) /\ WF_vars(DeliverCtrlTo(i)) /\ WF_vars(DeliverAckTo(i))`. Positive `FairSpec` runs check 4 properties including `MonotoneLedger`, `LyapunovDescentProp`, `ConditionalDepletion` and `EventualQuiescence`.
- **Exhaustive checks.** Java TLC2 ran `FairSpec` on 3/6 positive slices (`DropDup`, `FaultRefund`, `HighSupply`). On the other 3/6 (`Base`, `CrashReboot`, `ConcurrentRefund`) Java ran safety BFS (`Spec`, `SafetyInv`, `NoChiralPingPong`). [Python](formal/verify_protocol_liveness.py) checked 8-WF liveness via Tarjan Streett SCC and strict `Φ` descent on forward protocol edges across all 6 (0 violations, `131.48 s` for the suite). For the 4 negative controls, state columns give Python exploration totals. Java can stop earlier.

| Exhaustive slice configuration (`MaxInFlight=3`, zero external `CONSTRAINT`, pure 8-WF) | Distinct states | States generated | Depth | Key observations and conclusion (official Java TLC2 + Python checker) |
|---|---:|---:|---:|---|
| `ConservationFieldProtocol.cfg` (Base: `Drops=1, Dups=1, Crashes=1, Faults=1, Refunds=0`) | 823,925 | 2,676,666 | 45 | PASS (TLC2 10w Spec `01m40s` / Py `10.24s`); forward edges 2,332,768, complementary merges 14,698, causal transfers 11,879, negative-balance healing 64,976, 3-packet concurrency `282,681` |
| `ConservationFieldProtocol_DropDup.cfg` (`Drops=2, Dups=2, Faults=2`) | 247,145 | 1,157,829 | 39 | PASS (TLC2 FairSpec+4Prop tableau `494,290` `02m54s` / Py `2.28s`); `drop+drop=31,969`, `dup+dup=55,715`, `drop+dup=68,021`, 3-packet concurrency `91,570` |
| `ConservationFieldProtocol_CrashReboot.cfg` (`MaxTotalDem=3, Drops=1, Dups=1, Crashes=1, Faults=2`) | 4,013,886 | 16,291,440 | 46 | PASS (TLC2 10w Spec `08m56s` / Py `42.35s`); complementary merges `56,913`, `drop+crash=1,381,700`, `dup+crash=1,740,240`, `post_crash_healed=2,077,661`, 3-packet concurrency `1,556,632` |
| `ConservationFieldProtocol_ConcurrentRefund.cfg` (`Dups=1, Faults=1, Refunds=2`) | 990,353 | 4,237,102 | 49 | PASS (TLC2 10w Spec `01m50s` / Py `10.52s`); complementary merges `11,051`, `ooo_r2_only=432,952`, same-/cross-node double releases `41,262/21,938`, concurrent in-flight releases `198,706`, 3-packet concurrency `431,165` |
| `ConservationFieldProtocol_FaultRefund.cfg` (`InitQuota=[[1,0],[0,1]]`, crash/loss combined with quota release) | 819,318 | 2,671,125 | 44 | PASS (TLC2 FairSpec+4Prop `-lncheck final` tableau `1,638,636` `09m24s` / Py `10.27s`); `coalesce_steps=249`, `healing_refund_steps=14,442`, `crash+refund=643,793`, `drop+refund=25,287`, 3-packet concurrency `290,582` |
| `ConservationFieldProtocol_HighSupply.cfg` (new: `InitQuota=[[2,1],[2,0]]`, `Supply(1)=4>=3`) | 601,214 | 2,514,750 | 39 | PASS (TLC2 FairSpec+4Prop tableau `1,202,428` `10m07s` / Py `5.48s`); verifies `PendingDem` local reservation (`ce_21_20_pend2=19`, `ce_10_20_pend2=78,051`), 3-packet concurrency `228,422` |
| `ConservationFieldProtocol_NoCoalesce.cfg` (negative control A: `ENABLE_COALESCE=FALSE`) | 16,562 | 48,916 | 34 | Liveness violation caught by both (TLC2 exit=13 `03s`); an 11-state starvation stem falls into a 1-step `IdleStep` fair stuttering loop |
| `ConservationFieldProtocol_PingPong.cfg` (negative control B: `ALLOW_PINGPONG=TRUE`) | 2,187 | 4,791 | 15 | Invariant `NoChiralPingPong` violation caught by both (TLC2 `4,652/2,130` depth 15 exit=12 `01s`) |
| `ConservationFieldProtocol_NonMonotoneRefund.cfg` (negative control C1: `DECREMENT_WAL_ON_REFUND=TRUE, OMIT_REFUND_DEDUP=FALSE`) | 315,573 | 1,410,108 | 40 | `SafetyInv`/`MonotoneWAL` violation caught by both (TLC2 `66/50` depth 7 exit=12 `00s`; Py `MonotoneWAL_viol=79,798, NoOversell_viol=0`, 4-state counterexample) |
| `ConservationFieldProtocol_NaiveRefund.cfg` (negative control C2: `DECREMENT_WAL_ON_REFUND=FALSE, OMIT_REFUND_DEDUP=TRUE`) | 4,007,355 | 15,093,958 | 63 | `NoOversell` violation caught by both (TLC2 `1,243,991/402,747` depth 21 exit=12 `22s`; Py `NoOversell_viol=213,273, MonotoneWAL_viol=0`, 21-state counterexample) |
- **Bounded-depth sampling (#0).** `ConservationFieldProtocol_FullMultiFault.cfg` combined `Drops=2, Dups=2, Crashes=1, Faults=2, Refunds=2`. TLC2 `-simulate num=2000 -depth 60` with 10 workers checked `FairSpec` and all 4 properties over **20,000** traces and **1,212,303** states in `03m29s` (0 errors). Python's `2 × 1,500`-state fast-vs-labeled differential self-check passed.
- **Java reproduction.** Set `TLA2TOOLS` to the absolute path of an external `tla2tools.jar`. Run from the repository root. Expect exit 0 for positives and simulation, 12 for negative controls except `NoCoalesce` (13). All 6 positive `.cfg` files default to `FairSpec` + 4 `PROPERTIES`, so rerun times differ from the 3 recorded `SPECIFICATION Spec` safety-only timings.
```sh
cd formal
java -cp "$TLA2TOOLS" tla2sany.SANY ConservationField.tla ConservationFieldWriteOff.tla ConservationFieldProtocol.tla
for c in ConservationField ConservationFieldWriteOff; do java -cp "$TLA2TOOLS" tlc2.TLC -workers auto -config "$c.cfg" "$c.tla"; done
java -cp "$TLA2TOOLS" tlc2.TLC -workers 1 -config ConservationFieldWriteOff_NoFreeze.cfg ConservationFieldWriteOff.tla
for c in Consumed Sent; do java -cp "$TLA2TOOLS" tlc2.TLC -workers 1 -config "ConservationField_NoWAL_$c.cfg" ConservationField.tla; done
for suffix in '' _DropDup _CrashReboot _ConcurrentRefund _FaultRefund _HighSupply _NoCoalesce _PingPong _NonMonotoneRefund _NaiveRefund; do
  java -cp "$TLA2TOOLS" tlc2.TLC -workers auto -lncheck final -cleanup -config "ConservationFieldProtocol$suffix.cfg" ConservationFieldProtocol.tla; echo "exit=$?"
done
java -cp "$TLA2TOOLS" tlc2.TLC -workers 10 -simulate num=2000 -depth 60 -cleanup -config ConservationFieldProtocol_FullMultiFault.cfg ConservationFieldProtocol.tla; echo "exit=$?"
```
## Honest Limitations <a name="limits"></a>
- **Formal scope.** Algebraic derivations, bounded exhaustive checks, bounded-depth sampling and prototype measurements are separate evidence. For 8 positive models, generated states, distinct states and maximum depth agree without a state-by-state or edge-by-edge isomorphism proof. Both checkers caught 7 controls. Java checked `FairSpec` + 4 properties on 3/6 slices (`DropDup`, `FaultRefund`, `HighSupply`) and sampled `FullMultiFault`. For 3/6 (`Base`, `CrashReboot`, `ConcurrentRefund`) Java checked safety only and Python checked 8-WF liveness and `LyapunovDescentProp`. Liveness assumes finite faults/releases, weak fairness and the global retransmission guard. Auxiliary `Φ` uses chosen lexicographic weights. Atomic `BurnDiskFenced`, `FencedWriteOff` and `AttestConsumed` assume external linearizability and irreversible fencing. Go and Python lack formal refinement proofs.
- **Control.** Uncapped backoff delays H4 recovery without restarts. H1 remains sensitive to asymmetry, S3 and H2 to recovery delays, S4 and S7 to tail FR. V3 retains heuristic and tuned parameters. Part A regressed on S1/S3/S4. Part B passed pooled and aggregate checks but recorded `per-world=REGRESSION` (3/60 remainder, 3/60 FR).
- **Write-off evidence.** For positive ordinary reissue, [Go](go-proto/writeoff.go) requires irreversible fencing, a confirmed final checkpoint (`Final`) and freeze proofs from the entire [survivor complement](formal/ConservationFieldWriteOff.tla#L147-L159), which must form a strict majority (`2 * len(Survivors) > N`). One missing proof blocks reissue even with a majority. For cascades, explicitly list previously written-off peers and supply verified frozen receipts, including zeros. Each participant checks prior local contracts. Callers must verify remote proofs and historical amounts. With incomplete coverage a majority can still seal without reissue or isolate `Compensable` credit up to the contract amount. Callers must cap aggregate exposure.
- **Decision uniqueness.** Before applying a cut, callers must obtain one external linearizable decision binding the loss, generation, frozen counters, recipient and amount. Go checks duplicates locally. Without that external guarantee, two recipients can each credit a conflicting decision based on identical proofs.
- **History.** Even at zero net usage, the multi-key engine retains request components and release markers for idempotent retries. State grows with distinct historical request IDs and their total component count. No bounded reclamation is implemented.
- **Engines and WAL.** Only the single-key [write-off API](go-proto/writeoff.go) implements `FreezeDeadPeer`, write-off and reissue. Separate `multikey.go` lacks these and priority aging, so long queues may be biased. Only uncommitted tails are truncatable. Committed corruption returns `errCorrupt`. After restart, late same-epoch frames may briefly arrive first. Monotone high-water marks absorb duplicates.
- **Recovery and operations.** Nonnegative balances do not prove complete replay. Partitions lock sent credit. Unpropagated state can be lost with its disk. Measurements cover loopback only (multi-key in one process) and one Apple Silicon APFS drive, without real WAN, power-cut or physical damage tests. Outside darwin both barriers use `os.File.Sync`. No online M-of-N service, HSM/KMS custody or offline Ed25519 chain is included (`crypto_contract.go` removed). Without permanent fencing operators cap exposure and callers must execute write-off and compensation.
- **Vector and scale.** Coloring assigns continuous slots at execution. Admission does not pre-lock a slot. Simulated WAL/crashes omit CPU and disk latency. There is no global FIFO. Greedy `CentralLock` need not be offline-optimal. Static escrow led V8b, V8a trailed `CentralLock`, and V2 cost +58.9% wire bytes. Fixed replay cannot establish live equivalence. Membership is fixed, with `O(N)` edges per node and `O(N²)` global simulation audit. Multi-key tests reach 3 nodes × 1,000 keys and 3-node binding. Dynamic membership and cross-node client deduplication remain unimplemented.
## Cross-node retries
- **Identity.** `sent[i][j]` merges idempotently by `max` and the protocol model unions `applied_refunds`. Scalar addition is associative and commutative but `1 + 1 = 2`, so repeating `request_id` across nodes can deduct twice.
- **Sticky routing.** Retry at the origin with WAL deduplication. If the origin is unreachable or a response is lost, keep duplicate reservations frozen until WAL reconciliation establishes the outcome. Never blindly credit `returned`. Release only confirmed unused reservations or explicit withdrawals.
- **Unimplemented alternative.** A keyed join-semilattice would deduplicate identity alone. Reclaiming duplicate reservations requires per-node attribution, a verifiable single-release proof and cluster-wide synchronous reconciliation before folding to counters. Never fold or release unilaterally during a partition.
## Related Repositories
- **This repository** implements a fungible scalar/vector quota ledger. In 4-Base / 4-Layer Causality, layer 2 conserves flux via `sent[i][j]` and `returned`. Layer 3 uses leaderless echo ranging without wall time and single-key two-phase majority write-off.
- [causal-fields/causal-queue-field](https://github.com/causal-fields/causal-queue-field) maintains the TLA+ queue and permit specification for causal messaging, withdrawable delayed tasks and conserved backpressure (`THEORY.md`, `AXIOMS.md`, `CausalQueueField.tla`).
- [causal-fields/field-engine](https://github.com/causal-fields/field-engine) is a separate C++20 runtime prototype for causal scheduling and concurrency permits. No machine-checked refinement proof connects the formal specifications to this C++20 prototype.
