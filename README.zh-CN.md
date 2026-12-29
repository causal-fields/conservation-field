[English](README.md) | **简体中文**
# Conservation Field V2.2 配额实验
本仓库研究可互换的标量与向量配额守恒。`ConservationFieldV2`（V2.2）根据请求计数、唤醒步数和消息顺序调配本地到账额度。
Java `TLC2` 与独立 Python 检查器在 8 个有界正向模型上统计一致，均检出全部 7 个负对照。详见[形式化验证](#formal)和[适用边界](#limits)。
## 复现入口
各命令均从仓库根目录独立运行。Python 只用标准库。Go 1.26 无外部依赖，测试环境需支持 `-race`、本地 UDP 和 `SIGKILL`。

| 入口 | 验证内容 | 复现命令 | 结果记录 |
|---|---|---|---|
| [experiment.py](experiment.py) | S1–S10、因果重放与 WAL 负对照 | `python3 -I experiment.py` | [575 次主运行、30 次负对照](results/benchmark_output.txt) |
| [blind_eval.py](blind_eval.py) | H1–H6 回归与摘要校验 | `python3 -I blind_eval.py` | [350 次回归](results/blind_eval_output.txt) |
| [vector_field.py](vector_field.py) | 向量授权、区间着色与释放 | `python3 -I vector_field.py` | [480 次主运行](results/vector_field_output.txt) |
| [adaptive_field.py](adaptive_field.py) + [chaos_fuzz.py](chaos_fuzz.py) | 自适应 V3、测距、重试与 60 个对抗世界 | `python3 -I chaos_fuzz.py` | [491 次常规/正对照 + 10 次负对照（共 501 次）](results/chaos_fuzz_output.txt) |
| [go-proto/](go-proto/) | WAL、鉴权 UDP、坏盘与 1,000 个键 | `cd go-proto && go vet ./... && go test -v -race -count=1 ./...` | [30/30 测试通过](results/go_proto_output.txt) |
| [formal/](formal/) | 账本与核销 BFS | `python3 -I formal/verify_bfs.py` | [5 个配置](results/tla_verification.txt) |
| [formal/verify_protocol_liveness.py](formal/verify_protocol_liveness.py) | 协议安全性与活性 | `python3 -I formal/verify_protocol_liveness.py` | [10 个切片与 Java 仿真](results/tla_protocol_verification.txt) |
- 只有冻结 V2.1 属于独立盲测。V2.2 已参考 H 系列场景，[复测](results/blind_eval_output.txt)只用于回归。`blind_eval.py` 在导入前和评测后打印 `experiment.py` 的 SHA-256，不一致时退出 1。用 64 位十六进制摘要锁定两次校验，首次不符即停止导入和运行。
```sh
python3 -I blind_eval.py --freeze-sha256 548128c952b358cd737e3d4cffeabbc79c8856a4a0935aa914a6b3445463f91b
```
## 账本与 V2.2 控制律
节点消费或转出前先检查 `avail(i) = init[i] + sum(recv[i]) - sum(sent[i]) - consumed[i]`，写 WAL 后再应用。断联不回收转出，接收方按 `max` 合并累计到账，重复、乱序不重复入账。重启恢复 `consumed` 和 `sent`，递增 `epoch`，清空易失的 `recv`、探针和缓存。负余额期间暂停消费与转出，等待重放补足。
- **审计。** 每次消费、转出、到账变化、崩溃、重启和结束时检查 `0 <= recv[i][j] <= sent[j][i]` 与 `consumed[i] + sum(sent[i]) <= init[i] + sum(max_recv[i])`。独立记录的 `max_recv` 跨崩溃保留实际交付历史，只供审计。
- **守恒。** 以独立提交记录核对 `sum(avail) + sum(sent - transpose(recv)) + sold == Q` 和 `sum(consumed) == sold`。独立持久化高水位 `wal_consumed_hist`、`wal_sent_hist` 能发现等式漏检的回退，包括丢失单笔未送达的转出。
- **调度。** 仿真器按 `τᵢ(t) = offsetᵢ + rateᵢ × t` 调度，默认每 20 ms 本地时间唤醒。节点每 2 步计算一次，低水位脉冲或空仓报告可提前触发。控制器和账本不读取物理时刻、时钟倍率、全局余额、末 5% 统计窗口或场景编号。决策无需选主、租约、集中协调或全局时间屏障。
- **报文。** V2.2 发包白名单为 `t f e q s r a c p aq g`，丢包前逐包审计。`t` 取 `ST` 或 `PL`，严格整数 `f e q s r a c` 依次表示来源、代号、序号、累计转出与收款、余额和请求计数。`c` 跨重启保留，含被拒请求，用于末件转移去重。共用校验器还接受 `dq`，V2.2 不发送。可选整数 `p aq` 是探针和回声编号。报文不带时间。
- **快照。** 仅更新的 `(epoch,q)` 同时替换 `rep_a,rep_r`。令 `infl = sent[i][j] - rep_r`，有效余额取 `max(0,rep_a + infl)`（−8 加 10 得 2）。可选 `g` 单存五个整数 `[k,e_k,q_k,a_k,vq_k]`，需求按千分之一件编码。提示仅供选边，不改变快照、确认或可花余额。
- **测距。** 每条边跟踪一个当前探针，保留最近至多 `MAX_OPEN_PROBES = 16` 个编号匹配迟到回声。代号与边序号用 Cantor 配对，最低位区分类型。偶数探针立即回声（前 2 个、每第 8 个及超时重探）。冷启动和 RTT 跳变时按本地步数无上限 2× 退避。匹配回声或报告过期后重新收到新鲜联系时重置 `retry_window`，忽略未匹配回声。
- **回复。** 普通 `pending_echo` 由下一包用 `aq` 捎带，包括新到账确认、`r < sent` 重放或新 `PL` 的即时回复。重复探针本身不触发重复回声。同边转出与计划探测合包，等待时跳过无新内容的状态包。
- **采样。** 仅偶数探针闭合更新往返步数 `W_bar`、方差、本地往返需求 `rtt_ci` 和跨边均值。本地收包与对端发包时取计数，匹配回声时以 `1 - exp(-1/6)` 同步平滑相邻切面差 `du,dv` 与步数跨度。两个区间都含捎带等待，按 `νⱼ = v_bar × W_bar / cycle_bar` 估算每往返需求。换代、报告过期或计数回退时重建锚点。单程时延变化会带来偏差。
- **突发。** 新鲜直连 `PL` 的增量超过六个切面（`dv > 6 × max(1,v_bar)` 且 `dv > 2 × du`）时，两端增量和跨度改用 `dv / (dv + 6 × v_bar)`，与回声同包只采一次。普通脉冲不改锚点，脉冲本身不闭合测距也不解除反向冻结。
- **扇出。** 常规间隔 `max(8, W_bar)` 步，首次闭合可立即再探。候选超过 2 条时先选最久未探测者（未确认边优先一步），再选低水位下最富者或其余情况下 `νⱼ / (1 + max(0, stock))` 最大者。从 4 节点起，每个计划包至多轮带一条提示。仅在低水位、提示对端已空或距上次探测超过 8 步时优先用较新提示。有效总量为正时，低水位每步至多向 2 个更富的直连节点发 `PL`。
- **恢复。** 重启向所有对端发 `PL`。负余额期间每步只向缺直连报告者重发无探针脉冲。负余额报告且 `r < sent` 时立即单播无探针 `ST` 重放。换代清除旧需求。`rep_a < 0` 时暂停向该端新增转出，非负即恢复。只有到账增加才冻结反向转出，只有到账后发起的探针闭合才解冻。直连报零或新 `PL` 可提前补给，无固定等待。
### 转出预算
1. **可达配额。** 正 `rep_a` 先扣 `νⱼ × (age_steps / W_bar + 1/2)`，最低为零，再加 `infl`。非正时用 `max(0,rep_a + infl)`。对端估值与本地余额合计为 `A`，仅供控制。
2. **权重。** 匹配增量乘以往返步数与周期步数之比，本地取跨边均值，远端求和，合得 `N_rtt`。令 `R_eq = A / max(N_rtt,1)`、`α = 1 / (1 + (R_eq / 96)²)`。归一化每步需求权重为 `α`，不按稀疏测距均值截断。均分权重 `1-α` 在耗尽时二次趋零，两者混合得 `wᵢ`。
3. **保留。** 对端估值全正时 `Bᵢ = (1-α) × sqrt(wᵢ × (1-wᵢ) × A) + α × A × wᵢ × 0.25 × R_eq / (R_eq + 8)`，否则为零。普通转出至少保留 `ceil(A × wᵢ + Bᵢ - 0.5)` 与单程内本地需求四舍五入值中的较大者。96 和 8 个往返、摩擦系数 0.25、EWMA 记忆长度均为实验设定。
4. **流量。** `u_bar,v_bar` 按 `1-α` 向均值收缩得 `u,v`。取 `q_star = (aᵢ × v - aj × u)/(u+v)` 与对端缺口的较小者，乘 `γ = 1-exp(-Δstep/(exp(1-α) × W_eff))`。`W_eff` 取平滑往返、未闭合测距年龄和未确认年龄的最大值，排除捎带等待。对端为空或缺口 ≥ 1 且 `R_eq < H_M/2` 时允许保底一件。按预算比例缩放，再按流量降序分配。
5. **上限。** 每边含在途最多 `max(2,ceil(2.2 × νⱼ + 1))`，未确认超过 `5 × (W_bar + 3 × W_std)` 步时只重放。末件合并要求 `aj == 0`、`infl == 0`、同切面 `v_bar > 2 × u_bar` 且 `v_bar > 0`、直连 `c > 0`、`(epoch,c)` 新于上次转出、经验阈值 `νᵢ < 0.45`，且无更安静的可达节点持有可用配额。跨边均值低于 EWMA 增益视为静默。每笔转出记录 `(epoch,c)`，以后仍可能反向转移。
## S1–S10 仿真
- **基线。** V1、账本、网络、S1–S10 请求和统计沿用 `c49f320`，保留 S1–S5b 原网络参数。`CentralLock` 固定节点 0、一次往返，半双工多数派检查修正为 `not blocked(L, j) and not blocked(j, L)`，不计复制开销。`StaticEscrow` 均分，`NaiveTransfer` 转出余额差的一半且不超本地余额。决策耗时 0 ms，不计 CPU、排队和 WAL 刷盘。
- **V1。** 每 50 ms 本地时间广播。续航采用 0.5 秒平滑、最低每本地秒 1 次请求、20% 死区、0.4 阻尼、1 秒失效。低于 0.25 秒时最多每 25 ms 发一次脉冲。`max(0, rep_a) + infl` 在重启负余额下有偏差。上限只约束一对快照，观测延迟或并发转移可能改变续航顺序。
- **样本。** S7 用种子 1–5，其余 11 个场景用 1–10。每个种子下 5 种机制共用请求序列与网络随机流初值，实际丢包对象和转移触发的崩溃时刻可能不同。先按种子计算窗口，再对非空样本求均值与极值，空窗口记 `n/a`。
- **指标。** 客户端获准数、拒绝时全局仍有余额的请求数（含宕机拒绝）分别除以总请求数，得成功率与误拒率（FR）。尾盘按到达时剩余量划分，利用率为提交数/Q。同一对节点在此前 1 秒内有反向转移即记乒乓。计时只用于统计。
- **流量。** 每包按 28 B IPv4/UDP 加紧凑 JSON 计，含丢包与复制包，按发送时刻分为 `[0, dur)` 和排空期。排空期停新转移，继续同步与审计 3 秒（H2 为 5 秒，H3 为 5.5 秒，另记录 3 秒时的在途量）。两期每成功字节均除以全程客户端成功数。按类型统计的发送端字节不含复制包。

| 场景 | 节点 / Q | 负载和故障 |
|---|---|---|
| S1 | 5 / 9500 | 20 秒，平均每秒 500 次，10 秒时热点从节点 0 切到节点 3，丢包 3% |
| S2 | 2 / 5000 | `[6,14)` 秒硬分区，10 秒时 80/20 反转为 20/80 |
| S2b | 2 / 4000 | 相同分区，80/20 不反转 |
| S3 | 5 / 6000 | 15% 丢包、10% 重复、10% 乱序，节点 1 在 5 秒后转出写 WAL 后、发送前宕机 2 秒 |
| S4 | 5 / 10000 | 20 秒内 12000 次请求，10 秒时负载反转，观察末 10% 和末 5% |
| S5 / S5b | 5 / 8000 或 7300 | `[5,12)` 秒 RTT 从 20 ms 增至 200 ms，18 秒内平均约 7200 次请求 |
| S6_strand | 5 / 1000 | 15 秒内 1500 次请求，5 秒起节点 1–4 停流，节点 0 处理全部请求 |
| S7_N20 | 20 / 2800 | 6 秒 WAN，平均每秒 500 次请求，3 秒时 80% 热点从节点 0 切到节点 19 |
| S8_crash_importer | 5 / 6000 | 节点 0 在 10 秒时从 55% 升至 85%，消费超过 2160 后在收到新增额度、确认之前宕机 0.5 秒，重启后仍为 85% |
| S9_clock | 2 / 4000 | 物理负载均分，时钟分别为 `(10⁷, 2.5)` 与 `(0, 0.4)`，`[6,14)` 秒硬分区 |
| S10_half_duplex | 2 / 4000 | 20/80 负载，`[4,12)` 秒仅 0 → 1 全丢，1 → 0 保持畅通 |
- S8 从 55% 起步使节点成为净进口方，避免直接从 85% 开始时 V1 提前拿足配额而错过故障。两版均检查触发点、消费门槛、重启负余额和重建。S10 逐笔检查边上限，核对断链峰值、熔断与恢复后确认。
- **主运行。** 耗时 113.6 秒，退出 0。575/575 通过，超扣、审计违规、泄漏、排空残余、账本偏差、未决请求均为零。主运行审计 505,892 包，负对照 108,952 包，非法样本拒绝 5/5。
- **重放。** 两个新实例按原序重放 1,644 个到达、交付、唤醒和排空事件，重新生成的包不再投递。`1.0×/1.0×` 和 `2.5×/0.4×` 下全部序列化报文、`consumed`、`sent`、`recv` 与 33 笔有序转移逐字节相同。S9 单独改变实时调度。
- **另计回归。** 崩溃断点通过 4/4。`Q=2` 的 `[1,0]` 只转一次，剩余 0。覆盖 4 节点提示、双发送方首轮脉冲全丢、负余额只重放、只重试缺报告者、归零即恢复、2× 退避、换代重探与迟到回声。破坏消费、转出或两者的 WAL 各检出 10/10（共 30/30），含无超扣且最终偏差为零的 10 次仅转出损坏。
### 成功率、流量与转移
S、H 表均为跨种子均值，顺序为 **V1 → 冻结 V2.1 → V2.2**。`—` 表示未进入窗口，舍入到 0.00% 仍可能有少量误拒。改动前 V2.1 的 `results/benchmark_output.txt` 摘要为 SHA-256 `5a929ebebf25d9053726f9d921a3acb662d24f34285a05be2b37c5e3c36427c4`。

| 场景 | 成功率 | 全程误拒率 | 末 5% 误拒率 | 剩余未消费 |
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

| 场景 | 请求期 KiB | V2.2 较 V1 降幅 | 排空期 KiB | 乒乓次数 | 转移笔数 |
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
- **流量与分区。** 12 个场景两期流量均低于 V1。相比 V2.1，提示和退避在 4–9 节点增加开销。S2、S9 分区最低成功率均为 100%。S10 `CentralLock` 误拒率 39.82%（分区成功率 0.22%），V2.2 峰值 15 件，观察上限最大 18 件，恢复后未确认量 0。
- **尾盘。** S4 末 5% 误拒率最大 6.02%，V1 为 5.48%。S6 每次合并 4 笔并耗尽。S7 耗尽 5/5（最大剩余 0.0），热点切换首秒误拒率从 V2.1 的 0.58% 降至 0.00%，尾盘误拒与乒乓增加。
- **恢复。** 两场景各 10 次崩溃均命中预定窗口。V2.1 到 V2.2 的重建均值/最大值（ms），S3 从 50.7 / 76.2 升至 86.6 / 330.4，S8 从 52.6 / 102.3 降至 43.3 / 48.1（最低重置余额 −1,383）。
## H1–H6 分布外回归
每个子场景用 5 种机制、10 个与主实验无交集的种子（101–110），350/350 通过，耗时 66.03 秒，主实验六项异常均为零。V2.2 的 70 次运行共 344,928 包通过无时间字段审计，排空 3 秒时在途为零。冻结 V2.1 的 `results/blind_eval_output.txt` 摘要为 SHA-256 `2071892a7f1d87894c9d2862f96fcef9e86ccaba7463882b4607f81fd2576ba9`。

| 场景 | 成功率 | 全程误拒率 | 末 5% 误拒率 | 剩余未消费 | 请求期 KiB | 乒乓次数 | 转移笔数 |
|---|---|---|---|---|---|---|---|
| H1 | 92.00% → 92.00% → 92.00% | 2.14% → 5.37% → 3.94% | 18.87% → 31.65% → 33.77% | 0.0 → 0.1 → 0.0 | 1043.8 → 591.2 → 672.8 | 385.3 → 82.4 → 123.0 | 964.2 → 970.4 → 938.3 |
| H2 | 85.89% → 85.89% → 85.89% | 9.59% → 4.78% → 4.75% | 27.64% → 20.77% → 20.16% | 0.0 → 0.0 → 0.0 | 3115.4 → 852.3 → 1046.2 | 432.9 → 31.2 → 37.6 | 1079.8 → 1178.4 → 1126.9 |
| H3 | 88.45% → 99.62% → 99.64% | 11.55% → 0.20% → 0.16% | — → 3.75% → 2.98% | 423.4 → 22.7 → 22.0 | 331.5 → 98.2 → 86.0 | 5.5 → 2.3 → 5.4 | 54.7 → 27.9 → 36.1 |
| H4 | 85.71% → 85.71% → 78.94% | 1.89% → 0.55% → 20.82% | 6.97% → 5.71% → 41.73% | 0.0 → 0.0 → 379.5 | 1161.2 → 504.0 → 451.2 | 105.2 → 31.2 → 15.7 | 411.2 → 827.2 → 623.0 |
| H5 | 30.50% → 30.42% → 33.33% | 69.50% → 69.58% → 5.33% | 98.77% → 99.38% → 47.62% | 3.4 → 3.5 → 0.0 | 1435.6 → 590.5 → 682.7 | 27.8 → 20.3 → 43.0 | 73.9 → 72.7 → 121.7 |
| H6a | 89.25% → 100.00% → 100.00% | 10.75% → 0.00% → 0.00% | — → 0.00% → 0.00% | 530.4 → 111.7 → 111.7 | 129.3 → 21.7 → 29.5 | 0.0 → 1.2 → 0.0 | 39.7 → 13.7 → 7.7 |
| H6b | 92.90% → 99.94% → 100.00% | 7.10% → 0.06% → 0.00% | — → — → — | 247.9 → 198.2 → 197.8 | 189.1 → 91.2 → 97.2 | 12.8 → 1.1 → 0.2 | 63.4 → 191.9 → 186.4 |
- **H1。** 7 节点非对称 WAN 叠加突发和 3 次随机跳变，首秒误拒率为 3.60% → 11.83% → 5.72%。全程较 V2.1 降 1.43 个百分点，仍高于 V1。半往返估计存在方向偏差。
- **H2。** 9 节点，时钟倍率 0.4–2.5，丢包 12%、重复 8%、乱序 8%、6× RTT、两次崩溃。各种子取较慢重建值（均值/最大值，ms），126.5 / 320.6 → 592.9 / 980.0 → 275.1 / 307.5。10 个种子均恢复，最低重置余额 −1,024。
- **H3。** 3 节点等负载，RTT 为 30/300 ms。V2.2 分区起点持有 1205 / 1192 / 1202，各节点成功率均为 100%，V1 快钟节点为 24.78%。
- **H4。** 6 节点分成三岛后分段恢复，长分区无重启时 `retry_window` 可持续翻倍、超过原 128 步上限，可能推迟首次恢复联系。各阶段成功率为 `100.00% | 80.07% | 47.40%`，误拒率为 `0.00% | 19.93% | 51.81%`，最大剩余 643.0。[Part A](#adaptive) 单独比较 3 个种子的结果。
- **H5。** 8 节点共享 40 单位，120 次请求，4 节点中途停流。10 个种子均耗尽，静默节点剩余均值、最大值均为零。单件合并次数均值/最大值为 22.5/30.0。
- **H6a。** 2 个等负载节点互换 2.5× 与 0.4× 时钟后，平均转出 19.8 件，最大归属偏移 41.0 件。
- **H6b。** 3 节点丢包，停流时平均在途 14.0 件，接收方重启后最低 −362。重建均值/最大值（ms）为 38.4 / 153.8 → 105.8 / 237.2 → 73.6 / 169.9。停流后另转 0.9 笔（1.2 件），10 次均在排空前清零在途。
## Go 原型
[Go 测试记录](results/go_proto_output.txt)覆盖 14 个 `.go` 文件与 `go.mod`，环境为 `go1.26.2 darwin/arm64`。`go vet ./...` 无告警，`-race` 下 30/30 个顶层测试通过，耗时 45.475 秒。磁盘和进程调度会影响吞吐、延迟、转移量和包数。
### WAL 与刷盘屏障
- **提交。** 64 个协程每种模式共扣减 4,096 笔，不计启动写入的代号。组提交每批最多合并 256 笔已排队操作，每次刷盘以 76 B `RecordCommit` 封口，屏障成功后才确认。创建与截断后执行 `syncDir`。组提交吞吐为逐笔的 35.50 倍，刷盘减少 97.36%。重启重放原请求无重复扣减。
- **恢复。** `TestTornTailAndCRC`、`TestWALAlignedUncommittedTail` 检查最后有效提交后的半写、非对齐或未提交尾帧可截断，已提交批次内损坏帧返回 `errCorrupt`。

| 模式 | 吞吐（ops/s） | fsync 次数 | 每次刷盘笔数 | P50（ms） | P95（ms） | P99（ms） | 恢复笔数 | 超额扣减 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 逐笔刷盘 `PerOpSync` | 251.5 | 4,096 | 1.00 | 255.968 | 285.953 | 347.984 | 4,096/4,096 | 0 |
| 组提交 `GroupCommit` | 8,928.9 | 108 | 37.93 | 7.857 | 9.893 | 10.007 | 4,096/4,096 | 0 |
- [wal.go](go-proto/wal.go) 将 `BarrierMode` 与批处理分开。[darwin](go-proto/wal_sync_darwin.go) 默认 `fcntl(F_FULLFSYNC)`，遇 `ENOTSUP` 直接失败，不采用 `os.File.Sync` 的降级方式。原始 `SyncFsync` 不清空磁盘易失缓存。[其他平台](go-proto/wal_sync_other.go) 两种模式都用 `os.File.Sync`。[屏障测试](go-proto/wal_test.go) 各用独立 APFS 文件。

| 原语（200 次追加 76 B + 刷盘） | P50（ms） | P99（ms） | 均值（ms） |
|---|---:|---:|---:|
| `fsync(2)` | 0.030 | 0.076 | 0.033 |
| `os.File.Sync` | 3.960 | 4.044 | 3.706 |
| `fcntl(F_FULLFSYNC)` | 3.948 | 4.032 | 3.698 |

| 模式（2,048 笔，独立 APFS 文件） | 并发数 | 吞吐（ops/s） | 刷盘次数 | 每次刷盘笔数 | P50（ms） | P99（ms） | 恢复 | 超额扣减 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 逐笔 `fsync(2)` | 64 | 25,045.6 | 2,048 | 1.00 | 2.239 | 5.469 | 2,048/2,048 | 0 |
| 组提交 `fsync(2)` | 64 | 380,828.4 | 60 | 34.13 | 0.150 | 0.454 | 2,048/2,048 | 0 |
| 逐笔 `F_FULLFSYNC` | 64 | 249.9 | 2,048 | 1.00 | 255.039 | 360.043 | 2,048/2,048 | 0 |
| 组提交 `F_FULLFSYNC` | 64 | 9,318.9 | 53 | 38.64 | 7.151 | 9.907 | 2,048/2,048 | 0 |
| 组提交 `F_FULLFSYNC` | 256 | 29,305.0 | 14 | 146.29 | 7.758 | 11.684 | 2,048/2,048 | 0 |
- 64 并发下，组提交吞吐分别为逐笔 `F_FULLFSYNC` 的 37.3 倍和逐笔 `fsync(2)` 的 15.2 倍，逐笔与组提交的完整刷盘次数之比为 38.6 倍。逐笔 `fsync(2)` 的 100.2 倍吞吐不代表掉电持久性。
### 单键 UDP 与坏盘
各[单键节点](go-proto/node.go)独立进程运行，支持直连，以静态 X25519 ECDH 协商密钥，逐包用绑定 `ClusterID` 的成对 HMAC-SHA256 鉴权。回环代理注入丢包、重复、乱序和分区。审计逐笔核对确认与落盘提交，转发前检查无时间字段。`TestUDPReplayNoAmplification` 验证 `field.go` 只对状态推进、新偶数探针或序号更新或携带新探针的紧急包回复。

| 场景 | 进程数 | ACK/WAL | 转移件数 | 合规报文/发出报文 | 故障与恢复观测 |
|---|---:|---:|---:|---:|---|
| 热点 0 → 3 | 5 | 200/200 | 196 | 761/761 | 两个热点各从初始 40 单位扣减至 55 单位，丢包 40、重复 45、乱序 25 |
| 净进口方遭 `SIGKILL` | 3 | 108/108 | 68 | 145/145 | 崩溃前已扣减 48 单位、在途 6 单位。重启 epoch 1 → 2，余额 −12 时拒绝扣减，UDP 重放使 `recv` 从 `[0,0,0]` 恢复到 `[0,33,6]`（丢包 6、重复 5、乱序 19、分区 7） |
| 2.5× 与 0.4× 时钟，热点 0 → 1 | 2 | 160/160 | 108 | 203/203 | 请求间隔 25 ms，分区内 32/32 成功，排空前 116/116 成功（100%），丢包 1、重复 0、乱序 1、分区 7 |
| 合计 | — | **468/468** | **372** | **1,109/1,109** | 三组超额扣减、已确认请求丢失、泄漏和排空后在途量均为 0 |
- **测距。** `TestWANHighRTTRangingConvergence` 在 300 ms RTT（`rate=2.5`）下用退避与即时二次探针，1.354 秒收敛，热点扣减 48 笔，共 60/60，转移 29 件。`TestSingleKeyAlreadyRangedRTTJumpReconverges` 在 6 ms（`w=1.0/1.0`）→ 300 ms 时重置 `ranged=false`，903 ms 重收敛（`w=37.0/37.0`），687 ms 完成 60 笔热点扣减（共 80/80，转移 56 件，合规 225/225）。两组均无泄漏或超扣。
- **丢包与偏斜。** `TestHeterogeneousStepRateRangingAndRTTJump` 覆盖 `8x_asymmetric_no_odd_probe_drop`（奇数回声延后不误判断链）和 `4x_asymmetric_midrun_rtt_jump`（跳变后重收敛），无停滞、超扣或泄漏。`TestDroppedSteadyStateAndHealingPacketsNoStall` 验证稳态控制包与重启恢复包丢失后补发收敛。
- **直连。** `TestUDPSpoofRejectionDirectRoutesAndLowWaterPulse` 在 3 节点拦截 4 个伪造包（`Epoch=999999, S=1000000`），`minted=0, deafened=false`，扣减 45/45，`recv0=[0,15,15]`。唤醒间隔 50 ms，低水位 `PL` 仅用 3.376 ms 发出。
- **隔离。** `SIGKILL` 后删除 WAL 目录模拟坏盘，重启不得重领初始额度。存活方先用 `FreezeDeadPeer` 持久化 `RecordFreezeDead`，再由严格多数（`2 * len(Survivors) > N`）持久化隔离记录，防止重启后旧节点接入或重复补发。检查点仅证明已消费下界，最终封账才能确定余额。

| 有永久隔离的凭据 | 节点额度上界 | 已消费检查点 | 可证未消费 | 未知 | 核销 | 补发 | 存活节点扣减 | 总量核对 | 超额扣减 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 普通检查点 | 22 | 4 | 0 | 18 | 18 | 0 | 38 | 60/60 | 0 |
| 最终封账 | 22 | 7 | 15 | 0 | 5 | 10 | 48 | 60/60 | 0 |
- 无法永久隔离时，重复扣减可能达到敞口上限。测试从旧 WAL 快照复活节点，按封账明细定位重叠，补偿记录中断后继续对账。

| 场景 | 额度上界 | 补发上限 | 已用 | 僵尸节点累计扣减 | 重叠量与敞口 | 待对账请求 | 净总量 | 静默损坏 |
|---|---:|---:|---:|---:|---:|---|---:|---:|
| 无永久隔离，旧快照复活 | 17 | 8 | 7 | 15 | **5 ≤ 8** | #202 补偿 2 单位，#203 补偿 3 单位 | 60/60 | 0 |
- **冻结与多数派。** `TestFreezePreventsInFlightOversell` 验证未冻结核销返回 `ErrContract`，冻结后迟到 UDP、`Admit` 和 `Transfer` 返回 `ErrFenced`。`TestFreezeClearsHealingOnRebootedSurvivor` 验证重启存活方清除 `Healing[dead]`。`TestMajorityWriteOffRejectsMinorityAndRetiredPadding` 拒绝少数派或已退役节点充数。
- **级联。** `TestContingentSalesIsolatedOnCascadingFailure` 验证回放与二次坏盘时隔离 `ContingentSales` 和 `Sales`。`TestCascadingWriteOffContingentRetry`（`N=5`）中 `dead4`（4/5，上界 25）补发 10，`node0` 扣减 20，超过 `Initial − out = 15` 后坏盘。`PriorReissued=0` 被拒，传 `PriorReissued=10` 时 `dead0`（3/5）上界 25、检查点 20、补发 4，重试仅扣一次 4 单位。
### 多键 UDP
[multikey.go](go-proto/multikey.go) 使用 `mkVersion=2`、直连路由、规范 `int64` 编码与同样的 X25519/HMAC 鉴权。57 B 帧头，每帧最多 21 个 52 B 增量，上限 `1,149 B + 32 B HMAC = 1,181 B ≤ 1,200 B`。[测试](go-proto/multikey_test.go)用同进程 3 节点，回环 UDP 丢包 4%、重复 2%、延迟 1 ms/4 ms、抖动 0–3 ms，组提交 `F_FULLFSYNC`。1,000 键各 6 单位，两种模式均完成 6,000/6,000 笔单单位请求，WAL 精确回放，`send_err=0`，无超扣、泄漏、在途残留。

| 通道 | 数据报 | 载荷 KiB | 含 IPv4/UDP KiB | 保活包 | 增量 | 增量/帧 | 最大帧（B） | 排空（ms） | WAL 刷盘 | 合规/捕获 | 丢包 | 重复 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 共享通道（1 条） | 1,276 | 1,411.7 | 1,446.6 | 6 | 25,615 | 20.07 | 1,181 | 226 | 57 | 1,276/1,276 | 55 | 18 |
| 每资源键一条（1,000 条） | 41,435 | 5,704.4 | 6,837.4 | 6,457 | 41,416 | 1.00 | 141 | 631 | 91 | 41,435/41,435 | 1,607 | 804 |
- **复用。** 64 位计数下，逐键与共享通道的数据报之比为 32.5 倍（不含保活 27.5 倍），载荷 4.0 倍，含 28 B IPv4/UDP 头的流量 4.7 倍。
- **绑定。** `TestCoupledVectorGroupsDualMonotone` 用 2 节点、4 键各 20 单位。独立转移仅完成 28 组中的 12 组，16 个半成品滞留 32 单位。耦合 A 阶段 36 ms 完成 20/20（滞留 0）。节点 0 调用 8 次 `ReleaseGroup`（每键 `Returned` 0 → 8），节点 1 在 B 阶段 25 ms 清完 8/8。C 阶段释放 3 组并新增 3 组，用时 34 ms。共转移 84，合规 33/33，终态在用 20 组，`consumed=[23,8]`、`returned=[8,3]`，重放与重启精确。
- **授权与意图。** `TestMultiKeyAntiStarvationAndPriorityOrder` 验证 `allocateGrants()` 按 `(rank, nodeID)` 排序。3 节点 A1（空仓）、A2（持 `Key0`）中不可满足的 `{0,1,2}` 均不阻塞 `{0,1}`（`stranded=0`）。`TestMultiKeyValidationCrashRebootAndSpoofedUDP` 检查 `mkRecIntent`/`mkRecCancel`、哈希不符返回 `ErrEpochHash`、拒收 4 个伪造包，重启后恢复 `recv=[0,2]` 并在 `epoch=3` 完成已持久化的 `#104`。
- **隔离。** `TestMultiKeyPerPeerHealingWithDeadPeer` 检查逐对端 `p.healing`。C 离线，`A.Epoch=2`、`A.Healing=[false, false, true]`、`A.Avail=[0, -2, 0]` 时，`plan()` 跳过赤字键，健康键仍可双向转移，`A.Sent[B]=[3,0,0]`、`B.Sent[A]=[0,0,4]`，合规 45/45，无超扣或泄漏。
- **恢复。** `TestMultiKeyPeerRebootClearsAvailAndKnown` 验证换代清除旧 `avail`、`known`。`TestMultiKeyOutOfOrderCoverDoesNotEndHealing` 检查 `healCoverMax` 防止乱序分片提前结束恢复。`TestMultiKeySilentPeerHoldNeedNoDeadlock` 验证 `holdTTL()` 按本地步数释放沉默或分区对端的预留。
- **RT6/RT7/RT8。** `TestMultiKeyRT6StaleAndHalfDuplexDoNotBalloonHoldTTL` 验证陈旧报文与半双工丢包不会放大 `holdTTL`。`TestMultiKeyRT7MonotonicEchoPAndRebootReset` 检查 `echoP` 严格单调及重启重置。`TestMultiKeyRT8DelayedOldEpochAndDoubleRebootHealing` 验证旧代报文迟到和双重启并发下安全恢复。
## 耦合向量配额
- **分配。** [向量控制](vector_field.py)的 K 维共用一条整数探针/回声通道。V2.2 各维独立提出标量转移。绑定请求受阻时，依据本地额度、两两传播的 `Avail`、`(rank, id)` 优先级和多供方授权上限协商互补预留。`held` 按本地步数或因果轮次过期。P0 环形死锁测试按因果秩收敛。控制器不读全局时间、事件队列或审计器。
- **重放与释放。** 重启清空 `recv`，只靠对端 `max(recv, sent)` 重放，V5 重建 2,832 单位。`balance [2,-1]` 下可合法转出 `(1,0)` 再重放补齐。`consumed` 与 `returned` 各自只增。释放持久化去重，重复、跨节点和未知请求拒绝 10/10。陈旧重放检出 `NaiveMutableRefund` 10/10。
- **推导。** 请求占用 `[l, r)` 的全部区段。区间图是完美图，执行期着色可让首尾相接区间复用槽位，仅最大团变大时增配。`seat_audit()` 检查 400/400 次着色、25,412/25,412 个绑定请求、101,018 个区段槽位，`seat_switches=0, seat_conflicts=0`。越界、重复和超容量拒绝 4/4。
- **饥饿。** 3 节点含部分持有者和零初始额度网关，不可满足的 `(1,1,1,1)` 与可满足的 `(1,1,1,0)` 竞争，饥饿 `0/20`（`oversells=0, leaks=0, seat_switches=0, wire_audited=4,406/4,406`）。2 节点 `(1,1,1)` 与 `(1,1,0)` 竞争通过 10/10（`transfers=13, false=67/10000, oversells=0, leaks=0`）。多供方单授权与回声丢失后预留过期通过 10/10。
- **V8。** 两组容量均为 `(CPU, RAM, GPU, NVMe) = (8, 16, 3, 8)`，四类请求 `(1,2,0,1)`、`(2,4,1,2)`、`(4,8,2,2)`、`(1,6,0,2)`，权重 1/5/3/1，时长 6–14。V8a 初始失配，V8b 均衡切分为 `[4,8,1,4]` 和 `[4,8,2,4]`。
- **汇总。** 12 个场景 × 4 种机制 × 种子 1–10。下表为 10 个种子的获准总数，含后续释放。

| 场景 | 规模 | CentralLock | StaticVectorEscrow | IndependentScalarFields | VectorConservationField |
|---|---|---:|---:|---:|---:|
| `V1_complementary_trap` | N=2，K=6，C=1 | 10 | 0 | 2 | **10** |
| `V1b_complementary_bulk` | N=2，K=6，C=10 | 100 | 0 | 96 | **100** |
| `V2_12306_mixed_rush` | N=5，K=9，C=120 | 2,042 | 1,633 | 2,034 | 2,030 |
| `V3_hotspot_shift` | N=5，K=6，C=96 | 1,690 | 1,066 | 1,690 | 1,693 |
| `V4_partition_skewed_clock` | N=3，K=6，C=120 | 679 | 1,413 | 1,377 | 1,381 |
| `V5_crash_reboot` | N=4，K=6，C=96 | 1,494 | 963 | 1,486 | 1,479 |
| `V6_micro_last_seat` | N=3，K=4，C=4 | 40 | 30 | 32 | **40** |
| `V7_refund_recirculation` | N=2，K=6，C=12 | 340 | 300 | 340 | 340 |
| `V8a_mismatch_recovery` | N=2，4 维 BOM（失配初始） | 739 | 285 | 594 | 617 |
| `V8b_balanced_layout` | N=2，4 维 BOM（均衡初始） | 739 | **661** | 625 | 632 |
| `V9_nway_3leg_starvation` | N=3，K=3，C=1 | 10 | 0 | 1 | **10** |
| `V9b_nway_4leg_starvation` | N=4，K=4，C=1 | 10 | 0 | 1 | **10** |
- **互补。** V1、V1b、V6、V9 和 V9b 与 `CentralLock` 持平。V9/V9b 各节点只持本段，两两无法凑齐。两组标量与向量饥饿均为 9/10 对 0/10（`nway_legs=16`、`nway_legs=30`）。V7 与标量持平，比静态托管多 40 笔（10 胜 0 负）。
- **布局。** V8a 比静态托管多 332 笔（胜/平/负 10/0/0），比标量多 23 笔（6/1/3），比 `CentralLock` 少 122 笔。V8b 静态托管避免迁移碎片，以 **661 对 632** 领先（向量 −29，1/1/8），向量比标量多 7 笔（6/1/3）。V2–V5 相对标量差值依次为 −4、+3、+4、−7。
- **分区与流量。** V4 分区内严格多数派 `CentralLock` 获准 0/761（0.00%），两种场均为 730/761（95.93%），静态托管 761/761。V2 向量与标量流量为 `4,683,746 B` / `2,947,750 B`（+58.9%）。V1、V1b、V6、V7 中向量更少。
- **审计。** 主运行通过 480/480，非法包拒收 18/18，账本检查 63,503 次，区段切面匹配 190,506 次，报文合规 132,222/132,222，加权检查 80/80。超扣、负余额、总量误差、WAL 偏差、在途残余、泄漏均为零。耦合与 N 路转向 50/62 次，乒乓均为 0。≥3 节点循环检测检出负对照 1/1，主运行 `cycle_pingpong=0`。
- **重放。** 1× 与 2.5×/0.4× 下固定输入逐字节一致，按事件/报文/转移/释放（如有）计为 V3 `2,456/1,374/176`、V7 `794/147/4/14`、V8a `1,975/651/57/51`、V8b `1,957/635/49/52`。`noWAL-consumed` 与 `noWAL-sent` 各检出 10/10，各审计 6,934 包。
## 自适应 V3 与混沌测试 <a name="adaptive"></a>
- **模型推导。** [V3](adaptive_field.py) 采用二项标准差 `sqrt(w_i(1 - w_i)A)` 与右删失 Gamma–指数后验 `(H_0 + sum(rev_flights) + active_flights_since_rev) / (1 + rev_count)`，含上次反转后的存活下界。末件检查 `aj == 0`，静默时恢复 `credit_cut`。
- **启发式。** `_edge_window()` 在反转后从 1 个周期增长，上限由 `T_rev / e` 截至 `[e, 2e]`，经验下界可能高于延迟估计，未证明严格临界阻尼。
- **调优。** 选定先验 `H_0 = e^2(1 + ln N_vis)`、泊松风险 `1/e` 及阈值 `-ln(1 - 1/e) ≈ 0.4587`、迟滞 `1/(1 + e) ≈ 0.2689`、节点窗口 `e(1 + ln N_vis)`、`1σ` 在途界 `ceil(2ν_j + sqrt(2ν_j) + 1)` 和屏障 `2e(w_bar + 3w_std)`。
- **结构常数。** 两版均每 `0.02 s` 唤醒，扇出 2、探测间隔 8、测距稀疏比 8、`MAX_OPEN_PROBES = 16`，共用无上限 2× 退避与重置规则。
- **释放。** [审计](chaos_fuzz.py)拒绝带时间报文 7/7。V3 与 `CentralLock` 拒绝无效、跨节点及重复释放 14/14，重启重试幂等（`oversells=0, double_credits=0`）。原节点粘性路由与 WAL 重放在 `1.0×`、`2.5×/0.4×`、`0.25×/4.0×` 下账本与报文逐位一致，含 2,922 个事件、125 次转移、110 单位释放和 36 次重复 RPC。
- **负对照。** 10 次崩溃试验中 20%–40% 释放 RPC 自然重试 1–2 次。`NaiveMutableRefund`（`consumed -= 1`）重复执行全部 411 次，超扣检出 10/10（平均 41.1 单位，审计违规 1,730.9 次）。V3 通过 10/10，重复生效、泄漏、超扣、违规均为 0，14,365 包合规。
- **测距。** 4×/1× 下 40 次运行（每场景每版本 10 个种子）每次耗尽 20/20 单位，无停滞。两版 150 ms 冷启动误拒均为 `395/6000`，10 ms → 150 ms RTT 跳变均为 `400/6000`（各 0 胜 10 平 0 负）。
- **实时偏斜。** 30 次运行（`N=6, Q=900`，150 次释放，30% 重复重试）覆盖 5 组 × 3 种子 × V2.2/V3。`0.25×/4.0×`、`4.0×/0.25×`、对数均匀偏斜和中途翻转的轨迹均不同于 `1.0×`。V3 误拒率 2.73%–3.74%。剩余、超扣、泄漏、重复生效均为 0。两版 62,140 / 57,415 包全部合规。

**Part A。** V3 对比冻结 V2.2，19 个场景（S1–S10 种子 1–3，H1–H6b 种子 101–103），共 171 次。V2.2/V3 分别审计 291,737 / 269,587 包。

| 指标 | 胜 / 平 / 负 |
|---|---|
| 误拒率（±0.05pp 容差） | 6 / 10 / 3（精确比较 7 / 8 / 4） |
| 剩余未消费（±0.05 单位） | 1 / 17 / 1 |
| 活跃期 KiB（±1 KiB） | 14 / 1 / 4 |
| 乒乓次数（±0.5） | 7 / 6 / 6 |
- **V2.2 → V3。** S7_N20 和 H5 均剩 `0.0`（`[0, 0, 0]`）。误拒率分别为 `3.71% → 2.70%`（`−1.01pp`，2σ `0.52pp` PASS）和 `3.33% → 1.67%`（`−1.67pp`，2σ `2.33pp` PASS）。H4 误拒率 `21.93% → 9.58%`（`WIN −12.36pp`），剩余 `428.3 → 8.0`。超出容差的误拒退化为 S1 `+0.18pp`、S3 `+0.31pp`、S4 `+0.09pp`。

**Part B。** 2 个主种子 `20261221` 和 `20261222` 各生成 30 个世界（共 60 个世界、240 次运行）。N 为 2–14，Q 为 16–2,781，非对称 RTT 4.8–163.3 ms，时钟倍率 0.25×–3.98× 且中途翻转，最大非对称丢包 2.2%–24.8%，叠加黑洞、分区、崩溃和重启。15%–40% 释放波含 16,718 次重复 RPC，重复生效 0 次。冻结 V1 和 V2.2 通过 `DualMonotoneLedger` 支持释放，控制律不变。

| 机制 | 误拒率 均值 / 中位 / 最差 | 剩余未消费 均值 / 中位 / 最差 | 线上 KiB 均值 / 中位 / 最差 | 乒乓 均值 / 中位 / 最差 |
|---|---|---|---|---|
| CentralLock | 12.69% / 13.71% / 33.70% | 100.6 / 0.0 / 1683 | 238.2 / 239.0 / 596.0 | 0.0 / 0.0 / 0 |
| ConservationFieldV1 | 18.07% / 14.11% / 58.54% | 59.3 / 3.0 / 1086 | 3354.9 / 2439.6 / 8248.8 | 220.2 / 73.5 / 1676 |
| ConservationFieldV2（V2.2） | 9.28% / 6.20% / 52.50% | 52.6 / 0.0 / 1066 | 1044.6 / 762.8 / 2479.9 | 61.3 / 30.5 / 675 |
| ConservationFieldV3 | 9.47% / 6.01% / 42.50% | 52.8 / 0.0 / 1064 | 1008.1 / 724.1 / 2373.4 | 36.0 / 14.0 / 469 |
- **V3 对比 V2.2。** 误拒胜/平/负为 20/18/22（精确 `21 / 17 / 22`），剩余 `5 / 48 / 7`，流量 KiB 为 50/2/8，乒乓 42/8/10。合并误拒率 4.83% 对 5.14%（2σ `0.29pp`），总剩余 `3,169` 对 `3,156`，均通过。`CentralLock` 客户端成功 `36,548` 笔，拒绝 `9,205` 笔，已提交但响应丢失 `orph=213` 笔。
- **`per-world=REGRESSION`。** 剩余超过 `V2.2 + 1` 的有 **3/60**（`20261221/W16`、`20261221/W29`、`20261222/W27`），误拒率相对 V2.2 的增幅超过 `2σ`的有 **3/60**（`20261221/W09`、`20261221/W29`、`20261222/W21`）。
- **审计。** 491 次常规与正对照（171 + 240 + 30 + 40 + 10）中超扣、泄漏、在途残余、账本偏差、释放重复生效均为零。V2.2/V3 审计 `918,192` / `884,013` 包，均为纯整数且无时间字段。另计 10 次负对照共 501 次。`experiment.py`（见上方锁定值）和 `blind_eval.py`（`11c18f7f5efc522be43de90c5b4b77c41f8fd9e88ccc0e257e48f999e8ed7e43`）运行前后 SHA-256 不变。
## 形式化验证 <a name="formal"></a>
[账本](results/tla_verification.txt)与[协议](results/tla_protocol_verification.txt)记录使用官方 Java `SANY2 Version 2.2`（0 错误）和 `TLC2 Version 2026.12.16.022133 (rev: 7c00e6c)`，OpenJDK 23.0.1 aarch64，10 个工作线程。TLC2 与独立 Python 检查器在全部 8 个正向穷举配置上的生成状态数、去重状态数、最大深度一致，未做逐状态、逐边图同构证明。双方均检出全部 7 个负对照。
### 账本与核销
[Python BFS](formal/verify_bfs.py) 检查 5 个配置共 `90.69 s`。两个正模型均取 `N=3`、`Q=3`，累计转出上限依次为 3 和 2。`ConservationFieldWriteOff.tla` 不读取已毁磁盘，要求 `2 * Cardinality(S) > N` 与 `TWO_PHASE_FREEZE=TRUE`。`Consume` 和 `AttestConsumed` 分离，允许检查点缺口（`MaxUnattested = 1`）。单节点和全局补发敞口上限均为 1。正向退出 0，负向深度含初始状态。

| 正向配置 | Java TLC2 / Python BFS 不同状态数 | 生成状态数 | 深度 | 违规数 | 主要检查项与非空性观测 |
|---|---:|---:|---:|---:|---|
| `ConservationField.cfg` | 17,608（TLC2 `00s` / Py `0.23s`） | 163,405 | 16 | 0 | 无超额扣减、收款因果上界、总量守恒、本地供给上界、WAL 单调性（`min_avail=-2`） |
| `ConservationFieldWriteOff.cfg`（无预言机、严格多数 + 两阶段冻结） | 4,466,643（TLC2 `02m03s` / Py `60.87s`） | 35,493,535 | 23 | 0 | 核销守恒、隔离后无超额扣减、未隔离敞口有界、确定性对账（触发 `fenced_reissue=867,228`、`cascading_2burn_reissue=526,560`、`forfeited_inflight_reclaim=196,512`、`survivor_crash_implied_recv=8,280`、`unattested_burn_gap=1,747,872`、`zombie_contingent_overlap=436,128`） |

| 负向配置 | 最短轨迹 | 违规结果 | Java TLC2（exit=12） / Python BFS |
|---|---|---|---|
| `ConservationFieldWriteOff_NoFreeze.cfg`（`TWO_PHASE_FREEZE=FALSE`） | 深度 14，未先冻结即完成封账补发，随后迟到在途包落袋造成超额扣减 | `FencedNoOversell` | TLC2 `30s` 捕获 / Py `2,415,819/15,760,086`（`29.42s`） |
| `ConservationField_NoWAL_Consumed.cfg` | 深度 6，初始 → 节点 1、2、3 各消费 1 单位 → 1 崩溃重启 → 1 再消费 1 单位 | `NoOversell`，实际扣减 4 > 3 | TLC2 `451/214` / Py `590/1,997` |
| `ConservationField_NoWAL_Sent.cfg` | 深度 4，初始 → 1 向 2 转出 1 单位 → 2 收到 → 1 崩溃重启 | `CausalRecvBound`，`recv[2][1]=1 > sent[1][2]=0` | TLC2 `504/243` / Py `140/296` |
### 协议切片
- **模型。** [TLA+](formal/ConservationFieldProtocol.tla) 取 2 节点 × 2 维，默认 `InitQuota = << <<2,1>>, <<0,1>> >>`，绑定请求 `[1,1]`。覆盖双单调 WAL、`applied_refunds` 并集、并发释放与 `RetryRefundRPC`、易失 `recv` 丢失与累计重放、无全局时钟的 `NodeStamp(i)`、`unacked_ctrl`/`need_ack` 重传、无除法叉积转移、DAG 定向互补合并与 `IdleStep`。
- **通道。** 11 个配置均以 `MaxInFlight = 3` 允许同向乱序与双向并发。上界写入 `Next` 守卫，无外部 `CONSTRAINT`、丢包预言机或额外转移燃料。本地决策不读全局 `InFlight`。模型动作 `LocalRetransmit` 用 `tx_pkt[i][j] \notin InFlight` 与 `Cardinality(InFlight) + 1 < MaxInFlight` 去重并预留 1 个前向槽位。
- **预算。** `(MaxDem, MaxTotalDem, MaxTotalEvents, EdgeCap, EdgeSentCap)` 默认 `(2,3,4,1,4)`，例外为 `FaultRefund` `(2,2,3,1,4)`、`HighSupply` `(3,5,5,1,5)` 和 `NaiveRefund` `(2,4,5,1,4)`。表中未列出的丢包/重复/崩溃/故障总数/释放预算默认为零，例外为 `FaultRefund` `(1,1,1,1,1)`、`HighSupply` `(1,1,0,1,0)` 与 C1/C2 `(0,1,0,1,1)`。`HighSupply` 在 `InitQuota = << <<2,1>>, <<2,0>> >>`、`Supply(1) = 4 >= 3` 下检查 `PendingDem`。
- **公平性。** 8 项弱公平为 `\A i \in Nodes : WF_vars(NodeProgress(i)) /\ WF_vars(NodeRetransmit(i)) /\ WF_vars(DeliverCtrlTo(i)) /\ WF_vars(DeliverAckTo(i))`。`FairSpec` 正向运行检查 4 项性质 `MonotoneLedger`、`LyapunovDescentProp`、`ConditionalDepletion` 与 `EventualQuiescence`。
- **穷举。** Java TLC2 在 3/6 个正向切片（`DropDup`、`FaultRefund`、`HighSupply`）检查 `FairSpec`，其余 3/6（`Base`、`CrashReboot`、`ConcurrentRefund`）只做安全性 BFS（`Spec`、`SafetyInv`、`NoChiralPingPong`）。[Python](formal/verify_protocol_liveness.py) 在全部 6 个切片用 Tarjan Streett SCC 检查 8-WF 活性，并逐条检查前向协议边的 `Φ` 严格下降（0 违规，整套 `131.48 s`）。4 个负对照的状态列为 Python 探索总量，Java 可提前停止。

| 穷举切片配置（`MaxInFlight=3`，零外部 `CONSTRAINT`，纯 8-WF） | 不同状态数 | 生成状态数 | 深度 | 关键观测与结论（官方 Java TLC2 + Python 检查器） |
|---|---:|---:|---:|---|
| `ConservationFieldProtocol.cfg`（Base：`Drops=1, Dups=1, Crashes=1, Faults=1, Refunds=0`） | 823,925 | 2,676,666 | 45 | PASS（TLC2 10w Spec `01m40s` / Py `10.24s`）；前向边 2,332,768，互补合并 14,698、因果转移 11,879、负余额愈合 64,976、3 包并发 `282,681` |
| `ConservationFieldProtocol_DropDup.cfg`（`Drops=2, Dups=2, Faults=2`） | 247,145 | 1,157,829 | 39 | PASS（TLC2 FairSpec+4Prop tableau `494,290` `02m54s` / Py `2.28s`）；`drop+drop=31,969`、`dup+dup=55,715`、`drop+dup=68,021`、3 包并发 `91,570` |
| `ConservationFieldProtocol_CrashReboot.cfg`（`MaxTotalDem=3, Drops=1, Dups=1, Crashes=1, Faults=2`） | 4,013,886 | 16,291,440 | 46 | PASS（TLC2 10w Spec `08m56s` / Py `42.35s`）；互补合并 `56,913`、`drop+crash=1,381,700`、`dup+crash=1,740,240`、`post_crash_healed=2,077,661`、3 包并发 `1,556,632` |
| `ConservationFieldProtocol_ConcurrentRefund.cfg`（`Dups=1, Faults=1, Refunds=2`） | 990,353 | 4,237,102 | 49 | PASS（TLC2 10w Spec `01m50s` / Py `10.52s`）；互补合并 `11,051`、`ooo_r2_only=432,952`、同/跨节点双释放 `41,262/21,938`、并发在途释放 `198,706`、3 包并发 `431,165` |
| `ConservationFieldProtocol_FaultRefund.cfg`（`InitQuota=[[1,0],[0,1]]`，崩溃/丢包叠加配额释放） | 819,318 | 2,671,125 | 44 | PASS（TLC2 FairSpec+4Prop `-lncheck final` tableau `1,638,636` `09m24s` / Py `10.27s`）；`coalesce_steps=249`、`healing_refund_steps=14,442`、`crash+refund=643,793`、`drop+refund=25,287`、3 包并发 `290,582` |
| `ConservationFieldProtocol_HighSupply.cfg`（新增：`InitQuota=[[2,1],[2,0]]`，`Supply(1)=4>=3`） | 601,214 | 2,514,750 | 39 | PASS（TLC2 FairSpec+4Prop tableau `1,202,428` `10m07s` / Py `5.48s`）；验证 `PendingDem` 本地保留（`ce_21_20_pend2=19`、`ce_10_20_pend2=78,051`）、3 包并发 `228,422` |
| `ConservationFieldProtocol_NoCoalesce.cfg`（负对照 A：`ENABLE_COALESCE=FALSE`） | 16,562 | 48,916 | 34 | 双方捕获活性违规（TLC2 exit=13 `03s`）；11 状态饥饿茎落入 1 步 `IdleStep` 公平口吃环 |
| `ConservationFieldProtocol_PingPong.cfg`（负对照 B：`ALLOW_PINGPONG=TRUE`） | 2,187 | 4,791 | 15 | 双方捕获不变量 `NoChiralPingPong`（TLC2 `4,652/2,130` 深度 15 exit=12 `01s`） |
| `ConservationFieldProtocol_NonMonotoneRefund.cfg`（负对照 C1：`DECREMENT_WAL_ON_REFUND=TRUE, OMIT_REFUND_DEDUP=FALSE`） | 315,573 | 1,410,108 | 40 | 双方捕获 `SafetyInv`/`MonotoneWAL`（TLC2 `66/50` 深度 7 exit=12 `00s`；Py `MonotoneWAL_viol=79,798, NoOversell_viol=0`，4 状态反例） |
| `ConservationFieldProtocol_NaiveRefund.cfg`（负对照 C2：`DECREMENT_WAL_ON_REFUND=FALSE, OMIT_REFUND_DEDUP=TRUE`） | 4,007,355 | 15,093,958 | 63 | 双方捕获 `NoOversell`（TLC2 `1,243,991/402,747` 深度 21 exit=12 `22s`；Py `NoOversell_viol=213,273, MonotoneWAL_viol=0`，21 状态反例） |
- **有界深度抽样（#0）。** `ConservationFieldProtocol_FullMultiFault.cfg` 联合开启 `Drops=2, Dups=2, Crashes=1, Faults=2, Refunds=2`。TLC2 `-simulate num=2000 -depth 60` 用 10 个工作线程检查 `FairSpec` 与全部 4 项性质，共 **20,000** 条轨迹、**1,212,303** 个状态，耗时 `03m29s`（0 错误）。Python `2 × 1,500` 状态 fast-vs-labeled 差分自检通过。
- **Java 复核。** 把 `TLA2TOOLS` 设为仓库外 `tla2tools.jar` 的绝对路径，从仓库根目录运行。正向与仿真预期退出 0，负对照除 `NoCoalesce`（13）外均为 12。6 个正向 `.cfg` 默认执行 `FairSpec` 与 4 项 `PROPERTIES`，重跑耗时与记录中 3 个仅安全性 `SPECIFICATION Spec` 的口径不同。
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
## Honest Limitations（适用边界） <a name="limits"></a>
- **形式化范围。** 代数推导、有界穷举、有界深度抽样、原型实测是四类独立证据。8 个正模型的生成状态数、去重状态数和最大深度一致，未做逐状态、逐边同构证明。双方均检出 7 个负对照。Java 在 3/6（`DropDup`、`FaultRefund`、`HighSupply`）检查 `FairSpec` 与 4 项性质，对 `FullMultiFault` 仅抽样。另 3/6（`Base`、`CrashReboot`、`ConcurrentRefund`）由 Java 检查安全性，Python 检查 8-WF 活性与 `LyapunovDescentProp`。活性依赖有限故障与释放、弱公平及全局重传守卫。辅助 `Φ` 使用选定的字典序权重。原子步 `BurnDiskFenced`、`FencedWriteOff`、`AttestConsumed` 假设外部线性一致性和不可逆隔离。Go 和 Python 尚无形式化精化证明。
- **控制权衡。** 无上限退避会拖慢无重启的 H4 恢复。H1 受非对称影响，S3、H2 有恢复延迟，S4、S7 有尾盘误拒。V3 仍含启发式和调优参数。Part A 在 S1/S3/S4 退化。Part B 合并与汇总通过，逐世界仍为 `per-world=REGRESSION`（剩余 3/60，误拒 3/60）。
- **引擎与 WAL。** 仅单键 `node.go` 实现 `FreezeDeadPeer`、核销和补发。独立的 `multikey.go` 缺少这些能力及优先级老化，长队列可能偏置。只可截断未提交尾部，已提交损坏返回 `errCorrupt`。重启后同代迟到帧可能短暂先到，由单调高水位幂等吸收。
- **恢复与运维。** 余额非负不能证明重放完整，分区时转出无法回收。未传播状态可能随坏盘丢失。仅测回环网络（多键同进程）和单台 Apple Silicon 内置 APFS 盘，未测真实跨机房 WAN、断电或物理损坏。非 darwin 两种屏障均用 `os.File.Sync`。无在线 M-of-N 服务、HSM/KMS 托管或离线 Ed25519 凭据链（已移除 `crypto_contract.go`）。无永久隔离时由运维设敞口上限，调用方须执行核销和补偿。
- **向量与规模。** 着色只在执行期分配连续槽位，受理时不预锁。模拟 WAL 与崩溃不含 CPU、磁盘延迟。无全局 FIFO，贪心 `CentralLock` 不保证离线最优。V8b 静态托管领先，V8a 落后于 `CentralLock`，V2 流量增加 58.9%。固定重放一致不能推断实时一致。成员固定，每节点 `O(N)` 条边，仿真全局审计 `O(N²)`。多键测至 3 节点 × 1,000 键和 3 节点绑定。未实现动态成员与跨节点客户端去重。
## 跨节点重试
- **身份。** `sent[i][j]` 以 `max` 幂等合并，协议模型对 `applied_refunds` 取并集。标量加法满足结合律和交换律，但 `1 + 1 = 2`，同一 `request_id` 跨节点重试仍可重复扣减。
- **粘性路由。** 同一请求回原节点重试，以本地 WAL 去重。原节点不可达或响应丢失时，重复预留保持冻结，等待 WAL 对账确认结果。严禁盲写 `returned`，仅可释放确认未生效的预留或明确撤回的额度。
- **未实现的扩展。** 键控并半格只能合并请求身份。回收重复预留还需逐节点预留归属、可验证的一次性释放凭据、折叠回标量前的全集群同步对账。分区未愈合时严禁单边折叠或释放。
## 关联仓库
- **本仓库**实现可互换标量/向量配额账本。在四基 / 四层因果（4-Base / 4-Layer Causality）中，第 2 层以 `sent[i][j]`、`returned` 约束通量守恒，第 3 层涵盖不读墙钟的无主回声测距和单键两阶段多数派核销。
- [causal-fields/causal-queue-field](https://github.com/causal-fields/causal-queue-field) 维护队列与许可的 TLA+ 规约，涵盖因果消息、可撤回延迟任务与守恒背压（`THEORY.md`、`AXIOMS.md`、`CausalQueueField.tla`）。
- [causal-fields/field-engine](https://github.com/causal-fields/field-engine) 是独立的 C++20 运行时原型，验证因果调度与并发许可。形式规约与该 C++20 原型之间尚无经机器检查的精化证明。

> [核销与历史状态复核](audit/stage-2.4/README.md)区分边证明覆盖、补发决定一致性和请求历史。单键离线核销的严格多数若漏掉非零边，可能超额补发。普通本地写入不在该反例范围内。
