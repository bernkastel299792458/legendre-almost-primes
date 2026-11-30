# H25 逐行成本与并行派工

行号 `row1` 从 1 开始，Lean 的 `i = row1 − 1`。格号 `j` 从 0 开始。第 38 行是 `[125,130]`。支付始终使用原冻结格的端点和高度。

## 怎样读每行成本

|文件与列|含义|
|---|---|
|`cost_rows.tsv` 的 `lo, hi, cells, wheel, square, radius_pairs`|闭行端点、原格总数、原选轮与选平方数量、不同平方半径对数。该表从工作区 G25 的打包 Lean 常量解码，覆盖全部 38 行。|
|`short6, profile210, profile210_needs_geometry, wheel_open`|依次尝试未拆分的模 6 与模 210 检查后，各自通过数及剩余轮格数。`profile210_needs_geometry` 是模 210 中还需行几何接口的子集，本表为零。|
|`g25_index_checked`|G25 已在内核中逐索引覆盖的格数。第 19 行为 158，第 32 行为 74。|
|`fixed1200_price_fit, fixed1200_best_j, fixed1200_best_ratio`|固定 `(R,C)=(1200,600)`、Gram 下界 8.31、矩上界 720000 的数值模板能通过几格，哪一格费用/高度最小及其 Arb 包络。模板另需半径可用和余对界。|
|`max_frozen_radius_scan, n_windows`|按冻结指数逐一枚举 `d<R` 时最宽扫描的长度，以及用 Arb 在两端唯一取整得到的整数窗数。前者取整个实闭行右端。|
|`model_*_s, python_scan_s`|G25 成功模块的归一化估算与本机 Python 分类秒数。短轮按 27 秒/61 格、模 210 按 56 秒/155 格、已证 Abel 有理账按 995 秒/36,301 格外推。`NA` 表示目标方法缺少同类可用基准。模型包含相应模块的编译费用。|
|`cost_ranges.tsv`|逐行连续闭索引区间及原方法。`proved_by_g25` 标出已有 G25 索引定理。|
|`cost_jobs.tsv` 的 `conditional_lp38, complement_lp38`|同一个最高行待证轮格包里，分别列出 76 个仍待 LP 表付款的原格及另外 95 格的索引段。原 LP 的 81 格中有 5 格由细分模 2310 单列。各包独立且不重叠。|
|`cost_builds.tsv` 的 `conditional_lp_budget_cells, conditional_lp_wall_s`|单列已成功构建的条件预算格数和模块时间。无条件的 `index_proved` 与 `h25_row_modules_wall_s` 只累计实际付款。|
|`cost_kernel.tsv` 的 `command_ms, inputs`|声明行列出该批带 `#time` 命令的同步耗时与处理的原格数。`index_union` 测量有限索引并集的基数证明。素数前缀的整窗、分窗各记一次，包含原轮格和原平方格。|
|`cost_kernel.tsv` 的 `type_checking_ms, import_ms, module_wall_ms`|每个 `kind=module` 的记录列出 Lean profiler 累计的内核类型检查与导入开销，以及构建进程墙钟，单位均为毫秒。Lake 日志给出源位置时，声明行的 `type_checking_ms` 还记录该位置唯一的内核事件。profiler 会舍入读数。未成功、来源不明或缺少相应计时的字段留空。每个值有 `log` 和 `timing_source` 标明来源。|
|`cost_builds.tsv`|仅列派工的 22 行，按未拆分、拆分、模 2310、定宽平方、整窗素数前缀、分窗素数前缀分别列出成功构建的原格数。前缀两种分支各自区分原轮格及平方格。`index_proved, index_remaining` 是原格并集及其补集。|
|`*_wall_s, combined_module_wall_s, prefix_slab_module_wall_s, h25_row_modules_wall_s`|成功构建的实测墙钟秒数，包含导入、精化与内核检查。多个分支在同一 `RowNN` 或 `PrefixSlabRowNN` 中验证时统一记入对应的模块列。最后一列按不同模块相加。空白表示该分支没有独立实测值。原始退出码及日志名在任务根 `logs/timings.tsv`。|

例如第 38 行原有 311 轮格和 1,023 平方格。独立模块 `WheelRow38` 为 19 个短轮和 48 个模 210 格给出逐素数界，用时 42.064 秒。该行最大冻结半径的平铺扫描长达 140,085,786,601。一个格的收据运算和该格在任意真实窗中的扣费证明需分别计量。

第 37 行合并模块的模 2310 检查、素数前缀检查和集合计数分别为 1,062、3,464、1,514 毫秒，累计内核时间为 6,030 毫秒。第 38 行先导模块有三项未标声明的内核事件，按日志顺序为 1,360、3,400、1,920 毫秒。其累计内核时间为 6,680 毫秒。原模块没有逐项 `#time` 标记，事件序列保存在 `unlabeled_kernel_events_ms`。后续同步模块依据源码标记的位置或顺序配对，在 `cost_kernel.tsv` 的声明行报告 `command_ms`。累计内核与命令墙钟采用不同的计时范围。

## 按行分工

`cost_jobs.tsv` 恰好覆盖 `L≥40` 的 23,061 个原格。一个 `module` 对应一个文件、一个写入者，同名的多条 `stage` 明细交给同一写入者。`reuse` 引用 G25，`replay_*` 有具体候选，`supply_*_witness` 仍需构造见证。`zero_based_inclusive` 是逗号分隔的闭索引段，单个数表示一格。判定已证时看 `cost_builds.tsv`。冻结时已存在的文件在各工作区内只读。

|工作区|独占的行，从高往低|共用 L7 前缀文件编号|
|---|---|---|
|A|38、34、30、26、22、18|01、05、09，依次加 4 至 65|
|B|37、33、29、25、21、17|02、06、10，依次加 4 至 66|
|C|36、32、28、24、20|03、07、11，依次加 4 至 67|
|D|35、31、27、23、19|04、08、12，依次加 4 至 64|

同一工作区依次建机器表列明的 `FutureWheelNNPartKK.lean`、`FutureSquareNNPartKK.lean` 和行汇总 `FutureJoinNN.lean`。轮格按 128 个索引分片，平方格每 16 个原半径编号一片，同一格的相位、余对及预算归一人负责。2026 年 11 月 30 日 14:25 查阅 `F2b_extend_seam/REPORT.md`，默认 Lean 已到 L=66，独立 Nanoda 完整闭包已到 L=62。按 L=66 的有限接口整合时优先行 38–24，行 23–17 可由有限前缀覆盖。使用已获 Nanoda 复核的接口时，应保留行 23 的 [62,66]。所有工作区分别核对新模块的公理，整合时单线程、逐模块构建。

L9 行汇总用 `rowReceipt_of_partition`。对每个未注册的有效 `j`，所交目标为 `PaidIndex i j`。若在原平方半径上收费，取 `r=(frozenRow i).band`、`e=rowStep i code` 及冻结的 `(a,c)`，按下式给出同一套函数。三个命题与装配入口均在 G25 的 `PhaseJobs.lean`。

```lean
∃ t : PhasePrices,
  PhaseErrorJob r e a c t ∧ PairCountJob r e a c t ∧ PhaseBudgetJob r e a c t
```

在任一可用 `n,q` 上令 `S=gramSupport (r.cut n a) (r.cut n c)`、`k=r.kernel n`、`K=t.amplitude n q`。第一项支付 `squarePhase r n q S ≤ t.phase n q`。第二项对所有 `p ∈ pairSupport k S q` 且 `0 < pairCoeff k S K p` 支付 `quotientMass r n (p*q) (fun v => siftIndicator v q) ≤ t.pair n q p`。末项要求 `k.W-k.w q ≤ K`，并把 Gram 主项、相位和逐素数余对加到同一冻结高度。

```lean
K * (((1-(r.delta:ℝ))*(2*n)/q) / gram S + t.phase n q) +
  ∑ p ∈ pairSupport k S q, pairCoeff k S K p * t.pair n q p
  ≤ r.unitMass n * e.height / q
```

## 最高行余下轮格的实际见证

以冻结的 `Row38.known` 为基线，第 38 行的 311 个原轮格中，135 个已支付，176 个用于下述 S8 原始见证重建。`s9_replay.py` 对此行采用 S8 的 `smooth_general.local_wheel`。V10 派工表只冻结“轮”和高度，S8 在每格取小的具体分支可从端点重建。`cost_original_wheel.tsv` 记录这 176 格的有向宽度、真实冻结高度、乘数、费率和 S8 子表索引。用原程序的选择方式，81 格取十素数 LP，43 格取截点 109 的有限平方轮，45 格取轮的最短跨度，7 格取短商的层积分。包括并列通过时，这四种方法各可支付 81、46、69、7 格。该分类是 Python 重放。

|原格与冻结高度|原始收费如何取得|尚需的内核见证|
|---|---|---|
|`j=1091`，`[1317/1600,659/800]`，`6725063895715035549/5000000000000000000`|缩短宽度下界 `10233741/512`。S8 的统一密度为 `3050/20957`。其中一段 `20957 < H ≤ 21480` 取 LP 宽 `B=21480`、整数上界 3050。|对原轮 `W=9699690` 及 23 至 61 的十个额外素数验证各平移。例中系数为 −1 的除数 23 需要宽 933 的轮整数至少有 150 个。用 G24 的 `wheelLP_bound wheelMask_bound` 接出每个整数块的轮计数，再用逐格宽区间归一化。|
|`j=1073`，`[1301/1600,651/800]`，`69399103137371080321/50000000000000000000`|下界 `38962023/1024`，截点 109 的表在宽 `39167` 给上界 5377，前一宽为 38396，密度为 `5377/38396`。|从 S8 的 `finite8_square_109.json` 取每个所需宽的整数半径，宽 39167 对应半径 180。`finite8_square_table.square(r,109)` 生成同一最小公倍数归并后的有符号平方系数。须在其实际支撑上证明平方上盖与逐符号上下计数，再包住整个格的宽度。|
|`j=1304`，`[1511/1600,189/200]`，`51047277517576768531/100000000000000000000`|全宽包在 `[173309/16384,386331/32768]`。所用层积分依赖宽 6 至 12 的微型轮计数，层均值 `32866189/8885613`，归一密度 `53847964057600/118576666163109`。|用 `finite8_tiny.exact` 复算微型宽度的上盖，把每一层的整数块上界按固定梯形权累加。只核对最外宽一个值不足以推出这一费率。|

81 个 LP 格有单独的可重放见证。`cost_lp_witness.py` 在每格的有限宽范围上分段，输出 1,225 段 `cost_lp_domains.tsv`，其中 `fee ≤ height` 逐段做有理数检验。相邻分段共用边界，等号由左段负责。`cost_lp_weights.tsv` 取自 S8 的 `finite8_blocks.json`，列出 178 个实际用到的整数宽、4,209 个非零有理系数的分子、公共分母、因子支撑和正负计费界。对每个整数宽用整数枚举全部 1,024 个掩码。对 713 个不同的轮计数宽度，在全部 9,699,690 个平移上取前缀差的最小值和最大值，写入 `cost_lp_extrema.tsv`。本机外部重放为 9.124 秒。这些表可直接翻译为 G24 的 `WheelTerm` 与 `WheelLP`。把 713 个极值有效地证成 `boundsOK` 仍需实现 Lean 前缀差检查器。这 178 行的公共分母均为 1。对未计费的一侧，正系数取下界 0，负系数取整数宽作上界。全表复验包含 S8 的 349 个 LP 宽和截点 109 的全部 815 个有限平方宽。

`LPWidths.lean` 已证明共享整数轮计数表给出的每一个原格 `PaidIndex`，编译 34.639 秒。`LPWidthsRow38.lean` 已用 40.325 秒核验上述 81 格的全部 1,225 个分段、上下端的有理指数包络、`z > 61`、权的振幅和冻结高度。定理 `lpWidths38Paid` 的数论前件只有 `LPCounts lpTable38`，即对所列 178 个 `(B,K)` 给出 `∀ s, wheelCount lpPeriod s B ≤ K`，其中 `lpPeriod` 为所有不超过 61 的素数之积。其中 5 格已由细分模 2310 无条件支付，余下 76 格归入 LP 条件集。

后续可按 `cost_lp_extrema.tsv` 的宽度顺序每 32 项一片，共 23 片。在 A–D 四个工作区按编号模 4 分配 `FutureLP19Extrema01.lean` 至 `FutureLP19Extrema23.lean`，分别接收 01/02/03/04 起的文件。每片产出 `∀ s, wheelCount 9699690 s k ≤ U` 和 `∀ s, L ≤ wheelCount 9699690 s k`。共用周期表的前缀递推证明确认后，G24 的 `wheelPrefix_count` 可把任意起点的上述命题化为两项查表及周期归约。A 另建 `FutureLP38Counts.lean` 汇集分片，逐项运行 G24 的掩码证明和带符号求和，交付 `LPCounts lpTable38`。这里的相位起点 `s` 是全称量词，须覆盖每个平移。

### 细分模 2310 对原 176 格的检验

`refined_2310.py` 在实窗 `L` 与素数指数 `t` 两个方向闭合原格，保留每个原冻结高度。5 个 LP 原格 `j=1235,1236,1237,1238,1241` 分别有 14、9、11、13、8 个叶子。全部 55 叶及冻结高度的逐格检查耗时 1,927 毫秒，索引并集计数耗时 3,816 毫秒。`Refined2310.lean` 与 `Refined2310Row38.lean` 构建分别耗时 27.778 和 32.473 秒。`Refined2310Row38.count` 证明总计 182 格，即 140 轮格和 42 平方格。另 171 格都有阻止 `wideTest_wheel` 单独付款的有理内点见证，完整列表在 `refined_2310.tsv`。在其中 82 个见证点，缩短宽度 `x=2(1−δ)exp((1/2−τt)L)` 的向上整数宽至少为轮周期 2310。其余 89 个见证点令 `b=ceil(x)`，用有理 Taylor 包络确认该整数，再验证 `(U−t)τ L cap2310(b) > e.height*x`。包含该点的子矩形仍须核验这一整数宽，且其预算下界不会提高，故沿两轴继续细分也无法通过这一检查。模 210 的同宽最大计数至少与模 2310 相等。

原有 7 个短商层积分格和 45 个跨度格全部有后一种见证。例中 `j=1304` 取 `L=16005/128,t=38707/40960,b=9`，费用与高度之比严格大于 1，向下保留九位为 1.000906350。`j=1167` 取 `L=255/2,t=8321/9600,b=1433`，该比值向下保留九位为 1.144533571。这些是现有分段检查器的障碍，原 S8 的层积分和较大轮仍提供单独的付款路径。

## L7 的有向取整与交接

对每个闭的 `1/32` 窗格 `[l,r]`，用 256 位 Arb 唯一确定 `floor(exp(l/2))`、`top=ceil(exp(τ b r))` 和保守的标记素数区间 `[ceil(exp(τ a r)), ceil(exp(τ b l)))`。筛到严格端点 `top`。H23 的商筛递推使用 104 个容量 `2^k`、定点精度 `10^12`；除法向下取整，下界扣除子窗上界时再扣一单位。对一个标记素数，以 `floor(10^6 log p)/10^6` 下估其对数，以 `1/4096` 网格下估其指数，权乘 `10^6` 后向下取整。每个 `p` 按同一真实窗口的可用容量扣取，整数除以 `p` 后向下取整再求和。

`cost_hybrid_cells.tsv` 记录 800 格的筛顶、标记范围、容量与两项精确有理净裕，`cost_hybrid.tsv` 给七行最小裕量乘 `10^9` 后的下整。最高行根、标记两项分别至少有 0.001824997、0.004686462。这里已完成外部整数及球算术验证。Lean 还需把 H23 的容量宽度与素数覆盖上限扩至数据使用范围，并接到 `HybridCellBound`。

`cost_hybrid_prefixes.tsv` 给 853 个转移，覆盖 787 个几何端点。每个容量项的上下端各占 48 位，容量 `k` 的数字从 `96*k` 位起，低 48 位存下界。文件名 `FutureHybridPrefixNN.lean` 与上表对应，单个文件至多处理 1,024 个素数；各自证明从给定输入向量到输出向量的递推，最后串接。随后依照 `cost_hybrid_jobs.tsv` 各建 `FutureHybridNNRoot.lean` 和 `FutureHybridNNMarked.lean`，分别证明 `∀ j, HybridCellBound (row1-32) j .root` 和标记版本；A–D 按行拥有这些文件。

在任务根以 PowerShell 运行下列命令。成本模型和覆盖快照分别重算，后者读取当前实际成功的编译记录。

```powershell
$pyH25 = 'D:\UGit\AI4S\.venv\Scripts\python.exe'
$srcH25 = 'lean\LegendreP2\Proofs\H25'
& $pyH25 -X utf8 -B "$srcH25\cost_rows.py"
& $pyH25 -X utf8 -B "$srcH25\cost_hybrid.py" --prefixes
& $pyH25 -X utf8 -B "$srcH25\cost_jobs.py"
& $pyH25 -X utf8 -B "$srcH25\cost_audit.py"
& $pyH25 -X utf8 -B "$srcH25\cost_builds.py"
& $pyH25 -X utf8 -B "$srcH25\cost_kernel.py"
& $pyH25 -X utf8 -B "$srcH25\cost_original_wheel.py" --verify-blocks --verify-tier
& $pyH25 -X utf8 -B "$srcH25\cost_lp_witness.py"
& $pyH25 -X utf8 -B "$srcH25\refined_2310.py"
```

`cost_audit.py` 从 Lean 中的十六进制常量独立解出 31 个素数前缀，逐项复核 15,872 个容量状态。它以有理 Taylor 多项式逐张复核整窗 577 个轮格、493 个平方格，以及分窗 908 个轮格、806 个平方格的 4,958 个叶子，并检查派工表全部 23,061 个有效索引各出现一次。
