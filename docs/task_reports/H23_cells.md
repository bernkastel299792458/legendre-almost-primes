# H23 · S9 全标签正栏逐格证书

## 1　结论

已从 R31 到 R20 逐行完成全部 12 行，覆盖 `50 ≤ logX n ≤ 105`。24 个原始栏、1,760 个双栏细格均得到无前件 Lean 证明，按列计共 3,520 个命题。原表行号减一得到 Lean 的 `TagIndex`。
生成器将细格归入 223 个闭段。每个闭段内的标记桶互不相交，累计使用 8,177 个桶。每行均输出逐格合取与整行合取。
检查器使用 G23 的商窗分裂、G16 的 F2a/F2b 和有向舍入的整数递推。证明无 RH、GRH 或 Dusart56 输入。
12 行的首次成功构建命令累计 2,114.475 秒，共用前缀构建 565.497 秒。36 个公开定理的公理审计全部通过，独立内核 con-ron 单线程重放 307.473 秒，接受全部 44,422 条声明。

## 2　依据

### 方法选择与收费

先用 Python 检查 G23 第 19 行的精确小轮、三阶中层和二阶上界扣尾。在 R31、R30、R29 各自最左的 1/32 格，所搜参数中最好的浮点根价依次为 2.53165766、2.54809747、2.56226956，冻结价分别为 2.60180925、2.60069515、2.59918096。此试算只排除了被搜索的选择。参数和其余九行的结果见 [独立读回](receipt_audit.log) 与 [复算脚本](audit_receipts.py)。

对每一实际窗置 `H=(1−δ)2n`。令 `M(P,d)` 为窗内被 `d` 整除且商不被 `P` 中素数整除的梯形质量。G23 给出的恒等式为

```text
M(p::P,d) = M(P,d) − M(P,d*p).
```

其中 `p` 是尚未入筛的素数，允许 `p ∣ d`。设 `B=10^12`。一张表的第 `k` 项包住所有满足 `2^k d ≤ 32H` 的 `B*d/H*M(P,d)`，共用 85 项。令 `R=32/2^k`。在空筛处，F2a 给主项 `H/d`，F2b 给误差 `≤ min(1,d/(8δn))`。由于本批各行 `δ=11/50 ≥ 1/5`，有 `(1−δ)/(4δ) ≤ 1`。初始绝对收费可取 `1+min(⌊B*R⌋,⌊B*R²⌋)`。初始下端与零取最大。

加入素数 `p` 时取 `s=⌈log₂ p⌉`。当 `s≤k` 时，原上界和下界分别由父窗及容量 `k−s` 的子窗相减。全部整数更新如下，减法是自然数的截断减法。表在严格上端点处分块，因此同一轮前缀演算为所有行和所有标记商服务。

```text
lower'[k] = lower[k] − (upper[k−s] / p + 1)
upper'[k] = upper[k] − lower[k−s] / p
k < s 时取 [0, upper[k]]
```

此处的除法向下取整。取 `d=1` 给根窗，标记栏在每个闭整数桶中取 `d=p`，按该桶最大素数认证容量。若某个 `p²` 整除窗中整数，商中剩下的 `p` 仍须经过同一张筛表。用严格上端点的全部实际素数筛到整数 `top ≥ Z`，得到原筛的下界。此法在本批 12 行的有理试算全部够价，因此没有引入 Rosser 表的额外报价前件。

内核先用 F8 的 `blockPrime_correct` 核验 256 个长度为 256 的素数块。两种递推执行器在同一个 16 素数样本上都通过：Lake 记录数组版 Lean 模块耗时 17 秒，按两个错位列表顺序读取的版本耗时 5.4 秒。`fold_sieveStep_of_list` 证明它们给出相同的数组。交付保留首个前缀模块的原数组验证，其余 11 个前缀模块使用列表版。12 个模块共扫描 5,407 个素数，墙钟时间合计 565.497 秒，可供所有行复用。[前缀规则](lean/LegendreP2/Proofs/H23/Prefix.lean) · [等价执行器](lean/LegendreP2/Proofs/H23/ListScan.lean) · [计时原文](logs/timings.tsv)

### 几何与逐格装配

每个粗段录入 `lo,hi,top,nMin`，其中 `expPoint` 验证 `Z ≤ top`、`nMin ≤ n`。每个标记桶录入整数首末端、归一素数对数下界 `t`、权下界 `w`、容量下标 `k` 和定点密度 `den`。桶价为

```text
w * den/10^12 * (Σ_{first≤p≤last, p prime} ⌊10^9/p⌋)/10^9.
```

对闭桶的两个整数端点，内核分别证明 `z ≤ first`、`last < Z` 以及桶内每个实际素数的权至少为 `w`。有序且不交的桶逐个加回同一窗。根取骨架的 `W=U−V`。两栏均用正数 `τ·lo ≤ τ·logX n` 归一化。每个原细格的左右闭端点另行核对，最右端同样在验收范围内。完整定义见 [几何](lean/LegendreP2/Proofs/H23/Geometry.lean)、[素数表接口](lean/LegendreP2/Proofs/H23/PrimeTable.lean)、[标记求和](lean/LegendreP2/Proofs/H23/Buckets.lean) 与 [逐格检查器](lean/LegendreP2/Proofs/H23/Checker.lean)。

通用入口的完整 Lean 陈述如下。命名空间为 `LegendreP2.Proofs.H23`，打开 `LegendreP2.Skeleton` 和 `LegendreP2.Proofs.G23`。`cell_bounds` 的三个证书前件分别核对严格素数前缀、行的实际有理数据和原细格的覆盖。

```lean
theorem prefix_sound {t : ℕ} {v : Array SieveEntry} (h : PrefixChecked t v) :
    SieveValid t v

theorem sieve_lower {top : ℕ} {v : Array SieveEntry} (hv : SieveValid top v)
    (n d k : ℕ) (δ Z : ℝ) (hn : 0 < n) (hd : 0 < d) (hδ : 1/5 ≤ δ ∧ δ ≤ 1/2)
    (hk : k < 85) (hcap : (2:ℝ)^k * d ≤ ((1-δ)*(2*n))*32) (hZ : Z ≤ (top:ℝ)) :
    ((1-δ)*(2*n)/(d:ℝ)) * (((v[k]!).lo:ℝ)/1000000000000) ≤
      weightedTotal n δ (divisorTarget d Z)

theorem cell_bounds (i : TagIndex) (j : Fin (cellCount i)) (c : CellReceipt)
    (v : Array SieveEntry) (prec : ℕ) (hv : SieveValid c.slab.top v)
    (h : c.Check i v prec) (hcov : c.slab.CoversCell i j) :
    RootCellBound i j ∧ MarkedCellBound i j

theorem columns_of_cell_bounds (i : TagIndex)
    (h : ∀ j, RootCellBound i j ∧ MarkedCellBound i j) : RootColumn i ∧ MarkedColumn i
```

在具体格上，驱动代码是 `cell_bounds i j c v prec (prefix_sound prefix) checked covered`。`prefix` 来自共用的整型前缀证书，`checked` 用 `decide +kernel` 核验本段数据，`covered` 来自对原细格两个端点的有理比较。发布的行定理已经填入全部三项。

### 行入口与成本

每个 `rowN_cells` 对任意原格给出两栏合取，`rowN_columns` 对原行的所有合法整数窗给出两栏合取。各行定理均在同名 `RowN.lean` 模块中，签名如下。

```lean
theorem row31_cells (j : Fin (cellCount 30)) : RootCellBound 30 j ∧ MarkedCellBound 30 j
theorem row31_columns : RootColumn 30 ∧ MarkedColumn 30
theorem row30_cells (j : Fin (cellCount 29)) : RootCellBound 29 j ∧ MarkedCellBound 29 j
theorem row30_columns : RootColumn 29 ∧ MarkedColumn 29
theorem row29_cells (j : Fin (cellCount 28)) : RootCellBound 28 j ∧ MarkedCellBound 28 j
theorem row29_columns : RootColumn 28 ∧ MarkedColumn 28
theorem row28_cells (j : Fin (cellCount 27)) : RootCellBound 27 j ∧ MarkedCellBound 27 j
theorem row28_columns : RootColumn 27 ∧ MarkedColumn 27
theorem row27_cells (j : Fin (cellCount 26)) : RootCellBound 26 j ∧ MarkedCellBound 26 j
theorem row27_columns : RootColumn 26 ∧ MarkedColumn 26
theorem row26_cells (j : Fin (cellCount 25)) : RootCellBound 25 j ∧ MarkedCellBound 25 j
theorem row26_columns : RootColumn 25 ∧ MarkedColumn 25
theorem row25_cells (j : Fin (cellCount 24)) : RootCellBound 24 j ∧ MarkedCellBound 24 j
theorem row25_columns : RootColumn 24 ∧ MarkedColumn 24
theorem row24_cells (j : Fin (cellCount 23)) : RootCellBound 23 j ∧ MarkedCellBound 23 j
theorem row24_columns : RootColumn 23 ∧ MarkedColumn 23
theorem row23_cells (j : Fin (cellCount 22)) : RootCellBound 22 j ∧ MarkedCellBound 22 j
theorem row23_columns : RootColumn 22 ∧ MarkedColumn 22
theorem row22_cells (j : Fin (cellCount 21)) : RootCellBound 21 j ∧ MarkedCellBound 21 j
theorem row22_columns : RootColumn 21 ∧ MarkedColumn 21
theorem row21_cells (j : Fin (cellCount 20)) : RootCellBound 20 j ∧ MarkedCellBound 20 j
theorem row21_columns : RootColumn 20 ∧ MarkedColumn 20
theorem row20_cells (j : Fin (cellCount 19)) : RootCellBound 19 j ∧ MarkedCellBound 19 j
theorem row20_columns : RootColumn 19 ∧ MarkedColumn 19

theorem high_columns (i : TagIndex) (hi : 19 ≤ i.val) :
    RootColumn i ∧ MarkedColumn i
```

汇总入口在 [High.lean](lean/LegendreP2/Proofs/H23/High.lean)。对 G23 的高行分支，`(high_columns i hi).1 n hn hc` 和 `(high_columns i hi).2 n hn hc` 直接给出两栏实窗不等式，适用于相应行内的任何细格。

两栏余量分别对全行取最小值后向下舍入，单位同原骨架冻结净价。行模块编译时间取本行各数据模块和整行模块的首次成功构建墙钟时间之和，可由 `costs.py` 从日志重建。该口径包含 Lake 启动时间，也包含 R31 构建时触发的 CellData 和 Checker 重编。跨行共享的 12 个素数前缀模块另计。

<!-- costs-begin -->
|行|原细格|合并格|标记桶|最高筛顶|素数前缀长度|根余量 ≥|标记余量 ≥|Python 秒|行模块编译秒|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|R31|160|41|2369|52998|5407|0.000014804|0.000000769|3.109|543.115|
|R30|192|42|2018|31572|3397|0.000026793|0.000006977|3.116|359.017|
|R29|192|36|1612|16957|1955|0.000019686|0.000010065|2.777|224.236|
|R28|160|22|720|14367|1683|0.000078134|0.000080723|1.402|98.782|
|R27|160|17|480|10794|1314|0.000015100|0.000007869|1.036|111.783|
|R26|128|14|272|7251|927|0.000075184|0.000004231|0.776|116.741|
|R25|128|12|240|4597|621|0.000091019|0.000049088|0.668|113.907|
|R24|128|13|226|2914|421|0.000180382|0.000065761|0.686|105.424|
|R23|128|8|110|2600|378|0.000225914|0.000048331|0.39|91.814|
|R22|128|6|58|2226|331|0.000144300|0.000016769|0.294|115.758|
|R21|128|6|44|1354|217|0.000599589|0.000010574|0.408|112.221|
|R20|128|6|28|921|157|0.000753991|0.000489748|0.406|121.677|
<!-- costs-end -->

### 复现与按行分工

工作目录为本任务根目录。编译器设置 `LEAN_NUM_THREADS=1`，并以跨进程文件锁串行执行 `lake --no-cache build LegendreP2.Proofs.H23.ModuleName`。全批次的构建顺序由 `build_rows.py` 控制，原始输出见 `logs/ModuleName.log`，墙钟时间见 [构建记录](logs/timings.tsv)。完整复现命令如下。

```powershell
$pyH23 = 'D:\UGit\AI4S\.venv\Scripts\python.exe'
& $pyH23 -B -X utf8 generate_primes.py
& $pyH23 -B -X utf8 generate_cells.py
& $pyH23 -B -X utf8 audit_receipts.py
& $pyH23 -B -X utf8 generate_lean.py
& $pyH23 -B -X utf8 build_rows.py
& $pyH23 -B -X utf8 make_audit.py
& $pyH23 -B -X utf8 build_one.py High
& $pyH23 -B -X utf8 build_one.py Audit
& $pyH23 -B -X utf8 build_one.py Audit --audit
& $pyH23 -B -X utf8 make_audit.py --check
& $pyH23 -B -X utf8 crosscheck.py
```

重建时由一名维护者先冻结 12 份 JSON 与公共前缀模块。各格按自己的 `top` 查共享前缀表，所有任务采用同一定点尺度和 85 个容量下标。其后可按四组分发。各工作区只运行 `generate_lean.py --row N`，先逐个编译本行的 `RowNPart*`，最后编译 `RowN`。

|并行任务|行号|独占文件名|
|---|---|---|
|A|31、27、23|`Row31*`、`Row27*`、`Row23*`|
|B|30、26、22|`Row30*`、`Row26*`、`Row22*`|
|C|29、25、21|`Row29*`、`Row25*`、`Row21*`|
|D|28、24、20|`Row28*`、`Row24*`、`Row20*`|

同一行还可以按已有的 `RowNPartXX` 分工，每个模块拥有独立的粗段和定理名。共用前缀只编译一次，审计入口由整编者生成。在 R20–R31 内试验新参数时，先用 `generate_cells.py --row N --out 路径` 单独输出。引入新筛顶时，整编者须更新冻结的 JSON 和公共前缀索引。向更低行扩展还需扩充行号范围并重新验价。

## 3　证据等级

* **严格（Lean 内核）**。R31–R20 全部 12 对整行栏及其 1,760 对细格结论已单线程逐模块构建，保留原始 G23 类型。汇总定理只要求 `19 ≤ i.val`。36 条公开定理均通过 `#print axioms` 检查，传递公理只见 `propext`、`Classical.choice`、`Quot.sound`。High、Audit 及单线程公理输出分别用时 50.821、59.683、33.510 秒。[公理输出原文](AXIOMS.txt) · [汇总构建](logs/High.log) · [审计构建](logs/Audit.log)
* **严格（有理数据复算）**。生成器和独立读回均验证 1,760 组细格的覆盖和两栏预算。复算包含每个实际素数、两端指数区间、整数舍入、容量测试和标签桶权。逐行的下包余量见 [每行数据](certificates/costs.csv)。
* **严格（独立内核）**。Audit 导出用时 28.892 秒，闭包为 285,883,875 字节，SHA-256 为 `b4b3a927a5d2b3fd1299a1993394f51a512bd0d00aefb1f7d17daf0c58a7f1f1`。脚本查到全部 36 个具名目标并核对所有公理。`con-ron --verified --jobs=1` 对同一导出完成 43,488/43,488 个类型检查，返回 `accepted 44422 declarations (--verified)`，退出码 0，墙钟 307.473 秒。[导出与独立内核回执](kernel_replay/Audit.log)
* **浮点**。选择原三阶容斥参数、比较备选方法和搜索合并格宽时的初筛。冻结后的预算全部重新用整数与有理数计算。

## 4　未完成与风险

H23 对应 L5 的逐格输出，行定理直接使用 G23 的 `RootColumn`、`MarkedColumn`。G23 已有 R19 的两栏和 R01–R06 的零标记栏。全局 L5 在本任务覆盖范围外仍需 R01–R06 的根栏及 R07–R18 的两栏，合计 1,640 个栏格。本次没有改动 Skeleton 或 G23 的源文件。

把检查器复用于其他表时，当前平滑初值要求 `1/5 ≤ δ ≤ 1/2`，素数表要求 `top ≤ 65536`。R17、R18 的 δ 满足此条件，但其预算未在本任务试算。对于更小的 δ，初值的平方误差要保留因子 `(1−δ)/(4δ)` 并重做数值验收。两栏的最小余量可以出现在不同粗段，R31 的标记栏尤其依赖有向舍入。
