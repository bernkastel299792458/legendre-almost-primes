# H25　S9 接合的逐格支付

## 1　结论

已把轮格、定宽 Selberg 平方、逐素数支付和整块 Fourier/Abel 支付接到同一冻结格的费用。逐素数定理量化每个实际整数窗口及其中每个符合半开截点的素数。

L7 的七个根栏及七个标记栏已经归约到 800 个闭区间上的两族下界。外部有向取整检查全部通过，Lean 中仍显传两族下界。L9 的行级定理显传该行尚未注册的原格。未使用 RH 或 GRH。

<!-- COUNTS START -->
**22 行共 23,061 个原格，Lean 已逐索引证明 5,464 格，其中 H25 新增 5,232 格，G25 已有 232 格。** 已付轮格 4,128、平方格 1,336。尚余轮格 4,712、平方格 12,885。全部原格已经付清的 L9 整行为 0 行。

第 38 行 [125,130] 已付 182/1,334，第 32 行 [105,108] 已付 199/1,266，第 19 行 [46,50] 已付 464/898。最高行另有 76 个轮格已归约到一张共享计数表。

194 个公开定理的公理审计通过。独立内核 con-ron 以单线程 verified 模式接受 49,490 条闭包声明。

<!-- COUNTS END -->

## 2　依据

行号沿用 G25 派工表的一基编号，Lean 取 `i = row1 − 1`。H25 核对了 G25 的 38 行、36,301 格，实作范围为第 38 行 [125,130] 向下至第 17 行起点 40，共 23,061 格。[逐行成本与拆分](lean/LegendreP2/Proofs/H25/COSTS_AND_SPLIT.md)

Python 先从 G25 的数值常量解码每行原选轮格、平方格和半径组合。按 G25 已成功的构建估算，短轮 61 格约 27 秒，模 210 的 155 格约 56 秒。36,301 格的整份 Abel 预算盘约 995 秒。缺少同类基准的相位和大轮逐平移核验记为 `NA`。例如最高行有 311 个原选轮格、1,023 个原选平方格、180 对半径。相应的模 6、模 210 和已有 Abel 运算估计各为 8.41、17.34、36.56 秒。每行实测另列于下表。[Python 逐行预估](lean/LegendreP2/Proofs/H25/cost_rows.tsv)

**轮格。** `PaymentTree.sound` 允许在实际的 `logX n` 或外素数的切点二分。纵向闭区间在中点相接，横向素数格为左闭右开。每个子格都沿用父格原高度。短窗和模 210 表用 G25 已证的正确性。另用 `wideTest_wheel` 按真实宽度的上整逐宽查表，模 2310 的所有平移均由 G24 的 `wheel2310Cap_sound` 支付。整数窗和素数格细分均不改 Abel 结点。

核对 L7、L9 的参数范围、端点、费用符号和下游使用处后，本次保留原骨架陈述。`hybridLowGrant` 与 `lowOuterReceipts` 的新增参数只在原参数列之前传入。交付时逐字比对两条原签名的参数尾部和结论，再用 Lean 检查赋值给骨架原类型。19 个 Skeleton 源文件、58 个 G25 源文件均与 G25 交付目录逐文件 SHA-256 相同。[逐文件散列](logs/input_integrity.json)

**平方格。** 支撑中的平方自由数、倒数 φ 和与有符号系数均取同一组半径。 `squareCell_paid` 以真实梯形窗的宽度、Gram 下界、一阶矩和剩余素数项给出 `singletonPaid`。 `squareAPI` 组装实际的 G07、G12–G16 叶子。工作区 G12 的 `JointSingleton.lean` 只检查名称，H25 在 `WheelSquareSingleton.lean` 补证了所需的互斥单素数式。 `Geometry.lean` 使用 G01 的指数部分和引理供应度数条件。闭包公理检查见任务根的原始输出。[平方检查器](lean/LegendreP2/Proofs/H25/WheelSquareCell.lean)　[Selberg 接口](lean/LegendreP2/Proofs/H25/WheelSquareAPI.lean)

**逐素数前缀。** 对 `d=q`，将 `divSiftMass n δ ps d` 乘以 `10^12 d/((1−δ)2n)`。空前缀用 G16 的实际剩余类质量与格点误差。每加入素数 p，用 G23 已证的等式把 d 的质量减去 dp 的质量。容量采用 `(17/16)^k`，素数位移 s 满足 `p·16^s ≤ 17^s`。下界减子窗上界并多扣一单位，上界减子窗下界。31 个素数、每素数 512 个容量共 15,872 项。同一前缀表跨行复用。 `prefixCharge` 从实际商的素因子筛条件推出原始外扣款上界，保留 q 整除商的情形。筛顶严格小于该行内端。 `prefix_rows.py` 给每个通过的原格选 p 和 k，`prefix_slabs.py` 允许不同实窗子段选不同的 p 和 k。固定这些参数后只需有理数和自然数运算。[递推与取整](lean/LegendreP2/Proofs/H25/Prefix.lean)　[实际扣款](lean/LegendreP2/Proofs/H25/PrefixCell.lean)

**整块支付。** `pointwiseBlockCheck_sound` 核对数据长度与 `stepsFit`，逐步支付再用 G22 拼为 `OuterBlock.Sound`。 `HardBlockBudget.sound` 对真实 `FourierBox` 调用 G17 的 Vaaler 界和 G20 的有限频率界，按零频与每个正频登记费用，再由 G22 支付整块的有符号振荡。使用者须给出同一实际余项的有符号比较、频率界和主项支付。G25 所有冻结块的振荡预算为零，L9 原文要求每个 `singletonPaid`，整块有符号界单独不足以给某个素数出具收据。 `rowNegative_of_receipt` 使用 G22 的 Abel 部分求和与整块相加，结论是实际的 `negativeTotal ≤ unitMass * cost`。[整块检查](lean/LegendreP2/Proofs/H25/PaymentBlock.lean)　[Abel 行装配](lean/LegendreP2/Proofs/H25/RowAssembly.lean)

若已知盒内绝对系数和之积至多为 `unitMass * P`，`rationalFourier_paid` 从三角不等式推出统一频率界，以 `P/(K+1)` 付零频，以 `2P·(1/(3k)+(1−k/(K+1))/(K+1))` 付第 k 个频率。G17 的权界和 `3 ≤ π` 在 Lean 中统一证明。给定盒与实际余项的对应后，每个频率的收费只需有理运算。此模块单线程编译 31.859 秒。[有理 Fourier 检查器](lean/LegendreP2/Proofs/H25/FourierPrice.lean)

**L7。** G23/H23 的正式索引为 31 个 all-tags 行，G25 的 hybrid 净价由另一张表提供。H25 的 `HybridCellBound` 直接使用实际 `weightedTotal` 及 `hybridPrices`，`hybridCover` 包含每个闭行的右端点。`hybridLowGrant` 加减两栏与 G25 已付坏平方价后，原骨架的参数及结论原序保留，用 `type_of%` 编译检查。外部整数筛使用 104 个容量，经有向取整得到的最大筛顶 854,097，超过 H23 现成库的 65,536，不能直接调用其逐行价格。最高行的根栏和标记栏净裕分别至少 0.001824997 和 0.004686462。[七行逐项数值](lean/LegendreP2/Proofs/H25/cost_hybrid.tsv)　[L7 接口](lean/LegendreP2/Proofs/H25/HybridColumns.lean)

`H23.cell_bounds` 从 `CellReceipt.Check`、`SieveValid`、`Slab.CoversCell` 推出 `G23.RootCellBound i j ∧ G23.MarkedCellBound i j`。G23 的 `rootQuote` 和 `markedQuote` 在 `.hybrid` 分支均为零。第 38 行 H25 的实际净价分别是 `258134492888216/10^14` 和 `25040160506834/10^14`。两栏可复用 `H23.slab_bounds` 和 `H23.normalize_price`，根栏另用 `H23.root_mass_eq`，标记栏可用 `H23.mark_bucket_sound` 与 `G23.marked_subsum_lower`。需将 `H23.buckets_lower` 的行参数从 `TagIndex` 推广到混合行。原 `CellReceipt.Check` 使用 `k < 85` 及桶端 `last+1 ≤ 65536`，而第 38 行用到 k=99 和 67,913 个前缀素数。[H23 格检查](../H23_cells/lean/LegendreP2/Proofs/H23/Checker.lean)　[H23 桶装配](../H23_cells/lean/LegendreP2/Proofs/H23/Buckets.lean)　[G25 净价](lean/LegendreP2/Proofs/G25/Positive.lean)

**L9。** `PaidIndex i j` 要求 `(packedRow i).codes[j]? = some c` 时，每个合法 n 都有 `singletonPaid (frozenRow i).band n (rowStep i c)`。原定义中外素数逐个取 `r.cut n e.lo ≤ q < r.cut n e.hi`，价格保持 `r.unitMass n * e.height / q`。每行的 `known.indices` 是有限集并，同一索引只计一次。`RowNN.receipt` 将 `PrimeEstimates` 及其有限补集的证明接回 `FrozenRowReceipt`。G25 的结点界和 Abel 收支随即适用于全部合法 n。`lowOuterReceipts` 增加已注册族与其补集后，直接赋予骨架原类型。[骨架接口](lean/LegendreP2/Proofs/H25/Join.lean)　[已付格注册](lean/LegendreP2/Proofs/H25/Registry.lean)

表中的“轮格”“平方格”按冻结收据里的原方法标签统计。前缀筛可直接为带平方标签的原格证明上述 `singletonPaid`，从而付款。这些行的统计不表示已经计算了原半径的 `PhaseCellJob`。直接注册某格也不能越过同一行的其他正高度。

**复现。** 在 H25 任务根的 PowerShell 中使用下列命令。`prefix_rows.py --check-bank` 会用精确有理数重新核对打包表。`cost_audit.py` 独立计算费用及原始索引分配。有关轮表和 LP 原始见证的复现命令另见成本说明。选定单行时可将行号传给 `generate_rows.py`。每次索引检查的标准输出、返回码和墙钟分别存于逐模块日志与 `logs/timings.tsv`。

```powershell
$pyH25 = 'D:\UGit\AI4S\.venv\Scripts\python.exe'
$srcH25 = 'lean\LegendreP2\Proofs\H25'
& $pyH25 -B -X utf8 "$srcH25\prefix_rows.py" --check-bank
& $pyH25 -B -X utf8 "$srcH25\payment_tree.py" --check --rows (38..32)
& $pyH25 -B -X utf8 "$srcH25\wheel_rows.py" --check (38..33)
& $pyH25 -B -X utf8 "$srcH25\prefix_slabs.py" --check --rows (38..36)
& $pyH25 -B -X utf8 "$srcH25\cost_audit.py"
& $pyH25 -B -X utf8 "$srcH25\generate_rows.py" --check --join (38..17)
& $pyH25 -B -X utf8 "$srcH25\rebuild_h25.py"
& $pyH25 -B -X utf8 verify_h25.py --replay
& $pyH25 -B -X utf8 "$srcH25\cost_builds.py"
& $pyH25 -B -X utf8 "$srcH25\cost_kernel.py"
```

若只重放已导出的独立证明，可从任务根读取归档名，解压并核对散列，再在钉死的 Lean 环境运行同一核验器。

```powershell
$proofInfoH25 = Get-Content -Raw -Encoding utf8 logs/proof-archive.json | ConvertFrom-Json
$archiveH25 = (Resolve-Path (Join-Path logs $proofInfoH25.archive)).Path
& $pyH25 -B -X utf8 -m gzip -d $archiveH25
$streamH25 = $archiveH25.Substring(0, $archiveH25.Length - 3)
if ((Get-FileHash -LiteralPath $streamH25 -Algorithm SHA256).Hash -ne $proofInfoH25.uncompressed_sha256) { throw 'SHA-256 mismatch' }
Push-Location lean
try { lake --no-cache env con-ron --verified --jobs=1 $streamH25 } finally { Pop-Location }
```

重建脚本按 H25 导入拓扑排序，高行优先。它在原钉死的 Mathlib 环境中为同一源码创建临时的单目标 Lake 配置，运行 `lake build LegendreP2.Proofs.H25.<模块>`，将 `-j1` 传到 Lean。这避免了常规项目图因复制后的时间戳而重编 G25 的大表。开发过程还使用了 `lake --no-cache env lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o …` 对同一模块逐次检验。两种入口共用排他编译锁。

<!-- EVIDENCE START -->
### 每行真实付款及实测

分子为冻结索引并集内的真实逐素数定理，分母为原格总数。秒数包括导入、精化和内核检查。合并模块列计 `RowNN`。最后一列对各行所用的独立行模块去重相加，最高行在此加计模 2310 细分模块的 32.473 秒。共用支撑与前缀表的首次构建见后表。22 个 `RowNN` 的实测墙钟合计 1,251.788 秒，最短 33.277 秒，最长 110.185 秒。Lean profiler 的累计内核类型检查为 452.150 秒，导入为 358.700 秒。计入各自的独立行证书模块后，最后一列合计 2,041.881 秒。[逐类成本](lean/LegendreP2/Proofs/H25/cost_builds.tsv)　[内核与逐命令计时](lean/LegendreP2/Proofs/H25/cost_kernel.tsv)

|行|闭区间 L|轮格已付/总数|平方格已付/总数|原格已付/总数|剩余|合并模块秒|本行模块合计秒|
|---:|---|---:|---:|---:|---:|---:|---:|
|38|[125,130]|140/311|42/1023|182/1334|1152|40.901|184.242|
|37|[122,125]|134/327|41/1000|175/1327|1152|33.277|161.917|
|36|[118,122]|143/334|42/980|185/1314|1129|36.5|153.567|
|35|[114,118]|147/346|44/954|191/1300|1109|41.244|129.56|
|34|[112,114]|137/361|43/932|180/1293|1113|45.511|155.561|
|33|[108,112]|158/365|47/913|205/1278|1073|47.123|132.328|
|32|[105,108]|157/381|42/885|199/1266|1067|56.179|89.432|
|31|[100,105]|112/256|38/709|150/965|815|57.044|57.044|
|30|[94,100]|123/269|36/696|159/965|806|46.677|46.677|
|29|[88,94]|134/288|41/677|175/965|790|49.74|49.74|
|28|[83,88]|140/308|45/644|185/952|767|49.642|49.642|
|27|[78,83]|152/328|43/617|195/945|750|46.829|46.829|
|26|[74,78]|167/361|67/578|234/939|705|53.024|53.024|
|25|[70,74]|163/369|54/570|217/939|722|48.612|48.612|
|24|[66,70]|174/391|52/548|226/939|713|43.032|43.032|
|23|[62,66]|191/417|54/510|245/927|682|40.916|40.916|
|22|[58,62]|205/444|69/470|274/914|640|53.416|53.416|
|21|[54,58]|253/506|72/408|325/914|589|62.884|62.884|
|20|[50,54]|297/557|81/352|378/909|531|80.718|107.904|
|19|[46,50]|340/586|124/312|464/898|434|106.459|131.23|
|18|[43,46]|312/643|123/251|435/894|459|101.875|134.139|
|17|[40,43]|349/692|136/192|485/884|399|110.185|110.185|

### 编译与独立内核

Lean 原始公理查询共 194 个，耗时 34.838 秒。原始 binders 和结论与 Skeleton 的 L7、L9 对应文本逐字一致，Lean 也以匿名 example 检查了原类型。按名字解析导出文件，找到全部 194 个 theorem。导出 328,576,975 字节，SHA-256 为 `1d9f17310c1d0e6474f924e5175e8baaf1661d9e108407bcf34ba5d713a424ff`。导出耗时 40.050 秒，con-ron 重放耗时 1930.152 秒。同一导出流的 gzip 文件为 64,469,559 字节，解压后 SHA-256 已复核。[证明流压缩包](logs/H25-1d9f17310c1d.ndjson.gz)　[公理原文](AXIOMS.txt)　[独立核记录](logs/replay.json)　[原始输出](logs/con-ron.log)

|模块|最终源码的一次成功构建（秒）|
|---|---:|
|CheckedRows|42.781|
|FourierPrice|31.859|
|Geometry|30.907|
|HybridColumns|37.915|
|Join|38.702|
|LPJoined38|37.056|
|LPWidths|34.639|
|LPWidthsRow38|40.325|
|LargeWheel|45.529|
|Payment|37.091|
|PaymentAudit|34.436|
|PaymentBlock|41.869|
|PaymentRow32|33.253|
|PaymentRow33|38.746|
|PaymentRow34|38.960|
|PaymentRow35|37.430|
|PaymentRow36|39.621|
|PaymentRow37|41.222|
|PaymentRow38|30.929|
|Prefix|48.690|
|PrefixBank|114.901|
|PrefixCell|47.595|
|PrefixSlabBatch|30.501|
|PrefixSlabRow36|27.637|
|PrefixSlabRow37|34.496|
|PrefixSlabRow38|37.875|
|PrefixSlabs|31.228|
|PrioritySquare|31.144|
|Refined2310|27.778|
|Refined2310Row38|32.473|
|RefinedLP38|37.978|
|Registry|31.628|
|Row17|110.185|
|Row18|101.875|
|Row19|106.459|
|Row20|80.718|
|Row21|62.884|
|Row22|53.416|
|Row23|40.916|
|Row24|43.032|
|Row25|48.612|
|Row26|53.024|
|Row27|46.829|
|Row28|49.642|
|Row29|49.740|
|Row30|46.677|
|Row31|57.044|
|Row32|56.179|
|Row33|47.123|
|Row34|45.511|
|Row35|41.244|
|Row36|36.500|
|Row37|33.277|
|Row38|40.901|
|RowAssembly|35.275|
|WheelRow33|46.459|
|WheelRow34|71.090|
|WheelRow35|50.886|
|WheelRow36|49.809|
|WheelRow37|52.922|
|WheelRow38|42.064|
|WheelSquare18A|56.430|
|WheelSquare19A|56.297|
|WheelSquare19B|77.955|
|WheelSquare20A|155.135|
|WheelSquareAPI|37.208|
|WheelSquareBucket1400Block000|34.105|
|WheelSquareBucket1400Block001|72.816|
|WheelSquareBucket1400Weights|58.826|
|WheelSquareBucket1600Weights|72.883|
|WheelSquareBucketData1400|31.525|
|WheelSquareBucketData1600|31.404|
|WheelSquareBuckets|28.345|
|WheelSquareCell|34.818|
|WheelSquareChunks|35.648|
|WheelSquareFrozen|32.973|
|WheelSquareMerged|27.535|
|WheelSquarePhaseSlabs|27.714|
|WheelSquareReuse|28.393|
|WheelSquareRow18|32.264|
|WheelSquareRow19|24.771|
|WheelSquareRow20|27.186|
|WheelSquareScaled|22.458|
|WheelSquareSignedRow36|28.859|
|WheelSquareSignedRow38|29.028|
|WheelSquareSingleton|32.977|
|WheelSquareSupport|36.427|
|WheelSquareWeight|28.531|
|WorkOrders|30.875|
|Audit（含全部公理查询）|34.838|

### 全部公开定理的完整 Lean 陈述

命题的全部前件均保留在下列 binders 中。具体行的 `paid` 只要求索引在该行已经认证的有限集中。整行的 `receipt`、`checkedLowOuterReceipts` 和 `hybridLowGrant` 仍有研究前件，见第 4 节。

#### `LegendreP2.Proofs.H25.checkedLowOuterReceipts`

命名空间 `LegendreP2.Proofs.H25`。[CheckedRows.lean 第 56 行](lean/LegendreP2/Proofs/H25/CheckedRows.lean#L56)

```lean
theorem checkedLowOuterReceipts
    (rest : ∀ i j, j < (packedRow i).codes.length → j ∉ (checkedRows i).indices → PaidIndex i j) :
    type_of% LegendreP2.Skeleton.lowOuterReceipts
```

#### `LegendreP2.Proofs.H25.rationalFourier_paid`

命名空间 `LegendreP2.Proofs.H25`。[FourierPrice.lean 第 54 行](lean/LegendreP2/Proofs/H25/FourierPrice.lean#L54)

```lean
theorem rationalFourier_paid (r : BandRow) (n : ℕ) (o : OuterBlock) (model : OuterKernel)
    (K : ℕ) (P : ℚ) (hP : 0 ≤ P) (ok : (rationalFourierBudget K P).check model o = true)
    (box : FourierBox) (a b : ℕ → ℂ) (X W θ : ℝ) (hW : 0 ≤ W)
    (coeff : (∑ u ∈ box.left, ‖a u‖)*(∑ v ∈ box.right, ‖b v‖) ≤ r.unitMass n * (P:ℝ))
    (signed : (∑ q ∈ (LegendreInputs.primesLT (r.cut n o.hi)).filter
      (fun q : ℕ => r.cut n o.lo ≤ (q:ℝ)), model.remainderAt r n q) ≤
      ‖sawSum box.left box.right a b X θ - sawSum box.left box.right a b (X+W) θ‖)
    (base : 1 < (r.kernel n).D) (mass : 0 ≤ r.unitMass n)
    (fine : ∀ e ∈ o.steps, model.paysStep r n e) : o.Sound r n
```

#### `LegendreP2.Proofs.H25.verifiedDegree`

命名空间 `LegendreP2.Proofs.H25`。[Geometry.lean 第 9 行](lean/LegendreP2/Proofs/H25/Geometry.lean#L9)

```lean
theorem verifiedDegree (r : BandRow) (terms : ℕ) (h : r.DegreeTest terms) : r.DegreeOK
```

#### `LegendreP2.Proofs.H25.hybridCover`

命名空间 `LegendreP2.Proofs.H25`。[HybridColumns.lean 第 28 行](lean/LegendreP2/Proofs/H25/HybridColumns.lean#L28)

```lean
theorem hybridCover (i : Fin 7) (n : ℕ) (hc : (hybridRow i).band.Contains (logX n)) :
    ∃ j : Fin (hybridCount i), HybridWindow i j n
```

#### `LegendreP2.Proofs.H25.hybridLowGrant`

命名空间 `LegendreP2.Proofs.H25`。[HybridColumns.lean 第 57 行](lean/LegendreP2/Proofs/H25/HybridColumns.lean#L57)

```lean
theorem hybridLowGrant
    (root : ∀ i j, HybridCellBound i j .root)
    (marked : ∀ i j, HybridCellBound i j .marked)
    (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI)
    (smooth : type_of% lattice_smooth) (s : LowRow) (hs : s ∈ lowRows)
    (hf : s.method = .hybrid) (n : ℕ) (hn : 1 ≤ n) (hc : s.band.Contains (logX n)) :
    s.band.unitMass n * s.band.grant ≤
      positiveTotal n s.band.delta (s.band.kernel n) - badTotal n s.band.delta (s.band.kernel n)
```

#### `LegendreP2.Proofs.H25.lowOuterReceipts`

命名空间 `LegendreP2.Proofs.H25`。[Join.lean 第 9 行](lean/LegendreP2/Proofs/H25/Join.lean#L9)

```lean
theorem lowOuterReceipts (registered : Fin 38 → ℕ → Prop)
    (closed : ∀ i j, registered i j → PaidIndex i j)
    (rest : ∀ i j, j < (packedRow i).codes.length → ¬ registered i j → PaidIndex i j)
    (pe : LegendreInputs.PrimeEstimates) (sq : SelbergAPI)
    (wheel : type_of% wheelCap_sound) (s : LowRow) (hs : s ∈ lowRows) :
    ∃ p : NegativeReceipt, p.check s.band = true ∧
      ∀ n : ℕ, 1 ≤ n → s.band.Contains (logX n) →
        p.Knots s.band n ∧ ∀ b ∈ p.blocks,
          (b.method = .wheel ∨ b.method = .phaseSquare) ∧ b.oscillation = 0 ∧
          stepsFit b.lo b.steps b.hi = true ∧ ∀ e ∈ b.steps, singletonPaid s.band n e
```

#### `LegendreP2.Proofs.H25.wideTest_wheel`

命名空间 `LegendreP2.Proofs.H25`。[LargeWheel.lean 第 52 行](lean/LegendreP2/Proofs/H25/LargeWheel.lean#L52)

```lean
theorem wideTest_wheel (m : CertifiedWheel) {r : BandRow} {hi : ℚ} {e : AbelStep}
    (hhi : r.hi = some hi) (test : wideTest m r hi e = true) : WheelCountJob r e
```

#### `LegendreP2.Proofs.H25.largeAt_sound`

命名空间 `LegendreP2.Proofs.H25`。[LargeWheel.lean 第 127 行](lean/LegendreP2/Proofs/H25/LargeWheel.lean#L127)

```lean
theorem largeAt_sound (i : Fin 38) (j : ℕ) (ok : largeAt i j = true) :
    ∃ c, (packedRow i).codes[j]? = some c ∧ ∀ n : ℕ, 1 ≤ n →
      (frozenRow i).band.Contains (logX n) → singletonPaid (frozenRow i).band n (rowStep i c)
```

#### `LegendreP2.Proofs.H25.withLP38_count`

命名空间 `LegendreP2.Proofs.H25`。[LPJoined38.lean 第 14 行](lean/LegendreP2/Proofs/H25/LPJoined38.lean#L14)

```lean
theorem withLP38_count (counts : LPCounts lpTable38) : (withLP38 counts).indices.card = 258
```

#### `LegendreP2.Proofs.H25.receipt38_withLP`

命名空间 `LegendreP2.Proofs.H25`。[LPJoined38.lean 第 18 行](lean/LegendreP2/Proofs/H25/LPJoined38.lean#L18)

```lean
theorem receipt38_withLP (pe : LegendreInputs.PrimeEstimates) (counts : LPCounts lpTable38)
    (rest : ∀ j, j < (packedRow 37).codes.length → j ∉ (withLP38 counts).indices → PaidIndex 37 j) :
    FrozenRowReceipt 37
```

#### `LegendreP2.Proofs.H25.LPWidthJob.wheel`

命名空间 `LegendreP2.Proofs.H25`。[LPWidths.lean 第 60 行](lean/LegendreP2/Proofs/H25/LPWidths.lean#L60)

```lean
theorem LPWidthJob.wheel (w : LPWidthJob) {table : List (ℕ × ℕ)} (counts : LPCounts table)
    {r : BandRow} {hi : ℚ} {e : AbelStep} (hh : r.hi = some hi)
    (ok : w.check table r hi e = true) : WheelCountJob r e
```

#### `LegendreP2.Proofs.H25.LPWidthJob.paid`

命名空间 `LegendreP2.Proofs.H25`。[LPWidths.lean 第 120 行](lean/LegendreP2/Proofs/H25/LPWidths.lean#L120)

```lean
theorem LPWidthJob.paid (w : LPWidthJob) {table : List (ℕ × ℕ)} (counts : LPCounts table)
    (i : Fin 38) (ok : w.atIndex table i = true) : PaidIndex i w.index
```

#### `LegendreP2.Proofs.H25.lpWidths38Checked`

命名空间 `LegendreP2.Proofs.H25`。[LPWidthsRow38.lean 第 95 行](lean/LegendreP2/Proofs/H25/LPWidthsRow38.lean#L95)

```lean
theorem lpWidths38Checked : lpJobs38.all (fun w => w.atIndex lpTable38 37) = true
```

#### `LegendreP2.Proofs.H25.lpWidths38Paid`

命名空间 `LegendreP2.Proofs.H25`。[LPWidthsRow38.lean 第 98 行](lean/LegendreP2/Proofs/H25/LPWidthsRow38.lean#L98)

```lean
theorem lpWidths38Paid (counts : LPCounts lpTable38) (j : ℕ)
    (hj : j ∈ lpJobs38.map LPWidthJob.index) : PaidIndex 37 j
```

#### `LegendreP2.Proofs.H25.PaymentTree.sound`

命名空间 `LegendreP2.Proofs.H25`。[Payment.lean 第 31 行](lean/LegendreP2/Proofs/H25/Payment.lean#L31)

```lean
theorem PaymentTree.sound (t : PaymentTree) {r : BandRow} {b : ℚ} {e : AbelStep}
    (hb : r.hi = some b) (ok : t.check r b e = true) (n : ℕ) (hn : 1 ≤ n)
    (hc : r.Contains (logX n)) : singletonPaid r n e
```

#### `LegendreP2.Proofs.H25.indexedPayment_sound`

命名空间 `LegendreP2.Proofs.H25`。[Payment.lean 第 63 行](lean/LegendreP2/Proofs/H25/Payment.lean#L63)

```lean
theorem indexedPayment_sound (i : Fin 38) (j : ℕ) (t : PaymentTree)
    (ok : indexedPayment i j t = true) :
    ∃ c, (packedRow i).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow i).band.Contains (logX n) →
        singletonPaid (frozenRow i).band n (rowStep i c)
```

#### `LegendreP2.Proofs.H25.pointwiseBlockCheck_sound`

命名空间 `LegendreP2.Proofs.H25`。[PaymentBlock.lean 第 40 行](lean/LegendreP2/Proofs/H25/PaymentBlock.lean#L40)

```lean
theorem pointwiseBlockCheck_sound {r : BandRow} {b : ℚ} {o : OuterBlock}
    {ts : List PaymentTree} (hb : r.hi = some b) (ok : pointwiseBlockCheck r b o ts = true)
    (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n)) (base : 1 < (r.kernel n).D)
    (mass : 0 ≤ r.unitMass n) : o.Sound r n
```

#### `LegendreP2.Proofs.H25.indexedPayment_block_sound`

命名空间 `LegendreP2.Proofs.H25`。[PaymentBlock.lean 第 51 行](lean/LegendreP2/Proofs/H25/PaymentBlock.lean#L51)

```lean
theorem indexedPayment_block_sound (i : Fin 38) (j : ℕ) (t : PaymentTree)
    (ok : indexedPayment i j t = true) :
    ∃ c, (packedRow i).codes[j]? = some c ∧
      let r := (frozenRow i).band
      let o := blockOfCode r (packedRow i).grid c
      o ∈ (frozenReceipt i).blocks ∧
        ∀ n : ℕ, 1 ≤ n → r.Contains (logX n) → o.Sound r n
```

#### `LegendreP2.Proofs.H25.HardBlockBudget.sound`

命名空间 `LegendreP2.Proofs.H25`。[PaymentBlock.lean 第 114 行](lean/LegendreP2/Proofs/H25/PaymentBlock.lean#L114)

```lean
theorem HardBlockBudget.sound {r : BandRow} {n : ℕ} {o : OuterBlock} {model : OuterKernel}
    {p : HardBlockBudget} (ok : p.check model o = true) (w : HardBlockRealization r n o model p)
    (base : 1 < (r.kernel n).D) (mass : 0 ≤ r.unitMass n)
    (fine : ∀ e ∈ o.steps, model.paysStep r n e) : o.Sound r n
```

#### `LegendreP2.Proofs.H25.paymentChecked32`

命名空间 `LegendreP2.Proofs.H25`。[PaymentRow32.lean 第 24 行](lean/LegendreP2/Proofs/H25/PaymentRow32.lean#L24)

```lean
theorem paymentChecked32 :
    paymentTrees32.all (fun p => indexedPayment 31 p.1 p.2) = true
```

#### `LegendreP2.Proofs.H25.paymentPaid32`

命名空间 `LegendreP2.Proofs.H25`。[PaymentRow32.lean 第 28 行](lean/LegendreP2/Proofs/H25/PaymentRow32.lean#L28)

```lean
theorem paymentPaid32 (j : ℕ) (t : PaymentTree) (mem : (j,t) ∈ paymentTrees32) :
    ∃ c, (packedRow 31).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow 31).band.Contains (logX n) →
        singletonPaid (frozenRow 31).band n (rowStep 31 c)
```

#### `LegendreP2.Proofs.H25.paymentChecked33`

命名空间 `LegendreP2.Proofs.H25`。[PaymentRow33.lean 第 23 行](lean/LegendreP2/Proofs/H25/PaymentRow33.lean#L23)

```lean
theorem paymentChecked33 :
    paymentTrees33.all (fun p => indexedPayment 32 p.1 p.2) = true
```

#### `LegendreP2.Proofs.H25.paymentPaid33`

命名空间 `LegendreP2.Proofs.H25`。[PaymentRow33.lean 第 27 行](lean/LegendreP2/Proofs/H25/PaymentRow33.lean#L27)

```lean
theorem paymentPaid33 (j : ℕ) (t : PaymentTree) (mem : (j,t) ∈ paymentTrees33) :
    ∃ c, (packedRow 32).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow 32).band.Contains (logX n) →
        singletonPaid (frozenRow 32).band n (rowStep 32 c)
```

#### `LegendreP2.Proofs.H25.paymentChecked34`

命名空间 `LegendreP2.Proofs.H25`。[PaymentRow34.lean 第 23 行](lean/LegendreP2/Proofs/H25/PaymentRow34.lean#L23)

```lean
theorem paymentChecked34 :
    paymentTrees34.all (fun p => indexedPayment 33 p.1 p.2) = true
```

#### `LegendreP2.Proofs.H25.paymentPaid34`

命名空间 `LegendreP2.Proofs.H25`。[PaymentRow34.lean 第 27 行](lean/LegendreP2/Proofs/H25/PaymentRow34.lean#L27)

```lean
theorem paymentPaid34 (j : ℕ) (t : PaymentTree) (mem : (j,t) ∈ paymentTrees34) :
    ∃ c, (packedRow 33).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow 33).band.Contains (logX n) →
        singletonPaid (frozenRow 33).band n (rowStep 33 c)
```

#### `LegendreP2.Proofs.H25.paymentChecked35`

命名空间 `LegendreP2.Proofs.H25`。[PaymentRow35.lean 第 17 行](lean/LegendreP2/Proofs/H25/PaymentRow35.lean#L17)

```lean
theorem paymentChecked35 :
    paymentTrees35.all (fun p => indexedPayment 34 p.1 p.2) = true
```

#### `LegendreP2.Proofs.H25.paymentPaid35`

命名空间 `LegendreP2.Proofs.H25`。[PaymentRow35.lean 第 21 行](lean/LegendreP2/Proofs/H25/PaymentRow35.lean#L21)

```lean
theorem paymentPaid35 (j : ℕ) (t : PaymentTree) (mem : (j,t) ∈ paymentTrees35) :
    ∃ c, (packedRow 34).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow 34).band.Contains (logX n) →
        singletonPaid (frozenRow 34).band n (rowStep 34 c)
```

#### `LegendreP2.Proofs.H25.paymentChecked36`

命名空间 `LegendreP2.Proofs.H25`。[PaymentRow36.lean 第 25 行](lean/LegendreP2/Proofs/H25/PaymentRow36.lean#L25)

```lean
theorem paymentChecked36 :
    paymentTrees36.all (fun p => indexedPayment 35 p.1 p.2) = true
```

#### `LegendreP2.Proofs.H25.paymentPaid36`

命名空间 `LegendreP2.Proofs.H25`。[PaymentRow36.lean 第 29 行](lean/LegendreP2/Proofs/H25/PaymentRow36.lean#L29)

```lean
theorem paymentPaid36 (j : ℕ) (t : PaymentTree) (mem : (j,t) ∈ paymentTrees36) :
    ∃ c, (packedRow 35).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow 35).band.Contains (logX n) →
        singletonPaid (frozenRow 35).band n (rowStep 35 c)
```

#### `LegendreP2.Proofs.H25.paymentChecked37`

命名空间 `LegendreP2.Proofs.H25`。[PaymentRow37.lean 第 24 行](lean/LegendreP2/Proofs/H25/PaymentRow37.lean#L24)

```lean
theorem paymentChecked37 :
    paymentTrees37.all (fun p => indexedPayment 36 p.1 p.2) = true
```

#### `LegendreP2.Proofs.H25.paymentPaid37`

命名空间 `LegendreP2.Proofs.H25`。[PaymentRow37.lean 第 28 行](lean/LegendreP2/Proofs/H25/PaymentRow37.lean#L28)

```lean
theorem paymentPaid37 (j : ℕ) (t : PaymentTree) (mem : (j,t) ∈ paymentTrees37) :
    ∃ c, (packedRow 36).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow 36).band.Contains (logX n) →
        singletonPaid (frozenRow 36).band n (rowStep 36 c)
```

#### `LegendreP2.Proofs.H25.paymentChecked38`

命名空间 `LegendreP2.Proofs.H25`。[PaymentRow38.lean 第 19 行](lean/LegendreP2/Proofs/H25/PaymentRow38.lean#L19)

```lean
theorem paymentChecked38 :
    paymentTrees38.all (fun p => indexedPayment 37 p.1 p.2) = true
```

#### `LegendreP2.Proofs.H25.paymentPaid38`

命名空间 `LegendreP2.Proofs.H25`。[PaymentRow38.lean 第 23 行](lean/LegendreP2/Proofs/H25/PaymentRow38.lean#L23)

```lean
theorem paymentPaid38 (j : ℕ) (t : PaymentTree) (mem : (j,t) ∈ paymentTrees38) :
    ∃ c, (packedRow 37).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow 37).band.Contains (logX n) →
        singletonPaid (frozenRow 37).band n (rowStep 37 c)
```

#### `LegendreP2.Proofs.H25.Prefix.initial_bounds`

命名空间 `LegendreP2.Proofs.H25.Prefix`。[Prefix.lean 第 68 行](lean/LegendreP2/Proofs/H25/Prefix.lean#L68)

```lean
theorem initial_bounds : SieveBounds [] initialEntry
```

#### `LegendreP2.Proofs.H25.Prefix.step_bounds`

命名空间 `LegendreP2.Proofs.H25.Prefix`。[Prefix.lean 第 184 行](lean/LegendreP2/Proofs/H25/Prefix.lean#L184)

```lean
theorem step_bounds {ps : List ℕ} {v : Entries} (hv : SieveBounds ps v) (p s : ℕ) (hshift : p*16^s ≤ 17^s)
    (hp : p.Prime) (hc : ∀ q ∈ ps, Nat.Coprime q p) :
    SieveBounds (p::ps) (sieveEntryStep v p s)
```

#### `LegendreP2.Proofs.H25.Prefix.prefixMassUpper`

命名空间 `LegendreP2.Proofs.H25.Prefix`。[Prefix.lean 第 221 行](lean/LegendreP2/Proofs/H25/Prefix.lean#L221)

```lean
theorem prefixMassUpper (v : DensityTable)
    (n q k : ℕ) (δ : ℝ) (hn : 0 < n) (hq : 0 < q) (hd : 1/5 ≤ δ ∧ δ ≤ 1/2)
    (hk : k < 512) (cap : ((17/16):ℝ)^k*q ≤ ((1-δ)*(2*n))*32) :
    divSiftMass n δ v.primes q ≤ ((1-δ)*(2*n)/q)*((v.entries k).hi:ℝ)/sieveScale
```

#### `LegendreP2.Proofs.H25.prefixCell_paid`

命名空间 `LegendreP2.Proofs.H25`。[PrefixCell.lean 第 57 行](lean/LegendreP2/Proofs/H25/PrefixCell.lean#L57)

```lean
theorem prefixCell_paid (t : DensityTable) (k : ℕ) {r : BandRow} {hi : ℚ} {e : AbelStep}
    (hh : r.hi = some hi) (ok : prefixCellCheck t k r hi e = true) (n : ℕ)
    (hn : 1 ≤ n) (hc : r.Contains (logX n)) (hk : (r.kernel n).Valid)
    (domain : ∀ q, G25.InCell r n e q → (r.kernel n).z ≤ q ∧ (q:ℝ) < (r.kernel n).y) :
    singletonPaid r n e
```

#### `LegendreP2.Proofs.H25.prefixSlabsChecked36`

命名空间 `LegendreP2.Proofs.H25`。[PrefixSlabRow36.lean 第 44 行](lean/LegendreP2/Proofs/H25/PrefixSlabRow36.lean#L44)

```lean
theorem prefixSlabsChecked36 : prefixSlabs36.all
    (fun p => prefixSlabAt Prefix.lookupTable 35 p.1 p.2) = true
```

#### `LegendreP2.Proofs.H25.prefixSlabsPaid36`

命名空间 `LegendreP2.Proofs.H25`。[PrefixSlabRow36.lean 第 48 行](lean/LegendreP2/Proofs/H25/PrefixSlabRow36.lean#L48)

```lean
theorem prefixSlabsPaid36 (j : ℕ) (t : PrefixSlab) (hm : (j,t) ∈ prefixSlabs36) :
    ∃ c, (packedRow 35).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow 35).band.Contains (logX n) →
        singletonPaid (frozenRow 35).band n (rowStep 35 c)
```

#### `LegendreP2.Proofs.H25.prefixSlabsChecked37`

命名空间 `LegendreP2.Proofs.H25`。[PrefixSlabRow37.lean 第 34 行](lean/LegendreP2/Proofs/H25/PrefixSlabRow37.lean#L34)

```lean
theorem prefixSlabsChecked37 : prefixSlabs37.all
    (fun p => prefixSlabAt Prefix.lookupTable 36 p.1 p.2) = true
```

#### `LegendreP2.Proofs.H25.prefixSlabsPaid37`

命名空间 `LegendreP2.Proofs.H25`。[PrefixSlabRow37.lean 第 38 行](lean/LegendreP2/Proofs/H25/PrefixSlabRow37.lean#L38)

```lean
theorem prefixSlabsPaid37 (j : ℕ) (t : PrefixSlab) (hm : (j,t) ∈ prefixSlabs37) :
    ∃ c, (packedRow 36).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow 36).band.Contains (logX n) →
        singletonPaid (frozenRow 36).band n (rowStep 36 c)
```

#### `LegendreP2.Proofs.H25.prefixSlabsChecked38`

命名空间 `LegendreP2.Proofs.H25`。[PrefixSlabRow38.lean 第 48 行](lean/LegendreP2/Proofs/H25/PrefixSlabRow38.lean#L48)

```lean
theorem prefixSlabsChecked38 : prefixSlabs38.all
    (fun p => prefixSlabAt Prefix.lookupTable 37 p.1 p.2) = true
```

#### `LegendreP2.Proofs.H25.prefixSlabsPaid38`

命名空间 `LegendreP2.Proofs.H25`。[PrefixSlabRow38.lean 第 52 行](lean/LegendreP2/Proofs/H25/PrefixSlabRow38.lean#L52)

```lean
theorem prefixSlabsPaid38 (j : ℕ) (t : PrefixSlab) (hm : (j,t) ∈ prefixSlabs38) :
    ∃ c, (packedRow 37).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow 37).band.Contains (logX n) →
        singletonPaid (frozenRow 37).band n (rowStep 37 c)
```

#### `LegendreP2.Proofs.H25.PrefixSlab.sound`

命名空间 `LegendreP2.Proofs.H25`。[PrefixSlabs.lean 第 23 行](lean/LegendreP2/Proofs/H25/PrefixSlabs.lean#L23)

```lean
theorem PrefixSlab.sound (tables : ℕ → Prefix.DensityTable) (t : PrefixSlab)
    {r : BandRow} {b : ℚ} {e : AbelStep} (hb : r.hi = some b)
    (ok : t.check tables r b e = true) (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n))
    (hk : (r.kernel n).Valid) (domain : ∀ q, InCell r n e q →
      (r.kernel n).z ≤ q ∧ (q : ℝ) < (r.kernel n).y) : singletonPaid r n e
```

#### `LegendreP2.Proofs.H25.prefixSlabAt_sound`

命名空间 `LegendreP2.Proofs.H25`。[PrefixSlabs.lean 第 44 行](lean/LegendreP2/Proofs/H25/PrefixSlabs.lean#L44)

```lean
theorem prefixSlabAt_sound (tables : ℕ → Prefix.DensityTable) (i : Fin 38) (j : ℕ) (t : PrefixSlab)
    (ok : prefixSlabAt tables i j t = true) :
    ∃ c, (packedRow i).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow i).band.Contains (logX n) →
        singletonPaid (frozenRow i).band n (rowStep i c)
```

#### `LegendreP2.Proofs.H25.WideSplit.sound`

命名空间 `LegendreP2.Proofs.H25`。[Refined2310.lean 第 25 行](lean/LegendreP2/Proofs/H25/Refined2310.lean#L25)

```lean
theorem WideSplit.sound (t : WideSplit) {r : BandRow} {b : ℚ} {e : AbelStep}
    (hb : r.hi = some b) (ok : t.check r b e = true) (n : ℕ) (hn : 1 ≤ n)
    (hc : r.Contains (logX n)) : singletonPaid r n e
```

#### `LegendreP2.Proofs.H25.wideSplitAt_paid`

命名空间 `LegendreP2.Proofs.H25`。[Refined2310.lean 第 57 行](lean/LegendreP2/Proofs/H25/Refined2310.lean#L57)

```lean
theorem wideSplitAt_paid (i : Fin 38) (j : ℕ) (t : WideSplit)
    (ok : wideSplitAt i j t = true) : PaidIndex i j
```

#### `LegendreP2.Proofs.H25.Refined2310Row38.count`

命名空间 `LegendreP2.Proofs.H25.Refined2310Row38`。[Refined2310Row38.lean 第 29 行](lean/LegendreP2/Proofs/H25/Refined2310Row38.lean#L29)

```lean
theorem count : known.indices.card = 182
```

#### `LegendreP2.Proofs.H25.Refined2310Row38.paid`

命名空间 `LegendreP2.Proofs.H25.Refined2310Row38`。[Refined2310Row38.lean 第 31 行](lean/LegendreP2/Proofs/H25/Refined2310Row38.lean#L31)

```lean
theorem paid (j : ℕ) (hj : j ∈ known.indices) : PaidIndex 37 j
```

#### `LegendreP2.Proofs.H25.Refined2310Row38.receipt`

命名空间 `LegendreP2.Proofs.H25.Refined2310Row38`。[Refined2310Row38.lean 第 33 行](lean/LegendreP2/Proofs/H25/Refined2310Row38.lean#L33)

```lean
theorem receipt (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow 37).codes.length → j ∉ known.indices → PaidIndex 37 j) :
    FrozenRowReceipt 37
```

#### `LegendreP2.Proofs.H25.refined38_le_withLP`

命名空间 `LegendreP2.Proofs.H25`。[RefinedLP38.lean 第 11 行](lean/LegendreP2/Proofs/H25/RefinedLP38.lean#L11)

```lean
theorem refined38_le_withLP (counts : LPCounts lpTable38) :
    Refined2310Row38.known.indices ⊆ (withLP38 counts).indices
```

#### `LegendreP2.Proofs.H25.remainingLP38_count`

命名空间 `LegendreP2.Proofs.H25`。[RefinedLP38.lean 第 16 行](lean/LegendreP2/Proofs/H25/RefinedLP38.lean#L16)

```lean
theorem remainingLP38_count (counts : LPCounts lpTable38) :
    ((withLP38 counts).indices \ Refined2310Row38.known.indices).card = 76
```

#### `LegendreP2.Proofs.H25.prefixAt_paid`

命名空间 `LegendreP2.Proofs.H25`。[Registry.lean 第 44 行](lean/LegendreP2/Proofs/H25/Registry.lean#L44)

```lean
theorem prefixAt_paid (i : Fin 38) (v : ℕ × ℕ × ℕ) (ok : prefixAt i v = true) : PaidIndex i v.1
```

#### `LegendreP2.Proofs.H25.PaidBatch.receipt`

命名空间 `LegendreP2.Proofs.H25`。[Registry.lean 第 73 行](lean/LegendreP2/Proofs/H25/Registry.lean#L73)

```lean
theorem PaidBatch.receipt {i : Fin 38} (b : PaidBatch i) (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow i).codes.length → j ∉ b.indices → PaidIndex i j) :
    FrozenRowReceipt i
```

#### `LegendreP2.Proofs.H25.PaidBatch.completeReceipt`

命名空间 `LegendreP2.Proofs.H25`。[Registry.lean 第 83 行](lean/LegendreP2/Proofs/H25/Registry.lean#L83)

```lean
theorem PaidBatch.completeReceipt {i : Fin 38} (b : PaidBatch i)
    (pe : LegendreInputs.PrimeEstimates) (ok : b.completeCheck = true) : FrozenRowReceipt i
```

#### `LegendreP2.Proofs.H25.Row17.count`

命名空间 `LegendreP2.Proofs.H25.Row17`。[Row17.lean 第 505 行](lean/LegendreP2/Proofs/H25/Row17.lean#L505)

```lean
theorem count : known.indices.card = 485
```

#### `LegendreP2.Proofs.H25.Row17.paid`

命名空间 `LegendreP2.Proofs.H25.Row17`。[Row17.lean 第 507 行](lean/LegendreP2/Proofs/H25/Row17.lean#L507)

```lean
theorem paid (j : ℕ) (hj : j ∈ known.indices) : PaidIndex 16 j
```

#### `LegendreP2.Proofs.H25.Row17.receipt`

命名空间 `LegendreP2.Proofs.H25.Row17`。[Row17.lean 第 509 行](lean/LegendreP2/Proofs/H25/Row17.lean#L509)

```lean
theorem receipt (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow 16).codes.length → j ∉ known.indices → PaidIndex 16 j) :
    FrozenRowReceipt 16
```

#### `LegendreP2.Proofs.H25.Row18.count`

命名空间 `LegendreP2.Proofs.H25.Row18`。[Row18.lean 第 450 行](lean/LegendreP2/Proofs/H25/Row18.lean#L450)

```lean
theorem count : known.indices.card = 435
```

#### `LegendreP2.Proofs.H25.Row18.paid`

命名空间 `LegendreP2.Proofs.H25.Row18`。[Row18.lean 第 452 行](lean/LegendreP2/Proofs/H25/Row18.lean#L452)

```lean
theorem paid (j : ℕ) (hj : j ∈ known.indices) : PaidIndex 17 j
```

#### `LegendreP2.Proofs.H25.Row18.receipt`

命名空间 `LegendreP2.Proofs.H25.Row18`。[Row18.lean 第 454 行](lean/LegendreP2/Proofs/H25/Row18.lean#L454)

```lean
theorem receipt (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow 17).codes.length → j ∉ known.indices → PaidIndex 17 j) :
    FrozenRowReceipt 17
```

#### `LegendreP2.Proofs.H25.Row19.count`

命名空间 `LegendreP2.Proofs.H25.Row19`。[Row19.lean 第 323 行](lean/LegendreP2/Proofs/H25/Row19.lean#L323)

```lean
theorem count : known.indices.card = 464
```

#### `LegendreP2.Proofs.H25.Row19.paid`

命名空间 `LegendreP2.Proofs.H25.Row19`。[Row19.lean 第 325 行](lean/LegendreP2/Proofs/H25/Row19.lean#L325)

```lean
theorem paid (j : ℕ) (hj : j ∈ known.indices) : PaidIndex 18 j
```

#### `LegendreP2.Proofs.H25.Row19.receipt`

命名空间 `LegendreP2.Proofs.H25.Row19`。[Row19.lean 第 327 行](lean/LegendreP2/Proofs/H25/Row19.lean#L327)

```lean
theorem receipt (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow 18).codes.length → j ∉ known.indices → PaidIndex 18 j) :
    FrozenRowReceipt 18
```

#### `LegendreP2.Proofs.H25.Row20.count`

命名空间 `LegendreP2.Proofs.H25.Row20`。[Row20.lean 第 405 行](lean/LegendreP2/Proofs/H25/Row20.lean#L405)

```lean
theorem count : known.indices.card = 378
```

#### `LegendreP2.Proofs.H25.Row20.paid`

命名空间 `LegendreP2.Proofs.H25.Row20`。[Row20.lean 第 407 行](lean/LegendreP2/Proofs/H25/Row20.lean#L407)

```lean
theorem paid (j : ℕ) (hj : j ∈ known.indices) : PaidIndex 19 j
```

#### `LegendreP2.Proofs.H25.Row20.receipt`

命名空间 `LegendreP2.Proofs.H25.Row20`。[Row20.lean 第 409 行](lean/LegendreP2/Proofs/H25/Row20.lean#L409)

```lean
theorem receipt (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow 19).codes.length → j ∉ known.indices → PaidIndex 19 j) :
    FrozenRowReceipt 19
```

#### `LegendreP2.Proofs.H25.Row21.count`

命名空间 `LegendreP2.Proofs.H25.Row21`。[Row21.lean 第 349 行](lean/LegendreP2/Proofs/H25/Row21.lean#L349)

```lean
theorem count : known.indices.card = 325
```

#### `LegendreP2.Proofs.H25.Row21.paid`

命名空间 `LegendreP2.Proofs.H25.Row21`。[Row21.lean 第 351 行](lean/LegendreP2/Proofs/H25/Row21.lean#L351)

```lean
theorem paid (j : ℕ) (hj : j ∈ known.indices) : PaidIndex 20 j
```

#### `LegendreP2.Proofs.H25.Row21.receipt`

命名空间 `LegendreP2.Proofs.H25.Row21`。[Row21.lean 第 353 行](lean/LegendreP2/Proofs/H25/Row21.lean#L353)

```lean
theorem receipt (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow 20).codes.length → j ∉ known.indices → PaidIndex 20 j) :
    FrozenRowReceipt 20
```

#### `LegendreP2.Proofs.H25.Row22.count`

命名空间 `LegendreP2.Proofs.H25.Row22`。[Row22.lean 第 296 行](lean/LegendreP2/Proofs/H25/Row22.lean#L296)

```lean
theorem count : known.indices.card = 274
```

#### `LegendreP2.Proofs.H25.Row22.paid`

命名空间 `LegendreP2.Proofs.H25.Row22`。[Row22.lean 第 298 行](lean/LegendreP2/Proofs/H25/Row22.lean#L298)

```lean
theorem paid (j : ℕ) (hj : j ∈ known.indices) : PaidIndex 21 j
```

#### `LegendreP2.Proofs.H25.Row22.receipt`

命名空间 `LegendreP2.Proofs.H25.Row22`。[Row22.lean 第 300 行](lean/LegendreP2/Proofs/H25/Row22.lean#L300)

```lean
theorem receipt (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow 21).codes.length → j ∉ known.indices → PaidIndex 21 j) :
    FrozenRowReceipt 21
```

#### `LegendreP2.Proofs.H25.Row23.count`

命名空间 `LegendreP2.Proofs.H25.Row23`。[Row23.lean 第 266 行](lean/LegendreP2/Proofs/H25/Row23.lean#L266)

```lean
theorem count : known.indices.card = 245
```

#### `LegendreP2.Proofs.H25.Row23.paid`

命名空间 `LegendreP2.Proofs.H25.Row23`。[Row23.lean 第 268 行](lean/LegendreP2/Proofs/H25/Row23.lean#L268)

```lean
theorem paid (j : ℕ) (hj : j ∈ known.indices) : PaidIndex 22 j
```

#### `LegendreP2.Proofs.H25.Row23.receipt`

命名空间 `LegendreP2.Proofs.H25.Row23`。[Row23.lean 第 270 行](lean/LegendreP2/Proofs/H25/Row23.lean#L270)

```lean
theorem receipt (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow 22).codes.length → j ∉ known.indices → PaidIndex 22 j) :
    FrozenRowReceipt 22
```

#### `LegendreP2.Proofs.H25.Row24.count`

命名空间 `LegendreP2.Proofs.H25.Row24`。[Row24.lean 第 247 行](lean/LegendreP2/Proofs/H25/Row24.lean#L247)

```lean
theorem count : known.indices.card = 226
```

#### `LegendreP2.Proofs.H25.Row24.paid`

命名空间 `LegendreP2.Proofs.H25.Row24`。[Row24.lean 第 249 行](lean/LegendreP2/Proofs/H25/Row24.lean#L249)

```lean
theorem paid (j : ℕ) (hj : j ∈ known.indices) : PaidIndex 23 j
```

#### `LegendreP2.Proofs.H25.Row24.receipt`

命名空间 `LegendreP2.Proofs.H25.Row24`。[Row24.lean 第 251 行](lean/LegendreP2/Proofs/H25/Row24.lean#L251)

```lean
theorem receipt (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow 23).codes.length → j ∉ known.indices → PaidIndex 23 j) :
    FrozenRowReceipt 23
```

#### `LegendreP2.Proofs.H25.Row25.count`

命名空间 `LegendreP2.Proofs.H25.Row25`。[Row25.lean 第 236 行](lean/LegendreP2/Proofs/H25/Row25.lean#L236)

```lean
theorem count : known.indices.card = 217
```

#### `LegendreP2.Proofs.H25.Row25.paid`

命名空间 `LegendreP2.Proofs.H25.Row25`。[Row25.lean 第 238 行](lean/LegendreP2/Proofs/H25/Row25.lean#L238)

```lean
theorem paid (j : ℕ) (hj : j ∈ known.indices) : PaidIndex 24 j
```

#### `LegendreP2.Proofs.H25.Row25.receipt`

命名空间 `LegendreP2.Proofs.H25.Row25`。[Row25.lean 第 240 行](lean/LegendreP2/Proofs/H25/Row25.lean#L240)

```lean
theorem receipt (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow 24).codes.length → j ∉ known.indices → PaidIndex 24 j) :
    FrozenRowReceipt 24
```

#### `LegendreP2.Proofs.H25.Row26.count`

命名空间 `LegendreP2.Proofs.H25.Row26`。[Row26.lean 第 253 行](lean/LegendreP2/Proofs/H25/Row26.lean#L253)

```lean
theorem count : known.indices.card = 234
```

#### `LegendreP2.Proofs.H25.Row26.paid`

命名空间 `LegendreP2.Proofs.H25.Row26`。[Row26.lean 第 255 行](lean/LegendreP2/Proofs/H25/Row26.lean#L255)

```lean
theorem paid (j : ℕ) (hj : j ∈ known.indices) : PaidIndex 25 j
```

#### `LegendreP2.Proofs.H25.Row26.receipt`

命名空间 `LegendreP2.Proofs.H25.Row26`。[Row26.lean 第 257 行](lean/LegendreP2/Proofs/H25/Row26.lean#L257)

```lean
theorem receipt (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow 25).codes.length → j ∉ known.indices → PaidIndex 25 j) :
    FrozenRowReceipt 25
```

#### `LegendreP2.Proofs.H25.Row27.count`

命名空间 `LegendreP2.Proofs.H25.Row27`。[Row27.lean 第 217 行](lean/LegendreP2/Proofs/H25/Row27.lean#L217)

```lean
theorem count : known.indices.card = 195
```

#### `LegendreP2.Proofs.H25.Row27.paid`

命名空间 `LegendreP2.Proofs.H25.Row27`。[Row27.lean 第 219 行](lean/LegendreP2/Proofs/H25/Row27.lean#L219)

```lean
theorem paid (j : ℕ) (hj : j ∈ known.indices) : PaidIndex 26 j
```

#### `LegendreP2.Proofs.H25.Row27.receipt`

命名空间 `LegendreP2.Proofs.H25.Row27`。[Row27.lean 第 221 行](lean/LegendreP2/Proofs/H25/Row27.lean#L221)

```lean
theorem receipt (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow 26).codes.length → j ∉ known.indices → PaidIndex 26 j) :
    FrozenRowReceipt 26
```

#### `LegendreP2.Proofs.H25.Row28.count`

命名空间 `LegendreP2.Proofs.H25.Row28`。[Row28.lean 第 210 行](lean/LegendreP2/Proofs/H25/Row28.lean#L210)

```lean
theorem count : known.indices.card = 185
```

#### `LegendreP2.Proofs.H25.Row28.paid`

命名空间 `LegendreP2.Proofs.H25.Row28`。[Row28.lean 第 212 行](lean/LegendreP2/Proofs/H25/Row28.lean#L212)

```lean
theorem paid (j : ℕ) (hj : j ∈ known.indices) : PaidIndex 27 j
```

#### `LegendreP2.Proofs.H25.Row28.receipt`

命名空间 `LegendreP2.Proofs.H25.Row28`。[Row28.lean 第 214 行](lean/LegendreP2/Proofs/H25/Row28.lean#L214)

```lean
theorem receipt (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow 27).codes.length → j ∉ known.indices → PaidIndex 27 j) :
    FrozenRowReceipt 27
```

#### `LegendreP2.Proofs.H25.Row29.count`

命名空间 `LegendreP2.Proofs.H25.Row29`。[Row29.lean 第 200 行](lean/LegendreP2/Proofs/H25/Row29.lean#L200)

```lean
theorem count : known.indices.card = 175
```

#### `LegendreP2.Proofs.H25.Row29.paid`

命名空间 `LegendreP2.Proofs.H25.Row29`。[Row29.lean 第 202 行](lean/LegendreP2/Proofs/H25/Row29.lean#L202)

```lean
theorem paid (j : ℕ) (hj : j ∈ known.indices) : PaidIndex 28 j
```

#### `LegendreP2.Proofs.H25.Row29.receipt`

命名空间 `LegendreP2.Proofs.H25.Row29`。[Row29.lean 第 204 行](lean/LegendreP2/Proofs/H25/Row29.lean#L204)

```lean
theorem receipt (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow 28).codes.length → j ∉ known.indices → PaidIndex 28 j) :
    FrozenRowReceipt 28
```

#### `LegendreP2.Proofs.H25.Row30.count`

命名空间 `LegendreP2.Proofs.H25.Row30`。[Row30.lean 第 185 行](lean/LegendreP2/Proofs/H25/Row30.lean#L185)

```lean
theorem count : known.indices.card = 159
```

#### `LegendreP2.Proofs.H25.Row30.paid`

命名空间 `LegendreP2.Proofs.H25.Row30`。[Row30.lean 第 187 行](lean/LegendreP2/Proofs/H25/Row30.lean#L187)

```lean
theorem paid (j : ℕ) (hj : j ∈ known.indices) : PaidIndex 29 j
```

#### `LegendreP2.Proofs.H25.Row30.receipt`

命名空间 `LegendreP2.Proofs.H25.Row30`。[Row30.lean 第 189 行](lean/LegendreP2/Proofs/H25/Row30.lean#L189)

```lean
theorem receipt (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow 29).codes.length → j ∉ known.indices → PaidIndex 29 j) :
    FrozenRowReceipt 29
```

#### `LegendreP2.Proofs.H25.Row31.count`

命名空间 `LegendreP2.Proofs.H25.Row31`。[Row31.lean 第 171 行](lean/LegendreP2/Proofs/H25/Row31.lean#L171)

```lean
theorem count : known.indices.card = 150
```

#### `LegendreP2.Proofs.H25.Row31.paid`

命名空间 `LegendreP2.Proofs.H25.Row31`。[Row31.lean 第 173 行](lean/LegendreP2/Proofs/H25/Row31.lean#L173)

```lean
theorem paid (j : ℕ) (hj : j ∈ known.indices) : PaidIndex 30 j
```

#### `LegendreP2.Proofs.H25.Row31.receipt`

命名空间 `LegendreP2.Proofs.H25.Row31`。[Row31.lean 第 175 行](lean/LegendreP2/Proofs/H25/Row31.lean#L175)

```lean
theorem receipt (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow 30).codes.length → j ∉ known.indices → PaidIndex 30 j) :
    FrozenRowReceipt 30
```

#### `LegendreP2.Proofs.H25.Row32.count`

命名空间 `LegendreP2.Proofs.H25.Row32`。[Row32.lean 第 126 行](lean/LegendreP2/Proofs/H25/Row32.lean#L126)

```lean
theorem count : known.indices.card = 199
```

#### `LegendreP2.Proofs.H25.Row32.paid`

命名空间 `LegendreP2.Proofs.H25.Row32`。[Row32.lean 第 128 行](lean/LegendreP2/Proofs/H25/Row32.lean#L128)

```lean
theorem paid (j : ℕ) (hj : j ∈ known.indices) : PaidIndex 31 j
```

#### `LegendreP2.Proofs.H25.Row32.receipt`

命名空间 `LegendreP2.Proofs.H25.Row32`。[Row32.lean 第 130 行](lean/LegendreP2/Proofs/H25/Row32.lean#L130)

```lean
theorem receipt (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow 31).codes.length → j ∉ known.indices → PaidIndex 31 j) :
    FrozenRowReceipt 31
```

#### `LegendreP2.Proofs.H25.Row33.count`

命名空间 `LegendreP2.Proofs.H25.Row33`。[Row33.lean 第 133 行](lean/LegendreP2/Proofs/H25/Row33.lean#L133)

```lean
theorem count : known.indices.card = 205
```

#### `LegendreP2.Proofs.H25.Row33.paid`

命名空间 `LegendreP2.Proofs.H25.Row33`。[Row33.lean 第 135 行](lean/LegendreP2/Proofs/H25/Row33.lean#L135)

```lean
theorem paid (j : ℕ) (hj : j ∈ known.indices) : PaidIndex 32 j
```

#### `LegendreP2.Proofs.H25.Row33.receipt`

命名空间 `LegendreP2.Proofs.H25.Row33`。[Row33.lean 第 137 行](lean/LegendreP2/Proofs/H25/Row33.lean#L137)

```lean
theorem receipt (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow 32).codes.length → j ∉ known.indices → PaidIndex 32 j) :
    FrozenRowReceipt 32
```

#### `LegendreP2.Proofs.H25.Row34.count`

命名空间 `LegendreP2.Proofs.H25.Row34`。[Row34.lean 第 121 行](lean/LegendreP2/Proofs/H25/Row34.lean#L121)

```lean
theorem count : known.indices.card = 180
```

#### `LegendreP2.Proofs.H25.Row34.paid`

命名空间 `LegendreP2.Proofs.H25.Row34`。[Row34.lean 第 123 行](lean/LegendreP2/Proofs/H25/Row34.lean#L123)

```lean
theorem paid (j : ℕ) (hj : j ∈ known.indices) : PaidIndex 33 j
```

#### `LegendreP2.Proofs.H25.Row34.receipt`

命名空间 `LegendreP2.Proofs.H25.Row34`。[Row34.lean 第 125 行](lean/LegendreP2/Proofs/H25/Row34.lean#L125)

```lean
theorem receipt (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow 33).codes.length → j ∉ known.indices → PaidIndex 33 j) :
    FrozenRowReceipt 33
```

#### `LegendreP2.Proofs.H25.Row35.count`

命名空间 `LegendreP2.Proofs.H25.Row35`。[Row35.lean 第 126 行](lean/LegendreP2/Proofs/H25/Row35.lean#L126)

```lean
theorem count : known.indices.card = 191
```

#### `LegendreP2.Proofs.H25.Row35.paid`

命名空间 `LegendreP2.Proofs.H25.Row35`。[Row35.lean 第 128 行](lean/LegendreP2/Proofs/H25/Row35.lean#L128)

```lean
theorem paid (j : ℕ) (hj : j ∈ known.indices) : PaidIndex 34 j
```

#### `LegendreP2.Proofs.H25.Row35.receipt`

命名空间 `LegendreP2.Proofs.H25.Row35`。[Row35.lean 第 130 行](lean/LegendreP2/Proofs/H25/Row35.lean#L130)

```lean
theorem receipt (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow 34).codes.length → j ∉ known.indices → PaidIndex 34 j) :
    FrozenRowReceipt 34
```

#### `LegendreP2.Proofs.H25.Row36.count`

命名空间 `LegendreP2.Proofs.H25.Row36`。[Row36.lean 第 88 行](lean/LegendreP2/Proofs/H25/Row36.lean#L88)

```lean
theorem count : known.indices.card = 185
```

#### `LegendreP2.Proofs.H25.Row36.paid`

命名空间 `LegendreP2.Proofs.H25.Row36`。[Row36.lean 第 90 行](lean/LegendreP2/Proofs/H25/Row36.lean#L90)

```lean
theorem paid (j : ℕ) (hj : j ∈ known.indices) : PaidIndex 35 j
```

#### `LegendreP2.Proofs.H25.Row36.receipt`

命名空间 `LegendreP2.Proofs.H25.Row36`。[Row36.lean 第 92 行](lean/LegendreP2/Proofs/H25/Row36.lean#L92)

```lean
theorem receipt (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow 35).codes.length → j ∉ known.indices → PaidIndex 35 j) :
    FrozenRowReceipt 35
```

#### `LegendreP2.Proofs.H25.Row37.count`

命名空间 `LegendreP2.Proofs.H25.Row37`。[Row37.lean 第 92 行](lean/LegendreP2/Proofs/H25/Row37.lean#L92)

```lean
theorem count : known.indices.card = 175
```

#### `LegendreP2.Proofs.H25.Row37.paid`

命名空间 `LegendreP2.Proofs.H25.Row37`。[Row37.lean 第 94 行](lean/LegendreP2/Proofs/H25/Row37.lean#L94)

```lean
theorem paid (j : ℕ) (hj : j ∈ known.indices) : PaidIndex 36 j
```

#### `LegendreP2.Proofs.H25.Row37.receipt`

命名空间 `LegendreP2.Proofs.H25.Row37`。[Row37.lean 第 96 行](lean/LegendreP2/Proofs/H25/Row37.lean#L96)

```lean
theorem receipt (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow 36).codes.length → j ∉ known.indices → PaidIndex 36 j) :
    FrozenRowReceipt 36
```

#### `LegendreP2.Proofs.H25.Row38.count`

命名空间 `LegendreP2.Proofs.H25.Row38`。[Row38.lean 第 78 行](lean/LegendreP2/Proofs/H25/Row38.lean#L78)

```lean
theorem count : known.indices.card = 177
```

#### `LegendreP2.Proofs.H25.Row38.paid`

命名空间 `LegendreP2.Proofs.H25.Row38`。[Row38.lean 第 80 行](lean/LegendreP2/Proofs/H25/Row38.lean#L80)

```lean
theorem paid (j : ℕ) (hj : j ∈ known.indices) : PaidIndex 37 j
```

#### `LegendreP2.Proofs.H25.Row38.receipt`

命名空间 `LegendreP2.Proofs.H25.Row38`。[Row38.lean 第 82 行](lean/LegendreP2/Proofs/H25/Row38.lean#L82)

```lean
theorem receipt (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow 37).codes.length → j ∉ known.indices → PaidIndex 37 j) :
    FrozenRowReceipt 37
```

#### `LegendreP2.Proofs.H25.paidIndex_intro`

命名空间 `LegendreP2.Proofs.H25`。[RowAssembly.lean 第 18 行](lean/LegendreP2/Proofs/H25/RowAssembly.lean#L18)

```lean
theorem paidIndex_intro {i : Fin 38} {j : ℕ}
    (h : ∃ a, (packedRow i).codes[j]? = some a ∧ ∀ n : ℕ, 1 ≤ n →
      (frozenRow i).band.Contains (logX n) → singletonPaid (frozenRow i).band n (rowStep i a)) :
    PaidIndex i j
```

#### `LegendreP2.Proofs.H25.rowReceipt_of_partition`

命名空间 `LegendreP2.Proofs.H25`。[RowAssembly.lean 第 36 行](lean/LegendreP2/Proofs/H25/RowAssembly.lean#L36)

```lean
theorem rowReceipt_of_partition (pe : LegendreInputs.PrimeEstimates) (i : Fin 38)
    (registered : ℕ → Prop)
    (closed : ∀ j, registered j → PaidIndex i j)
    (rest : ∀ j, j < (packedRow i).codes.length → ¬ registered j → PaidIndex i j) :
    FrozenRowReceipt i
```

#### `LegendreP2.Proofs.H25.rowNegative_of_receipt`

命名空间 `LegendreP2.Proofs.H25`。[RowAssembly.lean 第 56 行](lean/LegendreP2/Proofs/H25/RowAssembly.lean#L56)

```lean
theorem rowNegative_of_receipt (i : Fin 38) (h : FrozenRowReceipt i) (n : ℕ)
    (hn : 1 ≤ n) (hc : (frozenRow i).band.Contains (logX n)) :
    let r := (frozenRow i).band
    negativeTotal n r.delta (r.kernel n) ≤ r.unitMass n * r.cost
```

#### `LegendreP2.Proofs.H25.wheelChecked33`

命名空间 `LegendreP2.Proofs.H25`。[WheelRow33.lean 第 17 行](lean/LegendreP2/Proofs/H25/WheelRow33.lean#L17)

```lean
theorem wheelChecked33 :
    wheelCases33.all (fun p => indexedPayment 32 p.1 p.2) = true
```

#### `LegendreP2.Proofs.H25.wheelPaid33`

命名空间 `LegendreP2.Proofs.H25`。[WheelRow33.lean 第 21 行](lean/LegendreP2/Proofs/H25/WheelRow33.lean#L21)

```lean
theorem wheelPaid33 (j : ℕ) (t : PaymentTree) (mem : (j,t) ∈ wheelCases33) :
    ∃ c, (packedRow 32).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow 32).band.Contains (logX n) →
        singletonPaid (frozenRow 32).band n (rowStep 32 c)
```

#### `LegendreP2.Proofs.H25.wheelChecked34`

命名空间 `LegendreP2.Proofs.H25`。[WheelRow34.lean 第 20 行](lean/LegendreP2/Proofs/H25/WheelRow34.lean#L20)

```lean
theorem wheelChecked34 :
    wheelCases34.all (fun p => indexedPayment 33 p.1 p.2) = true
```

#### `LegendreP2.Proofs.H25.wheelPaid34`

命名空间 `LegendreP2.Proofs.H25`。[WheelRow34.lean 第 24 行](lean/LegendreP2/Proofs/H25/WheelRow34.lean#L24)

```lean
theorem wheelPaid34 (j : ℕ) (t : PaymentTree) (mem : (j,t) ∈ wheelCases34) :
    ∃ c, (packedRow 33).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow 33).band.Contains (logX n) →
        singletonPaid (frozenRow 33).band n (rowStep 33 c)
```

#### `LegendreP2.Proofs.H25.wheelChecked35`

命名空间 `LegendreP2.Proofs.H25`。[WheelRow35.lean 第 17 行](lean/LegendreP2/Proofs/H25/WheelRow35.lean#L17)

```lean
theorem wheelChecked35 :
    wheelCases35.all (fun p => indexedPayment 34 p.1 p.2) = true
```

#### `LegendreP2.Proofs.H25.wheelPaid35`

命名空间 `LegendreP2.Proofs.H25`。[WheelRow35.lean 第 21 行](lean/LegendreP2/Proofs/H25/WheelRow35.lean#L21)

```lean
theorem wheelPaid35 (j : ℕ) (t : PaymentTree) (mem : (j,t) ∈ wheelCases35) :
    ∃ c, (packedRow 34).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow 34).band.Contains (logX n) →
        singletonPaid (frozenRow 34).band n (rowStep 34 c)
```

#### `LegendreP2.Proofs.H25.wheelChecked36`

命名空间 `LegendreP2.Proofs.H25`。[WheelRow36.lean 第 18 行](lean/LegendreP2/Proofs/H25/WheelRow36.lean#L18)

```lean
theorem wheelChecked36 :
    wheelCases36.all (fun p => indexedPayment 35 p.1 p.2) = true
```

#### `LegendreP2.Proofs.H25.wheelPaid36`

命名空间 `LegendreP2.Proofs.H25`。[WheelRow36.lean 第 22 行](lean/LegendreP2/Proofs/H25/WheelRow36.lean#L22)

```lean
theorem wheelPaid36 (j : ℕ) (t : PaymentTree) (mem : (j,t) ∈ wheelCases36) :
    ∃ c, (packedRow 35).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow 35).band.Contains (logX n) →
        singletonPaid (frozenRow 35).band n (rowStep 35 c)
```

#### `LegendreP2.Proofs.H25.wheelChecked37`

命名空间 `LegendreP2.Proofs.H25`。[WheelRow37.lean 第 19 行](lean/LegendreP2/Proofs/H25/WheelRow37.lean#L19)

```lean
theorem wheelChecked37 :
    wheelCases37.all (fun p => indexedPayment 36 p.1 p.2) = true
```

#### `LegendreP2.Proofs.H25.wheelPaid37`

命名空间 `LegendreP2.Proofs.H25`。[WheelRow37.lean 第 23 行](lean/LegendreP2/Proofs/H25/WheelRow37.lean#L23)

```lean
theorem wheelPaid37 (j : ℕ) (t : PaymentTree) (mem : (j,t) ∈ wheelCases37) :
    ∃ c, (packedRow 36).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow 36).band.Contains (logX n) →
        singletonPaid (frozenRow 36).band n (rowStep 36 c)
```

#### `LegendreP2.Proofs.H25.wheelChecked38`

命名空间 `LegendreP2.Proofs.H25`。[WheelRow38.lean 第 16 行](lean/LegendreP2/Proofs/H25/WheelRow38.lean#L16)

```lean
theorem wheelChecked38 :
    wheelCases38.all (fun p => indexedPayment 37 p.1 p.2) = true
```

#### `LegendreP2.Proofs.H25.wheelPaid38`

命名空间 `LegendreP2.Proofs.H25`。[WheelRow38.lean 第 20 行](lean/LegendreP2/Proofs/H25/WheelRow38.lean#L20)

```lean
theorem wheelPaid38 (j : ℕ) (t : PaymentTree) (mem : (j,t) ∈ wheelCases38) :
    ∃ c, (packedRow 37).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow 37).band.Contains (logX n) →
        singletonPaid (frozenRow 37).band n (rowStep 37 c)
```

#### `LegendreP2.Proofs.H25.baseChecked18A`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquare18A.lean 第 92 行](lean/LegendreP2/Proofs/H25/WheelSquare18A.lean#L92)

```lean
theorem baseChecked18A : base18A.check = true
```

#### `LegendreP2.Proofs.H25.baseChecked19A`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquare19A.lean 第 129 行](lean/LegendreP2/Proofs/H25/WheelSquare19A.lean#L129)

```lean
theorem baseChecked19A : base19A.check = true
```

#### `LegendreP2.Proofs.H25.baseChecked19B`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquare19B.lean 第 153 行](lean/LegendreP2/Proofs/H25/WheelSquare19B.lean#L153)

```lean
theorem baseChecked19B : base19B.check = true
```

#### `LegendreP2.Proofs.H25.baseChecked20A`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquare20A.lean 第 206 行](lean/LegendreP2/Proofs/H25/WheelSquare20A.lean#L206)

```lean
theorem baseChecked20A : base20A.check = true
```

#### `LegendreP2.Proofs.H25.squareAPI`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareAPI.lean 第 18 行](lean/LegendreP2/Proofs/H25/WheelSquareAPI.lean#L18)

```lean
theorem squareAPI : SelbergAPI
```

#### `LegendreP2.Proofs.H25.bucket1400Checked1`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareBucket1400Block000.lean 第 9 行](lean/LegendreP2/Proofs/H25/WheelSquareBucket1400Block000.lean#L9)

```lean
theorem bucket1400Checked1 :
    lcmPriceTerms (bucketTerms bucket1400Weights bucket1400Group1 bucket1400Support0) ≤ bucket1400Expense1
```

#### `LegendreP2.Proofs.H25.bucket1400Checked2`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareBucket1400Block000.lean 第 13 行](lean/LegendreP2/Proofs/H25/WheelSquareBucket1400Block000.lean#L13)

```lean
theorem bucket1400Checked2 :
    lcmPriceTerms (bucketTerms bucket1400Weights bucket1400Group2 bucket1400Support1) ≤ bucket1400Expense2
```

#### `LegendreP2.Proofs.H25.bucket1400Checked3`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareBucket1400Block000.lean 第 17 行](lean/LegendreP2/Proofs/H25/WheelSquareBucket1400Block000.lean#L17)

```lean
theorem bucket1400Checked3 :
    lcmPriceTerms (bucketTerms bucket1400Weights bucket1400Group3 bucket1400Support2) ≤ bucket1400Expense3
```

#### `LegendreP2.Proofs.H25.bucket1400Checked4`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareBucket1400Block000.lean 第 21 行](lean/LegendreP2/Proofs/H25/WheelSquareBucket1400Block000.lean#L21)

```lean
theorem bucket1400Checked4 :
    lcmPriceTerms (bucketTerms bucket1400Weights bucket1400Group4 bucket1400Support3) ≤ bucket1400Expense4
```

#### `LegendreP2.Proofs.H25.bucket1400Shard000`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareBucket1400Block000.lean 第 24 行](lean/LegendreP2/Proofs/H25/WheelSquareBucket1400Block000.lean#L24)

```lean
theorem bucket1400Shard000 (previous : LcmBuckets bucket1400Weights bucket1400Support0 bucket1400Total0) :
    LcmBuckets bucket1400Weights bucket1400Support4 bucket1400Total4
```

#### `LegendreP2.Proofs.H25.bucket1400Checked5`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareBucket1400Block001.lean 第 9 行](lean/LegendreP2/Proofs/H25/WheelSquareBucket1400Block001.lean#L9)

```lean
theorem bucket1400Checked5 :
    lcmPriceTerms (bucketTerms bucket1400Weights bucket1400Group5 bucket1400Support4) ≤ bucket1400Expense5
```

#### `LegendreP2.Proofs.H25.bucket1400Checked6`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareBucket1400Block001.lean 第 13 行](lean/LegendreP2/Proofs/H25/WheelSquareBucket1400Block001.lean#L13)

```lean
theorem bucket1400Checked6 :
    lcmPriceTerms (bucketTerms bucket1400Weights bucket1400Group6 bucket1400Support5) ≤ bucket1400Expense6
```

#### `LegendreP2.Proofs.H25.bucket1400Checked7`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareBucket1400Block001.lean 第 17 行](lean/LegendreP2/Proofs/H25/WheelSquareBucket1400Block001.lean#L17)

```lean
theorem bucket1400Checked7 :
    lcmPriceTerms (bucketTerms bucket1400Weights bucket1400Group7 bucket1400Support6) ≤ bucket1400Expense7
```

#### `LegendreP2.Proofs.H25.bucket1400Checked8`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareBucket1400Block001.lean 第 21 行](lean/LegendreP2/Proofs/H25/WheelSquareBucket1400Block001.lean#L21)

```lean
theorem bucket1400Checked8 :
    lcmPriceTerms (bucketTerms bucket1400Weights bucket1400Group8 bucket1400Support7) ≤ bucket1400Expense8
```

#### `LegendreP2.Proofs.H25.bucket1400Shard001`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareBucket1400Block001.lean 第 24 行](lean/LegendreP2/Proofs/H25/WheelSquareBucket1400Block001.lean#L24)

```lean
theorem bucket1400Shard001 (previous : LcmBuckets bucket1400Weights bucket1400Support4 bucket1400Total4) :
    LcmBuckets bucket1400Weights bucket1400Support8 bucket1400Total8
```

#### `LegendreP2.Proofs.H25.bucket1400WeightsChecked`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareBucket1400Weights.lean 第 237 行](lean/LegendreP2/Proofs/H25/WheelSquareBucket1400Weights.lean#L237)

```lean
theorem bucket1400WeightsChecked : integerWeightCheck 1400 1400 7386384645774849764591281651853276383483603514228654297974520490673765540905295078006925444812214438427086914470109516833046683435695 bucket1400Weights = true
```

#### `LegendreP2.Proofs.H25.bucket1600WeightsChecked`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareBucket1600Weights.lean 第 282 行](lean/LegendreP2/Proofs/H25/WheelSquareBucket1600Weights.lean#L282)

```lean
theorem bucket1600WeightsChecked : integerWeightCheck 1600 1600 8729692313081250531765575925049882989389592502630088845419259294130258809796607385945962321980789797291661786950859456759341012758030043228528391157711805 bucket1600Weights = true
```

#### `LegendreP2.Proofs.H25.LcmBuckets.bound`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareBuckets.lean 第 33 行](lean/LegendreP2/Proofs/H25/WheelSquareBuckets.lean#L33)

```lean
theorem LcmBuckets.bound {a : Array ℤ} {xs : List ℕ} {total : ℕ}
    (receipt : LcmBuckets a xs total) (E : ℕ → ℝ) (B : ℝ) (hb : 0 ≤ B)
    (hE : ∀ m : ℕ, |E m| ≤ B*m) :
    |lcmEvaluate E (lcmProducts xs xs a)| ≤ B*total
```

#### `LegendreP2.Proofs.H25.lcmPrice_of_buckets`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareBuckets.lean 第 55 行](lean/LegendreP2/Proofs/H25/WheelSquareBuckets.lean#L55)

```lean
theorem lcmPrice_of_buckets {a : Array ℤ} {xs : List ℕ} {N R C M T : ℕ}
    (receipt : LcmBuckets a xs N)
    (same : squareRadix id (R.log2+1) xs = squareRadix id (R.log2+1) (supportList R C))
    (upper : N ≤ (M*T)^2) : LcmPrice R C T M a
```

#### `LegendreP2.Proofs.H25.squareCell_paid_withPhase`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareCell.lean 第 56 行](lean/LegendreP2/Proofs/H25/WheelSquareCell.lean#L56)

```lean
theorem squareCell_paid_withPhase (api : SelbergAPI) (d : SquareData) (facts : SquareFacts d)
    (M : ℕ) {r : BandRow} {b : ℚ} {e : AbelStep} {w : ℚ} (hb : r.hi = some b)
    (ok : squareCellCheck { d with momentMax := M } r b e w = true) (n : ℕ) (hn : 1 ≤ n)
    (hc : r.Contains (logX n)) (hk : (r.kernel n).Valid)
    (phase : ∀ q : ℕ, 0 < q → 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2 →
      squarePhase r n q (gramSupport d.R d.C) ≤ (q:ℝ)/(4*r.delta*(2*n))*(M:ℝ)^2)
    (domain : ∀ q, InCell r n e q → (r.kernel n).z ≤ q ∧ (q:ℝ) < (r.kernel n).y) :
    singletonPaid r n e
```

#### `LegendreP2.Proofs.H25.squareCell_paid`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareCell.lean 第 148 行](lean/LegendreP2/Proofs/H25/WheelSquareCell.lean#L148)

```lean
theorem squareCell_paid (api : SelbergAPI) (d : SquareData) (facts : SquareFacts d)
    {r : BandRow} {b : ℚ} {e : AbelStep} {w : ℚ} (hb : r.hi = some b)
    (ok : squareCellCheck d r b e w = true) (n : ℕ) (hn : 1 ≤ n)
    (hc : r.Contains (logX n)) (hk : (r.kernel n).Valid)
    (domain : ∀ q, InCell r n e q → (r.kernel n).z ≤ q ∧ (q:ℝ) < (r.kernel n).y) :
    singletonPaid r n e
```

#### `LegendreP2.Proofs.H25.squareChunk_at`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareChunks.lean 第 12 行](lean/LegendreP2/Proofs/H25/WheelSquareChunks.lean#L12)

```lean
theorem squareChunk_at {p : ℕ → Bool} {size count : ℕ} (hs : 0 < size)
    (h : ∀ k < count, squareChunk p size k = true) {j : ℕ} (hj : j < size*count) :
    p j = true
```

#### `LegendreP2.Proofs.H25.squareFromChunks`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareChunks.lean 第 36 行](lean/LegendreP2/Proofs/H25/WheelSquareChunks.lean#L36)

```lean
theorem squareFromChunks (d : SquareData) (D : ℕ) (v : Array ℕ)
    (count size : ℕ) (hD : 0 < D) (hs : 0 < size) (hr : d.R ≤ size*count)
    (hphi : ∀ k < count, squareChunk (phiAt d D v) size k = true)
    (hp : ∀ k < count, squareChunk (primeAt d D v) size k = true)
    (scalar : scalarAt d D v = true) : d.check = true
```

#### `LegendreP2.Proofs.H25.squareAt_sound`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareFrozen.lean 第 17 行](lean/LegendreP2/Proofs/H25/WheelSquareFrozen.lean#L17)

```lean
theorem squareAt_sound (api : SelbergAPI) (i : Fin 38) (ds : List SquareData) (j k : ℕ) (w : ℚ)
    (checked : ds.all SquareData.check = true) (ok : squareAt i ds (j,k,w) = true) :
    ∃ c, (packedRow i).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow i).band.Contains (logX n) →
        singletonPaid (frozenRow i).band n (rowStep i c)
```

#### `LegendreP2.Proofs.H25.squareRadix_perm`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareMerged.lean 第 69 行](lean/LegendreP2/Proofs/H25/WheelSquareMerged.lean#L69)

```lean
theorem squareRadix_perm {α : Type} (key : α → ℕ) (k : ℕ) (xs : List α) :
    (squareRadix key k xs).Perm xs
```

#### `LegendreP2.Proofs.H25.lcmEvaluate_append`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareMerged.lean 第 92 行](lean/LegendreP2/Proofs/H25/WheelSquareMerged.lean#L92)

```lean
theorem lcmEvaluate_append (E : ℕ → ℝ) (x y : List (ℕ × ℤ)) :
    lcmEvaluate E (x++y) = lcmEvaluate E x + lcmEvaluate E y
```

#### `LegendreP2.Proofs.H25.lcmProducts_eval`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareMerged.lean 第 95 行](lean/LegendreP2/Proofs/H25/WheelSquareMerged.lean#L95)

```lean
theorem lcmProducts_eval (E : ℕ → ℝ) (as bs : List ℕ) (a : Array ℤ) :
    lcmEvaluate E (lcmProducts as bs a) =
      (as.map fun i => (bs.map fun j => (weightValue a i:ℝ)*(weightValue a j:ℝ)*E (i.lcm j)).sum).sum
```

#### `LegendreP2.Proofs.H25.lcmPriceTerms_sound`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareMerged.lean 第 139 行](lean/LegendreP2/Proofs/H25/WheelSquareMerged.lean#L139)

```lean
theorem lcmPriceTerms_sound (raw : List (ℕ × ℤ)) (E : ℕ → ℝ) (B : ℝ)
    (hE : ∀ m : ℕ, |E m| ≤ B*m) : |lcmEvaluate E raw| ≤ B*lcmPriceTerms raw
```

#### `LegendreP2.Proofs.H25.squarePhase_of_lcmPrice`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareMerged.lean 第 147 行](lean/LegendreP2/Proofs/H25/WheelSquareMerged.lean#L147)

```lean
theorem squarePhase_of_lcmPrice (api : SelbergAPI) (R C T M : ℕ) (a : Array ℤ)
    (hc : integerWeightCheck R C T a = true)
    (price : LcmPrice R C T M a) (r : BandRow) (n q : ℕ)
    (hn : 0 < n) (hq : 0 < q) (hd : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2) :
    squarePhase r n q (gramSupport R C) ≤ (q:ℝ)/(4*r.delta*(2*n))*(M:ℝ)^2
```

#### `LegendreP2.Proofs.H25.mergedSquare_phase`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareMerged.lean 第 191 行](lean/LegendreP2/Proofs/H25/WheelSquareMerged.lean#L191)

```lean
theorem mergedSquare_phase (api : SelbergAPI) (R C T M : ℕ) (a : Array ℤ)
    (hc : integerWeightCheck R C T a = true)
    (hm : mergedMomentCheck R C T M a = true) (r : BandRow) (n q : ℕ)
    (hn : 0 < n) (hq : 0 < q) (hd : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2) :
    squarePhase r n q (gramSupport R C) ≤ (q:ℝ)/(4*r.delta*(2*n))*(M:ℝ)^2
```

#### `LegendreP2.Proofs.H25.squarePhaseSlabs_paid`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquarePhaseSlabs.lean 第 17 行](lean/LegendreP2/Proofs/H25/WheelSquarePhaseSlabs.lean#L17)

```lean
theorem squarePhaseSlabs_paid (api : SelbergAPI) (d : SquareData) (facts : SquareFacts d)
    (T M : ℕ) (a : Array ℤ) (weights : integerWeightCheck d.R d.C T a = true)
    (price : LcmPrice d.R d.C T M a) (depth : ℕ)
    {r : BandRow} {b : ℚ} {e : AbelStep} (hb : r.hi = some b)
    (ok : squarePhaseSlabs d M depth r b e = true) (n : ℕ) (hn : 1 ≤ n)
    (hc : r.Contains (logX n)) (hk : (r.kernel n).Valid)
    (domain : ∀ q, InCell r n e q → (r.kernel n).z ≤ q ∧ (q : ℝ) < (r.kernel n).y) :
    singletonPaid r n e
```

#### `LegendreP2.Proofs.H25.squarePhaseSlabAt_paid`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquarePhaseSlabs.lean 第 43 行](lean/LegendreP2/Proofs/H25/WheelSquarePhaseSlabs.lean#L43)

```lean
theorem squarePhaseSlabAt_paid (api : SelbergAPI) (d : SquareData) (checked : d.check = true)
    (T M : ℕ) (a : Array ℤ) (weights : integerWeightCheck d.R d.C T a = true)
    (price : LcmPrice d.R d.C T M a) (depth : ℕ) (i : Fin 38) (j : ℕ)
    (ok : squarePhaseSlabAt d M depth i j = true) :
    ∃ c, (packedRow i).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow i).band.Contains (logX n) →
        singletonPaid (frozenRow i).band n (rowStep i c)
```

#### `LegendreP2.Proofs.H25.squareCheck_raise`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareReuse.lean 第 8 行](lean/LegendreP2/Proofs/H25/WheelSquareReuse.lean#L8)

```lean
theorem squareCheck_raise {d : SquareData} {K : ℚ} (checked : d.check = true) (h : d.K ≤ K) :
    ({d with K := K} : SquareData).check = true
```

#### `LegendreP2.Proofs.H25.squareDataChecked18`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareRow18.lean 第 23 行](lean/LegendreP2/Proofs/H25/WheelSquareRow18.lean#L23)

```lean
theorem squareDataChecked18 : squareData18.all SquareData.check = true
```

#### `LegendreP2.Proofs.H25.squareCellsChecked18`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareRow18.lean 第 29 行](lean/LegendreP2/Proofs/H25/WheelSquareRow18.lean#L29)

```lean
theorem squareCellsChecked18 :
    squareCells18.all (squareAt 17 squareData18) = true
```

#### `LegendreP2.Proofs.H25.squarePaid18`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareRow18.lean 第 32 行](lean/LegendreP2/Proofs/H25/WheelSquareRow18.lean#L32)

```lean
theorem squarePaid18 (j k : ℕ) (w : ℚ)
    (mem : (j,k,w) ∈ squareCells18) :
    ∃ c, (packedRow 17).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow 17).band.Contains (logX n) →
        singletonPaid (frozenRow 17).band n (rowStep 17 c)
```

#### `LegendreP2.Proofs.H25.squareDataChecked19`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareRow19.lean 第 50 行](lean/LegendreP2/Proofs/H25/WheelSquareRow19.lean#L50)

```lean
theorem squareDataChecked19 : squareData19.all SquareData.check = true
```

#### `LegendreP2.Proofs.H25.squareCellsChecked19`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareRow19.lean 第 56 行](lean/LegendreP2/Proofs/H25/WheelSquareRow19.lean#L56)

```lean
theorem squareCellsChecked19 :
    squareCells19.all (squareAt 18 squareData19) = true
```

#### `LegendreP2.Proofs.H25.squarePaid19`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareRow19.lean 第 59 行](lean/LegendreP2/Proofs/H25/WheelSquareRow19.lean#L59)

```lean
theorem squarePaid19 (j k : ℕ) (w : ℚ)
    (mem : (j,k,w) ∈ squareCells19) :
    ∃ c, (packedRow 18).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow 18).band.Contains (logX n) →
        singletonPaid (frozenRow 18).band n (rowStep 18 c)
```

#### `LegendreP2.Proofs.H25.squareDataChecked20`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareRow20.lean 第 16 行](lean/LegendreP2/Proofs/H25/WheelSquareRow20.lean#L16)

```lean
theorem squareDataChecked20 : squareData20.all SquareData.check = true
```

#### `LegendreP2.Proofs.H25.squareCellsChecked20`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareRow20.lean 第 22 行](lean/LegendreP2/Proofs/H25/WheelSquareRow20.lean#L22)

```lean
theorem squareCellsChecked20 :
    squareCells20.all (squareAt 19 squareData20) = true
```

#### `LegendreP2.Proofs.H25.squarePaid20`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareRow20.lean 第 25 行](lean/LegendreP2/Proofs/H25/WheelSquareRow20.lean#L25)

```lean
theorem squarePaid20 (j k : ℕ) (w : ℚ)
    (mem : (j,k,w) ∈ squareCells20) :
    ∃ c, (packedRow 19).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow 19).band.Contains (logX n) →
        singletonPaid (frozenRow 19).band n (rowStep 19 c)
```

#### `LegendreP2.Proofs.H25.scaledMass_eq`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareScaled.lean 第 57 行](lean/LegendreP2/Proofs/H25/WheelSquareScaled.lean#L57)

```lean
theorem scaledMass_eq (d : SquareData) (D : ℕ) (v : Array ℕ)
    (hphi : scaledPhiCheck d D v = true) (p : ℕ) :
    (intPrimeMass d.R v p : ℚ)/D = ∑ i ∈ (squareSupport d.R d.C).filter (p ∣ ·), squareInvPhi i
```

#### `LegendreP2.Proofs.H25.scaledSupport_sound`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareScaled.lean 第 95 行](lean/LegendreP2/Proofs/H25/WheelSquareScaled.lean#L95)

```lean
theorem scaledSupport_sound (d : SquareData) (D : ℕ) (v : Array ℕ)
    (hphi : scaledPhiCheck d D v = true) (ok : scaledSupportCheck d D v = true) :
    d.check = true
```

#### `LegendreP2.Proofs.H25.signedRow36Cell934PriceTest`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareSignedRow36.lean 第 13 行](lean/LegendreP2/Proofs/H25/WheelSquareSignedRow36.lean#L13)

```lean
theorem signedRow36Cell934PriceTest : squarePhaseSlabAt signedRow36Cell934Data 100262 5 35 934 = true
```

#### `LegendreP2.Proofs.H25.signedRow36Cell934_of_support`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareSignedRow36.lean 第 16 行](lean/LegendreP2/Proofs/H25/WheelSquareSignedRow36.lean#L16)

```lean
theorem signedRow36Cell934_of_support (valid : signedRow36Cell934Data.check = true) {T : ℕ} {a : Array ℤ}
    (weights : integerWeightCheck 1400 1400 T a = true) (phase : LcmPrice 1400 1400 T 100262 a) :
    ∃ c, (packedRow 35).codes[934]? = some c ∧ ∀ n : ℕ, 1 ≤ n →
      (frozenRow 35).band.Contains (logX n) →
      singletonPaid (frozenRow 35).band n (rowStep 35 c)
```

#### `LegendreP2.Proofs.H25.signedRow38Cell974PriceTest`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareSignedRow38.lean 第 13 行](lean/LegendreP2/Proofs/H25/WheelSquareSignedRow38.lean#L13)

```lean
theorem signedRow38Cell974PriceTest : squarePhaseSlabAt signedRow38Cell974Data 129170 5 37 974 = true
```

#### `LegendreP2.Proofs.H25.signedRow38Cell974_of_support`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareSignedRow38.lean 第 16 行](lean/LegendreP2/Proofs/H25/WheelSquareSignedRow38.lean#L16)

```lean
theorem signedRow38Cell974_of_support (valid : signedRow38Cell974Data.check = true) {T : ℕ} {a : Array ℤ}
    (weights : integerWeightCheck 1600 1600 T a = true) (phase : LcmPrice 1600 1600 T 129170 a) :
    ∃ c, (packedRow 37).codes[974]? = some c ∧ ∀ n : ℕ, 1 ≤ n →
      (frozenRow 37).band.Contains (logX n) →
      singletonPaid (frozenRow 37).band n (rowStep 37 c)
```

#### `LegendreP2.Proofs.H25.signedRow38Cell975PriceTest`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareSignedRow38.lean 第 25 行](lean/LegendreP2/Proofs/H25/WheelSquareSignedRow38.lean#L25)

```lean
theorem signedRow38Cell975PriceTest : squarePhaseSlabAt signedRow38Cell975Data 129170 5 37 975 = true
```

#### `LegendreP2.Proofs.H25.signedRow38Cell975_of_support`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareSignedRow38.lean 第 28 行](lean/LegendreP2/Proofs/H25/WheelSquareSignedRow38.lean#L28)

```lean
theorem signedRow38Cell975_of_support (valid : signedRow38Cell975Data.check = true) {T : ℕ} {a : Array ℤ}
    (weights : integerWeightCheck 1600 1600 T a = true) (phase : LcmPrice 1600 1600 T 129170 a) :
    ∃ c, (packedRow 37).codes[975]? = some c ∧ ∀ n : ℕ, 1 ≤ n →
      (frozenRow 37).band.Contains (logX n) →
      singletonPaid (frozenRow 37).band n (rowStep 37 c)
```

#### `LegendreP2.Proofs.H25.signedRow38Cell976PriceTest`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareSignedRow38.lean 第 37 行](lean/LegendreP2/Proofs/H25/WheelSquareSignedRow38.lean#L37)

```lean
theorem signedRow38Cell976PriceTest : squarePhaseSlabAt signedRow38Cell976Data 129170 5 37 976 = true
```

#### `LegendreP2.Proofs.H25.signedRow38Cell976_of_support`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareSignedRow38.lean 第 40 行](lean/LegendreP2/Proofs/H25/WheelSquareSignedRow38.lean#L40)

```lean
theorem signedRow38Cell976_of_support (valid : signedRow38Cell976Data.check = true) {T : ℕ} {a : Array ℤ}
    (weights : integerWeightCheck 1600 1600 T a = true) (phase : LcmPrice 1600 1600 T 129170 a) :
    ∃ c, (packedRow 37).codes[976]? = some c ∧ ∀ n : ℕ, 1 ≤ n →
      (frozenRow 37).band.Contains (logX n) →
      singletonPaid (frozenRow 37).band n (rowStep 37 c)
```

#### `LegendreP2.Proofs.H25.squareSingleton`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareSingleton.lean 第 11 行](lean/LegendreP2/Proofs/H25/WheelSquareSingleton.lean#L11)

```lean
theorem squareSingleton : type_of% joint_singleton
```

#### `LegendreP2.Proofs.H25.squareSupport_eq`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareSupport.lean 第 13 行](lean/LegendreP2/Proofs/H25/WheelSquareSupport.lean#L13)

```lean
theorem squareSupport_eq (R C : ℕ) : gramSupport R C = squareSupport R C
```

#### `LegendreP2.Proofs.H25.SquareData.sound`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareSupport.lean 第 98 行](lean/LegendreP2/Proofs/H25/WheelSquareSupport.lean#L98)

```lean
theorem SquareData.sound (d : SquareData) (ok : d.check = true) : SquareFacts d
```

#### `LegendreP2.Proofs.H25.integerWeight_of_scaled`

命名空间 `LegendreP2.Proofs.H25`。[WheelSquareWeight.lean 第 20 行](lean/LegendreP2/Proofs/H25/WheelSquareWeight.lean#L20)

```lean
theorem integerWeight_of_scaled (d : SquareData) (D T : ℕ) (v : Array ℕ) (a : Array ℤ)
    (phi : scaledPhiCheck d D v = true) (hT : 0 < T) (sumWeights : intPrimeMass d.R v 1 = T)
    (weights : ∀ i < d.R, weightAt d v a i = true) :
    integerWeightCheck d.R d.C T a = true
```

#### `LegendreP2.Proofs.H25.paidIndex_of_wheel`

命名空间 `LegendreP2.Proofs.H25`。[WorkOrders.lean 第 11 行](lean/LegendreP2/Proofs/H25/WorkOrders.lean#L11)

```lean
theorem paidIndex_of_wheel {i : Fin 38} {j c : ℕ}
    (idx : (packedRow i).codes[j]? = some c)
    (job : WheelCountJob (frozenRow i).band (rowStep i c)) : PaidIndex i j
```

#### `LegendreP2.Proofs.H25.paidIndex_of_phasePrices`

命名空间 `LegendreP2.Proofs.H25`。[WorkOrders.lean 第 22 行](lean/LegendreP2/Proofs/H25/WorkOrders.lean#L22)

```lean
theorem paidIndex_of_phasePrices {i : Fin 38} {j c : ℕ} {a b : ℚ}
    (idx : (packedRow i).codes[j]? = some c) (method : recipeNumber c ≠ 0)
    (radii : (packedRow i).squareRadii c = some (a,b)) (t : PhasePrices)
    (errors : PhaseErrorJob (frozenRow i).band (rowStep i c) a b t)
    (pairs : PairCountJob (frozenRow i).band (rowStep i c) a b t)
    (budget : PhaseBudgetJob (frozenRow i).band (rowStep i c) a b t) : PaidIndex i j
```

<!-- EVIDENCE END -->

## 3　证据等级

- **严格（Lean、独立内核）**　表内的 5,464 个原格、共用检查器、带显式前件的 L7/L9 装配及 LP 条件结论均按各自完整陈述复核。全部公理落在 `propext`、`Classical.choice`、`Quot.sound` 中。单独的有限算术定理无外部解析输入。

- **严格（外部整数、精确有理数或向外 Arb）**　Python 按冻结索引逐格分类。独立程序逐项解码前缀表、核对容量、筛顶及价格，在全部 23,061 个索引上检查派工无遗漏和重复。L7 表是外部验证，Lean 仍须证明这两个全称族。
- **浮点**　`cost_h23_upper.py` 是筛选前缀参数用的浮点试验。逐格费用判定使用精确见证。成本模型按 G25 成功构建的墙钟时间外推，正式模块的实测另记。

## 4　未完成与风险

L7 的准确剩余目标为 `∀ i j, HybridCellBound i j .root` 和 `∀ i j, HybridCellBound i j .marked`，其中 `i : Fin 7`、`j : Fin (hybridCount i)`。可按位宽扩展 H23 的素数前缀转移和标记价格认证。853 个转移覆盖 787 个端点，分成 67 个互斥文件，每个文件至多 1,024 个素数。[前缀分片](lean/LegendreP2/Proofs/H25/cost_hybrid_prefixes.tsv)　[各栏工单](lean/LegendreP2/Proofs/H25/cost_hybrid_jobs.tsv)

L9 的准确剩余目标为各行 `∀ j, j < (packedRow i).codes.length → j ∉ known.indices → PaidIndex i j`。未付的原选平方可走 G25 的 `PhaseErrorJob`、`PairCountJob`、`PhaseBudgetJob`，三项必须共享实际半径、振幅和价格。大半径的 Gram、合并模数相位与余对估计仍需可约简的数学见证。第 38 行按原半径平铺的最长扫描为 140,085,786,601。

现有生成器已机械完成原格分类、已有见证的检查、剩余格的文件分配及接合。要把所有行直接生成无条件收据，尚需能对剩余每格成功出具上述见证的算法或共享证明。

若某个原选平方格已有另一条 `singletonPaid` 证明，可由 `paidIndex_intro` 登记。整包也可用 `PaidBatch.ofList` 对相同 `slots` 直接提供 `PaidIndex`。只要保持该包的原索引集，行合并的覆盖计算和原 Abel 账即可继续使用。

后续工作者可直接用 `paidIndex_of_wheel` 登记 `WheelCountJob`，用 `paidIndex_of_phasePrices` 登记同一个 `PhasePrices` 的以上三项。两个入口已通过单模块 Lake 构建，耗时 30.875 秒。它们自动提供 Selberg 接口、实际素数范围、半径许可及 G25 的共有行几何。[逐工单接口](lean/LegendreP2/Proofs/H25/WorkOrders.lean)

定宽支撑的一次性原始归约在半径 2,000 的试验中占用约 25 GB 后中止。改用 φ 公分母整数表、逐素数只扫描倍数、按支撑块验真后，`WheelSquare20A` 在 6,000 MB 的 Lean 配置下用 155.135 秒通过。再用 27.186 秒完成 [50,54] 的原格 j=39。有符号最小公倍数矩则先在同一模数内相加，再取绝对值。第 36 行 j=934 的完整候选需要 R=1,400，外部有 197,477 个不同模数。可按最大素因子分成 223 个互斥桶，同一模数只落入一个桶。每四桶生成一个独立模块。R=1,400 用分片 0–55，R=1,600 用 0–62。各自的 Data、Weights 和最后的 Price 归一人维护，各桶文件可以并行签收。[分桶生成器](lean/LegendreP2/Proofs/H25/wheel_square_buckets.py)

在最高七行，把相同 `lcm(i,j)` 的有符号系数相加后再计费，外部有 103 个平方格达到预算，其中 25 个尚无已有收据。第 38 行的 j=974、975、976 和第 36 行的 j=934 已在 Lean 中各核过 32 段有理价格。补付仍需给该半径的 `SquareData.check`、实际整数系数的 `integerWeightCheck` 及合并矩的 `LcmPrice`。R=1,600 的一次整份支撑归约在 6,000 MiB 上限用时 285.103 秒后退出，故交付保留显式前件。[固定支撑、矩与分片命令](lean/LegendreP2/Proofs/H25/WHEEL_SQUARE.md)

实际系数表在 R=1,400、1,600 下均已分别用 58.826、72.883 秒通过内核。R=1,400 的第 000、001 片分别用 34.105、72.816 秒通过，共核实 8/223 桶，尚余 215 桶。包含最大桶 p=41 的第 003 片运行 309.663 秒后为逐行构建让出编译槽，该片仍待验。各格共用整张矩表，只有完整矩上界和相应支撑检查均通过后才能新增收据。[已核系数](lean/LegendreP2/Proofs/H25/WheelSquareBucket1600Weights.lean)　[代表分片](lean/LegendreP2/Proofs/H25/WheelSquareBucket1400Block001.lean)　[平方模块实测](lean/LegendreP2/Proofs/H25/wheel_square_build.tsv)

第 38 行另外 176 个轮格已用 S9 实际候选重算过原高度。最优方法中，81 格选模 9,699,690 的轮加十素数 LP，43 格选有限平方轮，45 格选最小跨度界，7 格选短商层积分。81 个 LP 格的独立整数重放给出 1,225 段宽区间、178 个 LP 宽、4,209 项系数和 713 组平移极值。每组极值取遍该模数的所有起点，每个 LP 取遍 1,024 个掩码。这批明确见证仍需内核验证全部平移与 G24 的 `boundsOK`，未列入已付格。[逐原格选择](lean/LegendreP2/Proofs/H25/cost_original_wheel.tsv)　[确切 LP 见证](lean/LegendreP2/Proofs/H25/cost_lp_domains.tsv)

`lpWidths38Checked` 已由内核核完 1,225 段的预算与实际宽度许可。唯一共享输入 `LPCounts lpTable38` 对表中 178 个 `(B,K)` 要求 `∀ s, wheelCount lpPeriod s B ≤ K`，其中 `lpPeriod = 61#`。`withLP38_count` 证明接受该表后的最高行并集有 258 格，补集有 1,076 格。`receipt38_withLP` 的实参是该表、补集及结点所用的 `PrimeEstimates`。[有理宽表](lean/LegendreP2/Proofs/H25/LPWidthsRow38.lean)　[最高行含 LP 的条件装配](lean/LegendreP2/Proofs/H25/LPJoined38.lean)

对这 81 个 LP 预算格另试已证的模 2310 表，把 L 轴和素数格二分。原索引 1235、1236、1237、1238、1241 的 55 个子格均在原高度内。`Refined2310Row38.count` 由此证明最高行已有 182 格，其中轮格 140、平方格 42。新增的五格全部属于上述 81 格，故共享 LP 表能在当前并集上再付 76 格。通用证明编译 27.778 秒，具体行编译 32.473 秒。对其余 171 个轮格均找到该检查器无法覆盖的内部点，82 格超过模 2310 的容许宽度，89 格超过冻结高度。这些障碍只适用于本项具体检查。[五格及付款](lean/LegendreP2/Proofs/H25/Refined2310Row38.lean)　[并集与集合差](lean/LegendreP2/Proofs/H25/RefinedLP38.lean)

分配 A 负责 38、34、30、26、22、18 行，B 负责 37、33、29、25、21、17 行，C 负责 36、32、28、24、20 行，D 负责 35、31、27、23、19 行。每行的未来轮格文件按 128 个索引分片，平方格按 16 个原半径编号分片。每项有唯一写入者，合并文件为 `FutureJoinNN.lean`。各工作区将会受 F2b 影响的最低行排在最后。机器表给出每个文件的零基索引闭段及当前见证状态。[任务到文件及索引](lean/LegendreP2/Proofs/H25/cost_jobs.tsv)

`dispatch_module.py` 从同一张表生成 81 个轮包、157 个平方包和 22 个行合并模块的源码。例如在脚本所在目录运行 `& $pyH25 -B -X utf8 dispatch_module.py FutureSquare38Part00 --output FutureSquare38Part00.lean` 即得该包的冻结索引、固定半径和所需的 `Jobs` 类型。对 `FutureJoin38` 使用相同命令会生成整行合并，`PaidBatch.completeReceipt` 用内核枚举原格范围，核对每个索引都属于已证基线或一个工包。各包 `Jobs` 的证明由该包负责人填写。生成器缺省写标准输出，指定路径时只创建新文件。最高行的轮包样本 7 格、平方包样本 97 格，单线程编译分别为 55.523、24.597 秒，两份原始公理查询均只列三项标准公理。这两个样本的真实价格仍由 `Jobs` 传入。[工包与行合并生成器](lean/LegendreP2/Proofs/H25/dispatch_module.py)　[轮包验收](logs/FutureWheel38Part10_dispatch_1796019642757290500.log)　[平方包验收](logs/FutureSquare38Part00_dispatch_1796020201951999400.log)

2026 年 11 月 30 日 14:25（上海）核对 F2b 的报告时，原生 Lean 已证明 `n < 214643579785917 = ⌈exp(66/2)⌉`，独立 Nanoda 已复核至 L=62。用原生有限接口组装主定理时，可从第 24 行的下端 L=66 开始分析段。第 17–23 行的 `singletonPaid` 仍按真实付款单独计数。[F2b 已交付边界](../F2b_extend_seam/REPORT.md)
