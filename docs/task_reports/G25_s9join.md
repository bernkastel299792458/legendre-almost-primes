# G25　S9 的混合正栏和逐外素数负格

## 1　结论

L7、L9 均已归约到显式分栏、分格工单。原参数与结论逐字相同，完整声明仍带 G25 前提。未发现骨架反例。
L7 的七行坏平方均已达到冻结价格。剩余七个根栏和七个标记栏须给出适用于整行实际窗口的下界。
L9 已固定全部 38 行、36,301 格的收据，并由 G03 的素数估计推出所有合法窗口的结点界。收据在选取整数窗之前确定。
按 `grant − cost` 最紧的是第 19 行 [46,50]，差为 `175457/25000000`。Lean 已付清 142 个轮格和 16 个平方格，共 158/898 格；其余 740 格仍是整行证明的前件。
第 32 行 [105,108] 已付 74/1,266 个负格，剩余 1,192 格。两条优先行的原 S9 证书均已在本次重放通过，整行 Lean 端到端验收仍未达到。
第 1、6 行另有对实际窗口的外部穷尽。42 条审计定理的共同闭包已通过 Lean 原生内核和独立内核 con-ron 重放。完整签名和命令见第二节，按行、格、方法的剩余任务与依赖见第四节。

## 2　依据

**陈述核对。** L7 的 `hf : s.method = .hybrid` 只选后七行；两项 `some 0` 都选总水平 1/2。筛顶为 `Z = exp(τ b L)`，内标记端为 `z = exp(τ a L)`。七行的 `Z > 463181` 及标记格合法水平在 [PositiveDomain.lean](lean/LegendreP2/Proofs/G25/PositiveDomain.lean) 有全域证明。[46,50] 选 `.allTags false`，其根、标记与坏平方价分别为 `24537047/12500000`、`10583839/100000000` 和 `440199/12500000`。三栏相加减后恰得原 grant。[骨架原文](lean/LegendreP2/Skeleton/Low.lean)　[优先行正部](lean/LegendreP2/Proofs/G25/Positive46.lean)

[46,50] 的根、标记两栏在 G23 的专项定理 `tight_columns` 中已由 F2a、F2b 支付。G24 的 L6 已覆盖该行的坏平方。G25 装配按约定显传 G23 的 L5、G24 的 L6 的完整骨架类型。G23 尚有 54 个其他行的正栏留作前提，单行的 `tight_columns` 无法填入要求覆盖 31 行的 L5 参数。[G23 的逐窗证明](../G23_s9pos/REPORT.md)　[G24 的坏平方证明](../G24_wheel/REPORT.md)

L9 对每个 `s ∈ lowRows` 先取 `p = frozenReceipt i`，再对每个合法 `n` 证明 `p.Knots s.band n`，并对每个实际素数 `r.cut n e.lo ≤ q < r.cut n e.hi` 付 `outerCharge ≤ unitMass * height / q`。窗口是 `n² < m < (n+1)²`，商窗是 `n²/q < v ≤ (n²+2n)/q`（两端取自然数商）。以 160 位 Arb 对 `exp(L/2)` 两端唯一取整，[46,50] 对应 `9744803447 ≤ n ≤ 72004899337`，[105,108] 对应 `63162643790037920251405 ≤ n ≤ 283075330327469390044206`。负格的每笔振荡为零，主价与误差在同一高度合收。末端误差用最后高度支付，内部误差只乘相邻高度之差的绝对值。闭行共用端点时各行各守其账。[有理收据](lean/LegendreP2/Proofs/G25/DataCodec.lean)　[结点的实数语义](lean/LegendreP2/Proofs/G25/KnotsReceipt.lean)　[商窗恒等式](lean/LegendreP2/Proofs/G25/Quotient.lean)

**交付定理的完整签名。** 以下在 `namespace LegendreP2.Proofs.G25` 与 `open LegendreP2.Skeleton` 下读取。`type_of%` 取既有声明的类型。每个入口后的匿名 `example` 都把已提供全部新增参数的函数直接赋给骨架原类型。原参数与返回命题保持原顺序。[L7 实现](lean/LegendreP2/Proofs/G25/HybridGrant.lean)　[L9 实现](lean/LegendreP2/Proofs/G25/LowOuter.lean)

~~~~lean
theorem hybridLowGrant
    (parts : type_of% positiveParts) (residue : type_of% residue_mass)
    (table : type_of% lowTableChecks) (split : type_of% squareSplit_sound)
    (wheel : type_of% wheelCap_sound) (geom : type_of% band_geometry)
    (degree : type_of% degreeOK_of_test)
    (root : ∀ i, LegendreInputs.PrimeEstimates → RosserAPI → ColumnJob i .root)
    (marked : ∀ i, LegendreInputs.PrimeEstimates → RosserAPI → ColumnJob i .marked)
    (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI)
    (smooth : type_of% lattice_smooth) (s : LowRow) (hs : s ∈ lowRows)
    (hf : s.method = .hybrid) (n : ℕ) (hn : 1 ≤ n) (hc : s.band.Contains (logX n)) :
    s.band.unitMass n * s.band.grant ≤
      positiveTotal n s.band.delta (s.band.kernel n) - badTotal n s.band.delta (s.band.kernel n)
~~~~

~~~~lean
theorem lowOuterReceipts (table : type_of% lowTableChecks)
    (geom : type_of% band_geometry) (degree : type_of% degreeOK_of_test)
    (mask : type_of% wheelMask_bound) (lp : type_of% wheelLP_bound)
    (wheels : ∀ i, (type_of% wheelMask_bound) → (type_of% wheelLP_bound) →
      (type_of% wheelCap_sound) → RemainingWheelJobs i)
    (squares : ∀ i, LegendreInputs.PrimeEstimates → SelbergAPI → RemainingSquareJobs i)
    (pe : LegendreInputs.PrimeEstimates) (sq : SelbergAPI)
    (wheel : type_of% wheelCap_sound) (s : LowRow) (hs : s ∈ lowRows) :
    ∃ p : NegativeReceipt, p.check s.band = true ∧
      ∀ n : ℕ, 1 ≤ n → s.band.Contains (logX n) →
        p.Knots s.band n ∧ ∀ b ∈ p.blocks,
          (b.method = .wheel ∨ b.method = .phaseSquare) ∧ b.oscillation = 0 ∧
          stepsFit b.lo b.steps b.hi = true ∧ ∀ e ∈ b.steps, singletonPaid s.band n e
~~~~

L7 新增的项目前件来自 G23 的 L0a、G16 的 F2a、G21 的 L10b/T2a/C4d、G24 的 L4/L3。组内前件为每个混合行的根栏与标记栏，共 14 项。原有的 `pe/rs/smooth` 按骨架保留。L9 新增的项目前件是 G21 的 L10b/T2a/C4d 和 G24 的 F1a/F1b。组内两族前件分别取 `RemainingWheelJobs` 和 `RemainingSquareJobs`，逐行的 n、q、半开边界与价格见第四节。原有的 `pe/sq/wheel` 按骨架保留。G03 供 `PrimeEstimates`，G08–G11 提供 Rosser 接口。完整 Selberg 接口包括 G12–G16 的筛界及 G07 的 W3。两条终定理都带组内显参。

两条优先行使用的整行条件定理，以及 16 格全称实价定理，完整声明如下。前两条的 G25 剩余工单在第四节计数。第三条只显传 G21 的 L10b/T2a/C4d 与 G15 装配的 SelbergAPI。

~~~~lean
theorem bounds46_50_of_remaining (parts : type_of% positiveParts) (table : type_of% lowTableChecks)
    (pe : LegendreInputs.PrimeEstimates) (sq : SelbergAPI) (rs : RosserAPI)
    (geom : type_of% band_geometry) (degree : type_of% degreeOK_of_test)
    (block : type_of% block_of_singletons) (abel : type_of% NegativeReceipt.bound)
    (dom : type_of% finiteTagDomain) (ratio : type_of% continuousTagRatio)
    (split : type_of% squareSplit_sound)
    (columns : type_of% allTagColumns) (bad : type_of% allTagBadCap)
    (wheels : RemainingWheelJobs 18) (squares : RemainingSquare46)
    (n : ℕ) (hn : 1 ≤ n) (hc : fixed46Row.Contains (logX n)) : fixed46Row.Bounds n
~~~~

~~~~lean
theorem bounds105_108 (parts : type_of% positiveParts) (table : type_of% lowTableChecks) (pe : LegendreInputs.PrimeEstimates) (sq : SelbergAPI)
    (geom : type_of% band_geometry) (degree : type_of% degreeOK_of_test)
    (block : type_of% block_of_singletons) (abel : type_of% NegativeReceipt.bound)
    (split : type_of% squareSplit_sound) (wheel : type_of% wheelCap_sound)
    (root : ColumnJob 0 .root) (marked : ColumnJob 0 .marked)
    (w : RemainingWheelJobs 31) (ph : RowSquareJob 31) (n : ℕ) (hn : 1 ≤ n)
    (hc : (frozenRow 31).band.Contains (logX n)) : (frozenRow 31).band.Bounds n
~~~~

~~~~lean
theorem fixed46Square_paid (table : type_of% lowTableChecks)
    (geom : type_of% band_geometry) (degree : type_of% degreeOK_of_test)
    (sq : SelbergAPI) {j c : ℕ} (hj : 21 ≤ j ∧ j ≤ 36)
    (he : (packedRow 18).codes[j]? = some c) (n : ℕ) (hn : 1 ≤ n)
    (hc : fixed46Row.Contains (logX n)) : singletonPaid fixed46Row n (rowStep 18 c)
~~~~

**有限数据与真实结点。** 前 31 行取 V8 的 27,189 格，后七行取 V10 补录的 9,112 格。每条收据将原表的主价和误差相加。生成器用有理数解码每个端点、两种半径、选支、高度与小端误差。Lean 中独立验算半开覆盖、非负费用和完整 Abel 预算。`Knots` 对每个合法 n 成立。当 `τ*lo*t ≥ 7` 时依次使用 G03 的 7、11、23 档严格左前缀。小端以 F8 的逐素数前缀、经核验的对数包络和 11 档定标延拓。对数增量用 `u=(hi-lo)/(hi+lo)` 的有理奇次展开留尾。最小的 `cost − amount` 出现在第 6 行 [21,22]，为 `154484633090841070815921107 / 10^35`。第 19、32 行的 Abel 金额分别约 2.02543421402901494、2.33842442120192520，均向原 cost 支付。[逐行精确分数](receipt_totals.tsv)　[导出程序](generate_receipts.py)　[V10 全组审阅](../V10_review_skeleton/REPORT.md)

**两条优先行的原证书复跑。** 在任务根用规定的解释器执行 `python -X utf8 -B ../S9_below_130/certificate_s9.py --slab 46 50 --slab 105 108`，用时 77.29 秒，退出码 0。原 S9 算法分别报出严格裕量大于 0.007018303334 和 0.039466925791。第一行使用 586 个轮格、312 个平方格，第二行使用 381 个轮格、885 个平方格。程序重放的证据覆盖选支、向外舍入、实数预算的计算。把预算应用于任意实际整数窗和实际素数的 Lean 责任见第四节。[本次运行记录](priority_arb_replay.log)

**真实平方与余对。** 给定实际 n、q 和表中半径 a、c，令 S 为 `gramSupport (r.cut n a) (r.cut n c)`。G12 的最优平方和 G14 的最小公倍数合并把实际平方质量写为

```text
K * ((1−δ)·2n / (q·gram S) + squarePhase r n q S).
```

相位和在原窗中沿 `q*d`、零余数格点取值，保留合并系数的符号。不在 S 的内素数 p 满足 `w(p) ≤ W−w(q) ≤ K`，余对系数恰为零。余下各 p 的系数为 `max 0 (w(p)−K*(1+selbergCoeff S p)^2)`，分别乘原窗沿 pq 的商质量。给定同一份 K、相位价和逐 p 商价，即可独立派发相位、商计数、总预算三个子任务。[平方主项](lean/LegendreP2/Proofs/G25/SquarePrice.lean)　[余对恒等式](lean/LegendreP2/Proofs/G25/PairPrice.lean)　[三项作业](lean/LegendreP2/Proofs/G25/PhaseJobs.lean)

**两次完整外部核对。** 在第 1 和第 6 行直接从 q 整除原整数的商窗算梯形权。写 `h=2n`、`δ=a/b`。商点 v 的权乘 ah 后是整数 `min(ah, b(vq−n²), b(n²+h−vq))`。用 2 至 23 的素数做预筛，把存活位的计数及一次矩作前缀，逐对比较整数。格端以外向定点包络筛查，歧义处用整数幂比较。正部另枚举根筛与坏平方支撑，再对每个实际原窗求下界。行 1 有 1,570 个 n、1,933,442 个实际 (n,q)；行 6 有 23,559 个 n、101,142,259 个实际 (n,q)。在这两行，归一化正部减坏部至少分别为 `595444521503/422521380144` 和 `3650845385173/2405949480000`。完整实际计数、候选对数和最紧比较见原始日志。[外部检查器](audit_small_row.py)　[逐行结果](audit_small_rows.log)　[整数分子与原窗的 Lean 桥](lean/LegendreP2/Proofs/G25/AuditWeight.lean)

**最紧行的固定平方。** 零基 `21..36` 的全部外素数满足 `q/(2n) ≤ 1/20000000`、`600 ≤ k.cut q`，且原扣款振幅至多 `685/1000`。在同一真实窗取 `S = gramSupport 1200 600`。以平方自由自然数及 φ 的精确有理倒数求和，得 `gram S ≥ 831/100`。对每个可能的支撑素数 p，核对 `w(p) ≤ (685/1000)(1+λp)²`，使原扣款中的余对项逐个为零。有符号平方的剩余相位用格点平滑上界和 `∑ i∈S, i ≤ 1200²/2` 支付。代入全段共同的 `δ=11/50` 和 `log D ≤ 259/10`，每格所需高度至多

~~~~text
(685/1000)(259/10) [ 1/(831/100)
  + (1200²/2)² / (20000000² · 4 · (11/50) · (1−11/50)) ] < 217/100 .
~~~~

左边恰为 `51536822071/23766600000`。独立按素因子枚举得到 643 个支撑整数、90 个待比较的素数，余对比较的最小差出现在 p=79。这 16 格的原高度最小值为 `217645418068153/10^14`，在第 36 格。这里选用新的定宽平方上筛；L9 冻结的格子、方法类别、Abel 高度和结点取同一份收据，半径是估价证明中的辅助见证。[常数及格域](lean/LegendreP2/Proofs/G25/FixedDomain.lean)　[Gram 与余对系数](lean/LegendreP2/Proofs/G25/FixedSquareData.lean)　[逐素数装配](lean/LegendreP2/Proofs/G25/FixedSquare.lean)　[独立有理重算](fixed_square46.py)　[结果](fixed_square46.log)

**编译与复核。** 在本任务根目录执行以下 PowerShell 命令。`--build Audit` 将 `LEAN_NUM_THREADS` 设为 1，编译导入所有 58 个 G25 模块的审计入口。`--export` 先核对 L7、L9 原参数至结论的逐字一致性，再运行 `lake env lean -j1 --stdin` 读取各定理的公理，最后导出所列定理共同依赖的证明项，交给独立内核重检。

```powershell
$pyG25 = 'D:\UGit\AI4S\.venv\Scripts\python.exe'
& $pyG25 -X utf8 -B generate_receipts.py --check
& $pyG25 -X utf8 -B fixed_square46.py
& $pyG25 -X utf8 -B verify_g25.py --build Audit
& $pyG25 -X utf8 -B verify_g25.py --export
```

38 行逐行 `decide +kernel` 编译用时 995 秒，含 Lake 启动共 1011.10 秒。续做的联合入口 `DataAllChecks` 用时 80.35 秒，最紧行的 `FixedJoin` 连同其未缓存依赖用时 132.49 秒，最终 `Audit` 增量构建用时 65.34 秒，退出码 0。计时文件保留了修正前的失败记录。[逐行验算](resume_perrow.log)　[逐次构建计时](build_resume_timing.log)　[最终联编日志](resume_Audit.log)

42 条审计定理的共同闭包导出用时 29.778 秒。检查器在导出文件中逐个找到了这 42 条定理声明。闭包大小为 262,005,558 字节，SHA-256 为 `f0a0bf379aa90e0b5e2cf8305ddab17e5600a13f558df3c89266985201c1d293`。独立内核 `con-ron --verified --jobs=1` 接受了全部 42,066 条声明记录，用时 698.443 秒，退出码 0。[闭包与内核重放记录](crosscheck.json)

Nanoda 单线程首次重放在 117.554 秒后报告 Windows 主线程栈溢出，退出码为 `0xC00000FD`。改用绑定在一个逻辑核心的工作线程栈，28.442 秒后工作线程仍因栈溢出退出。两次 Nanoda 均未给出核验结论。恢复时执行 `verify_g25.py --export --resume`，脚本重新核对导出 SHA-256 后才会复用成功的 con-ron 记录，并以 `leanchecker --from-export` 对同一证明项作原生内核重放。两次重新导出分别用时 44.178 秒和 29.162 秒，三份导出的散列相同。[首次重放日志](crosscheck_first.json)

`leanchecker --from-export` 用时 871.223 秒，报告 `Lean default kernel accepts the solution`，退出码 0。查询 `leanchecker --help` 时曾短暂触发该工具默认的并行 `.olean` 扫描，发现后已停止。上述验收用时只计指定模块的单线程编译与指定导出文件的重放。[各内核的原始返回信息](crosscheck.json)

## 3　证据等级

- **严格（实际执行的有限整数及球算术）**　第 1、第 6 行上述全窗穷尽，有理预算重算，七行正栏价格向下、费用向上取整。在原算法使用的解析估计与这些数值之间，仍须逐个验明全域假设。[正栏回算](positive_prices.py)　[回算日志](positive_prices.log)
- **严格（数据重建）**　本次运行 `generate_receipts.py --check` 从 V8 的前 31 行和 V10 的后七行重算了每个端点、选支、费用、编码和整行金额。生成的 Lean 数据及 38 行总表与续做时留下的文件逐字相同。21,795 格选轮，14,506 格选平方。[重建日志](receipt_regeneration.log)
- **严格（Lean 与 con-ron）**　58 个模块已通过联编。`#print axioms` 实查了 42 条声明，包括 L7、L9、有剩余格前提的两行 `Bounds`、16 个真实平方格和两行的真窗轮界。检出的公理均在 `propext`、`Classical.choice`、`Quot.sound` 三项内，无 `sorryAx`。这些声明及其完整依赖已由 `leanchecker --from-export` 和 `con-ron --verified --jobs=1` 接受。L7、L9 量化的组内价格前提逐项列于第四节。[原始公理输出](AXIOMS.txt)　[复核日志](crosscheck.json)
- **书面证明未复核**　S7/S8 的完整细矩、受限 Gram、有限轮 LP 与原始相位极值表进入每个实格的全部推导。V10 的实窗抽查和这里的短格证明均有明确覆盖域。
- **未核实**　剩余行或格在所有 n、q 的实际价格。原骨架 L7、L9 的无附加假设版本，以及把它们接入全项目主定理后的闭包。此处没有用 RH 或 GRH。

## 4　未完成与风险

每个 L9 任务用一基行号 NN，Lean 索引用 `i=NN−1`，格索引用零基 j。将 j 分给不同工作者时，用 `(packedRow i).codes[j]?` 定位原记录。W-NN 支付该行轮格，S-NN 支付该行平方格；它们在同一份固定收据上汇合。第 1、6 行的外部穷尽仍需要可信的内核检查器或等价数学证明，才能替代正式的行参数。

下表先扣除模 6 的短格，列出原始分工基数。两条优先行再按下表之后的索引清单扣除新增结果。其他 36 行的规模直接取表中 W、S 两列。全表的 1,903 个短格由有理脚本逐格列出；Lean 的 `shortCheck_paid` 对任一检查成功的格给全窗定理，两条优先行的 38+23 个短格另经内核逐索引验真。按这一派工口径，全组还需处理 19,737 个轮格与 14,490 个平方格。[短格重放](wheel_dispatch.py)　[逐索引内核检查](lean/LegendreP2/Proofs/G25/PriorityCells.lean)

|工单编号|闭区间 L|总格数|六轮短格|其余轮格 W|其余平方格 S|不同半径对 (a,c)|
|---|---|---:|---:|---:|---:|---:|
|W-01 / S-01|[75/4,19]|757|106|651|0|0|
|W-02 / S-02|[19,77/4]|764|103|661|0|0|
|W-03 / S-03|[77/4,39/2]|795|114|681|0|0|
|W-04 / S-04|[39/2,20]|801|111|690|0|0|
|W-05 / S-05|[20,21]|815|106|709|0|0|
|W-06 / S-06|[21,22]|822|101|721|0|0|
|W-07 / S-07|[22,23]|830|82|748|0|0|
|W-08 / S-08|[23,24]|833|78|755|0|0|
|W-09 / S-09|[24,25]|843|107|736|0|0|
|W-10 / S-10|[25,26]|837|73|764|0|0|
|W-11 / S-11|[26,28]|837|68|751|18|3|
|W-12 / S-12|[28,30]|843|63|735|45|6|
|W-13 / S-13|[30,32]|843|59|713|71|10|
|W-14 / S-14|[32,35]|856|54|802|0|0|
|W-15 / S-15|[35,37]|882|51|799|32|4|
|W-16 / S-16|[37,40]|882|47|716|119|15|
|W-17 / S-17|[40,43]|884|45|647|192|24|
|W-18 / S-18|[43,46]|894|41|602|251|32|
|W-19 / S-19|[46,50]|898|38|548|312|39|
|W-20 / S-20|[50,54]|909|36|521|352|44|
|W-21 / S-21|[54,58]|914|33|473|408|51|
|W-22 / S-22|[58,62]|914|31|413|470|100|
|W-23 / S-23|[62,66]|927|28|389|510|109|
|W-24 / S-24|[66,70]|939|28|363|548|110|
|W-25 / S-25|[70,74]|939|26|343|570|115|
|W-26 / S-26|[74,78]|939|24|337|578|112|
|W-27 / S-27|[78,83]|945|23|305|617|121|
|W-28 / S-28|[83,88]|952|22|286|644|124|
|W-29 / S-29|[88,94]|965|20|268|677|126|
|W-30 / S-30|[94,100]|965|18|251|696|127|
|W-31 / S-31|[100,105]|965|17|239|709|123|
|W-32 / S-32|[105,108]|1266|23|358|885|149|
|W-33 / S-33|[108,112]|1278|23|342|913|162|
|W-34 / S-34|[112,114]|1293|22|339|932|145|
|W-35 / S-35|[114,118]|1300|22|324|954|169|
|W-36 / S-36|[118,122]|1314|21|313|980|173|
|W-37 / S-37|[122,125]|1327|20|307|1000|170|
|W-38 / S-38|[125,130]|1334|19|292|1023|180|

第 19 行的平方格在零基索引 `21..332`，轮格为 `0..20` 和 `333..897`。原来的 38 个短轮格为 `846..883`。新增模 210 的窗口覆盖 `725..820, 831..838` 共 104 格，固定平方覆盖 `21..36` 共 16 格。对应的剩余作业为 W-19 的 444 格与 S-19 的 `37..332` 共 296 格。[有余量工单的整行入口](lean/LegendreP2/Proofs/G25/FixedJoin.lean)

S-19 的下一格是 `j=37`，区间为 `[9/32,169/600)`，原高度为 `2056291779256621/10^15`，小于前 16 格统一推导所给的 `51536822071/23766600000`。该格记录的两个平方指数均为 `262989/953120`。已找到可形式化的定宽替代：取 `R=1450, C=800, K=269/400`，真实支撑的一次矩为 `541108`，Gram 下界为 `2133/250`。逐个比较 120 个支撑内候选素数，均足以使余对项为零。以 `2n/q ≥ 23700000` 代入相位界，所需高度至多 `22004810196097351/10709556000000000`，比冻结高度低约 `0.00160247`。这些数值已由有理与球算术核对，仍需在 Lean 接到 `squarePhase_le_supportMoment`、`singletonPaid`。同一组参数在 `j=38` 的估价比原高度高约 `0.00024676`。两格均计入 S-19 的 296 个待证格。[第 37、38 格的精确分数与端点包络](fixed_square46.log)

第 32 行原有短轮格为 `1241..1263` 共 23 格。新增模 210 的格为 `1167..1197, 1201..1204, 1206..1212, 1219..1223, 1231..1234` 共 51 格。W-32 还余 307 格，S-32 还余 885 格。W-NN 的统一 Lean 入口为 `RemainingWheelJobs i`。S-19 的专用类型为 `RemainingSquare46`，其余行使用 `RowSquareJob i`。L9 的每行装配从这两族前件推出同一冻结收据。[准确索引与轮算子](lean/LegendreP2/Proofs/G25/PriorityProfile.lean)　[两族前件](lean/LegendreP2/Proofs/G25/LowOuter.lean)

W-19 内可先派 `821..830, 839..845, 884..897` 的 31 格；W-32 同法有 25 格。其分层积分的有理预算已算过，仍需把每一层的真实平移窗宽接入 `quotientMass_le_wheel_layers`。这 56 格均计在上面的剩余量中。G24 的模 2310 余段上界还可供 W-19 的 `698..724` 使用，须检查该段实际筛顶超过 11 及其价格。[分层候选索引](wheel_profile.log)　[分层窗口定理](lean/LegendreP2/Proofs/G25/WheelLayers.lean)　[G24 的模 2310 上界](../G24_wheel/lean/LegendreP2/Proofs/G24/Wheel2310.lean)

|组内编号|精确 Lean 陈述与交付内容|规模与项目依赖|
|---|---|---|
|W-NN|[Negative.lean](lean/LegendreP2/Proofs/G25/Negative.lean) 的 `RowWheelJob i`、`WheelCountJob r e`。对每个未由短轮支付的轮格，比较同一窗的 `(k.W-k.w q)*quotientMass` 与原高度。|上表 W 列；G24 的 L3 或 F1a/F1b，所选 LP 的 `primalOK` 和 `boundsOK` 由该工单核证。缩短窗用全平移上界，层集积分则要逐层给宽度上界。|
|S-NN-E|[PhaseJobs.lean](lean/LegendreP2/Proofs/G25/PhaseJobs.lean) 的 `PhaseErrorJob r e a c t`。给实际 S 的带符号锯齿和上界 `t.phase n q`。|每个平方格一项，可按上表半径分批。G14 的 G4a–c、G15 的 G5、G16 的 F2a–c；取 OtherPhase.lean 的 groupedPhasePrice 时，phaseErrorJob_grouped 已由 F2c 支付本项，S-NN-B 仍须把所得有限极值和接到实际高度。改取原 210 周期分类矩时，须核证对应数值界。|
|S-NN-P|同文件 `PairCountJob r e a c t`。仅对 `p ∈ pairSupport` 且系数严格正的 p 支付实际 pq 商窗。|同上；G12 的 G3 消去互斥事件，逐 p 选择 G24 轮界或另一层 G12–G16 平方及 G03 的素数前缀。|
|S-NN-B|同文件 `PhaseBudgetJob r e a c t`。把 Gram 主项、相位误差和逐 p 非负余对加到原高度。三个作业由 `rowSquareJob_of_prices` 接入 `RowSquareJob i`。|同上；G12 的 G1、G13 的 G2a/b，必要时另证小半径受限分母，G21 供几何。三份作业共享同一半径及定价函数。|
|P-NN-R、P-NN-M|[Positive.lean](lean/LegendreP2/Proofs/G25/Positive.lean) 的 `ColumnJob i .root/.marked`，此 i 为 NN−32。先固定 n 到 `OddPolynomial` 的整套选择，再分别交 [ColumnJobs.lean](lean/LegendreP2/Proofs/G25/ColumnJobs.lean) 的 `ColumnPointwise`、`ColumnMain`、`ColumnFee`。|G03 的 I7、G06 的 W0（标记权非负）、G08–G11 的标签与 Rosser 估计及 F3 支撑计数、G16 的 F2a/F2b。同一列的有符号主项与绝对费用使用同一个多项式。HybridBoundary.lean 将合法层比接到 R23/R4，ColumnSupport.lean 和 ColumnDensity.lean 将两个真实格点费接到支撑计数；冻结的数值上、下界由各栏补齐。|

|NN（正部）|闭段|根树数|标记正格数|三栏对 grant 余额，单位 10⁻¹⁴|
|---:|---|---:|---:|---:|
|32|[105,108]|1|249|613978|
|33|[108,112]|1|239|642927|
|34|[112,114]|1|230|384193|
|35|[114,118]|1|225|340951|
|36|[118,122]|1|220|751125|
|37|[122,125]|1|210|391739|
|38|[125,130]|1|207|737073|

正栏还缺一层选择证明。`hybridBoundary64` 估计标签平均值 `tagMean`。要完成 `ColumnMain`，须为每个实际 n（标记栏还需每个 p）选出符合 R25 的标签，或将平均系数构成多项式并证明其逐点界和实际格点费用。主项和费用必须使用同一套系数。G11 的尾引理还需适用 K 的第 64 层实际范数，F3 支撑递推还需定点密度与上取整状态表。G15 的有限双和、G13 的一般 Gram 估计分别要接到所用的周期表、小半径前缀。低段冻结方法没有调用 G17–G20 的 Fourier 分支或 G26 的无穷尾。L8/T1n（G22）在由逐素数收据进入整行负笔时使用。[S9 解析分支](../S9_below_130/PROOF.md)　[S8 有限轮](../S8_close_seam/FINITE8.md)　[38 行分配边界](wheel_dispatch.tsv)
