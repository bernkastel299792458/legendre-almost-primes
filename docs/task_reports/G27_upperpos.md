# G27　S8、S7、S5 的正筛三栏

## 1. 结论

- **U1c 完成。** 九条 S5 行，包括从 950 开始的无穷行，均已证得真实窗口的坏平方上界。定理与骨架逐字相同，无新增假设。
- **U1a、U1b、U1d 完成条件归约。** U1a/b 接收逐行、逐格的筛估计。U1d 核验了 71 组收据并证完其中 18 个坏平方栏，剩余前件为 70 行的根栏、标记栏及前 53 行的坏平方栏。
- 全部 80 行按 `grant−cost` 排序，最紧的是 S7 **[339,340]**，余量为 **6007/100000000**。若只比较中段正收据与 grant 的舍入差，最紧的是 S8 **[204,207]**，差为 **961/25000000000000**。本次以第一种口径选择攻关行。
- **S7 [339,340] 端到端证完。** 对每个落在该行的平方窗口，净正部至少为 \(3.02952353\,\mathrm{unitMass}\)。根、标记和坏平方共用原收据，只用 U1d 原有的四项输入。
- 剩余工作共 782 项，S8 有 161 项、S7 有 32 项、S5 有 589 项。每条派工命题都已在 Lean 中通过类型检查，表中列出具体格、规模和依赖。[派工明细](dispatch.tsv) · [类型检查日志](dispatch_check.log)

## 2. 依据

**陈述、域与价格方向。** 已读三份 COMMON、项目交接、F1 索引及 V10 关于 U1、R4、Gram/矩、尾行、实际分栏和 Abel 预算的审阅。四个目标共用 `L=log(n²)`、`D=exp(τL)`、`unitMass=(1−δ)2n/(τL)`，根、标记为下界，坏平方为上界。根筛到 Z，标记在 [z,Z) 中去掉一份 p 再筛到 Z，最低坏平方按最小素因子收费。S5 的 δ=0，S8 的曲率 13/10 行使用同一曲率的坏价。闭行可以重叠，U1d 对给定行先选 p，三个 Job 才量化行内的 n。两条左端为 200 的行分别占不同索引。38 行 36,301 细格属于低段负部 G25，不提供本组任一真窗正栏。没有发现四个原陈述的反例。原文及定义见 [Bands.lean](lean/LegendreP2/Skeleton/Bands.lean)、[BandsTasks.lean](lean/LegendreP2/Skeleton/BandsTasks.lean)、[V10 审阅](../V10_review_skeleton/REPORT.md)。

对每条行，`upperRow_has_window` 取 \(n=\lceil\exp(r.lo/2)\rceil\)，证明 \(1\le n\) 且 \(r.\mathrm{Contains}(\log(n^2))\)，包括无穷末行。\(e^{1/2}\ge 1+1/2\) 和 \(e^{r.lo/2}\ge2\) 吸收向上取整增加的不到一个单位。两个最小余量和相应的取等行也有 Lean 证明。[InhabitedRows.lean](lean/LegendreP2/Proofs/G27/InhabitedRows.lean)

**四个交付定理的完整 Lean 陈述。** 公共命名空间为 `LegendreP2.Proofs.G27`，已 `open LegendreP2.Skeleton`。U1c 保留完整原签名。其余三条在原参数前增加下列显式前件，随后逐字保留原参数及结论。U1a、U1b、U1d 均仍有本组数学工作待消去。[U1a/b](lean/LegendreP2/Proofs/G27/S5Columns.lean) · [U1c](lean/LegendreP2/Proofs/G27/BadRows.lean) · [U1d](lean/LegendreP2/Proofs/G27/TightPaidSlab.lean) · [四个类型测试](lean/LegendreP2/Proofs/G27/Audit.lean)

```lean
theorem s5RootPrices
    (rows : ∀ i, LegendreInputs.PrimeEstimates → RosserAPI → FourierAPI → TailControl → S5RootReplay i)
    (h : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI)
    (tail : TailControl) (r : BandRow) (hr : r ∈ s5Rows) : RootJob r (s5Positive r)

theorem s5MarkedPrices
    (rows : ∀ i, LegendreInputs.PrimeEstimates → RosserAPI → FourierAPI → TailControl → S5MarkedReplay i)
    (h : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI)
    (tail : TailControl) (r : BandRow) (hr : r ∈ s5Rows) : MarkedJob r (s5Positive r)

theorem s5BadPrices (sq : SelbergAPI) (tail : TailControl) (r : BandRow) (hr : r ∈ s5Rows) :
    BadSquareJob r (s5Positive r)

theorem middlePositiveTable
    (roots : ∀ i, i ≠ tightIndex → LegendreInputs.PrimeEstimates → RosserAPI →
      SelbergAPI → FourierAPI → MiddleRoot i)
    (marks : ∀ i, i ≠ tightIndex → LegendreInputs.PrimeEstimates → RosserAPI →
      SelbergAPI → FourierAPI → MiddleMarked i)
    (bads : ∀ i : MiddleIndex, i.val < 53 → SelbergAPI → MiddleBad i)
    (stage : UpperStage) (hstage : stage ≠ .s5)
    (h : LegendreInputs.PrimeEstimates) (rosser : RosserAPI) (sq : SelbergAPI) (fourier : FourierAPI)
    (r : BandRow) (hr : r ∈ stage.rows) :
    ∃ p : PositiveReceipt, PositiveRegistration r p
```

**U1a、U1b 的九行分解。** 从 S5 原单文件证书的内嵌方案读取筛端、总水平、B+ 轴方向及截断指数；逐项与 `positive_ledger.csv` 的格边、水平、方法核比。九行共用四套方案。取原日志的 `base,positive` 球左端及 `root_abs,root_extra,positive_abs,positive_B` 球右端作有理数。`s5Frozen` 在内核中逐格验半开覆盖，逐行验两个不等式

\[
r_{\rm price}\le B_0-E_0-E_{\rm deduct},\qquad
m_{\rm price}\le B_p-E_{\rm abs}-E_{B+}.
\]

对每行每栏先给同一个模型 `v : S5Model`，其 `base n, main n c, error n c` 是未归一的实数。根的真实格量为两筛端之间的根筛和之差。标记的真实格量为按素因子、在商上筛到原 Z 的两个前缀之差。`s5Chain_sum` 对这些真实量望远镜求和，`markedPrefix_start/stop` 将两个端点直接接回骨架。根基底误差、整条根扣回的误差、标记绝对误差与标记 B+ 误差分别付款。主项保持全行相加，容许相邻细格使用同一个 Abel 跳差。单格 CSV 报出的局部两端费用没有被相加当作原全局价。完整定义及归约见 [S5Plan.lean](lean/LegendreP2/Proofs/G27/S5Plan.lean)、[S5Data.lean](lean/LegendreP2/Proofs/G27/S5Data.lean)、[S5Columns.lean](lean/LegendreP2/Proofs/G27/S5Columns.lean)。

**U1c 与中段 18 行坏平方。** 写 \(e=\tau L_0,\ell=\tau L,z=\exp(a\ell),W=U-V\)。用 G07 的 W3，即骨架已有参数 `sq.bad`。有理测试验证 `r.Admissible`、\(6\le L_0\)、\(a e\ge1\)、\(a\tau\le1/3\) 及其余正性门槛。对 \(t=\log(z-1)\) 有 \(0\le t\le a\ell\)，故二次项除以 \(\ell^2\) 后至多为 \(a^2+2a/e+2/e^2\)。指数切线界控制 \(\ell/(z-1)\) 及 \(\ell e^{-L/6}\) 在整个射线的值；\(1+1/n\le2\)。取 \(Z_*\le e^{ae}, T_*\le e^{L_0/6}\)，内核最终检验

\[
2We/T_*+
9\,\mathrm{curve}\,(U-1/3)(a^2+2a/e+2/e^2)e/(Z_*-1)
\ \le\ (1-\delta)\,p.\mathrm{bad}.
\]

F4 的 `expPoint_sound`、有理向下舍入和八次平方提供这两个指数下界。证明包含实际 W3 所需的 `k.Valid`、\(e^1\le z-1\) 和 \(z\le x^{1/3}\)。`tail : TailControl` 保留骨架原签名，本证法不调用它。`middleBadTests` 在中段索引 53 至 70 检验同一条件，含 S8 [325,339] 和全部 S7。相应 27 份 BadSquareJob 均对全行 n 成立。[BadCheck.lean](lean/LegendreP2/Proofs/G27/BadCheck.lean) · [MiddleBad.lean](lean/LegendreP2/Proofs/G27/MiddleBad.lean)

**U1d 与最紧行。** `middleRow i` 为 `s8Rows ++ s7Rows` 的第 i 项。V10 的 71 组分子均按 \(10^{14}\) 归一，Lean 验证每一项的左右端、曲率及 `p.check r=true`。54 个 S8 方案分别保留根和标记所选的 g；17 个 S7 方案均取 g=11。零基索引 54（第 55 行）的根、标记、坏平方分子依次是 \((279495208909384,23459604591441,2459728693)\)，净价高于 grant 的精确差为 \(193033/25000000000000\)。该行有 \(a=7/100,b=37/200,\tau=13/25,c=131/800,T_b=T_p=317/678\)。根基底在 \(D^c\)，扣回半开后缀到 \(D^b\)。标记 15 粗格中 3 格用绝对支撑计数、12 格用有限 Fourier，193 个细格共用一次 Abel 标定。原始算法按 160 位 Arb 重放，源算法选出的方向与截断 K 在 [replay_339.json](replay_339.json)，向外定点表在 [TightData.lean](lean/LegendreP2/Proofs/G27/TightData.lean)。[V10 三栏原表](../V10_review_skeleton/middle_positive.tsv) · [MiddleData.lean](lean/LegendreP2/Proofs/G27/MiddleData.lean)

| [339,340] 已验证的量 | 界（以 unitMass 为单位，分母均为 \(10^{24}\)） | 对实际对象的依据 |
|---|---:|---|
| 初始根树的绝对格点费用 | ≤ 58674294021213248623 | 奇商类模数为 \(2pd\)。即使 \(p\mid d\)，仍按 \(pd\mid m\) 处理。每个保留子集单射到一个真实奇平方自由模数。模 22050 的区块用模 2、9、25、49 的余数计数。 |
| 34 格根扣回主高度的素数和 | ≤ 366441632945699403240503 | 对行内每个 n 的半开素数轴求和，调用 `pe.h11/h23`，保留首尾及内部跳差。 |
| 193 格标记主高度的素数和 | ≥ 234763331249995073735638 | 用负高度运行同一有向 Abel 检查器，得到实窗的下界。 |
| 193 格标记绝对误差高度的素数和 | ≤ 613940907995127334 | 复用同一组严格素数前缀，求有理上包。实际支撑与壳估计将各格余项接到这份预算。 |

对上述后三个总价分别向安全方向多留 \(10^{-18}\)。`tightColumnPrices` 用有理数验证加上 34+15 个分组费用后仍满足原收据。`tightFullBound` 给出同窗真实 `positiveTotal - badTotal` 的下界 \((302952353/10^8)\,\mathrm{unitMass}\)。中间不依赖 G28 的负部。局部桥及其完整签名见 [TightWindow.lean](lean/LegendreP2/Proofs/G27/TightWindow.lean)、[OddLattice.lean](lean/LegendreP2/Proofs/G27/OddLattice.lean)、[SupportFee.lean](lean/LegendreP2/Proofs/G27/SupportFee.lean)、[HardSupport.lean](lean/LegendreP2/Proofs/G27/HardSupport.lean)、[TightPrimeSum.lean](lean/LegendreP2/Proofs/G27/TightPrimeSum.lean)、[TightAbelCalc.lean](lean/LegendreP2/Proofs/G27/TightAbelCalc.lean)、[TightKnots.lean](lean/LegendreP2/Proofs/G27/TightKnots.lean)、[TightPrimePaid.lean](lean/LegendreP2/Proofs/G27/TightPrimePaid.lean)。

对最紧行，`tightSieve_of_methodJobs` 已把原先的基底、34 个扣回格与 15 个标记格同时归约到 228 项 Rosser 层价和 46 个实际素数壳费用。基底与三个绝对标记块的余项用支撑数支付。每个 Fourier 块先定一套树标签；标记块只对格点误差为负的素数子集收费，壳界覆盖该子集。有限频率和使用 Vaaler 权反射和 Fejér 三角项的精确和。严格前缀与右闭半盒相接时平移两个端点并保留原对数门槛。`tightFullJobs` 用混合网格的层价定理支付 228 项，用素数半盒计数与向外舍入支付 46 个壳费用。`tightFullRegistration` 将根和标记与同窗坏平方上界合并。[方法装配](lean/LegendreP2/Proofs/G27/TightMethodJobs.lean) · [共同标签](lean/LegendreP2/Proofs/G27/HybridWitness.lean) · [有符号标记和](lean/LegendreP2/Proofs/G27/MarkedFourier.lean) · [频率和](lean/LegendreP2/Proofs/G27/SlabMoments.lean)

最紧行的两个最终接口如下。第一个给出同一收据的根、标记、坏平方三栏，第二个将三栏合成真实窗口的净正部下界。四个参数与 U1d 已有的四项数学输入相同。具体用到 G03 的维数、调和前缀与半盒计数，G08–G11 的 Rosser 标签、递推与余尾，G16 的同余类质量、G07 的坏平方界，以及 Fourier 接口的 `odd` 和 `hard` 两个字段。[TightPaidSlab.lean](lean/LegendreP2/Proofs/G27/TightPaidSlab.lean)

```lean
theorem tightFullRegistration (h : LegendreInputs.PrimeEstimates) (rs : RosserAPI)
    (sq : SelbergAPI) (f : FourierAPI) : PositiveRegistration tightRow tightReceipt

theorem tightFullBound (h : LegendreInputs.PrimeEstimates) (rs : RosserAPI)
    (sq : SelbergAPI) (f : FourierAPI) : OnRow tightRow fun n =>
    tightRow.unitMass n * (302952353 / 100000000 : ℝ) ≤
      positiveTotal n tightRow.delta (tightRow.kernel n) -
      badTotal n tightRow.delta (tightRow.kernel n)
```

**复现。** 从本任务目录运行。脚本在任务构建缓存内为 Lake 添加弱编译参数 `-j1`，直接 Lean 审计也传入 `-j1`。验证脚本逐字核对原参数和结论，要求每个目标都有导出的证明体，检查公理白名单，再用独立内核复查。

```powershell
$py = 'D:\UGit\AI4S\.venv\Scripts\python.exe'
$env:LEAN_NUM_THREADS = '1'
& $py -X utf8 -B freeze_s5.py
& $py -X utf8 -B audit_middle.py
& $py -X utf8 -B replay_339.py --lean
& $py -X utf8 -B make_price_table.py
& $py -X utf8 -B replay_slab_checks.py
& $py -X utf8 -B verify.py
& $py -X utf8 -B dispatch.py --check
```

**本次编译与公理核验。** 先重编上次留下的总入口，再对续做后的 79 个 G27 模块按依赖顺序单线程编译或复用已核验的产物。最终 `TightPaidSlab` 用时 49.60 秒，`Audit` 用时 41.92 秒，Lake 报告 `Build completed successfully (9160 jobs).`。四个骨架类型测试通过，另逐字比较了四条原签名。对四条交付定理及最紧行的两个最终定理运行 `#print axioms`，六项均仅列出 `propext, Classical.choice, Quot.sound`。核验命令与原始输出见 [最终构建](serial_logs/Audit.log)、[公理清单](AXIOMS.txt)、[交叉验证](verify_all.log)。

六个具名定理均在导出中查到证明体。联合闭包为 292,872,297 字节，SHA-256 为 `14091ca3820ac5a807af9e142d35695e4c65cccf2dad9e46f87a4368b9e6cb35`。独立内核 con-ron 以 verified 模式、一个工作线程复查，耗时 1346.34 秒，退出码 0。原始输出为 `check done: 44394/44394` 和 `accepted 45354 declarations (--verified)`。[原始日志](verify_all.log)

对 [339,340] 重放整数 Rosser 表及全部实际查询。基底 1 项、扣回 34 项、标记 193 项。第 1–21 层用步长 1/256，第 22–64 层用 1/16，另对整个第 64 层验证范数系数上界 \(10^{-6}\)。在本行全部筛比上有 \(s\ge 2\)。利用 \(H(s)\le 1\)，R4 的两种奇偶余尾均由 \(1/20000\) 支付。粗表有 35,328 格，细表有 69,888 格。细表按每块 128 列归约，共 546 块。除法带余分解把每个列号送入唯一小块，因而从所有小块证明推出整表条件。[分块引理](lean/LegendreP2/Proofs/G27/PriceBlockChecks.lean) · [层价的实数上界](lean/LegendreP2/Proofs/G27/PriceQueryBounds.lean)

六个细表模块均已冷编通过，依次覆盖第 1–6、7–10、11–14、15–17、18–19、20–21 层，六次构建墙钟时间合计 2681.58 秒。粗表模块编译用时 215 秒。后七层以除以二的幂读取压缩数据，Lean 证明它与右移取位相等。包含余尾费的 228 项有理比较均通过，标记细格 34 的无量纲层损失许可余量最小，约 \(2.81952\cdot10^{-6}\)。[串行耗时](serial_logs/timings.tsv) · [粗表编译](serial_logs/PriceCoarse.log) · [取位等价](lean/LegendreP2/Proofs/G27/PriceDivision.lean) · [Rosser 数值核对](price_table_checks.log)

对 46 个 Fourier 收费表达式按 88 位向外取整重放。先算 \(\exp(q/256)\)，再做八次区间平方。分母取 \(10^{24}\)，根 34 格的最小余量分子为 6721533196492490（格 2），标记 12 格为 9019838535535395（格 14）。Lean 在每一格验证了检查器返回成功，并把结果转为该格的实数收费界。右闭素数半盒的计数和根、标记块的实际素数计数界均已编译。[收费算式与正确性](lean/LegendreP2/Proofs/G27/SlabChargeCert.lean) · [逐格重放](slab_charge_checks.tsv) · [素数半盒](lean/LegendreP2/Proofs/G27/ClosedHalfBox.lean)

## 3. 证据等级

- **严格，Lean 内核。** S5 九个真窗坏平方上界、18 个中段坏平方栏、71 份收据的行与额度检查、U1a/b/d 的条件装配均有 Lean 证明。[339,340] 的 Buchstab 分解、真实商窗、三条 Abel 素数和、228 项 Rosser 层价、46 项 Fourier 费用和坏平方上界已合成同一窗口的净正部下界。
- **严格，有理转录与球比较。** `freeze_s5.py` 用有理数读取原日志注明的球端点；`audit_middle.py` 对照 V10 文件并独立计算余量排序。`replay_339.py` 的 Arb 上下端与相应定点包络构成数值证据。最紧行所用的三个 Abel 合计、层价、费用及最终有理比较都有对应的 Lean 证明。
- **书面证明未复核为 Lean。** 其余行在原证书中使用 Rosser 递推、支撑或 Fourier。各行仍须把所选方法接到真实窗口并给出相应价格的证明。
- **未核实。** 消去额外 G27 参数后的 U1a、U1b、U1d。

## 4. 未完成与风险

**派工表。** [dispatch.tsv](dispatch.tsv) 逐行或逐格列出全部 782 项。S5 的 417 个根格、118 个标记格与 54 个全行界合计 589 项，中段余下 140 个根或标记栏和 53 个坏平方栏。索引均从零开始；`⟨i, by decide⟩` 指中段冻结列表，S5 另用 \(i:\mathrm{Fin}\ 9\)。Lean 中每一份工作对应下列精确定义。不同人可同时处理同一行的各格；每个 S5 行的根栏和标记栏各选择一个共享模型（九行共 18 个存在见证），各格在对应模型上证明派工命题。782 的计数已把模型的选取并入各行工作。G03 等编号列出产出证明的依赖。已编译的总装配只接收签名中明示的项目参数。

| 工作编号 | 陈述位置 | 数量与分派单位 | 依赖 |
|---|---|---|---|
| M00…M53 的 R、M | `Middle.lean / MiddleRoot i, MiddleMarked i` | S8 共 108 个整行分栏。标记细网共有 11,480 格，每行 197–225 格，步长 \(1/1600\) 并保留末端 | G03、G08–G11、G16，特别是 F3 的支撑递推与 F2a/b 的梯形质量 |
| M00…M52 的 B | `Middle.lean / MiddleBad i` | S8 53 个整行坏价；原方案在小端使用至 2,000,000 的素数平方加权前缀；M53-B 已付 | G07 及本组的精细素数平方预算 |
| M55…M70 的 R、M | `Middle.lean / MiddleRoot i, MiddleMarked i` | S7 其他 16 行、32 个整行分栏。每行 193 标记细格，g=11 | G03、G08–G11、G16–G20 |
| S0…S8 的 B0、RA、RE | `S5Columns.lean / S5RootBase, S5RootMain, S5RootError` | 每行 3 个全局界：基底支付、减去所有扣回主项后的界、所有扣回余项总费 | G03、G08–G11、G16–G20；尾段另核 G26 的适用域 |
| S0…S8 的 Rjj | `S5RootCell i vR ((s5Grid i).deduct[j])` | 每行扣回格数依次 51、51、51、51、51、39、39、42、42，共 417 个 B+ 格 | G03、G08–G11、G16–G20 |
| S0…S8 的 MA、MEa、MEb | `S5MarkedMain i vM, S5MarkedError i vM true/false` | 每行 3 个全局界：标记主项、绝对误差、B+ 误差 | G03、G08–G11、G16–G20、G26 |
| S0…S8 的 Mjj | `S5MarkedCell i vM ((s5Grid i).marked[j])` | 前五行各 14 格（2 绝对、12 B+），后四行各 12 格（均 B+），共 118 格 | G03、G08–G11、G16；B+ 另用 G17–G20 |

U1d 的原接口可用 `sq.residue : type_of% LegendreP2.Skeleton.residue_mass` 支付 F2a，用 `sq.bad` 支付 W3。U1a/b 的原接口只给 `h, rs, f, tail`。若某个 S5 格采用 F2a，负责该格的证明可显传 `(residue : type_of% LegendreP2.Skeleton.residue_mass)`，整合时用 G16 已完成的定理填入，再把所得行证明交给 `rows`。表中的依赖列表示各个工作项所用的方法，四个交付定理的参数以第 2 节的签名为准。

其余行可复用 G10 的 R23 与 G11 的 1/2048 网格。G11 的 `lossLayer64_bound` 给出统一的 \(N=12391163/10^{15}\)。每个新格仍须给出本格的筛比、层价许可和共同标签，逐项核对本行价格。最紧行在 G27 内验证了单独的混合步长表与 \(N=10^{-6}\)，直接满足骨架 `RosserAPI.tail` 的范数前件。[G10 报告](../G10_tags/REPORT.md) · [G11 报告](../G11_rossertable/REPORT.md) · [G27 的范数](lean/LegendreP2/Proofs/G27/PriceQueries.lean)

其余 S7、S5 的 B+ 格须按各自冻结的方向、频率、内层系数估计整块有符号差，并支付该格费用。S5 尾行还须逐费核对零幂隙、逆对数与截距。V10 提到的 4 个零隙 absolute 外块属 G28。S8 的小端素数项可能低于 \(\exp 7\)，需有限前缀。G13–G15 的周期矩、G20 的频率矩和 G26 的单项结论各有适用域。骨架下游 `upperPositiveTable` 可沿用原陈述，整合时以上表诸项消去新增参数。
