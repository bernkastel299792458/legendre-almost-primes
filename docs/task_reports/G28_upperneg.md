# G28 · U2t 高段外素数负栏

## 1　结论

U2t 的陈述与 S8、S7、S5 的负栏相符，未发现反例。80 行已按实际表下标、外块和细格拆开，Lean 已证明给齐这些子引理即可得到原签名的 `registerOuterPlan`。[Rows.lean](lean/LegendreP2/Proofs/G28/Rows.lean)

最紧行是 S7 的 `[339,340]`。175 个块、2,007 个高度、112 笔整块振荡及每个 Abel 结点已冻结到同一份 Lean 计划。内核验证了完整的 `tightPlan.check tightRow = true`，负账距骨架上限约有 $5.26\times10^{-9}$。[TightCheck.lean](lean/LegendreP2/Proofs/G28/TightCheck.lean)

在骨架的素数估计、筛法与行几何前件下，最紧行已有 1,178 个细格的逐素数价格对每个合法整数窗成立。余下 829 个细格和 112 笔整块振荡仍有显式前件，第 (3) 项的整行端到端证明尚未完成。第 4 节给出这些前件的精确位置与派工编号。[175 块明细](tight_jobs.tsv) · [整行注册与负和上界](lean/LegendreP2/Proofs/G28/TightRemaining.lean)

首批四行的固定计划均已通过 Lean 的完整骨架检查。S5 全九行的负价外表也已重建为有理数，保留模型、端点、逐格高度和整块费用。逐行安排见第 4 节。[首批四行的统一入口](lean/LegendreP2/Proofs/G28/PriorityPlans.lean) · [S8 回读](freeze226.log) · [S5 回读](freeze_s5.log) · [80 行派工数据](rows.tsv)

## 2　依据

### 陈述核对

`Skeleton/Bands.lean` 中的 `registerOuterPlan` 给定 stage、六项接口和所属行，要求先选一个 `p : OuterPlan`，然后在该行所有整数窗上成立。设 $L=\log(n^2), D=\exp(\tau L)$。相邻行的 $L$ 区间两端均闭，末行覆盖 $L\ge950$。一个外细格的实际素数范围是 $D^{s.lo}\le q<D^{s.hi}$。`outerCharge` 对开平方窗内所有 $m$ 求硬窗或梯形加权和，仅在 $q\mid m$ 时以 $m/q$ 作商。归一质量为 $(1-\delta)2n/(\tau L)$。`price` 要逐素数付高度除以 $q$，并留下模型规定的有符号余项。`osc` 对同一余项在同一整块求和，只付一次。S8 的三条曲率 $13/10$ 行继续使用该行自己的核。[骨架](lean/LegendreP2/Skeleton/Bands.lean) · [负栏字段](lean/LegendreP2/Skeleton/BandsTasks.lean) · [V10 整体缺口](../V10_review_skeleton/REPORT.md)

`rowAt ⟨stage,i⟩` 直接取 `stage.rows[i]`。`registerRow` 把成员见证变成块、格的 `Fin` 下标，再按实际模型的三个构造子恢复注册。一个平方块的 radius、cut 和已平方的 share 同时出现在逐素数界与整块价格中。树块同样固定 level、cut 和第一枚取真实对数的素数。收据与窗口无关。已在 Lean 中用 `type_of% LegendreP2.Skeleton.registerOuterPlan` 对应用全部新增前件后的声明作类型检查，骨架占位的证明体未用于推导。[接口与签名检查](lean/LegendreP2/Proofs/G28/Rows.lean)

下面是 `Rows.lean` 中与骨架逐字一致的定理头。Lean 另外将前置 section 中 `include plans checked prices square tree` 指定的五个参数纳入最终类型。因此本交付的 U2t 有条件。本次 Lean 和 con-ron 对全部公开定理的统一复核见本节末。旧交付中的两个通用装配根另有 Nanoda 通过记录。[两内核记录](crosscheck_Rows.json)

```lean
theorem registerOuterPlan (stage : UpperStage) (h : LegendreInputs.PrimeEstimates)
    (rosser : RosserAPI) (sq : SelbergAPI) (wheel : WheelAPI) (fourier : FourierAPI) (tail : TailControl)
    (r : BandRow) (hr : r ∈ stage.rows) :
    ∃ p : OuterPlan, NegativeRegistration r p
```

五个前件的完整类型如下。`WithInputs P` 展开为 `LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → WheelAPI → FourierAPI → TailControl → P`。其中 `plans` 先于各行的任意实窗选定。

```lean
(plans : RowId → OuterPlan)
(checked : ∀ id, (plans id).check (rowAt id) = true)
(prices : ∀ id method, WithInputs (CellPrices (rowAt id) (plans id) method))
(square : ∀ id, WithInputs (SquareOscillations (rowAt id) (plans id)))
(tree : ∀ id, WithInputs (TreeOscillations (rowAt id) (plans id)))
```

`registerFromTariffs` 已将这五项一般前件细化到当前进度。它内置四个首批计划，用 `id ≠ row339` 把其他 79 行的实窗任务保留给各行。在 S7-00，它直接使用已证明的格价和奇树常频费，只显传第 4 节的余项。三个额外的骨架引理分别以 `type_of% band_geometry`、`type_of% expLowerSum_sound`、`type_of% expBox_sound` 显传。装配后的类型就是 `type_of% LegendreP2.Skeleton.registerOuterPlan`。[精化后的 U2t 入口](lean/LegendreP2/Proofs/G28/Registration.lean)

### 首批四行

V10 恢复的 71 组三栏见证用于 G27 的正栏，38 行、36,301 格的 Abel 预算用于 G25 的低段负栏。U2t 的行号、外素数范围、冻结高度与振荡均从 S8/S7/S5 的高段负计划读回，其中第一批包含下列四行。[V10 审阅](../V10_review_skeleton/REPORT.md) · [高段外表交叉索引](rows.tsv)

|行及下标|整块 / 高度 / 整块振荡|冻结模型|骨架负上限|有理账至负上限的余量（近似）|
|---|---:|---|---:|---:|
|S8-34，226–228|109 / 2,501 / 17|92 个逐点块、17 个 Fourier 平方|2.82075824|3.7074134 × 10⁻⁹|
|S7-00，339–340|175 / 2,007 / 112|28 棵奇树、84 个 Fourier 平方、10 个绝对平方、53 个轮块|3.02946346|5.2598651 × 10⁻⁹|
|S5-00，468–469|258 / 1,919 / 212|44 个 Rosser、39 个 q–lcm、129 个 g–e、46 个绝对块|2.72906222|9.0685330 × 10⁻⁷|
|S5-08，950–∞|118 / 1,751 / 114|43 个 Rosser、14 个 q–lcm、57 个 g–e、4 个绝对块|2.68760194|1.0356479 × 10⁻⁷|

上述余量是 `cost − amount`。选最紧行比较的是冻结的 `grant − cost`，其最小值为 `6007/100000000`，等号只在与 S7-00 相同的行值上成立。Lean 同时检查了四个首批任务两端的对应关系。[Priorities.lean](lean/LegendreP2/Proofs/G28/Priorities.lean)

**S7-00 的常数传递。** 从 V6 独立重算中截取 Abel 求和前的 2,007 个球上界及逐块振荡。见证包括原始布局、半径、筛端、整数截断、方向和轮参数。高度、振荡和误差均向上舍入至分母 $10^{15}$，对数上包再按骨架六项 Taylor 检查上调。跳费在整行统一计算，首高从零起步，末高回零。精确结果如下。[冻结脚本](freeze_tight.py) · [原始数表](tight339.json) · [分项与精确余量](freeze_tight.log)

$$
\text{amount}=\frac{75736586368503372859638375629}{25000000000000000000000000000}
=3.02946345474013491438553502516.
$$

`tightPlan_amount` 在内核中给出上式的有理数等号。`tightDebit_of_samples` 则把第 4 节的实窗前件、行几何和 Abel 引理接到真正的 `negativeTotal`，上界正是 `tightRow.unitMass n` 乘以上述分数。这样即使振荡与格价仍有待证项，也可以核查最后一步所用常数及其量纲。[有理等号](lean/LegendreP2/Proofs/G28/TightCheck.lean) · [实窗负和](lean/LegendreP2/Proofs/G28/TightRemaining.lean)

28 个树块分为两种水平各 14 块，共 308 个细格。84 个 Fourier 平方块分三种布局，g–e、lcm 外轴、q 外轴各 50、27、7 块，各有 951、116、179 个细格，全部 share 为 1。10 个绝对块有 119 格，53 个轮块有 334 格。绝对块与轮块的模型均为 `.pointwise`，整块余项按定义为零。上述数字相加恰得 2,007 格。[V6 见证](../V6_review_S7/independent_witness_339.json) · [外表](lean/LegendreP2/Proofs/G28/TightData.lean)

**实际筛法接口。** `quotientSquare_eq` 在真实的 $q\mid m$ 项上展开 $(\sum_{d\mid m/q}\lambda_d)^2$，用 G6 的 lcm、residue、optimal 字段得到主项与同号误差。模数是 $q[d,e]$，无互素要求。`outerCharge_square` 用 G6 的 singleton 把剩余标记保留为实际商上的非负截断和。在每个完整 Fourier 平方细格，`squareCell_price` 将“Gram 主价 + 尚未支付的实际标记价”接回骨架的 `PrimeHeightJob`。这一步绝对不改变平方余项的系数。树块的 `oddTree_remainder_eq` 通过奇倍数剩余类把相位从 $-1/2$ 改写为等价的 $+1/2$，模数为 $2q\prod p$。[平方展开](lean/LegendreP2/Proofs/G28/Square.lean) · [细格接口](lean/LegendreP2/Proofs/G28/SquareCells.lean) · [奇格展开](lean/LegendreP2/Proofs/G28/Odd.lean)

**已证实窗的一个实例。** 末块编号 174，唯一细格的冻结高度为 `797884529912/10^15`。对合法的每个 $n,q$，比较两个端点的对数得到 $9<n/q<10$，所以实际商窗宽度至多 20，且 $2n/q\ge18$。Buchstab 分解把整笔标记扣款上盖为 $(W-w(q))$ 乘以粗糙数指示，粗糙数指示非零的商均与 30 互素。逐个模 30 起点核验，20 个连续整数内至多 6 个与 30 互素。在这格 $W-w(q)\le13/10^6$，于是 $6(13/10^6)(13/25)340\le18\cdot\text{height}$。得到该格真实扣款上界，已对原始 `tightBlock174` 本身检查。上下端、商取整和重复素因子均包含在证明中。[AnalyticWheel.lean](lean/LegendreP2/Proofs/G28/AnalyticWheel.lean) · [AnalyticTight.lean](lean/LegendreP2/Proofs/G28/AnalyticTight.lean)

**S8-34。** 原逐点方案的总余量约为 −0.01691240869。采用 17 个 Fourier 块后，14 块取 share=1，3 块取 `361/400`。局部有符号项只接大空间平方的相应份额。两个平方的交叉项、小空间平方及未支付的单标记、双标记仍归逐素数侧。已回读总振荡 `10134924398537209/10^18`，并保留逐点格的候选来源与参数。V7 对另一方案给出的负部总价没有被用作 `price` 前件。[块的 r、c、share](s8_226_blocks.tsv) · [细格与候选来源](s8_226_steps.tsv.gz) · [重建程序](freeze226.py)

**S5。** 从原方案重建逐格的联合主项、剩余双标记主项、绝对余项和双标记误差。每块的四个局部积分都与原始日志包络核对，再合并逐格高度并重算整行全局跳费。整块振荡取原账有向区间的上端。这样覆盖 S5 全九行的 17,017 个细格。表内费用的真实窗口估计是独立任务。[重建与回读程序](freeze_s5.py) · [九行精确结果](freeze_s5.log) · [尾行块](s5_950_blocks.tsv)

S5 尾行绝对平方块是 114–117，四个实际几何均满足 `τ(t₁+2r)=1/2`。在全射线，取 `e=min(d,gτ·950)` 后，正 Gram 因子 `ℓ/(gℓ+e)²` 与细格指数因子的乘积由左端控制。证明只需 `(b−a)(g²ab−e²)≥0`，包含指数完全消失的情形。各块实际的 Gram 下界、模矩上界和其余射线费用仍须另外验证。[Ray.lean](lean/LegendreP2/Proofs/G28/Ray.lean)

**最紧行的直接价格。** 第一版 `tightDebit` 只消去末端 168–174 的 26 个轮格。恢复的平方模块还包含两种解析证明。55–63、90–107 的 27 个全支撑块共有 557 格。64–89、108–109 的 28 个受限支撑块共有 518 格。前者用 G13 全 Gram 截距，后者在两个闭半窗扣除禁素数导致的 Gram 损失。两者都在实际商的平方中保留符号，逐素数验证冻结高度，另行承担所属整块的振荡费。[全支撑](lean/LegendreP2/Proofs/G28/TightFullSquares.lean) · [受限支撑](lean/LegendreP2/Proofs/G28/RestrictedFees.lean) · [精确格价类型](lean/LegendreP2/Proofs/G28/SquareCells.lean)

**奇树。** 迭代积分的有限线性与唯一素因子分解，把原模型按奇平方自由数 $d$ 重排。系数是同一素数集的平均 Rosser 系数，其绝对值至多 1。硬窗的两个相位是 $n^2/2$ 和 $(n^2+2n)/2$，共享平移 $1/2$。对 $d<128$，每个块只有至多 64 个奇模数，且每个格点误差绝对值至多 1。按 V6 原来的方向和整数阶数，把 28 笔原预算拆为短模数、Fejér 常频、非零频三笔，逐笔保留有理金额。[重排与短模数界](lean/LegendreP2/Proofs/G28/OddBlock.lean) · [三项金额](s7_339_odd_spectrum.tsv) · [预算重放](freeze_odd_spectrum.py)

对每个实际抽样标签，G11 的支撑结论给出严格的 $d<0.10331Y$。在迭代积分中，素数 3、5、7 各自被抽样时取得加强的下界，从而平均系数在这个支撑外也等于零。奇数的间距为 2，本行 $Y≥1000$，因此 $d$ 轴绝对质量至多 $0.51·0.10331Y$。$q$ 轴取严格倒数前缀计数和至多三个半开半盒计数的较小值。将两轴绝对质量相乘并除以本块 $K+1$，即可同该窗单位质量乘以常频预算比较。28 次有理比较中，费用与预算之比最大在第 5 块，向上取十位小数为 0.9962029568。Lean 已证明这 28 笔常频费和对应的 28 笔短模数费对整行所有合法窗口有效。`tightTreeOsc_of_ac` 因而只显传非零频的 G28 估计，就能恢复 28 个原树块的振荡命题。[支撑](lean/LegendreP2/Proofs/G28/OddSupport.lean) · [短模数费](lean/LegendreP2/Proofs/G28/OddSmallPrices.lean) · [常频费](lean/LegendreP2/Proofs/G28/OddDCPrices.lean) · [非零频装配](lean/LegendreP2/Proofs/G28/TightOddSpectrum.lean) · [数值回读](freeze_odd_spectrum.log)

第 53、54 块的 55 格为剩余标记保留正预算。第 53 块在商 $m/(qp)$ 上再施一次平方，分别控制其主项和绝对余项，然后按实际标记素数 $p$ 求和。第 54 块把整段的剩余标记费用与同一个受限 Gram 下界逐格合并。因此 84 个平方块中，57 块的 1,130 个逐素数价格已付。再计入 163–174 的 48 个轮格，得到 1,178 格。已付的平方块仍各自承担整块振荡。[第 53 块](lean/LegendreP2/Proofs/G28/TightSquare53.lean) · [第 54 块](lean/LegendreP2/Proofs/G28/TightSquare54.lean) · [实际双标记收支](lean/LegendreP2/Proofs/G28/PairBudget.lean) · [轮块装配](lean/LegendreP2/Proofs/G28/TightWheelVerified.lean)

### 重放及完整 Lean 签名

在本任务目录运行以下命令。以下命令复算主要外表并从随附 Lean 源码重放审计。每次最多运行一个 Lean 编译进程，逐模块恢复可使用同目录的 build_serial.py。

```powershell
$py = 'D:\UGit\AI4S\.venv\Scripts\python.exe'
& $py -X utf8 -B dispatch.py
& $py -X utf8 -B freeze_tight.py
& $py -X utf8 -B emit_tight_lean.py
& $py -X utf8 -B emit_short_wheels.py
& $py -X utf8 -B freeze226.py
& $py -X utf8 -B freeze_s5.py
& $py -X utf8 -B freeze226.py --readback
& $py -X utf8 -B freeze_s5.py --readback
& $py -X utf8 -B freeze_odd_spectrum.py
& $py -X utf8 -B freeze_spectrum.py
& $py -X utf8 -B freeze_wheel_squares.py
& $py -X utf8 -B freeze_micro_census.py
$env:LEAN_NUM_THREADS = '1'
Push-Location lean
lake build LegendreP2.Proofs.G28.Audit
lake env lean -j1 LegendreP2/Proofs/G28/Audit.lean
Pop-Location
& $py -X utf8 -B verify_g28.py
& $py -X utf8 -B crosscheck.py Audit
& $py -X utf8 -B tight_jobs.py
& $py -X utf8 -B report_tables.py
```

101 个 G28 模块已全部构建。首次全量装配的最后一个 `Audit` 模块用时 40.22 秒，随后两条验收命令分别用时 18.003 秒和 30.683 秒，退出码均为 0。150 个公开定理的原始公理输出只出现 `propext`、`Classical.choice`、`Quot.sound`。第 53、54 块各自的最后一次构建用时 46.76、49.97 秒，最紧行的 `TightRemaining` 用时 40.63 秒，完整 U2t 条件入口 `Registration` 用时 40.21 秒。所有源码均位于本组目录。[逐模块用时和重试记录](serial_build.tsv) · [最终编译记录](verification.log) · [原始公理输出](AXIOMS.txt)

这 150 个定理的统一证明导出为 301,562,359 字节，SHA-256 为 `2347c1bff7ddc9591d3a6c67b34bd36ea62b830192a874c0a7c8b8ea453ca207`。逐项核对了证明体和导出的公理名。独立内核 `con-ron --verified --jobs=1` 用时 259.792 秒，接受全部 46,007 个声明。Lean 的独立导出重放命令 `leanchecker --from-export` 用时 342.592 秒，检查相同导出并以 0 退出。全量 Nanoda 在内存接近耗尽时停止，旧交付的两个通用装配根仍有单独通过 Nanoda 的记录。[统一闭包与各核回执](crosscheck_Audit.json) · [独立内核日志](crosscheck_conron.log) · [Nanoda 内存记录](nanoda_memory.tsv)

<!-- SIGNATURES -->

<details>
<summary>展开全部公开定理的 Lean 签名（内核已读取）</summary>

```lean
LegendreP2.Proofs.G28.negativeTotal_le_amount : (LegendreInputs.PrimeEstimates →
    ∀ (r : LegendreP2.Skeleton.BandRow),
      r.Admissible → ∀ (p : LegendreP2.Skeleton.OuterPlan), p.knotCheck r = true → LegendreP2.Skeleton.KnotJob r p) →
  (∀ (r : LegendreP2.Skeleton.BandRow) (n : ℕ) (b : LegendreP2.Skeleton.OuterBlock)
      (model : LegendreP2.Skeleton.OuterKernel),
      1 < (r.kernel n).D →
        LegendreP2.Skeleton.stepsFit b.lo b.steps b.hi = true →
          (∀ s ∈ b.steps, model.paysStep r n s) → model.paysOscillation r n b → b.Sound r n) →
    (∀ (p : LegendreP2.Skeleton.NegativeReceipt) (r : LegendreP2.Skeleton.BandRow) (n : ℕ),
        1 < (r.kernel n).D →
          LegendreP2.Skeleton.blocksFit r.b p.blocks r.U = true →
            (∀ s ∈ p.blocks, s.Sound r n) →
              LegendreP2.Skeleton.negativeTotal n (↑r.delta) (r.kernel n) ≤
                r.unitMass n *
                  ((List.map (LegendreP2.Skeleton.stepCost r n)
                        (List.flatMap LegendreP2.Skeleton.OuterBlock.steps p.blocks)).sum +
                    ↑(List.map LegendreP2.Skeleton.OuterBlock.oscillation p.blocks).sum)) →
      (∀ (p : LegendreP2.Skeleton.NegativeReceipt) (r : LegendreP2.Skeleton.BandRow) (n : ℕ),
          1 < (r.kernel n).D →
            LegendreP2.Skeleton.blocksFit r.b p.blocks r.U = true →
              0 ≤ p.lastError →
                p.Knots r n →
                  (List.map (LegendreP2.Skeleton.stepCost r n)
                        (List.flatMap LegendreP2.Skeleton.OuterBlock.steps p.blocks)).sum ≤
                    ↑(LegendreP2.Skeleton.abelCharge p.lastError 0
                        (List.flatMap LegendreP2.Skeleton.OuterBlock.steps p.blocks))) →
        LegendreInputs.PrimeEstimates →
          ∀ (r : LegendreP2.Skeleton.BandRow),
            r.Admissible →
              ∀ (p : LegendreP2.Skeleton.OuterPlan),
                LegendreP2.Skeleton.NegativeRegistration r p →
                  ∀ (n : ℕ),
                    1 ≤ n →
                      r.Contains (LegendreP2.Skeleton.logX n) →
                        1 < (r.kernel n).D →
                          0 ≤ r.unitMass n →
                            LegendreP2.Skeleton.negativeTotal n (↑r.delta) (r.kernel n) ≤
                              r.unitMass n * ↑p.receipt.amount
LegendreP2.Proofs.G28.ShortCert.counts_of_scan : ∀ (a : LegendreP2.Proofs.G28.ShortCert), a.scanOK → a.Counts
LegendreP2.Proofs.G28.shortCell_price : ∀ (s : LegendreP2.Skeleton.AbelStep) (a : LegendreP2.Proofs.G28.ShortCert),
  a.Geom s →
    a.Counts →
      a.Fees s →
        LegendreP2.Skeleton.OnRow LegendreP2.Proofs.G28.tightRow fun n =>
          LegendreP2.Skeleton.OuterKernel.pointwise.paysStep LegendreP2.Proofs.G28.tightRow n s
LegendreP2.Proofs.G28.tightBlock174_prices : ∀ s ∈ LegendreP2.Proofs.G28.tightBlock174.block.steps,
  LegendreP2.Skeleton.PrimeHeightJob LegendreP2.Proofs.G28.tightRow LegendreP2.Proofs.G28.tightBlock174 s
LegendreP2.Proofs.G28.tightBlock174_osc : LegendreP2.Skeleton.OscillationJob LegendreP2.Proofs.G28.tightRow
  LegendreP2.Proofs.G28.tightBlock174
LegendreP2.Proofs.G28.twice_mark_weight_le : ∀ (k : LegendreP2.Skeleton.Greaves),
  1 < k.D → 1 = k.U + 2 * k.V → ∀ (p q : ℕ), 0 < p → 0 < q → k.z ≤ ↑p → ↑p < k.cut q → 2 * k.w p ≤ k.W - k.w q
LegendreP2.Proofs.G28.markCharge_le_rough : ∀ (k : LegendreP2.Skeleton.Greaves),
  1 < k.D →
    1 = k.U + 2 * k.V →
      ∀ (q b : ℕ),
        0 < q →
          k.z ≤ ↑q →
            0 < b → LegendreP2.Skeleton.markCharge k q b ≤ (k.W - k.w q) * LegendreP2.Skeleton.siftIndicator b k.z
LegendreP2.Proofs.G28.outerCharge_le_wheelCount : ∀ (r : LegendreP2.Skeleton.BandRow) (n q M : ℕ),
  1 < (r.kernel n).D →
    r.delta = 0 →
      0 < q →
        (r.kernel n).z ≤ ↑q →
          (∀ (p : ℕ), Nat.Prime p → p ∣ M → ↑p < (r.kernel n).z) →
            LegendreP2.Skeleton.outerCharge r n q ≤
              ((r.kernel n).W - (r.kernel n).w q) *
                ↑(LegendreP2.Skeleton.wheelCount M (n ^ 2 / q + 1) ((n ^ 2 + 2 * n) / q - n ^ 2 / q))
LegendreP2.Proofs.G28.registerWithTight : (∀ (r : LegendreP2.Skeleton.BandRow) (n : ℕ),
    1 ≤ n →
      r.Contains (LegendreP2.Skeleton.logX n) →
        r.Admissible →
          r.DegreeOK → (r.kernel n).Valid ∧ ↑(n ^ 2 + 2 * n) < (r.kernel n).D ^ (r.kernel n).g ∧ 0 < r.unitMass n) →
  LegendreP2.Proofs.G28.WithInputs LegendreP2.Proofs.G28.TightSquareFees →
    LegendreP2.Proofs.G28.WithInputs LegendreP2.Proofs.G28.TightOtherPrices →
      LegendreP2.Proofs.G28.WithInputs
          (LegendreP2.Proofs.G28.SquareOscillations LegendreP2.Proofs.G28.tightRow LegendreP2.Proofs.G28.tightPlan) →
        LegendreP2.Proofs.G28.WithInputs
            (LegendreP2.Proofs.G28.TreeOscillations LegendreP2.Proofs.G28.tightRow LegendreP2.Proofs.G28.tightPlan) →
          ∀ (plans : LegendreP2.Proofs.G28.RowId → LegendreP2.Skeleton.OuterPlan),
            (∀ (id : LegendreP2.Proofs.G28.RowId),
                id ≠ LegendreP2.Proofs.G28.row339 → (plans id).check (LegendreP2.Proofs.G28.rowAt id) = true) →
              (∀ (id : LegendreP2.Proofs.G28.RowId),
                  id ≠ LegendreP2.Proofs.G28.row339 →
                    ∀ (m : LegendreP2.Skeleton.OuterMethod),
                      LegendreP2.Proofs.G28.WithInputs
                        (LegendreP2.Proofs.G28.CellPrices (LegendreP2.Proofs.G28.rowAt id) (plans id) m)) →
                (∀ (id : LegendreP2.Proofs.G28.RowId),
                    id ≠ LegendreP2.Proofs.G28.row339 →
                      LegendreP2.Proofs.G28.WithInputs
                        (LegendreP2.Proofs.G28.SquareOscillations (LegendreP2.Proofs.G28.rowAt id) (plans id))) →
                  (∀ (id : LegendreP2.Proofs.G28.RowId),
                      id ≠ LegendreP2.Proofs.G28.row339 →
                        LegendreP2.Proofs.G28.WithInputs
                          (LegendreP2.Proofs.G28.TreeOscillations (LegendreP2.Proofs.G28.rowAt id) (plans id))) →
                    ∀ (stage : LegendreP2.Skeleton.UpperStage),
                      LegendreInputs.PrimeEstimates →
                        LegendreP2.Skeleton.RosserAPI →
                          LegendreP2.Skeleton.SelbergAPI →
                            LegendreP2.Skeleton.WheelAPI →
                              LegendreP2.Skeleton.FourierAPI →
                                LegendreP2.Skeleton.TailControl →
                                  ∀ r ∈ stage.rows, ∃ p, LegendreP2.Skeleton.NegativeRegistration r p
@LegendreP2.Proofs.G28.gramExpLower_le : ∀ {x : ℚ}, 0 ≤ x → ↑(LegendreP2.Proofs.G28.gramExpLower x) ≤ Real.exp ↑x
LegendreP2.Proofs.G28.gramSlab_lower : (∀ (R : ℝ),
    1 ≤ R →
      have G := LegendreP2.Skeleton.gram (LegendreP2.Skeleton.gramSupport R R);
      Real.log R ≤ G ∧ G ≤ Real.log R + 1.48 ∧ Real.log R + 1.332 - 12 * R ^ (-(1 / 3)) ≤ G) →
  ∀ (rad a b x gain : ℚ),
    LegendreP2.Proofs.G28.gramSlabOK rad a b x gain = true →
      ∀ (R ell : ℝ),
        1 < R →
          Real.log R = ↑rad * ell →
            ↑a ≤ ell → ell ≤ ↑b → (↑rad + ↑gain) * ell ≤ LegendreP2.Skeleton.gram (LegendreP2.Skeleton.gramSupport R R)
LegendreP2.Proofs.G28.coeffMass_sigma : ∀ (S : Finset ℕ),
  LegendreP2.Skeleton.divClosed S →
    LegendreP2.Skeleton.gram S * ∑ d ∈ S, |LegendreP2.Skeleton.selbergCoeff S d| =
      ∑ u ∈ S, (∑ d ∈ u.divisors, ↑d) / ↑u.totient
LegendreP2.Proofs.G28.tripleSignal_dc_gram : ∀ (Q S : Finset ℕ) (w : ℕ → ℝ) (K : ℕ),
  LegendreP2.Skeleton.divClosed S →
    LegendreP2.Skeleton.gram S ^ 2 * (LegendreP2.Proofs.G28.tripleSignal Q S w).dc K =
      (∑ q ∈ Q, |w q|) * (∑ u ∈ S, (∑ d ∈ u.divisors, ↑d) / ↑u.totient) ^ 2 / (↑K + 1)
LegendreP2.Proofs.G28.tightBlock164_prices : ∀ s ∈ LegendreP2.Proofs.G28.tightBlock164.block.steps,
  LegendreP2.Skeleton.PrimeHeightJob LegendreP2.Proofs.G28.tightRow LegendreP2.Proofs.G28.tightBlock164 s
LegendreP2.Proofs.G28.tightBlock165_prices : ∀ s ∈ LegendreP2.Proofs.G28.tightBlock165.block.steps,
  LegendreP2.Skeleton.PrimeHeightJob LegendreP2.Proofs.G28.tightRow LegendreP2.Proofs.G28.tightBlock165 s
LegendreP2.Proofs.G28.tightBlock166_prices : ∀ s ∈ LegendreP2.Proofs.G28.tightBlock166.block.steps,
  LegendreP2.Skeleton.PrimeHeightJob LegendreP2.Proofs.G28.tightRow LegendreP2.Proofs.G28.tightBlock166 s
LegendreP2.Proofs.G28.tightBlock167_prices : ∀ s ∈ LegendreP2.Proofs.G28.tightBlock167.block.steps,
  LegendreP2.Skeleton.PrimeHeightJob LegendreP2.Proofs.G28.tightRow LegendreP2.Proofs.G28.tightBlock167 s
LegendreP2.Proofs.G28.latticeError_half_period : ∀ (x h d δ : ℝ),
  LegendreP2.Skeleton.latticeError x h d (-(1 / 2)) δ = LegendreP2.Skeleton.latticeError x h d (1 / 2) δ
LegendreP2.Proofs.G28.odd_multiple_residue : ∀ (m a : ℕ), 0 < a → (m % (2 * a) = a ↔ ∃ k, m = a * (2 * k + 1))
LegendreP2.Proofs.G28.odd_multiple_mass : LegendreP2.Skeleton.SelbergAPI →
  ∀ (n q d : ℕ) (δ : ℝ),
    0 < n →
      0 < q →
        0 < d →
          0 ≤ δ ∧ δ ≤ 1 / 2 →
            (LegendreP2.Skeleton.weightedTotal n δ fun m => if m % (2 * (q * d)) = q * d then 1 else 0) =
              (1 - δ) * (2 * ↑n) / (2 * ↑q * ↑d) +
                LegendreP2.Skeleton.latticeError (↑n ^ 2) (2 * ↑n) (2 * ↑q * ↑d) (1 / 2) δ
LegendreP2.Proofs.G28.oddTree_remainder_eq : LegendreP2.Skeleton.SelbergAPI →
  ∀ (r : LegendreP2.Skeleton.BandRow) (n q : ℕ) (lev cut : ℚ) (B : ℕ),
    0 < n →
      0 < q →
        0 ≤ ↑r.delta ∧ ↑r.delta ≤ 1 / 2 →
          (LegendreP2.Skeleton.OuterKernel.oddTree lev cut B).remainderAt r n q =
            ((r.kernel n).W - (r.kernel n).w q) *
              LegendreP2.Skeleton.tagMean (Real.log ↑B * LegendreP2.Skeleton.oddEuler ↑B) (↑B) (r.cut n cut)
                (LegendreP2.Proofs.G28.oddTreeWindowError r n q (r.cut n cut) (r.cut n lev))
LegendreP2.Proofs.G28.oddAxis_mass : LegendreP2.Skeleton.RosserAPI →
  ∀ (z Y : ℝ),
    1000 ≤ Y →
      ∑ d ∈ LegendreP2.Proofs.G28.oddModuli z, |LegendreP2.Proofs.G28.oddAxisCoeff 463181 z Y d| ≤
        51 / 100 * (0.10331 * Y)
LegendreP2.Proofs.G28.dyadicPrime_count : LegendreInputs.PrimeEstimates →
  ∀ (lo U s : ℝ) (m : ℕ),
    0 < lo →
      0 < U →
        23 ≤ s →
          s ≤ Real.log (lo / 2) →
            U / 2 ^ m ≤ lo →
              lo ≤ U →
                ↑{q ∈ LegendreInputs.primesLT U | lo ≤ ↑q}.card ≤
                  U * (1 / (2 * s) + 42 / 100 / s ^ 3) * ↑(LegendreP2.Proofs.G28.dyadicMass m)
LegendreP2.Proofs.G28.oddTree_block_eq : ∀ (r : LegendreP2.Skeleton.BandRow) (n : ℕ)
  (j : LegendreP2.Skeleton.OuterBlock) (lev cut : ℚ) (B : ℕ),
  have Q := LegendreP2.Proofs.G28.blockPrimes r n j;
  have z := r.cut n cut;
  have Y := r.cut n lev;
  ∑ q ∈ Q, (LegendreP2.Skeleton.OuterKernel.oddTree lev cut B).remainderAt r n q =
    LegendreP2.Proofs.G28.oddWindowSum Q (LegendreP2.Proofs.G28.oddModuli z)
      (fun q => (r.kernel n).W - (r.kernel n).w q) (LegendreP2.Proofs.G28.oddAxisCoeff B z Y) (↑n ^ 2) (2 * ↑n) ↑r.delta
@LegendreP2.Proofs.G28.oddModuli_odd : ∀ {z : ℝ} {d : ℕ}, d ∈ LegendreP2.Proofs.G28.oddModuli z → Odd d
LegendreP2.Proofs.G28.oddSmall_card : ∀ (z : ℝ), {x ∈ LegendreP2.Proofs.G28.oddModuli z | x < 128}.card ≤ 64
LegendreP2.Proofs.G28.oddSmall_bound : ∀ (Q : Finset ℕ) (B : ℕ) (z Y x h : ℝ) (w : ℕ → ℝ),
  |LegendreP2.Proofs.G28.oddWindowSum Q ({x ∈ LegendreP2.Proofs.G28.oddModuli z | x < 128}) w
        (LegendreP2.Proofs.G28.oddAxisCoeff B z Y) x h 0| ≤
    (∑ q ∈ Q, |w q|) * 64
LegendreP2.Proofs.G28.oddWindowSum_split : ∀ (Q M : Finset ℕ) (w b : ℕ → ℝ) (x h δ : ℝ),
  LegendreP2.Proofs.G28.oddWindowSum Q M w b x h δ =
    LegendreP2.Proofs.G28.oddWindowSum Q ({x ∈ M | x < 128}) w b x h δ +
      LegendreP2.Proofs.G28.oddWindowSum Q ({x ∈ M | 128 ≤ x}) w b x h δ
LegendreP2.Proofs.G28.upper_layer_short : ∀ (K s : ℝ),
  s < 3 →
    ∀ (N : ℕ),
      LegendreP2.Skeleton.layerSum LegendreP2.Skeleton.TreeSide.upper K s (N + 1) =
        3 * K / s * (1 + LegendreP2.Skeleton.layerSum LegendreP2.Skeleton.TreeSide.upper K 3 (N + 1)) - 1
LegendreP2.Proofs.G28.tightOddTariffs : LegendreInputs.PrimeEstimates →
  LegendreP2.Skeleton.RosserAPI →
    (∀ (t : ℚ) (terms : ℕ), 0 ≤ t → ↑(LegendreP2.Skeleton.expLowerSum t terms) ≤ Real.exp ↑t) →
      LegendreP2.Proofs.G28.OddNorm64 →
        (LegendreP2.Skeleton.OnRow LegendreP2.Proofs.G28.tightRow fun n =>
            (LegendreP2.Proofs.G28.tightRow.kernel n).Valid) →
          LegendreP2.Proofs.G28.TightOddLongSamples →
            LegendreP2.Proofs.G28.OddFrontSample 3 1 LegendreP2.Proofs.G28.tightOddLayerThree →
              LegendreP2.Proofs.G28.TightOddPositivePairs →
                ∀ (i : Fin LegendreP2.Proofs.G28.tightPlan.jobs.length) (lev cut : ℚ),
                  LegendreP2.Proofs.G28.tightPlan.jobs[i].model =
                      LegendreP2.Skeleton.OuterKernel.oddTree lev cut 463181 →
                    ∀ s ∈ LegendreP2.Proofs.G28.tightPlan.jobs[i].block.steps,
                      LegendreP2.Proofs.G28.OddTariff LegendreP2.Proofs.G28.tightRow s lev cut
LegendreP2.Proofs.G28.oddBox_majorant : LegendreP2.Skeleton.FourierAPI →
  ∀ (U V a b η L X H α β : ℝ) (I J : Finset ℕ) (A B : ℕ → ℝ),
    2 ≤ U →
      2 ≤ V →
        0 < X →
          0 ≤ a →
            0 ≤ b →
              0 ≤ η →
                I ⊆ LegendreP2.Skeleton.oddAxis U →
                  J ⊆ LegendreP2.Skeleton.oddAxis V →
                    ↑I.card ≤ a * U →
                      ↑J.card ≤ b * V →
                        ↑(LegendreP2.Skeleton.oddAxis U).card ≤ η * U →
                          1 + Real.log V ≤ L →
                            0 < α →
                              0 < β →
                                (∀ q ∈ I, A q ≤ α) →
                                  (∀ d ∈ J, B d ≤ β) →
                                    LegendreP2.Skeleton.FrequencyMajorant I J A B X H fun k =>
                                      α * β * LegendreP2.Proofs.G28.oddFrequencyRate U V a b η L (↑k * X) (↑k * (X + H))
LegendreP2.Proofs.G28.tightOddDCFee : LegendreInputs.PrimeEstimates →
  LegendreP2.Skeleton.RosserAPI →
    (∀ (q : ℚ) (k m : ℕ),
        LegendreP2.Skeleton.expOK q k m = true → (LegendreP2.Skeleton.expBox q k m).Holds (Real.exp ↑q)) →
      ∀ (i : Fin LegendreP2.Proofs.G28.tightPlan.jobs.length) (lev cut : ℚ),
        LegendreP2.Proofs.G28.tightPlan.jobs[i].model = LegendreP2.Skeleton.OuterKernel.oddTree lev cut 463181 →
          ∀ (v : LegendreP2.Proofs.G28.OddSpectrum),
            LegendreP2.Proofs.G28.oddSpectrum ↑i = some v →
              ∀ (n : ℕ),
                1 ≤ n →
                  LegendreP2.Proofs.G28.tightRow.Contains (LegendreP2.Skeleton.logX n) →
                    (LegendreP2.Proofs.G28.tightRow.kernel n).Valid →
                      have Q :=
                        LegendreP2.Proofs.G28.blockPrimes LegendreP2.Proofs.G28.tightRow n
                          LegendreP2.Proofs.G28.tightPlan.jobs[i].block;
                      have z := LegendreP2.Proofs.G28.tightRow.cut n cut;
                      have Y := LegendreP2.Proofs.G28.tightRow.cut n lev;
                      ((∑ q ∈ Q,
                              |(LegendreP2.Proofs.G28.tightRow.kernel n).W -
                                  (LegendreP2.Proofs.G28.tightRow.kernel n).w q|) *
                            ∑ d ∈ LegendreP2.Proofs.G28.oddModuli z,
                              |LegendreP2.Proofs.G28.oddAxisCoeff 463181 z Y d|) /
                          (↑v.order + 1) ≤
                        LegendreP2.Proofs.G28.tightRow.unitMass n * ↑v.dc
LegendreP2.Proofs.G28.oddBin_mem : ∀ (U : ℝ) (q : ℕ),
  0 < q →
    ↑q ≤ U →
      LegendreP2.Proofs.G28.oddBoxTop U (LegendreP2.Proofs.G28.oddBin U q) / 2 < ↑q ∧
        ↑q ≤ LegendreP2.Proofs.G28.oddBoxTop U (LegendreP2.Proofs.G28.oddBin U q)
LegendreP2.Proofs.G28.oddDyadic_partition : ∀ (Q : Finset ℕ) (U z Y : ℝ) (F : ℕ → ℕ → ℝ),
  (∀ (q d : ℕ), LegendreP2.Proofs.G28.oddAxisCoeff 463181 z Y d = 0 → F q d = 0) →
    have V := 0.10331 * Y;
    have M := {d ∈ LegendreP2.Proofs.G28.oddModuli z | 128 ≤ d ∧ LegendreP2.Proofs.G28.oddAxisCoeff 463181 z Y d ≠ 0};
    ∑ q ∈ Q, ∑ d ∈ LegendreP2.Proofs.G28.oddModuli z with 128 ≤ d, F q d =
      ∑ ij ∈ Finset.image (LegendreP2.Proofs.G28.oddBin U) Q ×ˢ Finset.image (LegendreP2.Proofs.G28.oddBin V) M,
        ∑ q ∈ LegendreP2.Proofs.G28.oddFiber Q U ij.1, ∑ d ∈ LegendreP2.Proofs.G28.oddFiber M V ij.2, F q d
LegendreP2.Proofs.G28.oddDyadic_axes : LegendreP2.Skeleton.RosserAPI →
  ∀ (U z Y : ℝ),
    100 ≤ Y →
      ∀ (Q : Finset ℕ),
        (∀ q ∈ Q, Odd q ∧ ↑q ≤ U) →
          ∀ (j k : ℕ),
            have V := 0.10331 * Y;
            have M :=
              {d ∈ LegendreP2.Proofs.G28.oddModuli z | 128 ≤ d ∧ LegendreP2.Proofs.G28.oddAxisCoeff 463181 z Y d ≠ 0};
            LegendreP2.Proofs.G28.oddFiber Q U j ⊆ LegendreP2.Skeleton.oddAxis (LegendreP2.Proofs.G28.oddBoxTop U j) ∧
              LegendreP2.Proofs.G28.oddFiber M V k ⊆ LegendreP2.Skeleton.oddAxis (LegendreP2.Proofs.G28.oddBoxTop V k)
LegendreP2.Proofs.G28.oddBox_frequency : LegendreP2.Skeleton.FourierAPI →
  ∀ (box : LegendreP2.Skeleton.FourierBox) (w b : ℕ → ℝ) (x h : ℝ) (K : ℕ) (price : ℕ → ℝ),
    0 ≤ h →
      1 ≤ K →
        LegendreP2.Skeleton.FrequencyMajorant box.left box.right (fun q => |w q|) (fun d => |b d|) (x / 2) (h / 2)
            price →
          |LegendreP2.Proofs.G28.oddWindowSum box.left box.right w b x h 0| ≤
            ((∑ q ∈ box.left, |w q|) * ∑ d ∈ box.right, |b d|) / (↑K + 1) +
              2 * ∑ k ∈ Finset.Icc 1 K, price k * LegendreP2.Skeleton.hardPrice K k (h / 2) (box.u₀ * box.v₀)
LegendreP2.Proofs.G28.oddTree_block_of_boxes : LegendreP2.Skeleton.FourierAPI →
  ∀ (r : LegendreP2.Skeleton.BandRow) (n : ℕ) (j : LegendreP2.Skeleton.OuterBlock) (lev cut : ℚ) (B K : ℕ),
    1 ≤ K →
      r.delta = 0 →
        ∀ {ι : Type u_1} (I : Finset ι) (box : ι → LegendreP2.Skeleton.FourierBox) (price : ι → ℕ → ℝ),
          (∀ (F : ℕ → ℕ → ℝ),
              (∀ (q d : ℕ), LegendreP2.Proofs.G28.oddAxisCoeff B (r.cut n cut) (r.cut n lev) d = 0 → F q d = 0) →
                ∑ q ∈ LegendreP2.Proofs.G28.blockPrimes r n j,
                    ∑ d ∈ LegendreP2.Proofs.G28.oddModuli (r.cut n cut) with 128 ≤ d, F q d =
                  ∑ i ∈ I, ∑ q ∈ (box i).left, ∑ d ∈ (box i).right, F q d) →
            (∀ i ∈ I,
                LegendreP2.Skeleton.FrequencyMajorant (box i).left (box i).right
                  (fun q => |(r.kernel n).W - (r.kernel n).w q|)
                  (fun d => |LegendreP2.Proofs.G28.oddAxisCoeff B (r.cut n cut) (r.cut n lev) d|) (↑n ^ 2 / 2) (↑n)
                  (price i)) →
              (∑ q ∈ LegendreP2.Proofs.G28.blockPrimes r n j, |(r.kernel n).W - (r.kernel n).w q|) * 64 +
                    ∑ i ∈ I,
                      (((∑ q ∈ (box i).left, |(r.kernel n).W - (r.kernel n).w q|) *
                            ∑ d ∈ (box i).right, |LegendreP2.Proofs.G28.oddAxisCoeff B (r.cut n cut) (r.cut n lev) d|) /
                          (↑K + 1) +
                        2 *
                          ∑ k ∈ Finset.Icc 1 K,
                            price i k * LegendreP2.Skeleton.hardPrice K k (↑n) ((box i).u₀ * (box i).v₀)) ≤
                  r.unitMass n * ↑j.oscillation →
                (LegendreP2.Skeleton.OuterKernel.oddTree lev cut B).paysOscillation r n j
LegendreP2.Proofs.G28.exp_neg_gamma_odd : Real.exp (-Real.eulerMascheroniConstant) ≤ 56145948358 / 10 ^ 11
LegendreP2.Proofs.G28.tightOddMain_of_frontSample : LegendreInputs.PrimeEstimates →
  LegendreP2.Skeleton.RosserAPI →
    (∀ (t : ℚ) (terms : ℕ), 0 ≤ t → ↑(LegendreP2.Skeleton.expLowerSum t terms) ≤ Real.exp ↑t) →
      LegendreP2.Proofs.G28.OddNorm64 →
        ∀ (i : Fin LegendreP2.Proofs.G28.tightPlan.jobs.length) (lev cut L J P : ℚ),
          LegendreP2.Proofs.G28.tightPlan.jobs[i].model = LegendreP2.Skeleton.OuterKernel.oddTree lev cut 463181 →
            LegendreP2.Proofs.G28.tightOddLayer180 ↑i = some L →
              LegendreP2.Proofs.G28.tightOddRates ↑i = some (J, P) →
                LegendreP2.Proofs.G28.OddFrontSample lev cut L →
                  LegendreP2.Proofs.G28.OddMainRate LegendreP2.Proofs.G28.tightRow lev cut J
LegendreP2.Proofs.G28.markCharge_le_cut : ∀ (k : LegendreP2.Skeleton.Greaves),
  k.Valid →
    ∀ (q b : ℕ),
      0 < q →
        0 < b →
          k.z ≤ ↑q →
            ∀ M ≤ k.cut q,
              LegendreP2.Skeleton.markCharge k q b ≤
                (k.W - k.w q) * LegendreP2.Skeleton.siftIndicator b M + LegendreP2.Proofs.G28.oddRemainingMarks k q M b
LegendreP2.Proofs.G28.sift_le_oddTree : LegendreP2.Skeleton.RosserAPI →
  ∀ (z Y M : ℝ) (t : ℕ → ℝ) (b : ℕ),
    0 < b →
      2 < M →
        (∀ p ∈ LegendreP2.Skeleton.oddPrimes z, M ≤ ↑p → Real.log Y ≤ 3 * t p) →
          LegendreP2.Skeleton.siftIndicator b M ≤
            if Odd b then
              LegendreP2.Skeleton.treeAt LegendreP2.Skeleton.TreeSide.upper (LegendreP2.Skeleton.oddPrimes z) t Y b
            else 0
LegendreP2.Proofs.G28.quotientOddTree_eq : ∀ (r : LegendreP2.Skeleton.BandRow) (n q : ℕ) (z Y : ℝ) (t : ℕ → ℝ),
  0 < q →
    (LegendreP2.Proofs.G28.quotientTotal r n q fun b =>
        if Odd b then
          LegendreP2.Skeleton.treeAt LegendreP2.Skeleton.TreeSide.upper (LegendreP2.Skeleton.oddPrimes z) t Y b
        else 0) =
      (1 - ↑r.delta) * (2 * ↑n) / (2 * ↑q) *
          LegendreP2.Skeleton.densityMain LegendreP2.Skeleton.TreeSide.upper (LegendreP2.Skeleton.oddPrimes z) t Y +
        LegendreP2.Proofs.G28.oddTreeWindowError r n q z Y t
LegendreP2.Proofs.G28.outerCharge_fixedOddTree : LegendreP2.Skeleton.RosserAPI →
  ∀ (r : LegendreP2.Skeleton.BandRow) (n q : ℕ) (z Y M : ℝ) (t : ℕ → ℝ),
    (r.kernel n).Valid →
      0 < q →
        (r.kernel n).z ≤ ↑q →
          2 < M →
            M ≤ (r.kernel n).cut q →
              (∀ p ∈ LegendreP2.Skeleton.oddPrimes z, M ≤ ↑p → Real.log Y ≤ 3 * t p) →
                have k := r.kernel n;
                LegendreP2.Skeleton.outerCharge r n q ≤
                  (k.W - k.w q) *
                      ((1 - ↑r.delta) * (2 * ↑n) / (2 * ↑q) *
                          LegendreP2.Skeleton.densityMain LegendreP2.Skeleton.TreeSide.upper
                            (LegendreP2.Skeleton.oddPrimes z) t Y +
                        LegendreP2.Proofs.G28.oddTreeWindowError r n q z Y t) +
                    LegendreP2.Proofs.G28.quotientTotal r n q (LegendreP2.Proofs.G28.oddRemainingMarks k q M)
LegendreP2.Proofs.G28.outerCharge_oddTree : LegendreP2.Skeleton.RosserAPI →
  LegendreP2.Skeleton.SelbergAPI →
    ∀ (r : LegendreP2.Skeleton.BandRow) (n q : ℕ) (lev cut : ℚ),
      0 < n →
        0 < q →
          (r.kernel n).Valid →
            (r.kernel n).z ≤ ↑q →
              0 ≤ ↑r.delta ∧ ↑r.delta ≤ 1 / 2 →
                ∀ (M : ℝ),
                  2 < M →
                    M ≤ (r.kernel n).cut q →
                      M = min (r.cut n cut) (Real.exp (Real.log (r.cut n lev) / 3)) →
                        have k := r.kernel n;
                        have z := r.cut n cut;
                        have Y := r.cut n lev;
                        LegendreP2.Skeleton.outerCharge r n q ≤
                          (k.W - k.w q) *
                                ((1 - ↑r.delta) * (2 * ↑n) / (2 * ↑q) *
                                  LegendreP2.Skeleton.tagMean LegendreP2.Skeleton.hybridC 463181 z fun t =>
                                    LegendreP2.Skeleton.densityMain LegendreP2.Skeleton.TreeSide.upper
                                      (LegendreP2.Skeleton.oddPrimes z) t Y) +
                              LegendreP2.Proofs.G28.quotientTotal r n q
                                (LegendreP2.Proofs.G28.oddRemainingMarks k q M) +
                            (LegendreP2.Skeleton.OuterKernel.oddTree lev cut 463181).remainderAt r n q
LegendreP2.Proofs.G28.oddCell_price : LegendreP2.Skeleton.RosserAPI →
  LegendreP2.Skeleton.SelbergAPI →
    ∀ (r : LegendreP2.Skeleton.BandRow) (j : LegendreP2.Skeleton.BlockJob) (s : LegendreP2.Skeleton.AbelStep)
      (lev cut : ℚ),
      j.model = LegendreP2.Skeleton.OuterKernel.oddTree lev cut 463181 →
        LegendreP2.Proofs.G28.oddCellOK r s lev cut = true →
          (LegendreP2.Skeleton.OnRow r fun n => (r.kernel n).Valid) →
            0 ≤ ↑r.delta ∧ ↑r.delta ≤ 1 / 2 →
              LegendreP2.Proofs.G28.OddTariff r s lev cut → LegendreP2.Skeleton.PrimeHeightJob r j s
LegendreP2.Proofs.G28.oddMarks_zero : ∀ (k : LegendreP2.Skeleton.Greaves) (q b : ℕ),
  ∀ M ≤ k.z, LegendreP2.Proofs.G28.oddRemainingMarks k q M b = 0
LegendreP2.Proofs.G28.oddMeanDensity_le : LegendreInputs.PrimeEstimates →
  LegendreP2.Skeleton.RosserAPI →
    ∀ (z Y : ℝ),
      463181 < z →
        1 ≤ Real.log Y / Real.log z →
          (LegendreP2.Skeleton.tagMean LegendreP2.Skeleton.hybridC 463181 z fun t =>
              LegendreP2.Skeleton.densityMain LegendreP2.Skeleton.TreeSide.upper (LegendreP2.Skeleton.oddPrimes z) t
                Y) ≤
            LegendreP2.Skeleton.oddEuler z *
              (1 +
                LegendreP2.Skeleton.layerSum LegendreP2.Skeleton.TreeSide.upper (100027 / 100000)
                  (Real.log Y / Real.log z) (LegendreP2.Skeleton.oddPrimes z).card)
LegendreP2.Proofs.G28.oddMeanDensity_tail : LegendreInputs.PrimeEstimates →
  LegendreP2.Skeleton.RosserAPI →
    ∀ (z Y N : ℝ),
      463181 < z →
        1 ≤ Real.log Y / Real.log z →
          0 ≤ N →
            (∀ (u : ℝ),
                2 ≤ u → LegendreP2.Skeleton.lossLayer (100027 / 100000) 64 u ≤ N * LegendreP2.Skeleton.rosserH u) →
              have s := Real.log Y / Real.log z;
              (LegendreP2.Skeleton.tagMean LegendreP2.Skeleton.hybridC 463181 z fun t =>
                  LegendreP2.Skeleton.densityMain LegendreP2.Skeleton.TreeSide.upper (LegendreP2.Skeleton.oddPrimes z) t
                    Y) ≤
                LegendreP2.Skeleton.oddEuler z *
                  (1 +
                    (LegendreP2.Skeleton.layerSum LegendreP2.Skeleton.TreeSide.upper (100027 / 100000) s 64 +
                      N * LegendreP2.Skeleton.rosserH s * 0.99 / (1 - 0.99 ^ 2)))
LegendreP2.Proofs.G28.tightTreeDomain : ∀ j ∈ LegendreP2.Proofs.G28.tightPlan.jobs,
  j.block.method = LegendreP2.Skeleton.OuterMethod.fourierRosser →
    ∃ lev cut,
      j.model = LegendreP2.Skeleton.OuterKernel.oddTree lev cut 463181 ∧
        ∀ s ∈ j.block.steps, LegendreP2.Proofs.G28.oddCellOK LegendreP2.Proofs.G28.tightRow s lev cut = true
LegendreP2.Proofs.G28.tightTreeQuery : ∀ j ∈ LegendreP2.Proofs.G28.tightPlan.jobs,
  ∀ (lev cut : ℚ),
    j.model = LegendreP2.Skeleton.OuterKernel.oddTree lev cut 463181 →
      ∀ (n : ℕ),
        LegendreP2.Proofs.G28.tightRow.Contains (LegendreP2.Skeleton.logX n) →
          463181 < LegendreP2.Proofs.G28.tightRow.cut n cut ∧
            Real.log (LegendreP2.Proofs.G28.tightRow.cut n lev) / Real.log (LegendreP2.Proofs.G28.tightRow.cut n cut) =
                ↑(lev / cut) ∧
              1 ≤ lev / cut ∧ lev / cut ≤ 16
LegendreP2.Proofs.G28.tightTreeMarks_zero : ∀ (i : Fin LegendreP2.Proofs.G28.tightPlan.jobs.length),
  119 ≤ ↑i ∧ ↑i ≤ 121 →
    ∀ (lev cut : ℚ),
      LegendreP2.Proofs.G28.tightPlan.jobs[i].model = LegendreP2.Skeleton.OuterKernel.oddTree lev cut 463181 →
        ∀ (n q b : ℕ),
          1 ≤ (LegendreP2.Proofs.G28.tightRow.kernel n).D →
            LegendreP2.Proofs.G28.oddRemainingMarks (LegendreP2.Proofs.G28.tightRow.kernel n) q
                (LegendreP2.Proofs.G28.tightRow.cut n (min cut (lev / 3))) b =
              0
LegendreP2.Proofs.G28.amplitude_le : ∀ (r : LegendreP2.Skeleton.BandRow) (n q : ℕ) (s : LegendreP2.Skeleton.AbelStep),
  (r.kernel n).Valid →
    0 < q →
      0 ≤ s.lo → r.cut n s.lo ≤ ↑q → (r.kernel n).W - (r.kernel n).w q ≤ ↑(LegendreP2.Proofs.G28.oddAmplitude r s.lo)
LegendreP2.Proofs.G28.tightOddTariff_of_rates : ∀ (i : Fin LegendreP2.Proofs.G28.tightPlan.jobs.length)
  (lev cut J P : ℚ),
  LegendreP2.Proofs.G28.tightPlan.jobs[i].model = LegendreP2.Skeleton.OuterKernel.oddTree lev cut 463181 →
    LegendreP2.Proofs.G28.tightOddRates ↑i = some (J, P) →
      ∀ s ∈ LegendreP2.Proofs.G28.tightPlan.jobs[i].block.steps,
        (LegendreP2.Skeleton.OnRow LegendreP2.Proofs.G28.tightRow fun n =>
            (LegendreP2.Proofs.G28.tightRow.kernel n).Valid) →
          LegendreP2.Proofs.G28.OddMainRate LegendreP2.Proofs.G28.tightRow lev cut J →
            LegendreP2.Proofs.G28.OddPairRate LegendreP2.Proofs.G28.tightRow LegendreP2.Proofs.G28.tightPlan.jobs[i] lev
                cut P →
              LegendreP2.Proofs.G28.OddTariff LegendreP2.Proofs.G28.tightRow s lev cut
LegendreP2.Proofs.G28.tightOddZeroPairRate : ∀ (i : Fin LegendreP2.Proofs.G28.tightPlan.jobs.length),
  119 ≤ ↑i ∧ ↑i ≤ 121 →
    ∀ (lev cut : ℚ),
      LegendreP2.Proofs.G28.tightPlan.jobs[i].model = LegendreP2.Skeleton.OuterKernel.oddTree lev cut 463181 →
        (LegendreP2.Skeleton.OnRow LegendreP2.Proofs.G28.tightRow fun n =>
            (LegendreP2.Proofs.G28.tightRow.kernel n).Valid) →
          LegendreP2.Proofs.G28.OddPairRate LegendreP2.Proofs.G28.tightRow LegendreP2.Proofs.G28.tightPlan.jobs[i] lev
            cut 0
LegendreP2.Proofs.G28.oddSpectrum_exists : ∀ (i : Fin LegendreP2.Proofs.G28.tightPlan.jobs.length) (lev cut : ℚ)
  (B : ℕ),
  LegendreP2.Proofs.G28.tightPlan.jobs[i].model = LegendreP2.Skeleton.OuterKernel.oddTree lev cut B →
    ∃ v,
      LegendreP2.Proofs.G28.oddSpectrum ↑i = some v ∧
        1 ≤ v.order ∧
          0 ≤ v.dc ∧ 0 ≤ v.ac ∧ v.small + v.dc + v.ac = LegendreP2.Proofs.G28.tightPlan.jobs[i].block.oscillation
LegendreP2.Proofs.G28.blockWeight_cap : ∀ (r : LegendreP2.Skeleton.BandRow) (n : ℕ)
  (j : LegendreP2.Skeleton.OuterBlock),
  0 ≤ j.lo →
    (r.kernel n).Valid →
      ∑ q ∈ LegendreP2.Proofs.G28.blockPrimes r n j, |(r.kernel n).W - (r.kernel n).w q| ≤
        ↑(LegendreP2.Proofs.G28.blockPrimes r n j).card * ↑(LegendreP2.Proofs.G28.oddAmplitude r j.lo)
LegendreP2.Proofs.G28.tightOddSmallFee : LegendreInputs.PrimeEstimates →
  ∀ (i : Fin LegendreP2.Proofs.G28.tightPlan.jobs.length) (lev cut : ℚ) (B : ℕ),
    LegendreP2.Proofs.G28.tightPlan.jobs[i].model = LegendreP2.Skeleton.OuterKernel.oddTree lev cut B →
      ∀ (v : LegendreP2.Proofs.G28.OddSpectrum),
        LegendreP2.Proofs.G28.oddSpectrum ↑i = some v →
          ∀ (n : ℕ),
            1 ≤ n →
              LegendreP2.Proofs.G28.tightRow.Contains (LegendreP2.Skeleton.logX n) →
                (LegendreP2.Proofs.G28.tightRow.kernel n).Valid →
                  have b := LegendreP2.Proofs.G28.tightPlan.jobs[i].block;
                  have Q := LegendreP2.Proofs.G28.blockPrimes LegendreP2.Proofs.G28.tightRow n b;
                  (∑ q ∈ Q,
                        |(LegendreP2.Proofs.G28.tightRow.kernel n).W - (LegendreP2.Proofs.G28.tightRow.kernel n).w q|) *
                      64 ≤
                    LegendreP2.Proofs.G28.tightRow.unitMass n * ↑v.small
LegendreP2.Proofs.G28.oddAxis_support : LegendreP2.Skeleton.RosserAPI →
  ∀ (z Y : ℝ),
    100 ≤ Y →
      ∀ d ∈ LegendreP2.Proofs.G28.oddModuli z, 0.10331 * Y ≤ ↑d → LegendreP2.Proofs.G28.oddAxisCoeff 463181 z Y d = 0
LegendreP2.Proofs.G28.tightBlock163_prices : ∀ s ∈ LegendreP2.Proofs.G28.tightBlock163.block.steps,
  LegendreP2.Skeleton.PrimeHeightJob LegendreP2.Proofs.G28.tightRow LegendreP2.Proofs.G28.tightBlock163 s
LegendreP2.Proofs.G28.packedLevels283_valid : ∀ m ∈ LegendreP2.Proofs.G28.packedLevels283,
  LegendreP2.Proofs.G28.packedPhaseOK m 9699690 283
LegendreP2.Proofs.G28.packedWheel_bound : ∀ (M span width cap root : ℕ)
  (levels : List LegendreP2.Proofs.G28.PrimeMasks),
  (∀ m ∈ levels, LegendreP2.Proofs.G28.packedPhaseOK m M span) →
    width ≤ span →
      width < 65535 →
        LegendreP2.Proofs.G28.sparseDigits width root = true →
          (∀ (i : Fin width), root.testBit (16 * ↑i) = true) →
            LegendreP2.Proofs.G28.packedWheelCheck cap levels root = true →
              ∀ (start : ℕ), LegendreP2.Skeleton.wheelCount M start width ≤ cap
LegendreP2.Proofs.G28.lcmAbs_le_card_sq : LegendreP2.Skeleton.SelbergAPI →
  ∀ (S : Finset ℕ),
    LegendreP2.Skeleton.divClosed S →
      ∑ l ∈ LegendreP2.Skeleton.lcmSupport S, |LegendreP2.Skeleton.lcmCoeff S (LegendreP2.Skeleton.selbergCoeff S) l| ≤
        ↑S.card ^ 2
LegendreP2.Proofs.G28.remainingMarks_pair_budget : LegendreP2.Skeleton.SelbergAPI →
  ∀ (r : LegendreP2.Skeleton.BandRow) (n q N : ℕ) (S : Finset ℕ) (u E : ℝ),
    (r.kernel n).Valid →
      0 < n →
        0 < q →
          r.delta = 0 →
            1 < N →
              N ≤ q →
                0 < u →
                  u ≤ Real.log ↑N →
                    0 ≤ E →
                      (∀ p ∈ LegendreP2.Proofs.G28.pairPrimes (r.kernel n) q S,
                          LegendreP2.Proofs.G28.pairWeight (r.kernel n) q S p ≤ E) →
                        have P := LegendreP2.Proofs.G28.pairPrimes (r.kernel n) q S;
                        LegendreP2.Proofs.G28.quotientTotal r n q
                            (LegendreP2.Proofs.G28.remainingMarks (r.kernel n) q S) ≤
                          E * (2 * ↑n / ↑q / u * ∑ p ∈ P, (↑p)⁻¹ + ↑P.card * ↑N ^ 2)
LegendreP2.Proofs.G28.markedRange53 : LegendreInputs.PrimeEstimates →
  ∀ (ell : ℝ) (P : Finset ℕ),
    176 ≤ ell →
      ell ≤ 177 →
        (∀ p ∈ P, Nat.Prime p ∧ Real.exp (7e-2 * ell) ≤ ↑p ∧ ↑p < Real.exp (0.302 * ell)) →
          ∑ p ∈ P, (↑p)⁻¹ ≤ 1.51 ∧ P.card ≤ 10 ^ 24
LegendreP2.Proofs.G28.remainingMarks_eq_pairs : ∀ (r : LegendreP2.Skeleton.BandRow) (n q : ℕ) (S : Finset ℕ),
  (r.kernel n).Valid →
    0 < q →
      have k := r.kernel n;
      LegendreP2.Proofs.G28.quotientTotal r n q (LegendreP2.Proofs.G28.remainingMarks k q S) =
        ∑ p ∈ LegendreP2.Proofs.G28.pairPrimes k q S,
          LegendreP2.Proofs.G28.pairWeight k q S p *
            LegendreP2.Proofs.G28.quotientTotal r n (q * p) fun b => LegendreP2.Skeleton.siftIndicator b ↑q
LegendreP2.Proofs.G28.pairSift_le_gram_norm : LegendreP2.Skeleton.SelbergAPI →
  ∀ (r : LegendreP2.Skeleton.BandRow) (n d : ℕ) (top : ℝ) (S : Finset ℕ),
    LegendreP2.Skeleton.divClosed S →
      0 < n →
        0 < d →
          r.delta = 0 →
            (∀ e ∈ S, ∀ p ∈ e.primeFactors, ↑p < top) →
              (LegendreP2.Proofs.G28.quotientTotal r n d fun b => LegendreP2.Skeleton.siftIndicator b top) ≤
                2 * ↑n / ↑d * (1 / LegendreP2.Skeleton.gram S) +
                  ∑ l ∈ LegendreP2.Skeleton.lcmSupport S,
                    |LegendreP2.Skeleton.lcmCoeff S (LegendreP2.Skeleton.selbergCoeff S) l|
LegendreP2.Proofs.G28.presievedHits_eq : ∀ (M lo hi d : ℕ),
  0 < d →
    d.Coprime M →
      LegendreP2.Proofs.G28.presievedHits M lo hi d = LegendreP2.Skeleton.wheelCount M (lo / d + 1) (hi / d - lo / d)
LegendreP2.Proofs.G28.presieved_square_diagonal : ∀ (S : Finset ℕ) (w : ℕ → ℝ),
  (∀ d ∈ S, ∀ (e : ℕ), e ∣ d → e ∈ S) →
    (∀ d ∈ S, d ≠ 0) → LegendreP2.Skeleton.gramForm S w w = ∑ k ∈ S, ↑k.totient * (∑ d ∈ S with k ∣ d, w d / ↑d) ^ 2
LegendreP2.Proofs.G28.wheelCount_le_presieved_square : ∀ (M P lo hi : ℕ) (S : Finset ℕ) (w : ℕ → ℝ),
  1 ∈ S →
    w 1 = 1 →
      (∀ d ∈ S, d ∣ P) →
        ∀ (x v err : ℝ),
          (∀ a ∈ S, ∀ b ∈ S, |↑(LegendreP2.Proofs.G28.presievedHits M lo hi (a.lcm b)) - v * x / ↑(a.lcm b)| ≤ err) →
            ↑(LegendreP2.Skeleton.wheelCount (M * P) (lo + 1) (hi - lo)) ≤
              v * x * LegendreP2.Skeleton.gramForm S w w + err * (∑ a ∈ S, |w a|) ^ 2
LegendreP2.Proofs.G28.outerCharge_le_presieved_square : ∀ (r : LegendreP2.Skeleton.BandRow) (n q M P : ℕ),
  1 < (r.kernel n).D →
    r.delta = 0 →
      0 < q →
        (r.kernel n).z ≤ ↑q →
          (∀ (p : ℕ), Nat.Prime p → p ∣ M * P → ↑p < (r.kernel n).z) →
            ∀ (S : Finset ℕ) (w : ℕ → ℝ),
              1 ∈ S →
                w 1 = 1 →
                  (∀ d ∈ S, d ∣ P) →
                    ∀ (v err : ℝ),
                      (∀ a ∈ S, ∀ b ∈ S, 0 < a.lcm b ∧ (a.lcm b).Coprime M) →
                        (∀ a ∈ S,
                            ∀ b ∈ S,
                              have d := q * a.lcm b;
                              |↑(LegendreP2.Skeleton.wheelCount M (n ^ 2 / d + 1) ((n ^ 2 + 2 * n) / d - n ^ 2 / d)) -
                                    v * (2 * ↑n / ↑q) / ↑(a.lcm b)| ≤
                                err) →
                          LegendreP2.Skeleton.outerCharge r n q ≤
                            ((r.kernel n).W - (r.kernel n).w q) *
                              (v * (2 * ↑n / ↑q) * LegendreP2.Skeleton.gramForm S w w + err * (∑ a ∈ S, |w a|) ^ 2)
LegendreP2.Proofs.G28.expBlock_log_count : LegendreInputs.PrimeEstimates →
  ∀ (e ell a b : ℝ),
    0 < e →
      e ≤ ell →
        0 < a →
          a ≤ b →
            23 ≤ e * a →
              ↑{q ∈ LegendreInputs.primesLT (Real.exp (ell * b)) | Real.exp (ell * a) ≤ ↑q}.card ≤
                Real.exp (ell * b) * (Real.log (b / a) + 42 / 100 / (e * a) ^ 3)
LegendreP2.Proofs.G28.expBlock_count : LegendreInputs.PrimeEstimates →
  ∀ (e ell a b : ℝ),
    0 < e →
      e ≤ ell →
        0 < a →
          a ≤ b →
            23 ≤ e * a →
              ↑{q ∈ LegendreInputs.primesLT (Real.exp (ell * b)) | Real.exp (ell * a) ≤ ↑q}.card ≤
                Real.exp (ell * b) * (b / a - 1 + 42 / 100 / (e * a) ^ 3)
LegendreP2.Proofs.G28.expBlock_qnorm : LegendreInputs.PrimeEstimates →
  ∀ (e ell a b : ℝ),
    0 < e →
      e ≤ ell →
        0 < a →
          a ≤ b →
            23 ≤ e * a →
              ↑{q ∈ LegendreInputs.primesLT (Real.exp (ell * b)) | Real.exp (ell * a) ≤ ↑q}.card ≤
                Real.exp (ell * b) * min (Real.log (b / a) + 42 / 100 / (e * a) ^ 3) (63 / 50 / (e * b))
LegendreP2.Proofs.G28.priorityEndpoints : ((LegendreP2.Proofs.G28.rowAt LegendreP2.Proofs.G28.row226).lo,
      (LegendreP2.Proofs.G28.rowAt LegendreP2.Proofs.G28.row226).hi) =
    (226, some 228) ∧
  ((LegendreP2.Proofs.G28.rowAt LegendreP2.Proofs.G28.row339).lo,
        (LegendreP2.Proofs.G28.rowAt LegendreP2.Proofs.G28.row339).hi) =
      (339, some 340) ∧
    ((LegendreP2.Proofs.G28.rowAt LegendreP2.Proofs.G28.row468).lo,
          (LegendreP2.Proofs.G28.rowAt LegendreP2.Proofs.G28.row468).hi) =
        (468, some 469) ∧
      ((LegendreP2.Proofs.G28.rowAt LegendreP2.Proofs.G28.row950).lo,
          (LegendreP2.Proofs.G28.rowAt LegendreP2.Proofs.G28.row950).hi) =
        (950, none)
LegendreP2.Proofs.G28.minimumGap : ∀ (id : LegendreP2.Proofs.G28.RowId),
  6007 / 100000000 ≤ (LegendreP2.Proofs.G28.rowAt id).grant - (LegendreP2.Proofs.G28.rowAt id).cost ∧
    ((LegendreP2.Proofs.G28.rowAt id).grant - (LegendreP2.Proofs.G28.rowAt id).cost = 6007 / 100000000 ↔
      LegendreP2.Proofs.G28.rowAt id = LegendreP2.Proofs.G28.rowAt LegendreP2.Proofs.G28.row339)
LegendreP2.Proofs.G28.plan226_check : LegendreP2.Proofs.G28.plan226.check
    (LegendreP2.Proofs.G28.rowAt LegendreP2.Proofs.G28.row226) =
  true
LegendreP2.Proofs.G28.plan468_check : LegendreP2.Proofs.G28.plan468.check
    (LegendreP2.Proofs.G28.rowAt LegendreP2.Proofs.G28.row468) =
  true
LegendreP2.Proofs.G28.plan950_check : LegendreP2.Proofs.G28.plan950.check
    (LegendreP2.Proofs.G28.rowAt LegendreP2.Proofs.G28.row950) =
  true
LegendreP2.Proofs.G28.priorityPlan_checked : ∀ (id : LegendreP2.Proofs.G28.RowId) (p : LegendreP2.Skeleton.OuterPlan),
  LegendreP2.Proofs.G28.priorityPlan id = some p → p.check (LegendreP2.Proofs.G28.rowAt id) = true
LegendreP2.Proofs.G28.registerPriorityRows : ∀ (plans : LegendreP2.Proofs.G28.RowId → LegendreP2.Skeleton.OuterPlan),
  (∀ (id : LegendreP2.Proofs.G28.RowId),
      LegendreP2.Proofs.G28.priorityPlan id = none → (plans id).check (LegendreP2.Proofs.G28.rowAt id) = true) →
    (∀ (id : LegendreP2.Proofs.G28.RowId) (method : LegendreP2.Skeleton.OuterMethod),
        LegendreP2.Proofs.G28.WithInputs
          (LegendreP2.Proofs.G28.CellPrices (LegendreP2.Proofs.G28.rowAt id)
            ((LegendreP2.Proofs.G28.priorityPlan id).getD (plans id)) method)) →
      (∀ (id : LegendreP2.Proofs.G28.RowId),
          LegendreP2.Proofs.G28.WithInputs
            (LegendreP2.Proofs.G28.SquareOscillations (LegendreP2.Proofs.G28.rowAt id)
              ((LegendreP2.Proofs.G28.priorityPlan id).getD (plans id)))) →
        (∀ (id : LegendreP2.Proofs.G28.RowId),
            LegendreP2.Proofs.G28.WithInputs
              (LegendreP2.Proofs.G28.TreeOscillations (LegendreP2.Proofs.G28.rowAt id)
                ((LegendreP2.Proofs.G28.priorityPlan id).getD (plans id)))) →
          ∀ (stage : LegendreP2.Skeleton.UpperStage),
            LegendreInputs.PrimeEstimates →
              LegendreP2.Skeleton.RosserAPI →
                LegendreP2.Skeleton.SelbergAPI →
                  LegendreP2.Skeleton.WheelAPI →
                    LegendreP2.Skeleton.FourierAPI →
                      LegendreP2.Skeleton.TailControl →
                        ∀ r ∈ stage.rows, ∃ p, LegendreP2.Skeleton.NegativeRegistration r p
LegendreP2.Proofs.G28.rayAbsoluteLevels : ∀ (i : Fin 4), LegendreP2.Proofs.G28.rayAbsoluteLevel i = 1 / 2
LegendreP2.Proofs.G28.absoluteFee_le_left : ∀ (τ T t₁ v g d K L₀ L : ℝ),
  0 < τ →
    T ≤ 1 / 2 →
      v ≤ t₁ →
        0 < g →
          0 ≤ d →
            0 < L₀ →
              L₀ ≤ L →
                LegendreP2.Proofs.G28.absoluteFee τ T t₁ v g d K L₀ L ≤
                  LegendreP2.Proofs.G28.absoluteFee τ T t₁ v g d K L₀ L₀
LegendreP2.Proofs.G28.rayAbsoluteFee_le : ∀ (i : Fin 4) (v g d K L : ℝ),
  v ≤ ↑(LegendreP2.Proofs.G28.rayAbsoluteGeometry i).1 →
    0 < g →
      0 ≤ d →
        950 ≤ L →
          LegendreP2.Proofs.G28.absoluteFee (↑LegendreP2.Proofs.G28.rayRow.tau)
              (↑(LegendreP2.Proofs.G28.rayAbsoluteLevel i)) (↑(LegendreP2.Proofs.G28.rayAbsoluteGeometry i).1) v g d K
              950 L ≤
            LegendreP2.Proofs.G28.absoluteFee (↑LegendreP2.Proofs.G28.rayRow.tau)
              (↑(LegendreP2.Proofs.G28.rayAbsoluteLevel i)) (↑(LegendreP2.Proofs.G28.rayAbsoluteGeometry i).1) v g d K
              950 950
LegendreP2.Proofs.G28.registerFromTariffs : (∀ (r : LegendreP2.Skeleton.BandRow) (n : ℕ),
    1 ≤ n →
      r.Contains (LegendreP2.Skeleton.logX n) →
        r.Admissible →
          r.DegreeOK → (r.kernel n).Valid ∧ ↑(n ^ 2 + 2 * n) < (r.kernel n).D ^ (r.kernel n).g ∧ 0 < r.unitMass n) →
  (∀ (t : ℚ) (terms : ℕ), 0 ≤ t → ↑(LegendreP2.Skeleton.expLowerSum t terms) ≤ Real.exp ↑t) →
    (∀ (q : ℚ) (k m : ℕ),
        LegendreP2.Skeleton.expOK q k m = true → (LegendreP2.Skeleton.expBox q k m).Holds (Real.exp ↑q)) →
      LegendreP2.Proofs.G28.WithInputs LegendreP2.Proofs.G28.EarlyLcmFees →
        LegendreP2.Proofs.G28.OddNorm64 →
          LegendreP2.Proofs.G28.TightOddLongSamples →
            LegendreP2.Proofs.G28.OddFrontSample 3 1 LegendreP2.Proofs.G28.tightOddLayerThree →
              LegendreP2.Proofs.G28.WithInputs LegendreP2.Proofs.G28.TightOddPositivePairs →
                LegendreP2.Proofs.G28.WithInputs LegendreP2.Proofs.G28.PointFees →
                  LegendreP2.Proofs.G28.WithInputs (LegendreP2.Proofs.G28.TightSpectralFees true) →
                    LegendreP2.Proofs.G28.WithInputs (LegendreP2.Proofs.G28.TightSpectralFees false) →
                      LegendreP2.Proofs.G28.WithInputs LegendreP2.Proofs.G28.TightOddAC →
                        ∀ (plans : LegendreP2.Proofs.G28.RowId → LegendreP2.Skeleton.OuterPlan),
                          (∀ (id : LegendreP2.Proofs.G28.RowId),
                              LegendreP2.Proofs.G28.priorityPlan id = none →
                                (plans id).check (LegendreP2.Proofs.G28.rowAt id) = true) →
                            (∀ (id : LegendreP2.Proofs.G28.RowId),
                                id ≠ LegendreP2.Proofs.G28.row339 →
                                  ∀ (m : LegendreP2.Skeleton.OuterMethod),
                                    LegendreP2.Proofs.G28.WithInputs
                                      (LegendreP2.Proofs.G28.CellPrices (LegendreP2.Proofs.G28.rowAt id)
                                        ((LegendreP2.Proofs.G28.priorityPlan id).getD (plans id)) m)) →
                              (∀ (id : LegendreP2.Proofs.G28.RowId),
                                  id ≠ LegendreP2.Proofs.G28.row339 →
                                    LegendreP2.Proofs.G28.WithInputs
                                      (LegendreP2.Proofs.G28.SquareOscillations (LegendreP2.Proofs.G28.rowAt id)
                                        ((LegendreP2.Proofs.G28.priorityPlan id).getD (plans id)))) →
                                (∀ (id : LegendreP2.Proofs.G28.RowId),
                                    id ≠ LegendreP2.Proofs.G28.row339 →
                                      LegendreP2.Proofs.G28.WithInputs
                                        (LegendreP2.Proofs.G28.TreeOscillations (LegendreP2.Proofs.G28.rowAt id)
                                          ((LegendreP2.Proofs.G28.priorityPlan id).getD (plans id)))) →
                                  ∀ (stage : LegendreP2.Skeleton.UpperStage),
                                    LegendreInputs.PrimeEstimates →
                                      LegendreP2.Skeleton.RosserAPI →
                                        LegendreP2.Skeleton.SelbergAPI →
                                          LegendreP2.Skeleton.WheelAPI →
                                            LegendreP2.Skeleton.FourierAPI →
                                              LegendreP2.Skeleton.TailControl →
                                                ∀ r ∈ stage.rows, ∃ p, LegendreP2.Skeleton.NegativeRegistration r p
LegendreP2.Proofs.G28.remainingMarks_le_cap : ∀ (k : LegendreP2.Skeleton.Greaves) (q b : ℕ) (S : Finset ℕ),
  0 < b →
    ∀ (E : ℝ),
      0 ≤ E →
        (∀ p ∈ LegendreP2.Skeleton.primeBand b k.z (k.cut q),
            k.w p - (k.W - k.w q) * (1 + if p ∈ S then LegendreP2.Skeleton.selbergCoeff S p else 0) ^ 2 ≤ E) →
          LegendreP2.Proofs.G28.remainingMarks k q S b ≤ E
LegendreP2.Proofs.G28.quotientTotal_le_hardCap : (∀ (n d r : ℕ) (δ : ℝ),
    0 < n →
      0 < d →
        r < d →
          0 ≤ δ ∧ δ ≤ 1 / 2 →
            (LegendreP2.Skeleton.weightedTotal n δ fun m => if m % d = r then 1 else 0) =
              (1 - δ) * (2 * ↑n) / ↑d + LegendreP2.Skeleton.latticeError (↑n ^ 2) (2 * ↑n) (↑d) (-↑r / ↑d) δ) →
  ∀ (r : LegendreP2.Skeleton.BandRow) (n q : ℕ) (f : ℕ → ℝ) (E : ℝ),
    0 ≤ E →
      0 < n →
        0 < q →
          r.delta = 0 →
            (∀ (b : ℕ), 0 < b → f b ≤ E) → LegendreP2.Proofs.G28.quotientTotal r n q f ≤ E * (2 * ↑n / ↑q + 1)
LegendreP2.Proofs.G28.tight53_slope : LegendreInputs.PrimeEstimates →
  LegendreP2.Skeleton.SelbergAPI →
    ∀ (ell : ℝ),
      339 * (13 / 25) ≤ ell →
        ell ≤ 340 * (13 / 25) →
          (↑LegendreP2.Proofs.G28.rad53 + ↑5889e-6) * ell ≤
            LegendreP2.Skeleton.gram
              (LegendreP2.Skeleton.gramSupport (Real.exp (↑LegendreP2.Proofs.G28.rad53 * ell))
                (Real.exp (↑LegendreP2.Proofs.G28.cut53 * ell)))
LegendreP2.Proofs.G28.tight54_slope : LegendreInputs.PrimeEstimates →
  LegendreP2.Skeleton.SelbergAPI →
    ∀ (ell : ℝ),
      339 * (13 / 25) ≤ ell →
        ell ≤ 340 * (13 / 25) →
          (↑LegendreP2.Proofs.G28.rad54 + ↑(7107 / 1000000)) * ell ≤
            LegendreP2.Skeleton.gram
              (LegendreP2.Skeleton.gramSupport (Real.exp (↑LegendreP2.Proofs.G28.rad54 * ell))
                (Real.exp (↑LegendreP2.Proofs.G28.cut54 * ell)))
LegendreP2.Proofs.G28.tightRestrictedFees : LegendreInputs.PrimeEstimates →
  LegendreP2.Skeleton.SelbergAPI →
    ∀ (i : Fin LegendreP2.Proofs.G28.tightPlan.jobs.length) (v : LegendreP2.Proofs.G28.RestrictedWitness),
      LegendreP2.Proofs.G28.restrictedWitness ↑i = some v →
        ∀ (rad cut : ℚ),
          LegendreP2.Proofs.G28.tightPlan.jobs[i].model = LegendreP2.Skeleton.OuterKernel.square rad cut 1 →
            ∀ s ∈ LegendreP2.Proofs.G28.tightPlan.jobs[i].block.steps,
              LegendreP2.Proofs.G28.SquareTariff LegendreP2.Proofs.G28.tightRow s rad cut
LegendreP2.Proofs.G28.weightedPrimeLoss : LegendreInputs.PrimeEstimates →
  ∀ (S : Finset ℕ) (a b E : ℝ),
    LegendreP2.Proofs.G28.GramTier a E →
      a ≤ b →
        (∀ p ∈ S, Nat.Prime p ∧ Real.exp a ≤ ↑p ∧ ↑p < Real.exp b) →
          ∑ p ∈ S, (b - Real.log ↑p + 1.48) * (↑p)⁻¹ ≤
            b * (Real.log b - Real.log a) - (b - a) + (b - a) * (E / a ^ 3) +
              1.48 * (Real.log b - Real.log a + E / a ^ 3)
LegendreP2.Proofs.G28.restrictedGram_price : LegendreInputs.PrimeEstimates →
  LegendreP2.Skeleton.SelbergAPI →
    ∀ (a b E : ℝ),
      LegendreP2.Proofs.G28.GramTier a E →
        a ≤ b →
          have C := Real.exp a;
          have R := Real.exp b;
          b + 1.332 - 12 * R ^ (-(1 / 3)) -
              C / (C - 1) *
                (b * (Real.log b - Real.log a) - (b - a) + (b - a) * (E / a ^ 3) +
                  1.48 * (Real.log b - Real.log a + E / a ^ 3)) ≤
            LegendreP2.Skeleton.gram (LegendreP2.Skeleton.gramSupport R C)
LegendreP2.Proofs.G28.restrictedSlab_lower : LegendreInputs.PrimeEstimates →
  LegendreP2.Skeleton.SelbergAPI →
    ∀ (rad cut lo hi gain : ℚ) (v : LegendreP2.Proofs.G28.GramWitness),
      LegendreP2.Proofs.G28.restrictedSlabOK rad cut lo hi gain v →
        ∀ (ell : ℝ),
          ↑lo ≤ ell →
            ell ≤ ↑hi →
              (↑rad + ↑gain) * ell ≤
                LegendreP2.Skeleton.gram
                  (LegendreP2.Skeleton.gramSupport (Real.exp (↑rad * ell)) (Real.exp (↑cut * ell)))
LegendreP2.Proofs.G28.registerRow : ∀ (r : LegendreP2.Skeleton.BandRow) (p : LegendreP2.Skeleton.OuterPlan),
  p.check r = true →
    (∀ (method : LegendreP2.Skeleton.OuterMethod), LegendreP2.Proofs.G28.CellPrices r p method) →
      LegendreP2.Proofs.G28.SquareOscillations r p →
        LegendreP2.Proofs.G28.TreeOscillations r p → LegendreP2.Skeleton.NegativeRegistration r p
LegendreP2.Proofs.G28.registerOuterPlan : ∀ (plans : LegendreP2.Proofs.G28.RowId → LegendreP2.Skeleton.OuterPlan),
  (∀ (id : LegendreP2.Proofs.G28.RowId), (plans id).check (LegendreP2.Proofs.G28.rowAt id) = true) →
    (∀ (id : LegendreP2.Proofs.G28.RowId) (method : LegendreP2.Skeleton.OuterMethod),
        LegendreP2.Proofs.G28.WithInputs
          (LegendreP2.Proofs.G28.CellPrices (LegendreP2.Proofs.G28.rowAt id) (plans id) method)) →
      (∀ (id : LegendreP2.Proofs.G28.RowId),
          LegendreP2.Proofs.G28.WithInputs
            (LegendreP2.Proofs.G28.SquareOscillations (LegendreP2.Proofs.G28.rowAt id) (plans id))) →
        (∀ (id : LegendreP2.Proofs.G28.RowId),
            LegendreP2.Proofs.G28.WithInputs
              (LegendreP2.Proofs.G28.TreeOscillations (LegendreP2.Proofs.G28.rowAt id) (plans id))) →
          ∀ (stage : LegendreP2.Skeleton.UpperStage),
            LegendreInputs.PrimeEstimates →
              LegendreP2.Skeleton.RosserAPI →
                LegendreP2.Skeleton.SelbergAPI →
                  LegendreP2.Skeleton.WheelAPI →
                    LegendreP2.Skeleton.FourierAPI →
                      LegendreP2.Skeleton.TailControl →
                        ∀ r ∈ stage.rows, ∃ p, LegendreP2.Skeleton.NegativeRegistration r p
LegendreP2.Proofs.G28.tightBlock167_price3 : LegendreP2.Skeleton.PrimeHeightJob LegendreP2.Proofs.G28.tightRow
  LegendreP2.Proofs.G28.tightBlock167 LegendreP2.Proofs.G28.tightBlock167.block.steps[3]
LegendreP2.Proofs.G28.tightBlock167_price4 : LegendreP2.Skeleton.PrimeHeightJob LegendreP2.Proofs.G28.tightRow
  LegendreP2.Proofs.G28.tightBlock167 LegendreP2.Proofs.G28.tightBlock167.block.steps[4]
LegendreP2.Proofs.G28.tightBlock168_prices : ∀ s ∈ LegendreP2.Proofs.G28.tightBlock168.block.steps,
  LegendreP2.Skeleton.PrimeHeightJob LegendreP2.Proofs.G28.tightRow LegendreP2.Proofs.G28.tightBlock168 s
LegendreP2.Proofs.G28.tightBlock169_prices : ∀ s ∈ LegendreP2.Proofs.G28.tightBlock169.block.steps,
  LegendreP2.Skeleton.PrimeHeightJob LegendreP2.Proofs.G28.tightRow LegendreP2.Proofs.G28.tightBlock169 s
LegendreP2.Proofs.G28.tightBlock170_prices : ∀ s ∈ LegendreP2.Proofs.G28.tightBlock170.block.steps,
  LegendreP2.Skeleton.PrimeHeightJob LegendreP2.Proofs.G28.tightRow LegendreP2.Proofs.G28.tightBlock170 s
LegendreP2.Proofs.G28.tightBlock171_prices : ∀ s ∈ LegendreP2.Proofs.G28.tightBlock171.block.steps,
  LegendreP2.Skeleton.PrimeHeightJob LegendreP2.Proofs.G28.tightRow LegendreP2.Proofs.G28.tightBlock171 s
LegendreP2.Proofs.G28.tightBlock172_prices : ∀ s ∈ LegendreP2.Proofs.G28.tightBlock172.block.steps,
  LegendreP2.Skeleton.PrimeHeightJob LegendreP2.Proofs.G28.tightRow LegendreP2.Proofs.G28.tightBlock172 s
LegendreP2.Proofs.G28.tightBlock173_prices : ∀ s ∈ LegendreP2.Proofs.G28.tightBlock173.block.steps,
  LegendreP2.Skeleton.PrimeHeightJob LegendreP2.Proofs.G28.tightRow LegendreP2.Proofs.G28.tightBlock173 s
@LegendreP2.Proofs.G28.HardSignal.original_bound : ∀ {ι : Type u_1} (a : LegendreP2.Proofs.G28.HardSignal ι)
  (e : ι ≃ ℕ), LegendreP2.Skeleton.FourierAPI → ∀ (x h : ℝ) (K : ℕ), 1 ≤ K → |a.error x h| ≤ a.dc K + a.ac x h K
LegendreP2.Proofs.G28.lcmSignal_error : ∀ (r : LegendreP2.Skeleton.BandRow) (n : ℕ) (b : LegendreP2.Skeleton.OuterBlock)
  (rad cut share : ℚ),
  r.delta = 0 →
    have Q := LegendreP2.Proofs.G28.blockPrimes r n b;
    have S := LegendreP2.Skeleton.gramSupport (r.cut n rad) (r.cut n cut);
    ∑ q ∈ Q, (LegendreP2.Skeleton.OuterKernel.square rad cut share).remainderAt r n q =
      (LegendreP2.Proofs.G28.lcmSignal Q S (LegendreP2.Proofs.G28.squareWeight r n share)).error (↑n ^ 2) (2 * ↑n)
LegendreP2.Proofs.G28.tripleSignal_error : LegendreP2.Skeleton.SelbergAPI →
  ∀ (Q S : Finset ℕ) (w : ℕ → ℝ) (x h : ℝ),
    (LegendreP2.Proofs.G28.lcmSignal Q S w).error x h = (LegendreP2.Proofs.G28.tripleSignal Q S w).error x h
LegendreP2.Proofs.G28.squareOsc_of_split : LegendreP2.Skeleton.FourierAPI →
  LegendreP2.Skeleton.SelbergAPI →
    ∀ (r : LegendreP2.Skeleton.BandRow) (j : LegendreP2.Skeleton.BlockJob) (rad cut share : ℚ),
      j.model = LegendreP2.Skeleton.OuterKernel.square rad cut share →
        r.delta = 0 →
          (LegendreP2.Skeleton.OnRow r fun n => 0 ≤ r.unitMass n) →
            ∀ (v : LegendreP2.Proofs.G28.SpectralSplit),
              v.check j.block = true →
                v.Paid r j.block rad cut share true →
                  v.Paid r j.block rad cut share false → LegendreP2.Skeleton.OscillationJob r j
LegendreP2.Proofs.G28.lcmSignal_dc : ∀ (Q S : Finset ℕ) (w : ℕ → ℝ) (K : ℕ),
  (LegendreP2.Proofs.G28.lcmSignal Q S w).dc K =
    ((∑ q ∈ Q, |w q|) *
        ∑ m ∈ LegendreP2.Skeleton.lcmSupport S,
          |LegendreP2.Skeleton.lcmCoeff S (LegendreP2.Skeleton.selbergCoeff S) m|) /
      (↑K + 1)
LegendreP2.Proofs.G28.tripleSignal_dc : ∀ (Q S : Finset ℕ) (w : ℕ → ℝ) (K : ℕ),
  (LegendreP2.Proofs.G28.tripleSignal Q S w).dc K =
    (∑ q ∈ Q, |w q|) * (∑ d ∈ S, |LegendreP2.Skeleton.selbergCoeff S d|) ^ 2 / (↑K + 1)
LegendreP2.Proofs.G28.lcmSignal_frequency : ∀ (Q S : Finset ℕ) (w : ℕ → ℝ) (x : ℝ) (k : ℕ) (absolute : Bool),
  have a := LegendreP2.Proofs.G28.lcmSignal Q S w;
  a.transform (if absolute = true then fun i => |a.weight i| else a.weight) x k =
    LegendreP2.Skeleton.singleSum Q (LegendreP2.Skeleton.lcmSupport S)
      (fun q => ↑(LegendreP2.Proofs.G28.transformWeight absolute w q))
      (fun m =>
        ↑(LegendreP2.Proofs.G28.transformWeight absolute
            (LegendreP2.Skeleton.lcmCoeff S (LegendreP2.Skeleton.selbergCoeff S)) m))
      (↑k * x)
LegendreP2.Proofs.G28.tripleSignal_frequency : LegendreP2.Skeleton.SelbergAPI →
  ∀ (Q S : Finset ℕ) (M : ℕ),
    S ⊆ Finset.Icc 1 M →
      ∀ (w : ℕ → ℝ) (x : ℝ) (k : ℕ) (absolute : Bool),
        have a := LegendreP2.Proofs.G28.tripleSignal Q S w;
        have v := LegendreP2.Proofs.G28.transformWeight absolute (LegendreP2.Skeleton.selbergCoeff S);
        a.transform (if absolute = true then fun i => |a.weight i| else a.weight) x k =
          ∑ q ∈ Q,
            ↑(LegendreP2.Proofs.G28.transformWeight absolute w q) *
              ∑ g ∈ Finset.Icc 1 M,
                ∑ e ∈ Finset.Icc 1 M,
                  ∑ u ∈ Finset.Icc 1 M with g * e * u ∈ S,
                    ∑ z ∈ Finset.Icc 1 M with g * e * z ∈ S,
                      ↑(↑(ArithmeticFunction.moebius e) * v (g * e * u) * v (g * e * z)) *
                        LegendreP2.Skeleton.fourierE (↑k * (x / (↑q * ↑(g * e ^ 2 * u * z))))
LegendreP2.Proofs.G28.quotientSquare_eq : LegendreP2.Skeleton.SelbergAPI →
  ∀ (r : LegendreP2.Skeleton.BandRow) (n q : ℕ) (S : Finset ℕ),
    LegendreP2.Skeleton.divClosed S →
      0 < n →
        0 < q →
          0 ≤ ↑r.delta ∧ ↑r.delta ≤ 1 / 2 →
            (LegendreP2.Proofs.G28.quotientTotal r n q fun b =>
                LegendreP2.Skeleton.divisorPoly S (LegendreP2.Skeleton.selbergCoeff S) b ^ 2) =
              (1 - ↑r.delta) * (2 * ↑n) / ↑q * (1 / LegendreP2.Skeleton.gram S) +
                ∑ m ∈ LegendreP2.Skeleton.lcmSupport S,
                  LegendreP2.Skeleton.lcmCoeff S (LegendreP2.Skeleton.selbergCoeff S) m *
                    LegendreP2.Skeleton.latticeError (↑n ^ 2) (2 * ↑n) (↑q * ↑m) 0 ↑r.delta
LegendreP2.Proofs.G28.square_main_and_remainder : LegendreP2.Skeleton.SelbergAPI →
  ∀ (r : LegendreP2.Skeleton.BandRow) (n q : ℕ) (rad cut share : ℚ),
    0 < n →
      0 < q →
        1 < r.cut n rad →
          0 ≤ ↑r.delta ∧ ↑r.delta ≤ 1 / 2 →
            have S := LegendreP2.Skeleton.gramSupport (r.cut n rad) (r.cut n cut);
            have coeff := ((r.kernel n).W - (r.kernel n).w q) * ↑share;
            (coeff *
                LegendreP2.Proofs.G28.quotientTotal r n q fun b =>
                  LegendreP2.Skeleton.divisorPoly S (LegendreP2.Skeleton.selbergCoeff S) b ^ 2) =
              coeff * ((1 - ↑r.delta) * (2 * ↑n) / ↑q * (1 / LegendreP2.Skeleton.gram S)) +
                (LegendreP2.Skeleton.OuterKernel.square rad cut share).remainderAt r n q
LegendreP2.Proofs.G28.outerCharge_square : LegendreP2.Skeleton.SelbergAPI →
  ∀ (r : LegendreP2.Skeleton.BandRow) (n q : ℕ) (rad cut : ℚ),
    0 < n →
      (r.kernel n).Valid →
        Nat.Prime q ∧ (r.kernel n).z ≤ ↑q ∧ ↑q < (r.kernel n).y →
          1 < r.cut n rad →
            0 < r.cut n cut ∧ r.cut n cut ≤ (r.kernel n).cut q →
              0 ≤ ↑r.delta ∧ ↑r.delta ≤ 1 / 2 →
                have k := r.kernel n;
                have S := LegendreP2.Skeleton.gramSupport (r.cut n rad) (r.cut n cut);
                LegendreP2.Skeleton.outerCharge r n q ≤
                  (k.W - k.w q) * ((1 - ↑r.delta) * (2 * ↑n) / ↑q * (1 / LegendreP2.Skeleton.gram S)) +
                      LegendreP2.Proofs.G28.quotientTotal r n q (LegendreP2.Proofs.G28.remainingMarks k q S) +
                    (LegendreP2.Skeleton.OuterKernel.square rad cut 1).remainderAt r n q
LegendreP2.Proofs.G28.squareCell_price : LegendreP2.Skeleton.SelbergAPI →
  ∀ (r : LegendreP2.Skeleton.BandRow) (j : LegendreP2.Skeleton.BlockJob) (s : LegendreP2.Skeleton.AbelStep)
    (rad cut : ℚ),
    j.model = LegendreP2.Skeleton.OuterKernel.square rad cut 1 →
      LegendreP2.Proofs.G28.squareCellOK r s rad cut = true →
        (LegendreP2.Skeleton.OnRow r fun n => (r.kernel n).Valid) →
          0 ≤ ↑r.delta ∧ ↑r.delta ≤ 1 / 2 →
            LegendreP2.Proofs.G28.SquareTariff r s rad cut → LegendreP2.Skeleton.PrimeHeightJob r j s
LegendreP2.Proofs.G28.primeCoeff_gram : ∀ (R C : ℝ) (p : ℕ),
  Nat.Prime p →
    1 < R →
      |LegendreP2.Skeleton.selbergCoeff (LegendreP2.Skeleton.gramSupport R C) p| *
          LegendreP2.Skeleton.gram (LegendreP2.Skeleton.gramSupport R C) ≤
        ↑p / (↑p - 1) * LegendreP2.Skeleton.gram (LegendreP2.Skeleton.gramSupport (R / ↑p) (R / ↑p))
LegendreP2.Proofs.G28.squareGram_tariff : (∀ (R : ℝ),
    1 ≤ R →
      have G := LegendreP2.Skeleton.gram (LegendreP2.Skeleton.gramSupport R R);
      Real.log R ≤ G ∧ G ≤ Real.log R + 1.48 ∧ Real.log R + 1.332 - 12 * R ^ (-(1 / 3)) ≤ G) →
  ∀ (s : LegendreP2.Skeleton.AbelStep) (rad cut gain alpha : ℚ),
    (∀ (ell : ℝ),
        339 * (13 / 25) ≤ ell →
          ell ≤ 340 * (13 / 25) →
            (↑rad + ↑gain) * ell ≤
              LegendreP2.Skeleton.gram
                (LegendreP2.Skeleton.gramSupport (Real.exp (↑rad * ell)) (Real.exp (↑cut * ell)))) →
      LegendreP2.Proofs.G28.squareGramOK s rad gain alpha = true →
        LegendreP2.Proofs.G28.SquareTariff LegendreP2.Proofs.G28.tightRow s rad cut
LegendreP2.Proofs.G28.average_bounded : ∀ (c B : ℝ) {F : (ℕ → ℝ) → ℝ},
  LegendreP2.Proofs.G28.BoundedTagFn F →
    ∀ (ps : List ℕ), LegendreP2.Proofs.G28.BoundedTagFn (LegendreP2.Skeleton.averageTags c B F ps)
@LegendreP2.Proofs.G28.tagMean_linear : ∀ {ι : Type u_1} (I : Finset ι) (c B z : ℝ) (F : ι → (ℕ → ℝ) → ℝ) (v : ι → ℝ),
  (∀ i ∈ I, LegendreP2.Proofs.G28.BoundedTagFn (F i)) →
    (LegendreP2.Skeleton.tagMean c B z fun t => ∑ i ∈ I, F i t * v i) =
      ∑ i ∈ I, LegendreP2.Skeleton.tagMean c B z (F i) * v i
LegendreP2.Proofs.G28.oddMeanCoeff_abs_le : ∀ (c B z Y : ℝ) (S : Finset ℕ),
  |LegendreP2.Proofs.G28.oddMeanCoeff c B z Y S| ≤ 1
LegendreP2.Proofs.G28.tagMean_oddExpansion : ∀ (c B z Y : ℝ) (v : Finset ℕ → ℝ),
  (LegendreP2.Skeleton.tagMean c B z fun t =>
      ∑ S ∈ (LegendreP2.Skeleton.oddPrimes z).powerset,
        LegendreP2.Skeleton.subsetCoeff LegendreP2.Skeleton.TreeSide.upper t Y S * v S) =
    ∑ S ∈ (LegendreP2.Skeleton.oddPrimes z).powerset, LegendreP2.Proofs.G28.oddMeanCoeff c B z Y S * v S
LegendreP2.Proofs.G28.tightPlan_amount : LegendreP2.Proofs.G28.tightPlan.receipt.amount =
  75736586368503372859638375629 / 25000000000000000000000000000
LegendreP2.Proofs.G28.tightPlan_check : LegendreP2.Proofs.G28.tightPlan.check LegendreP2.Proofs.G28.tightRow = true
LegendreP2.Proofs.G28.tightFullSquareFees : (∀ (R : ℝ),
    1 ≤ R →
      have G := LegendreP2.Skeleton.gram (LegendreP2.Skeleton.gramSupport R R);
      Real.log R ≤ G ∧ G ≤ Real.log R + 1.48 ∧ Real.log R + 1.332 - 12 * R ^ (-(1 / 3)) ≤ G) →
  ∀ (i : Fin LegendreP2.Proofs.G28.tightPlan.jobs.length),
    LegendreP2.Proofs.G28.TightFullIndex ↑i →
      ∀ (rad cut : ℚ),
        LegendreP2.Proofs.G28.tightPlan.jobs[i].model = LegendreP2.Skeleton.OuterKernel.square rad cut 1 →
          ∀ s ∈ LegendreP2.Proofs.G28.tightPlan.jobs[i].block.steps,
            LegendreP2.Proofs.G28.SquareTariff LegendreP2.Proofs.G28.tightRow s rad cut
@LegendreP2.Proofs.G28.frequencyMajorant_swap : ∀ {I J : Finset ℕ} {A B : ℕ → ℝ} {X H : ℝ} {fee : ℕ → ℝ},
  LegendreP2.Skeleton.FrequencyMajorant J I B A X H fee → LegendreP2.Skeleton.FrequencyMajorant I J A B X H fee
LegendreP2.Proofs.G28.tightTreeOsc_of_ac : LegendreInputs.PrimeEstimates →
  LegendreP2.Skeleton.RosserAPI →
    LegendreP2.Skeleton.FourierAPI →
      (∀ (q : ℚ) (k m : ℕ),
          LegendreP2.Skeleton.expOK q k m = true → (LegendreP2.Skeleton.expBox q k m).Holds (Real.exp ↑q)) →
        (∀ (r : LegendreP2.Skeleton.BandRow) (n : ℕ),
            1 ≤ n →
              r.Contains (LegendreP2.Skeleton.logX n) →
                r.Admissible →
                  r.DegreeOK →
                    (r.kernel n).Valid ∧ ↑(n ^ 2 + 2 * n) < (r.kernel n).D ^ (r.kernel n).g ∧ 0 < r.unitMass n) →
          LegendreP2.Proofs.G28.TightOddAC →
            LegendreP2.Proofs.G28.TreeOscillations LegendreP2.Proofs.G28.tightRow LegendreP2.Proofs.G28.tightPlan
LegendreP2.Proofs.G28.earlySquareFees_of_lcm : LegendreInputs.PrimeEstimates →
  LegendreP2.Skeleton.SelbergAPI →
    (∀ (r : LegendreP2.Skeleton.BandRow) (n : ℕ),
        1 ≤ n →
          r.Contains (LegendreP2.Skeleton.logX n) →
            r.Admissible →
              r.DegreeOK → (r.kernel n).Valid ∧ ↑(n ^ 2 + 2 * n) < (r.kernel n).D ^ (r.kernel n).g ∧ 0 < r.unitMass n) →
      LegendreP2.Proofs.G28.EarlyLcmFees → LegendreP2.Proofs.G28.EarlySquareFees
LegendreP2.Proofs.G28.tightSquareFees_of_early : LegendreInputs.PrimeEstimates →
  LegendreP2.Skeleton.SelbergAPI → LegendreP2.Proofs.G28.EarlySquareFees → LegendreP2.Proofs.G28.TightSquareFees
LegendreP2.Proofs.G28.tightOther_of_tariffs : LegendreP2.Skeleton.RosserAPI →
  LegendreP2.Skeleton.SelbergAPI →
    (∀ (r : LegendreP2.Skeleton.BandRow) (n : ℕ),
        1 ≤ n →
          r.Contains (LegendreP2.Skeleton.logX n) →
            r.Admissible →
              r.DegreeOK → (r.kernel n).Valid ∧ ↑(n ^ 2 + 2 * n) < (r.kernel n).D ^ (r.kernel n).g ∧ 0 < r.unitMass n) →
      LegendreP2.Proofs.G28.OddFees → LegendreP2.Proofs.G28.PointFees → LegendreP2.Proofs.G28.TightOtherPrices
LegendreP2.Proofs.G28.tightOddFees_of_samples : LegendreInputs.PrimeEstimates →
  LegendreP2.Skeleton.RosserAPI →
    (∀ (r : LegendreP2.Skeleton.BandRow) (n : ℕ),
        1 ≤ n →
          r.Contains (LegendreP2.Skeleton.logX n) →
            r.Admissible →
              r.DegreeOK → (r.kernel n).Valid ∧ ↑(n ^ 2 + 2 * n) < (r.kernel n).D ^ (r.kernel n).g ∧ 0 < r.unitMass n) →
      (∀ (t : ℚ) (terms : ℕ), 0 ≤ t → ↑(LegendreP2.Skeleton.expLowerSum t terms) ≤ Real.exp ↑t) →
        LegendreP2.Proofs.G28.OddNorm64 →
          LegendreP2.Proofs.G28.TightOddLongSamples →
            LegendreP2.Proofs.G28.OddFrontSample 3 1 LegendreP2.Proofs.G28.tightOddLayerThree →
              LegendreP2.Proofs.G28.TightOddPositivePairs → LegendreP2.Proofs.G28.OddFees
LegendreP2.Proofs.G28.tightRegistration_of_tariffs : LegendreInputs.PrimeEstimates →
  LegendreP2.Skeleton.RosserAPI →
    LegendreP2.Skeleton.SelbergAPI →
      LegendreP2.Skeleton.FourierAPI →
        (∀ (r : LegendreP2.Skeleton.BandRow) (n : ℕ),
            1 ≤ n →
              r.Contains (LegendreP2.Skeleton.logX n) →
                r.Admissible →
                  r.DegreeOK →
                    (r.kernel n).Valid ∧ ↑(n ^ 2 + 2 * n) < (r.kernel n).D ^ (r.kernel n).g ∧ 0 < r.unitMass n) →
          LegendreP2.Proofs.G28.EarlySquareFees →
            LegendreP2.Proofs.G28.OddFees →
              LegendreP2.Proofs.G28.PointFees →
                LegendreP2.Proofs.G28.TightSpectralFees true →
                  LegendreP2.Proofs.G28.TightSpectralFees false →
                    LegendreP2.Proofs.G28.TreeOscillations LegendreP2.Proofs.G28.tightRow
                        LegendreP2.Proofs.G28.tightPlan →
                      LegendreP2.Skeleton.NegativeRegistration LegendreP2.Proofs.G28.tightRow
                        LegendreP2.Proofs.G28.tightPlan
LegendreP2.Proofs.G28.tightDebit_of_tariffs : LegendreInputs.PrimeEstimates →
  LegendreP2.Skeleton.RosserAPI →
    LegendreP2.Skeleton.SelbergAPI →
      LegendreP2.Skeleton.FourierAPI →
        (∀ (r : LegendreP2.Skeleton.BandRow) (n : ℕ),
            1 ≤ n →
              r.Contains (LegendreP2.Skeleton.logX n) →
                r.Admissible →
                  r.DegreeOK →
                    (r.kernel n).Valid ∧ ↑(n ^ 2 + 2 * n) < (r.kernel n).D ^ (r.kernel n).g ∧ 0 < r.unitMass n) →
          (LegendreInputs.PrimeEstimates →
              ∀ (r : LegendreP2.Skeleton.BandRow),
                r.Admissible →
                  ∀ (p : LegendreP2.Skeleton.OuterPlan), p.knotCheck r = true → LegendreP2.Skeleton.KnotJob r p) →
            (∀ (r : LegendreP2.Skeleton.BandRow) (n : ℕ) (b : LegendreP2.Skeleton.OuterBlock)
                (model : LegendreP2.Skeleton.OuterKernel),
                1 < (r.kernel n).D →
                  LegendreP2.Skeleton.stepsFit b.lo b.steps b.hi = true →
                    (∀ s ∈ b.steps, model.paysStep r n s) → model.paysOscillation r n b → b.Sound r n) →
              (∀ (p : LegendreP2.Skeleton.NegativeReceipt) (r : LegendreP2.Skeleton.BandRow) (n : ℕ),
                  1 < (r.kernel n).D →
                    LegendreP2.Skeleton.blocksFit r.b p.blocks r.U = true →
                      (∀ s ∈ p.blocks, s.Sound r n) →
                        LegendreP2.Skeleton.negativeTotal n (↑r.delta) (r.kernel n) ≤
                          r.unitMass n *
                            ((List.map (LegendreP2.Skeleton.stepCost r n)
                                  (List.flatMap LegendreP2.Skeleton.OuterBlock.steps p.blocks)).sum +
                              ↑(List.map LegendreP2.Skeleton.OuterBlock.oscillation p.blocks).sum)) →
                (∀ (p : LegendreP2.Skeleton.NegativeReceipt) (r : LegendreP2.Skeleton.BandRow) (n : ℕ),
                    1 < (r.kernel n).D →
                      LegendreP2.Skeleton.blocksFit r.b p.blocks r.U = true →
                        0 ≤ p.lastError →
                          p.Knots r n →
                            (List.map (LegendreP2.Skeleton.stepCost r n)
                                  (List.flatMap LegendreP2.Skeleton.OuterBlock.steps p.blocks)).sum ≤
                              ↑(LegendreP2.Skeleton.abelCharge p.lastError 0
                                  (List.flatMap LegendreP2.Skeleton.OuterBlock.steps p.blocks))) →
                  LegendreP2.Proofs.G28.EarlySquareFees →
                    LegendreP2.Proofs.G28.OddFees →
                      LegendreP2.Proofs.G28.PointFees →
                        LegendreP2.Proofs.G28.TightSpectralFees true →
                          LegendreP2.Proofs.G28.TightSpectralFees false →
                            LegendreP2.Proofs.G28.TreeOscillations LegendreP2.Proofs.G28.tightRow
                                LegendreP2.Proofs.G28.tightPlan →
                              ∀ (n : ℕ),
                                1 ≤ n →
                                  LegendreP2.Proofs.G28.tightRow.Contains (LegendreP2.Skeleton.logX n) →
                                    LegendreP2.Skeleton.negativeTotal n (↑LegendreP2.Proofs.G28.tightRow.delta)
                                        (LegendreP2.Proofs.G28.tightRow.kernel n) ≤
                                      LegendreP2.Proofs.G28.tightRow.unitMass n *
                                        ↑(75736586368503372859638375629 / 25000000000000000000000000000)
LegendreP2.Proofs.G28.tightRegistration_of_samples : LegendreInputs.PrimeEstimates →
  LegendreP2.Skeleton.RosserAPI →
    LegendreP2.Skeleton.SelbergAPI →
      LegendreP2.Skeleton.FourierAPI →
        (∀ (r : LegendreP2.Skeleton.BandRow) (n : ℕ),
            1 ≤ n →
              r.Contains (LegendreP2.Skeleton.logX n) →
                r.Admissible →
                  r.DegreeOK →
                    (r.kernel n).Valid ∧ ↑(n ^ 2 + 2 * n) < (r.kernel n).D ^ (r.kernel n).g ∧ 0 < r.unitMass n) →
          (∀ (t : ℚ) (terms : ℕ), 0 ≤ t → ↑(LegendreP2.Skeleton.expLowerSum t terms) ≤ Real.exp ↑t) →
            LegendreP2.Proofs.G28.EarlyLcmFees →
              LegendreP2.Proofs.G28.OddNorm64 →
                LegendreP2.Proofs.G28.TightOddLongSamples →
                  LegendreP2.Proofs.G28.OddFrontSample 3 1 LegendreP2.Proofs.G28.tightOddLayerThree →
                    LegendreP2.Proofs.G28.TightOddPositivePairs →
                      LegendreP2.Proofs.G28.PointFees →
                        LegendreP2.Proofs.G28.TightSpectralFees true →
                          LegendreP2.Proofs.G28.TightSpectralFees false →
                            LegendreP2.Proofs.G28.TreeOscillations LegendreP2.Proofs.G28.tightRow
                                LegendreP2.Proofs.G28.tightPlan →
                              LegendreP2.Skeleton.NegativeRegistration LegendreP2.Proofs.G28.tightRow
                                LegendreP2.Proofs.G28.tightPlan
LegendreP2.Proofs.G28.tightDebit_of_samples : LegendreInputs.PrimeEstimates →
  LegendreP2.Skeleton.RosserAPI →
    LegendreP2.Skeleton.SelbergAPI →
      LegendreP2.Skeleton.FourierAPI →
        (∀ (r : LegendreP2.Skeleton.BandRow) (n : ℕ),
            1 ≤ n →
              r.Contains (LegendreP2.Skeleton.logX n) →
                r.Admissible →
                  r.DegreeOK →
                    (r.kernel n).Valid ∧ ↑(n ^ 2 + 2 * n) < (r.kernel n).D ^ (r.kernel n).g ∧ 0 < r.unitMass n) →
          (LegendreInputs.PrimeEstimates →
              ∀ (r : LegendreP2.Skeleton.BandRow),
                r.Admissible →
                  ∀ (p : LegendreP2.Skeleton.OuterPlan), p.knotCheck r = true → LegendreP2.Skeleton.KnotJob r p) →
            (∀ (r : LegendreP2.Skeleton.BandRow) (n : ℕ) (b : LegendreP2.Skeleton.OuterBlock)
                (model : LegendreP2.Skeleton.OuterKernel),
                1 < (r.kernel n).D →
                  LegendreP2.Skeleton.stepsFit b.lo b.steps b.hi = true →
                    (∀ s ∈ b.steps, model.paysStep r n s) → model.paysOscillation r n b → b.Sound r n) →
              (∀ (p : LegendreP2.Skeleton.NegativeReceipt) (r : LegendreP2.Skeleton.BandRow) (n : ℕ),
                  1 < (r.kernel n).D →
                    LegendreP2.Skeleton.blocksFit r.b p.blocks r.U = true →
                      (∀ s ∈ p.blocks, s.Sound r n) →
                        LegendreP2.Skeleton.negativeTotal n (↑r.delta) (r.kernel n) ≤
                          r.unitMass n *
                            ((List.map (LegendreP2.Skeleton.stepCost r n)
                                  (List.flatMap LegendreP2.Skeleton.OuterBlock.steps p.blocks)).sum +
                              ↑(List.map LegendreP2.Skeleton.OuterBlock.oscillation p.blocks).sum)) →
                (∀ (p : LegendreP2.Skeleton.NegativeReceipt) (r : LegendreP2.Skeleton.BandRow) (n : ℕ),
                    1 < (r.kernel n).D →
                      LegendreP2.Skeleton.blocksFit r.b p.blocks r.U = true →
                        0 ≤ p.lastError →
                          p.Knots r n →
                            (List.map (LegendreP2.Skeleton.stepCost r n)
                                  (List.flatMap LegendreP2.Skeleton.OuterBlock.steps p.blocks)).sum ≤
                              ↑(LegendreP2.Skeleton.abelCharge p.lastError 0
                                  (List.flatMap LegendreP2.Skeleton.OuterBlock.steps p.blocks))) →
                  (∀ (t : ℚ) (terms : ℕ), 0 ≤ t → ↑(LegendreP2.Skeleton.expLowerSum t terms) ≤ Real.exp ↑t) →
                    LegendreP2.Proofs.G28.EarlyLcmFees →
                      LegendreP2.Proofs.G28.OddNorm64 →
                        LegendreP2.Proofs.G28.TightOddLongSamples →
                          LegendreP2.Proofs.G28.OddFrontSample 3 1 LegendreP2.Proofs.G28.tightOddLayerThree →
                            LegendreP2.Proofs.G28.TightOddPositivePairs →
                              LegendreP2.Proofs.G28.PointFees →
                                LegendreP2.Proofs.G28.TightSpectralFees true →
                                  LegendreP2.Proofs.G28.TightSpectralFees false →
                                    LegendreP2.Proofs.G28.TreeOscillations LegendreP2.Proofs.G28.tightRow
                                        LegendreP2.Proofs.G28.tightPlan →
                                      ∀ (n : ℕ),
                                        1 ≤ n →
                                          LegendreP2.Proofs.G28.tightRow.Contains (LegendreP2.Skeleton.logX n) →
                                            LegendreP2.Skeleton.negativeTotal n (↑LegendreP2.Proofs.G28.tightRow.delta)
                                                (LegendreP2.Proofs.G28.tightRow.kernel n) ≤
                                              LegendreP2.Proofs.G28.tightRow.unitMass n *
                                                ↑(75736586368503372859638375629 / 25000000000000000000000000000)
LegendreP2.Proofs.G28.tightSquareDomain : ∀ j ∈ LegendreP2.Proofs.G28.tightPlan.jobs,
  j.block.method = LegendreP2.Skeleton.OuterMethod.fourierSquare →
    ∃ rad cut,
      j.model = LegendreP2.Skeleton.OuterKernel.square rad cut 1 ∧
        ∀ s ∈ j.block.steps, LegendreP2.Proofs.G28.squareCellOK LegendreP2.Proofs.G28.tightRow s rad cut = true
LegendreP2.Proofs.G28.tightDegree : LegendreP2.Proofs.G28.tightRow.DegreeOK
LegendreP2.Proofs.G28.tightRegistration : LegendreP2.Skeleton.SelbergAPI →
  (∀ (r : LegendreP2.Skeleton.BandRow) (n : ℕ),
      1 ≤ n →
        r.Contains (LegendreP2.Skeleton.logX n) →
          r.Admissible →
            r.DegreeOK → (r.kernel n).Valid ∧ ↑(n ^ 2 + 2 * n) < (r.kernel n).D ^ (r.kernel n).g ∧ 0 < r.unitMass n) →
    LegendreP2.Proofs.G28.TightSquareFees →
      LegendreP2.Proofs.G28.TightOtherPrices →
        LegendreP2.Proofs.G28.SquareOscillations LegendreP2.Proofs.G28.tightRow LegendreP2.Proofs.G28.tightPlan →
          LegendreP2.Proofs.G28.TreeOscillations LegendreP2.Proofs.G28.tightRow LegendreP2.Proofs.G28.tightPlan →
            LegendreP2.Skeleton.NegativeRegistration LegendreP2.Proofs.G28.tightRow LegendreP2.Proofs.G28.tightPlan
LegendreP2.Proofs.G28.tightDebit : LegendreInputs.PrimeEstimates →
  LegendreP2.Skeleton.SelbergAPI →
    (∀ (r : LegendreP2.Skeleton.BandRow) (n : ℕ),
        1 ≤ n →
          r.Contains (LegendreP2.Skeleton.logX n) →
            r.Admissible →
              r.DegreeOK → (r.kernel n).Valid ∧ ↑(n ^ 2 + 2 * n) < (r.kernel n).D ^ (r.kernel n).g ∧ 0 < r.unitMass n) →
      (LegendreInputs.PrimeEstimates →
          ∀ (r : LegendreP2.Skeleton.BandRow),
            r.Admissible →
              ∀ (p : LegendreP2.Skeleton.OuterPlan), p.knotCheck r = true → LegendreP2.Skeleton.KnotJob r p) →
        (∀ (r : LegendreP2.Skeleton.BandRow) (n : ℕ) (b : LegendreP2.Skeleton.OuterBlock)
            (model : LegendreP2.Skeleton.OuterKernel),
            1 < (r.kernel n).D →
              LegendreP2.Skeleton.stepsFit b.lo b.steps b.hi = true →
                (∀ s ∈ b.steps, model.paysStep r n s) → model.paysOscillation r n b → b.Sound r n) →
          (∀ (p : LegendreP2.Skeleton.NegativeReceipt) (r : LegendreP2.Skeleton.BandRow) (n : ℕ),
              1 < (r.kernel n).D →
                LegendreP2.Skeleton.blocksFit r.b p.blocks r.U = true →
                  (∀ s ∈ p.blocks, s.Sound r n) →
                    LegendreP2.Skeleton.negativeTotal n (↑r.delta) (r.kernel n) ≤
                      r.unitMass n *
                        ((List.map (LegendreP2.Skeleton.stepCost r n)
                              (List.flatMap LegendreP2.Skeleton.OuterBlock.steps p.blocks)).sum +
                          ↑(List.map LegendreP2.Skeleton.OuterBlock.oscillation p.blocks).sum)) →
            (∀ (p : LegendreP2.Skeleton.NegativeReceipt) (r : LegendreP2.Skeleton.BandRow) (n : ℕ),
                1 < (r.kernel n).D →
                  LegendreP2.Skeleton.blocksFit r.b p.blocks r.U = true →
                    0 ≤ p.lastError →
                      p.Knots r n →
                        (List.map (LegendreP2.Skeleton.stepCost r n)
                              (List.flatMap LegendreP2.Skeleton.OuterBlock.steps p.blocks)).sum ≤
                          ↑(LegendreP2.Skeleton.abelCharge p.lastError 0
                              (List.flatMap LegendreP2.Skeleton.OuterBlock.steps p.blocks))) →
              LegendreP2.Proofs.G28.TightSquareFees →
                LegendreP2.Proofs.G28.TightOtherPrices →
                  LegendreP2.Proofs.G28.SquareOscillations LegendreP2.Proofs.G28.tightRow
                      LegendreP2.Proofs.G28.tightPlan →
                    LegendreP2.Proofs.G28.TreeOscillations LegendreP2.Proofs.G28.tightRow
                        LegendreP2.Proofs.G28.tightPlan →
                      ∀ (n : ℕ),
                        1 ≤ n →
                          LegendreP2.Proofs.G28.tightRow.Contains (LegendreP2.Skeleton.logX n) →
                            LegendreP2.Skeleton.negativeTotal n (↑LegendreP2.Proofs.G28.tightRow.delta)
                                (LegendreP2.Proofs.G28.tightRow.kernel n) ≤
                              LegendreP2.Proofs.G28.tightRow.unitMass n *
                                ↑(75736586368503372859638375629 / 25000000000000000000000000000)
LegendreP2.Proofs.G28.tightSquareOsc_of_fees : LegendreP2.Skeleton.FourierAPI →
  LegendreP2.Skeleton.SelbergAPI →
    LegendreP2.Proofs.G28.TightSpectralFees true →
      LegendreP2.Proofs.G28.TightSpectralFees false →
        LegendreP2.Proofs.G28.SquareOscillations LegendreP2.Proofs.G28.tightRow LegendreP2.Proofs.G28.tightPlan
LegendreP2.Proofs.G28.tightSquare53_tariff : LegendreInputs.PrimeEstimates →
  LegendreP2.Skeleton.SelbergAPI →
    (LegendreP2.Skeleton.OnRow LegendreP2.Proofs.G28.tightRow fun n =>
        (LegendreP2.Proofs.G28.tightRow.kernel n).Valid) →
      ∀ s ∈ LegendreP2.Proofs.G28.tightBlock053.block.steps,
        LegendreP2.Proofs.G28.SquareTariff LegendreP2.Proofs.G28.tightRow s LegendreP2.Proofs.G28.rad53
          LegendreP2.Proofs.G28.cut53
LegendreP2.Proofs.G28.tightSquare53_index : LegendreInputs.PrimeEstimates →
  LegendreP2.Skeleton.SelbergAPI →
    (LegendreP2.Skeleton.OnRow LegendreP2.Proofs.G28.tightRow fun n =>
        (LegendreP2.Proofs.G28.tightRow.kernel n).Valid) →
      ∀ (i : Fin LegendreP2.Proofs.G28.tightPlan.jobs.length) (idx : ↑i = 53) (rad cut : ℚ),
        LegendreP2.Proofs.G28.tightPlan.jobs[i].model = LegendreP2.Skeleton.OuterKernel.square rad cut 1 →
          ∀ s ∈ LegendreP2.Proofs.G28.tightPlan.jobs[i].block.steps,
            LegendreP2.Proofs.G28.SquareTariff LegendreP2.Proofs.G28.tightRow s rad cut
@LegendreP2.Proofs.G28.markedCoeff_lower : ∀ {R C ell rad gain d A : ℝ} {p : ℕ},
  (∀ (R : ℝ),
      1 ≤ R →
        have G := LegendreP2.Skeleton.gram (LegendreP2.Skeleton.gramSupport R R);
        Real.log R ≤ G ∧ G ≤ Real.log R + 1.48 ∧ Real.log R + 1.332 - 12 * R ^ (-(1 / 3)) ≤ G) →
    Nat.Prime p →
      1 < R →
        Real.log R = rad * ell →
          176 ≤ ell →
            rad * ell ≤ 68 →
              0 < rad + gain →
                rad + gain ≤ A →
                  1.481 ≤ (gain + d) * ell →
                    d ≤ 7e-2 →
                      (rad + gain) * ell ≤ LegendreP2.Skeleton.gram (LegendreP2.Skeleton.gramSupport R C) →
                        p ∈ LegendreP2.Skeleton.gramSupport R C →
                          7e-2 * ell ≤ Real.log ↑p →
                            Real.log ↑p / ell - d ≤
                              A * (1 + LegendreP2.Skeleton.selbergCoeff (LegendreP2.Skeleton.gramSupport R C) p)
LegendreP2.Proofs.G28.tightSquare54_tariff : LegendreInputs.PrimeEstimates →
  LegendreP2.Skeleton.SelbergAPI →
    ∀ s ∈ LegendreP2.Proofs.G28.tightBlock054.block.steps,
      LegendreP2.Proofs.G28.SquareTariff LegendreP2.Proofs.G28.tightRow s LegendreP2.Proofs.G28.rad54
        LegendreP2.Proofs.G28.cut54
LegendreP2.Proofs.G28.tightSquare54_index : LegendreInputs.PrimeEstimates →
  LegendreP2.Skeleton.SelbergAPI →
    ∀ (i : Fin LegendreP2.Proofs.G28.tightPlan.jobs.length) (hi : ↑i = 54) (rad cut : ℚ),
      LegendreP2.Proofs.G28.tightPlan.jobs[i].model = LegendreP2.Skeleton.OuterKernel.square rad cut 1 →
        ∀ s ∈ LegendreP2.Proofs.G28.tightPlan.jobs[i].block.steps,
          LegendreP2.Proofs.G28.SquareTariff LegendreP2.Proofs.G28.tightRow s rad cut
LegendreP2.Proofs.G28.tightLateWheel_prices : ∀ (i : Fin LegendreP2.Proofs.G28.tightPlan.jobs.length),
  168 ≤ ↑i →
    ∀ s ∈ LegendreP2.Proofs.G28.tightPlan.jobs[i].block.steps,
      LegendreP2.Skeleton.PrimeHeightJob LegendreP2.Proofs.G28.tightRow LegendreP2.Proofs.G28.tightPlan.jobs[i] s
LegendreP2.Proofs.G28.tightVerifiedWheel_prices : ∀ (i : Fin LegendreP2.Proofs.G28.tightPlan.jobs.length),
  163 ≤ ↑i →
    ∀ s ∈ LegendreP2.Proofs.G28.tightPlan.jobs[i].block.steps,
      LegendreP2.Skeleton.PrimeHeightJob LegendreP2.Proofs.G28.tightRow LegendreP2.Proofs.G28.tightPlan.jobs[i] s
LegendreP2.Proofs.G28.wheel_discrepancy_of_prefix : ∀ (M phi : ℕ) (a b : ℤ),
  0 < M →
    LegendreP2.Proofs.G28.WheelPrefixBounds M phi a b →
      ∀ (u v d : ℕ),
        u ≤ v →
          0 < d →
            |↑(LegendreP2.Skeleton.wheelCount M (u / d + 1) (v / d - u / d)) - ↑phi / ↑M * ((↑v - ↑u) / ↑d)| ≤
              (↑b - ↑a + ↑phi) / ↑M
LegendreP2.Proofs.G28.tightWheelMasks_valid : ∀ m ∈ LegendreP2.Proofs.G28.tightWheelMasks, m.Valid 9699690 256
LegendreP2.Proofs.G28.ShortCert.counts_of_masks : ∀ (a : LegendreP2.Proofs.G28.ShortCert) (span : ℕ)
  (levels : List LegendreP2.Proofs.G28.PrimeMasks),
  (∀ m ∈ levels, m.Valid a.modulus span) → a.first + a.caps.length ≤ span + 1 → a.maskChecks levels → a.Counts
LegendreP2.Proofs.G28.maskWidth_bound : ∀ (M span width cap : ℕ) (levels : List LegendreP2.Proofs.G28.PrimeMasks),
  (∀ m ∈ levels, m.Valid M span) →
    width ≤ span →
      LegendreP2.Proofs.G28.masksCheck ((width + 7) / 8) cap levels (2 ^ width - 1) = true →
        ∀ (start : ℕ), LegendreP2.Skeleton.wheelCount M start width ≤ cap
LegendreP2.Proofs.G28.ShortCert.counts_of_limits : ∀ (a : LegendreP2.Proofs.G28.ShortCert) (limits : List (ℕ × ℕ)),
  (∀ p ∈ limits, ∀ (start : ℕ), LegendreP2.Skeleton.wheelCount a.modulus start p.1 ≤ p.2) →
    a.limitsFit limits → a.Counts
```

</details>

<!-- /SIGNATURES -->

## 3　证据等级

|等级|范围|
|---|---|
|严格，Lean 与 con-ron 内核|行号与最小间隙、子引理到 U2t 的条件装配、同一真实模型的平方与奇格恒等式、轮筛计数、实际关闭的轮块、首批四份有理计划的完整骨架检查、最紧行 1,178 格的真实价格、28 笔奇树短模数费及 28 笔常频费。各有前件的结论以其打印签名为准。|
|严格，限于数值证书|S8-34、S5 各行的有理预算及有向球算术重放。行高来源和预算分开核验。合格价格对所有实际 $n,q$ 有效仍要数学证明。|
|浮点|原搜索中的候选或布局选择可用浮点，保留的预算比较由有向上界和有理数完成。报告表格中的近似余量只为阅读，精确分数在日志中。|
|书面证明未复核|S5/S7/S8 原证书中的全部频率、所有受限 Gram 截距和各级符号矩估计，超出已列的 Lean 子证明与数值重放的部分。|
|未核实|80 行的全称 `NegativeRegistration`。最紧行尚缺第 4 节的实窗前件。本任务没有使用 RH 或 GRH。|

## 4　未完成与风险

对每个编号 `U2t-Sx-ii`，取缩写 $r=\texttt{rowAt id}$、$p=\texttt{plans id}$。行任务依次交付下列对象。报告末表给出每个编号应实例化的行号和规模；各方法、多精度布局和原始外表位置见 [rows.tsv](rows.tsv)。

最紧行的块、格都从 0 起算。下表中一个细格任务须对该行**每个**合法整数 $n$ 和格内**每个**素数 $q$ 交付。一个振荡任务按原块的全体素数求有符号和。逐素数界和振荡界可以分别派工，两者共享原计划的模型、系数和参数。[175 个块的任务、价格入口及截断阶数](tight_jobs.tsv)

|S7-00 子任务|实际范围及规模|Lean 接口及来源|
|---|---|---|
|P-SQ|16–42，共 116 格|逐格 `SquareTariff`，含 Gram 主项及商窗中尚未支付的单标记。取 G12–G16，涉及素数支出时取 G03。[SquareCells](lean/LegendreP2/Proofs/G28/SquareCells.lean)|
|P-ABS|43–52，共 119 格|逐格 `PrimeHeightJob`，需同时支付主平方、模数绝对矩和剩余标记。G03、G12–G16。[PointFees](lean/LegendreP2/Proofs/G28/TightRemaining.lean)|
|P-ROS|0–15 及 110–121，共 308 格|23 个长段查询及共用的一个筛比 3 查询，25 个正双素数收费；119–121 的 83 格中剩余标记为零。取 G01、G03、G08–G13、G15、G16。[OddBlocks](lean/LegendreP2/Proofs/G28/OddBlocks.lean)|
|P-W|122–162，共 286 格|逐格 `PrimeHeightJob`。235 格有预筛平方候选，共 75 套有理权；53 格有短商窗候选，共 7,307 个整数宽度界。两者在 (150,3)、(151,0) 重叠，合计恰覆盖这 286 格。这些外表已按整数或有理数回读，尚需在 Lean 将有限见证接到实际价格。取 G12–G16，按原候选取 G24 或有限轮计数。[平方表](s7_339_wheel_squares.tsv) · [短窗表](s7_339_micro_counts.tsv)|
|F-SQ|16–42、53–109，共 84 块|每块各交 `v.Paid … true` 和 `v.Paid … false`，对应真实模型的常频和非零频。50 个 g–e 布局在展开 Möbius 前按原三元支撑付常频，34 个 lcm 布局使用原先按 lcm 分组的系数。取 G03、G13–G15、G17、G19、G20。[TightSpectrum](lean/LegendreP2/Proofs/G28/TightSpectrum.lean) · [84 笔预算](s7_339_spectrum.tsv)|
|F-ROS|0–15、110–121，共 28 块|每块按原方向和截断阶数交空间分盒、整个相位范围的可重新加权单频界，以及非零频费用和。取 G01、G03、G08、G11、G17–G20。[方向、阶数及预算](s7_339_odd_spectrum.tsv)|

|派工后缀|精确 Lean 陈述位置|交付单位及主要依赖|
|---|---|---|
|`-C`|`Rows.registerOuterPlan` 的 `checked` 参数|一份行计划及 `p.check r = true`。几何、模型匹配、全局 Abel 跳费、Taylor 结点。首批四行已通过内核检查，其余 76 行须交计划及检查证明。|
|`-P-m-b-k`|`Rows.CellPrices` 的方法、块下标、细格下标|单个 `PrimeHeightJob r p.jobs[b] p.jobs[b].block.steps[k]`。平方分支取 G12–G16，Rosser 加 G08–G11，轮筛按实际方案取 G24 或有限轮计数。各实际素数估计用 G03。|
|`-F-b`|`Rows.SquareOscillations`|固定 `.square radius cut share` 的整块。按 q–lcm 或 g–e 布局交 G14/G15 矩与 G17–G20 频率价，原支撑的 Fejér 常频先按绝对原权付。|
|`-R-b`|`Rows.TreeOscillations`|固定 `.oddTree level cut first` 的整块。需要标签和支撑估计、奇格频率和截断，使用 G08–G11、G16–G20。|
|`-A`|`Amount.negativeTotal_le_amount`|已证的通用装配。将 G22 的 U2k、T1b、T1a、T2b 按原类型显传。与 G21 的 T2a 合用后即可把价格换算成实窗的未舍入负总和。|

G11 的 `lossLayer64_bound` 已经证明 $1 ≤ K ≤ 1.00027$ 时的具体全域范数 $12391163/10^{15}$，本组的 `OddNorm64` 是其在 $K=100027/100000$ 的实例。G11 另有从原递推到规范有理表的查询定理。尚需在 Lean 中把实际查询值与本行冻结的字面量比较。G15 的有符号矩和 G20 的 Fourier 定理还需要各块的实际半径、前 48 盒、深盒及可重新加权的频率价格。尾行四个零幂隙绝对块已证逆 Gram 因子的单调性，逐项截距和几何和仍需给出。[G11 实际交付](../G11_rossertable/REPORT.md) · [G15](../G15_moments/REPORT.md) · [G20](../G20_fourier/REPORT.md) · [G26](../G26_ray/REPORT.md)

P-W 的 235 个长窗候选可再分工。对 $M=210,30030,510510$ 各交一个有限周期命题 `WheelPrefixBounds M phi a b`，三个整数元组已列入日志。`wheel_discrepancy_of_prefix` 把它提升为每个商窗的误差上界 $(b-a+\varphi)/M$。`outerCharge_le_presieved_square` 已把同一误差、平方权的 Gram 二次型和绝对系数和接到真实扣款。随后可分别核验 75 套有理权的支撑与矩，最后按格核验窗口长度、费用与高度。53 个短窗候选各对应 `ShortCert` 的 `Counts`、`Geom`、`Fees` 三项。[轮模元组](wheel_squares.log) · [周期误差](lean/LegendreP2/Proofs/G28/WheelDiscrepancy.lean) · [实扣款的预筛平方](lean/LegendreP2/Proofs/G28/PresievedSquare.lean) · [两类证书的逐项说明](newwheel_notes.md)

F-SQ 的 50 个 g–e 常频任务已有一条精确恒等式。对任一约数封闭支撑 $S$，$G(S)\sum_{d\in S}|\lambda_d|=\sum_{u\in S}\sigma_1(u)/\varphi(u)$。因此可将每块原三重信号的常频费用归约为外素数权绝对和与一个非负单和的平方，再用该块的半径和筛端做数值上界。其余 34 个 lcm 布局仍按各自的 lcm 系数归并计算。[Gram 单和恒等式](lean/LegendreP2/Proofs/G28/GramMass.lean) · [两种布局的常频及单频恒等式](lean/LegendreP2/Proofs/G28/SpectrumMass.lean)

<!-- CONTRACTS -->

<details>
<summary>展开待证子引理的 Lean 命题（摘自源文件）</summary>

```lean
-- Rows.lean

def CellPrices (r : BandRow) (p : OuterPlan) (method : OuterMethod) : Prop :=
  ∀ (b : Fin p.jobs.length), p.jobs[b].block.method = method →
    ∀ s : Fin p.jobs[b].block.steps.length,
      PrimeHeightJob r p.jobs[b] p.jobs[b].block.steps[s]

def SquareOscillations (r : BandRow) (p : OuterPlan) : Prop :=
  ∀ (b : Fin p.jobs.length) (radius cut share : ℚ),
    p.jobs[b].model = .square radius cut share → OscillationJob r p.jobs[b]

def TreeOscillations (r : BandRow) (p : OuterPlan) : Prop :=
  ∀ (b : Fin p.jobs.length) (level cut : ℚ) (first : ℕ),
    p.jobs[b].model = .oddTree level cut first → OscillationJob r p.jobs[b]

-- SquareCells.lean

def SquareTariff (r : BandRow) (s : AbelStep) (rad cut : ℚ) : Prop :=
  OnRow r fun n => ∀ q ∈ LegendreInputs.primesLT (r.cut n s.hi),
    r.cut n s.lo ≤ (q : ℝ) →
    let k := r.kernel n
    let S := gramSupport (r.cut n rad) (r.cut n cut)
    (k.W-k.w q) * (((1-(r.delta : ℝ))*(2*n)/q) * (1/gram S)) +
      quotientTotal r n q (remainingMarks k q S) ≤ r.unitMass n * s.height / q

-- TightRemaining.lean

def EarlyLcmFees : Prop :=
  ∀ (i : Fin tightPlan.jobs.length), i.val < 43 → ∀ rad cut : ℚ,
    tightPlan.jobs[i].model = .square rad cut 1 →
      ∀ s ∈ tightPlan.jobs[i].block.steps, SquareTariff tightRow s rad cut

def PointFees : Prop :=
  ∀ (i : Fin tightPlan.jobs.length), i.val < 163 →
    tightPlan.jobs[i].block.method ≠ .fourierRosser →
    tightPlan.jobs[i].block.method ≠ .fourierSquare →
    ∀ s ∈ tightPlan.jobs[i].block.steps, PrimeHeightJob tightRow tightPlan.jobs[i] s

-- OddLayerRates.lean

def OddNorm64 : Prop :=
  ∀ u : ℝ, 2 ≤ u → lossLayer (100027/100000) 64 u ≤ (12391163/10^15) * rosserH u

def OddFrontSample (lev cut L : ℚ) : Prop :=
  layerSum .upper (100027/100000) ((lev/cut:ℚ):ℝ) 64 ≤ (L:ℝ)

-- OddRates.lean

def OddPairRate (r : BandRow) (j : BlockJob) (lev cut P : ℚ) : Prop :=
  OnRow r fun n => ∀ q ∈ LegendreInputs.primesLT (r.cut n j.block.hi),
    r.cut n j.block.lo ≤ (q:ℝ) →
    quotientTotal r n q (oddRemainingMarks (r.kernel n) q (r.cut n (min cut (lev/3)))) ≤
      r.unitMass n * P / q

-- OddBlocks.lean

def TightOddLongSamples : Prop :=
  ∀ (i : Fin tightPlan.jobs.length) (lev cut L : ℚ),
    tightPlan.jobs[i].model = .oddTree lev cut 463181 →
    tightOddLayer180 i = some L → 3 ≤ lev/cut → OddFrontSample lev cut L

def TightOddPositivePairs : Prop :=
  ∀ (i : Fin tightPlan.jobs.length) (lev cut J P : ℚ),
    tightPlan.jobs[i].model = .oddTree lev cut 463181 →
    tightOddRates i = some (J,P) → 0 < P →
    OddPairRate tightRow tightPlan.jobs[i] lev cut P

-- Spectrum.lean

def SpectralSplit.Paid (v : SpectralSplit) (r : BandRow) (b : OuterBlock)
    (rad cut share : ℚ) (constant : Bool) : Prop :=
  OnRow r fun n =>
    let Q := blockPrimes r n b
    let S := gramSupport (r.cut n rad) (r.cut n cut)
    let w := squareWeight r n share
    let test {ι : Type} (a : HardSignal ι) :=
      if constant then a.dc v.order ≤ r.unitMass n * v.dcCap
      else a.ac ((n:ℝ)^2) (2*n) v.order ≤ r.unitMass n * v.acCap
    match v.layout with
    | .lcm => test (lcmSignal Q S w)
    | .ge => test (tripleSignal Q S w)

-- TightSpectrum.lean

def TightSpectralFees (constant : Bool) : Prop :=
  ∀ (i : Fin tightPlan.jobs.length) (v : SpectralSplit), tightSplit i = some v →
    ∀ (rad cut share : ℚ), tightPlan.jobs[i].model = .square rad cut share →
      v.Paid tightRow tightPlan.jobs[i].block rad cut share constant

-- TightOddSpectrum.lean

def OddACJob (r : BandRow) (j : OuterBlock) (lev cut : ℚ) (v : OddSpectrum) : Prop :=
  OnRow r fun n =>
    let z := r.cut n cut
    let b := oddAxisCoeff 463181 z (r.cut n lev)
    let w := fun q => (r.kernel n).W-(r.kernel n).w q
    ∃ (N : ℕ) (box : Fin N → FourierBox) (fee : Fin N → ℕ → ℝ),
      (∀ F : ℕ → ℕ → ℝ, (∀ q d, b d = 0 → F q d = 0) →
        (∑ q ∈ blockPrimes r n j, ∑ d ∈ (oddModuli z).filter (128 ≤ ·), F q d) =
        ∑ i : Fin N, ∑ q ∈ (box i).left, ∑ d ∈ (box i).right, F q d) ∧
      (∀ i, if v.primeOuter then
        FrequencyMajorant (box i).left (box i).right (fun q => |w q|) (fun d => |b d|)
          ((n:ℝ)^2/2) n (fee i) else
        FrequencyMajorant (box i).right (box i).left (fun d => |b d|) (fun q => |w q|)
          ((n:ℝ)^2/2) n (fee i)) ∧
      (∑ i : Fin N, 2*∑ k ∈ Icc 1 v.order, fee i k * hardPrice v.order k n
        ((box i).u₀*(box i).v₀)) ≤ r.unitMass n*v.ac

def TightOddAC : Prop :=
  ∀ (i : Fin tightPlan.jobs.length) (lev cut : ℚ) (v : OddSpectrum),
    tightPlan.jobs[i].model = .oddTree lev cut 463181 → oddSpectrum i.val = some v →
    OddACJob tightRow tightPlan.jobs[i].block lev cut v
```

</details>

<!-- /CONTRACTS -->

### 80 行派工明细

S8、S7、S5 分别有 54、17、9 行。按原冻结计划汇总，共有 57,306 个外块、187,396 个细格和 5,524 笔整块振荡。行编号加上上表后缀即可指定一个块或一个格，块、格都从零起算。G21 提供实窗几何，G22 在各行收据完成后支付结点、合并块并完成 Abel 求和。各行的细格数含已证和待证两部分。

<!-- ROWS -->

|依赖组别|该行各方法对应的项目组|
|---|---|
|A|G01、G03、G12、G13、G14、G15、G16、G24|
|B|G01、G03、G12、G13、G14、G15、G16、G17、G19、G20、G24|
|C|G01、G03、G08、G09、G10、G11、G12、G13、G14、G15、G16、G17、G18、G19、G20、G24|
|D|G01、G03、G08、G09、G10、G11、G12、G13、G14、G15、G16、G17、G18、G19、G20|
|E|G01、G03、G08、G09、G10、G11、G12、G13、G14、G15、G16、G17、G18、G19、G20、G26|

|行任务编号|L 区间|外块|逐素数细格|整块振荡|依赖组别|
|---|---|---:|---:|---:|---|
|U2t-S8-00|[130, 135]|1960|1960|0|A|
|U2t-S8-01|[135, 140]|1960|1960|0|A|
|U2t-S8-02|[140, 145]|1960|1960|0|A|
|U2t-S8-03|[145, 149]|1960|1960|0|A|
|U2t-S8-04|[149, 154]|1801|1801|0|A|
|U2t-S8-05|[154, 158]|1801|1801|0|A|
|U2t-S8-06|[158, 160]|1801|1801|0|A|
|U2t-S8-07|[160, 161]|1813|1813|0|A|
|U2t-S8-08|[161, 163]|1801|1801|0|A|
|U2t-S8-09|[163, 165]|1801|1801|0|A|
|U2t-S8-10|[165, 171]|1801|1801|0|A|
|U2t-S8-11|[171, 175]|1801|1801|0|A|
|U2t-S8-12|[175, 177]|2187|2187|0|A|
|U2t-S8-13|[177, 180]|2396|2396|0|A|
|U2t-S8-14|[180, 184]|2153|2153|0|A|
|U2t-S8-15|[184, 187]|2153|2153|0|A|
|U2t-S8-16|[187, 190]|2153|2153|0|A|
|U2t-S8-17|[189, 192]|2393|2393|0|A|
|U2t-S8-18|[192, 194]|2393|2393|0|A|
|U2t-S8-19|[194, 198]|2393|2393|0|A|
|U2t-S8-20|[198, 199]|2393|2393|0|A|
|U2t-S8-21|[199, 200]|2393|2393|0|A|
|U2t-S8-22|[200, 203]|2393|2393|0|A|
|U2t-S8-23|[200, 204]|109|2501|3|B|
|U2t-S8-24|[204, 207]|109|2501|9|B|
|U2t-S8-25|[207, 210]|109|2501|11|B|
|U2t-S8-26|[210, 212]|109|2501|12|B|
|U2t-S8-27|[212, 214]|109|2501|13|B|
|U2t-S8-28|[214, 216]|109|2501|13|B|
|U2t-S8-29|[216, 218]|109|2501|14|B|
|U2t-S8-30|[218, 220]|109|2501|16|B|
|U2t-S8-31|[220, 222]|109|2501|17|B|
|U2t-S8-32|[222, 224]|109|2501|17|B|
|U2t-S8-33|[224, 226]|109|2501|17|B|
|U2t-S8-34|[226, 228]|109|2501|17|B|
|U2t-S8-35|[228, 230]|125|2517|27|C|
|U2t-S8-36|[230, 232]|125|2517|29|C|
|U2t-S8-37|[232, 234]|125|2517|30|C|
|U2t-S8-38|[234, 236]|125|2517|31|C|
|U2t-S8-39|[236, 237]|125|3742|35|C|
|U2t-S8-40|[237, 240]|125|3742|36|C|
|U2t-S8-41|[240, 244]|125|3742|36|C|
|U2t-S8-42|[244, 247]|125|3742|38|C|
|U2t-S8-43|[247, 250]|125|3742|38|C|
|U2t-S8-44|[250, 254]|160|3777|38|C|
|U2t-S8-45|[254, 258]|160|3777|42|C|
|U2t-S8-46|[258, 265]|125|3742|36|C|
|U2t-S8-47|[265, 268]|159|2586|57|C|
|U2t-S8-48|[268, 272]|158|2585|57|C|
|U2t-S8-49|[272, 279]|161|2588|62|C|
|U2t-S8-50|[279, 290]|161|2588|75|C|
|U2t-S8-51|[290, 306]|164|2591|95|C|
|U2t-S8-52|[306, 325]|167|2594|109|C|
|U2t-S8-53|[325, 339]|167|2594|113|C|
|U2t-S7-00|[339, 340]|175|2007|112|C|
|U2t-S7-01|[340, 341]|174|2006|111|C|
|U2t-S7-02|[341, 342]|174|2006|111|C|
|U2t-S7-03|[342, 343]|174|2006|112|C|
|U2t-S7-04|[343, 345]|177|2009|115|C|
|U2t-S7-05|[345, 348]|180|2012|122|C|
|U2t-S7-06|[348, 352]|178|2010|122|C|
|U2t-S7-07|[352, 358]|177|2009|121|C|
|U2t-S7-08|[358, 365]|178|2010|123|C|
|U2t-S7-09|[365, 368]|258|2054|204|C|
|U2t-S7-10|[368, 373]|258|2054|204|C|
|U2t-S7-11|[373, 380]|258|2054|205|C|
|U2t-S7-12|[380, 390]|258|2054|206|C|
|U2t-S7-13|[390, 403]|258|2054|206|C|
|U2t-S7-14|[403, 420]|258|2054|207|C|
|U2t-S7-15|[420, 440]|258|2054|208|C|
|U2t-S7-16|[440, 468]|258|2054|209|C|
|U2t-S5-00|[468, 469]|258|1919|212|D|
|U2t-S5-01|[469, 472]|258|1919|212|D|
|U2t-S5-02|[472, 479]|258|1919|212|D|
|U2t-S5-03|[479, 495]|258|1919|212|D|
|U2t-S5-04|[495, 515]|258|1919|212|D|
|U2t-S5-05|[515, 565]|196|1929|171|D|
|U2t-S5-06|[565, 625]|196|1929|171|D|
|U2t-S5-07|[625, 950]|180|1813|167|D|
|U2t-S5-08|[950, ∞)|118|1751|114|E|

<!-- /ROWS -->
