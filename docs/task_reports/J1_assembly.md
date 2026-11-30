# J1 总装配

## 1　结论

主入口为 `LegendreP2.Assembly.main_modulo (h : LegendreInputs.Dusart56) (rest : Remaining) : LegendreAlmostPrime`，目标沿用项目原定义。
`Remaining` 有 22 个待填字段，其中 S9 有 4 个，高段正栏有 5 个，高段负栏有 13 个。
整数 `1 ≤ n < 485165196` 由有限证书覆盖。S9 从零基索引 16 起覆盖 `40 ≤ logX n ≤ 130`，H23 已消去全部 G23 格证书。
另一主入口接受 `LegendreP2.Dusart56`。抬高有限接缝或接收 H 组整行回执均有独立入口。
G12 的交付报告与源码有一处缺项，Assembly 已用 H25 的对应证明补齐。
Lean 的 130 项公理审计通过。独立内核 con-ron 单线程接受最终证明闭包的 74,925 个声明。

## 2　依据

### 最终陈述与接缝

以下定理位于 `LegendreP2.Assembly`，`open LegendreP2.Skeleton`。当前两个入口只取 Dusart 与 `Remaining`。通用入口把未来有限段必须给出的窗口覆盖与对数下界也写成参数。[主定理](lean/LegendreP2/Assembly/Main.lean) · [原目标](lean/LegendreP2/Statement.lean)

```lean
theorem dusart56_iff : LegendreInputs.Dusart56 ↔ LegendreP2.Dusart56

theorem main_modulo (h : LegendreInputs.Dusart56) (rest : Remaining) : LegendreAlmostPrime

theorem main_modulo_dusart (h : LegendreP2.Dusart56) (rest : Remaining) : LegendreAlmostPrime

theorem main_at_seam (first : Fin 38) (hfirst : 16 ≤ first.val) (cutoff : ℕ)
    (finitePart : ∀ n : ℕ, 1 ≤ n → n < cutoff → Good n)
    (seam : ∀ n : ℕ, cutoff ≤ n → ((Proofs.G25.frozenRow first).band.lo : ℝ) ≤ logX n)
    (h : LegendreInputs.Dusart56) (rest : RemainingFrom first) : LegendreAlmostPrime

theorem main_of_receipts (h : LegendreInputs.Dusart56)
    (low : LegendreInputs.PrimeEstimates → LowReceipts 16)
    (positive : LegendreInputs.PrimeEstimates → ∀ (stage : UpperStage) (r : BandRow),
      r ∈ stage.rows → ∃ p : PositiveReceipt, PositiveRegistration r p)
    (negative : LegendreInputs.PrimeEstimates → ∀ (stage : UpperStage) (r : BandRow),
      r ∈ stage.rows → ∃ p : OuterPlan, NegativeRegistration r p) : LegendreAlmostPrime

theorem main_of_windows (first : Fin 38) (cutoff : ℕ)
    (finitePart : ∀ n : ℕ, 1 ≤ n → n < cutoff → Good n)
    (seam : ∀ n : ℕ, cutoff ≤ n → ((Proofs.G25.frozenRow first).band.lo : ℝ) ≤ logX n)
    (low : ∀ n : ℕ, 1 ≤ n → ((Proofs.G25.frozenRow first).band.lo : ℝ) ≤ logX n →
      logX n ≤ 130 → Good n)
    (high : ∀ n : ℕ, 1 ≤ n → 130 ≤ logX n → Good n) : LegendreAlmostPrime
```

`seam_bounds_40 : logX 485165195 < 40 ∧ 40 < logX 485165196` 用 64 位、20 项的有理区间检查两侧整数平方。`seam_lower_40 (n : ℕ) (hn : 485165196 ≤ n) : 40 ≤ logX n` 再用对数单调性。主证明在 130 将等号交给 S9；高段闭表依次覆盖 130–339、339–468、468 起的射线。S9 的正、负界取同一表下标，这在共享端点尤其重要。[对数接缝](lean/LegendreP2/Assembly/Seam.lean) · [有限证书](lean/LegendreP2/Finite/SeamRange.lean) · [低段](lean/LegendreP2/Assembly/Low.lean) · [高段](lean/LegendreP2/Assembly/High.lean)

### Remaining 的完整字段与责任

`Remaining := RemainingFrom 16`。其父结构为 `LowRemaining first` 和 `HighRemaining`，后者分为正栏与负栏。以下代码块逐字段列出源码类型。`plans` 是依赖后续检查的计划数据，因此整个记录属于 `Type`。其余 21 个字段是命题。以下各块使用 `open Skeleton Proofs.G25 Proofs.G27 Proofs.G28`，其中 `type_of%` 引用所指冻结声明的**类型**。[低段字段](lean/LegendreP2/Assembly/LowRemaining.lean) · [高段字段](lean/LegendreP2/Assembly/HighRemaining.lean)

**G25 → H25，4 个字段。** `root`、`marked` 支付 L7 的七个混合行；`wheels`、`squares` 支付 L9 对应的轮格、平方格。下列 `first : Fin 38` 在当前主入口为 16。`hybridIndex first j` 的范围是从第 \(\max(0,\mathrm{first}-31)\) 个混合行到最后一行。当前两个 L7 字段与 G25 的全 `Fin 7` 参数定义相等，源码中有两条 Lean 类型检查。L9 有意增加 `first.val ≤ i.val`，从而只取第 17–38 行。这是原整表类型与指定新接缝之间必须作的变化。[G25 L7](lean/LegendreP2/Proofs/G25/HybridGrant.lean) · [G25 L9](lean/LegendreP2/Proofs/G25/LowOuter.lean)

```lean
  root : ∀ j, LegendreInputs.PrimeEstimates → RosserAPI → ColumnJob (hybridIndex first j) .root
  marked : ∀ j, LegendreInputs.PrimeEstimates → RosserAPI → ColumnJob (hybridIndex first j) .marked
  wheels : ∀ i : Fin 38, first.val ≤ i.val →
    (type_of% wheelMask_bound) → (type_of% wheelLP_bound) →
    (type_of% wheelCap_sound) → RemainingWheelJobs i
  squares : ∀ i : Fin 38, first.val ≤ i.val →
    LegendreInputs.PrimeEstimates → SelbergAPI → RemainingSquareJobs i
```

**G27 → H27b，2 个字段；G27 → H27a，3 个字段。** H27b 负责 `s5Roots`、`s5Marks`。H27a 负责 `roots`、`marks`、`bads`。S5 的坏平方已由 G27 的 `s5BadPrices` 支付；S7 最紧行由 `tightFullRegistration` 支付，S7 坏平方的已证部分及其他已付子项按 G27 的原域排除。[S5](lean/LegendreP2/Proofs/G27/S5Columns.lean) · [S7/S8](lean/LegendreP2/Proofs/G27/TightPaidSlab.lean)

```lean
  s5Roots : ∀ i, LegendreInputs.PrimeEstimates → RosserAPI → FourierAPI →
    TailControl → S5RootReplay i
  s5Marks : ∀ i, LegendreInputs.PrimeEstimates → RosserAPI → FourierAPI →
    TailControl → S5MarkedReplay i
  roots : ∀ i, i ≠ tightIndex → LegendreInputs.PrimeEstimates → RosserAPI →
    SelbergAPI → FourierAPI → MiddleRoot i
  marks : ∀ i, i ≠ tightIndex → LegendreInputs.PrimeEstimates → RosserAPI →
    SelbergAPI → FourierAPI → MiddleMarked i
  bads : ∀ i : MiddleIndex, i.val < 53 → SelbergAPI → MiddleBad i
```

**G28 → H28，13 个字段。** 前 8 个是 S7 首行 [339,340] 的细化前件。`early` 支付早段 LCM 格，`long`、`three` 是奇树前表采样，`pairs` 是奇树正余对，`point` 支付逐点费用，`dc`、`ac` 分别是平方谱常频、非零频费用，`oddAC` 是奇树非零频费用。后 5 个是其余行的计划、检查、逐格价格、整块平方振荡、整块奇树振荡。G28 在 80 行中已固定 4 个优先计划，`checked` 只检查其余 76 个计划；`prices`、`square`、`tree` 的域排除 `row339`。H28 的 [339,340]、[468,469] 两条优先行与其余 78 行的派工应分别跟踪。[精确入口](lean/LegendreP2/Proofs/G28/Registration.lean) · [已固定的四个计划](lean/LegendreP2/Proofs/G28/PriorityPlans.lean) · [H28 分工](../H28_upperneg_checker/rollout.tsv)

```lean
  early : WithInputs EarlyLcmFees
  long : TightOddLongSamples
  three : OddFrontSample 3 1 tightOddLayerThree
  pairs : WithInputs TightOddPositivePairs
  point : WithInputs PointFees
  dc : WithInputs (TightSpectralFees true)
  ac : WithInputs (TightSpectralFees false)
  oddAC : WithInputs TightOddAC
  plans : RowId → OuterPlan
  checked : ∀ id, priorityPlan id = none → (plans id).check (rowAt id) = true
  prices : ∀ id, id ≠ row339 → ∀ m, WithInputs
    (CellPrices (rowAt id) ((priorityPlan id).getD (plans id)) m)
  square : ∀ id, id ≠ row339 → WithInputs
    (SquareOscillations (rowAt id) ((priorityPlan id).getD (plans id)))
  tree : ∀ id, id ≠ row339 → WithInputs
    (TreeOscillations (rowAt id) ((priorityPlan id).getD (plans id)))
```

`RowId := (stage : UpperStage) × Fin stage.rows.length`。`WithInputs P := LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → WheelAPI → FourierAPI → TailControl → P`。这些旧前件由已证接口传入。`registerFromTariffs` 的另外四个参数 `geometry, n1, n2, norm` 分别取 G21 行几何、G01 两条指数界与 G11 的 `lossLayer64_bound`。最后一项正好给出 G28 的 `OddNorm64`。[G28 类型](lean/LegendreP2/Proofs/G28/Rows.lean) · [G11 范数](lean/LegendreP2/Proofs/G11/Layer64.lean)

**H25 派工范围核对。** 在 G25 原派工表中过滤 `row1 ≥ 17` 后，短格、其余轮格、平方格三列整数和分别为 580、8,260、14,221，共 23,061 格。这个数字是 22 行的原表规模。其中已付项包含短格及 G25 优先行的额外付款，`RemainingWheelJobs` 和 `RemainingSquareJobs` 各自按原组定义扣除已付项。H25 还可经整行入口继续消去已经取得的实窗结论。[G25 逐行数量](../G25_s9join/wheel_dispatch.tsv) · [H25 行级报告](../H25_negcells/REPORT.md)

### 接口核对及 H 任务接线

- **G12 的缺失声明。** `G12_selberg/REPORT.md` 列有 `G12.joint_singleton`，交付文件与 J1 副本却都只有 `#check ∀ ...`。单查这个命题能通过，按名填 `SelbergAPI.singleton` 则缺少证明。移植 H25 的单素数互斥证明，用 `type_of% Skeleton.joint_singleton` 锁定原签名；两个原任务目录均保持原状。[原文件](lean/LegendreP2/Proofs/G12/JointSingleton.lean) · [H25 实现](../H25_negcells/lean/LegendreP2/Proofs/H25/WheelSquareSingleton.lean) · [Assembly 补证](lean/LegendreP2/Assembly/AnalyticSingleton.lean)
- **G23 的格证书与 H23 的行下界。** `window_columns_40_105` 给出存在的行及同一窗口两栏下界。任意给定行上的两个下界由其前件 `columns_from_40 i hi` 给出。J1 按给定下标调用后者，再用 G24 的坏平方、该行自己的 `pricesFit` 与负回执。下标 16–30 为全部 15 个保留的 all-tags 行，31–37 为七个 hybrid 行；在 105 的共享端点，两种行各有独立支付途径。[H23 行接口](lean/LegendreP2/Proofs/H23/Columns40.lean) · [低段装配](lean/LegendreP2/Assembly/Low.lean)
- **G25 的 G 接口与 H25 的实窗接口。** G25 的 `ColumnJob` 和逐格费用要求给出内部计算见证。H25 的 `HybridCellBound` 与 `PaidIndex` 可以给出最终窗口下界和 `FrozenRowReceipt`，反向恢复 G25 指定的树或平方见证没有已有定理。沿 H 接口交付时，调用 `hybridGrantsOfL7`，把 H25 的各行冻结回执交给 `LowReceipts.negative`，由 `s9FromReceipts` 或 `main_of_receipts` 接入。`LowReceipt i` 使用与 H25 相同的 `frozenRow i` 和 `frozenReceipt i`。[H25 L7](../H25_negcells/lean/LegendreP2/Proofs/H25/HybridColumns.lean) · [H25 行装配](../H25_negcells/lean/LegendreP2/Proofs/H25/RowAssembly.lean)
- **G27 与 H27。** H27a 的三项阶段类型与 `roots, marks, bads` 相同。H27b 的 `rootRows, markedRows` 阶段声明对应 `s5Roots, s5Marks`，逐行记录应汇入阶段定理。本次主入口只使用当前 J1 的已装模块。任一 H27 字段可独立补证；只要五个字段到齐，就能单独构造 `HighPositiveRemaining`。[H27a 类型](../H27a_pos_s78/lean/LegendreP2/Proofs/H27a/Interfaces.lean) · [H27b 阶段](../H27b_pos_s5/lean/LegendreP2/Proofs/H27b/Stage.lean)
- **G28 与 H28。** H28 的整行交付目标是 `NegativeRegistration r p`，该结论没有保存推导中每一笔内部费用。H28 的 `registerWithFees339` 还将 G28 的 `early` 化为 `MarkRemainder339`，由 `early339` 正向接回。若 H28 交整行，则可把 `⟨p, reg⟩` 直接送往 `upperRay_of_registrations`。若 H27 走原字段，`fun pe stage => Assembly.upperPositiveTable highPositive stage pe` 可作 `main_of_receipts` 的正栏参数。这条路线不需要反推整行的费用。[H28 最紧行入口](../H28_upperneg_checker/lean/LegendreP2/Proofs/H28/RegisterWithFees.lean) · [高段装配](lean/LegendreP2/Assembly/High.lean)
- **Dusart 的两种定义。** 两版使用相同闭素数倒数和及 M，误差分别写作 `H - (log(log x) + M)` 与 `H - log(log x) - M`。G03 已证双向桥，`main_modulo_dusart` 取其 `.mpr`，随后只派生一次 `PrimeEstimates`。[G03 桥](lean/LegendreP2/Proofs/G03/Bridge.lean)

### F1 的 36 条已有装配

|处理方式|F1 编号（与派工索引相同）|Assembly 对应位置|
|---|---|---|
|直接复用并逐条审计的 14 个无占位依赖声明|A0、C3a、A1a、C4、T1p、U1、U2z、L0a、L10a、L10b、C4l、C4h、C4r、U1.0|见 AuditLeaves 的 Skeleton 声明；C4l 的原全表检查保留验收，主链用 `lowChainFrom`|
|去占位的旧接缝和前缀|A3、C3c|Analytic 的 `seam_lower, prefixWitness`。主入口改用 Seam 的 40 接缝和 Finite.seam_range|
|输入、筛、评分、负回执|I7、W2a、A1b、R6、G6、B7、F1c、C4d、T1c、T1n、U2|Analytic 的 `derive, lower_le_corrected, witness_of_score, rosserAPI, selbergAPI, fourierAPI, wheelAPI, degreeOK_of_test, bandWitness, negativeReceiptBound, upperNegativeReceipts`|
|低段行与覆盖|L11、S9|Low 的 `lowBounds, s9FromReceipts, s9From, s9`|
|高段行与覆盖|C4s、C4g、U1t、U3、U4、S875|High 的 `upperSlack, upperGeometry, upperPositiveTable, upperBand, stageWitness, upperRay`|
|全称入口|Z|Main 的 `main_at_seam, main_modulo`|

67 个叶子的实际替代在 `AuditLeaves.lean` 按 F1 索引顺序列出。七个有剩余前件的原组定理接受显式参数；主证明选用上述更细的已付入口。为保留旧接口而审计的原小前缀、完整 S9 检查及不再需要的部分数值叶子均可单独使用。[F1 索引](../F1_lean_design/SKELETON_INDEX.md) · [叶子审计源码](lean/LegendreP2/Assembly/AuditLeaves.lean) · [新装配审计源码](lean/LegendreP2/Assembly/Audit.lean)

### 复现

在本任务目录运行，使用工程锁定的 Lean v4.35.0 和已预编译的 Mathlib 及 G/H23 库。`verify.py` 设置 `LEAN_NUM_THREADS=1`，每次只编一个模块；`--prebuilt` 对每个新模块执行 `lake env lean -j1 -o …`，可避免 Lake 重编复制过来的大表。`replay.py` 导出两个主定理与回执版主定理的依赖闭包，查验三个目标的定理记录，再运行单线程独立内核。

```powershell
$py = 'D:\UGit\AI4S\.venv\Scripts\python.exe'
& $py -X utf8 -B verify.py --prebuilt --audit
& $py -X utf8 -B replay.py --con-ron
```

同机各任务的预编译文件仍在时，`verify.py --restore-c Main AuditLeaves Audit --audit` 可走 `lake --old --no-cache build LegendreP2.Assembly.<模块>`。J1 初始复制漏掉了若干 Lean 已编译模块的配套 C 输出。仅当原任务的 Lean 源文、编译对象内容和 Lake 输出指纹匹配时，脚本才补齐缺失的 C 文件。本次恢复了 346 份，均位于 J1 自己的构建缓存。[恢复清单](restored_cache.txt)

Lake 构建完成后再次导出三个主定理，`replay.py --expect-sha256 975f5d852f5a3c97a7e23801af480b8f2fcd65ba4441f1dcedfe93b35bdbf672` 用时 62.44 秒，散列与独立内核所读的文件相同。[两次导出比较](lake_export_check.log)

## 3　证据等级

- **严格（Lean 内核）。** 十个 Assembly 模块已逐模块编译。Lake 对 `Main`、`AuditLeaves`、`Audit` 的三个构建目标也已全部通过，成功调用分别用时 194.50、53.85、57.47 秒。两次运行审计均核查 130 个不同声明，含 67 个替代叶子、14 个可直接复用的骨架声明、旧前缀入口，以及 48 个新装配或额外使用的接口。三个主入口均给出 `[propext, Classical.choice, Quot.sound]`。未使用 RH 或 GRH。[原始公理输出](AXIOMS.txt) · [Lake 主定理](lake_Main.log) · [Lake 叶子审计](lake_AuditLeaves.log) · [Lake 总审计](lake_Audit.log)
- **严格（整数、有理数与实数的 Lean 证明）。** 485165195 和 485165196 两端的对数界、全部 38 种后缀的闭覆盖、按下标 16 限制的 L7/L9 交接均在内核中核验。有限计算使用原有限证书及有理区间反射。[接缝编译](build_Seam.log) · [后缀覆盖](lean/LegendreP2/Assembly/Low.lean)
- **严格（独立内核，完整闭包）。** 三个主定理均在导出流中查到定理记录。对照冻结骨架的 67 个占位定理名，导出流中命中 0 个，导出的全部公理逐个通过三项白名单。导出 523,128,036 字节，SHA-256 为 `975f5d852f5a3c97a7e23801af480b8f2fcd65ba4441f1dcedfe93b35bdbf672`。独立内核 `con-ron --verified --jobs=1` 耗时 7,035.39 秒，输出 `con-ron: accepted 74925 declarations (--verified)`，退出码 0。[闭包逐名核验](closure_audit.txt) · [重放原始日志](replay_closure.log)
- **计时（墙钟秒）。** Seam 的 Lake 构建报告新模块用时 23 秒。其余各模块首个成功调用依次为 AnalyticSingleton 72.56、Analytic 114.95、LowRemaining 28.90、HighRemaining 29.77、Low 29.69、High 28.93、Main 29.22、AuditLeaves 30.83、Audit 26.69 秒。前两项含 Lake 的依赖处理。这些计时仅描述构建成本。[逐模块原始计时](build_times.tsv)

## 4　未完成与风险

- 全称定理仍显传 22 个字段及 Dusart。沿原组签名交付的 H 证明只需构造 `rest : Remaining`，即可写 `fun h => Assembly.main_modulo h rest`，得到仅以 Dusart 为外部输入的版本。沿整行接口交付时使用 `main_of_receipts`。
- Lean 的 `import` 以模块为单位。原 G 组模块为复用类型而传递导入含 `sorry` 的冻结骨架，例如 G27/S5Columns 经其依赖导入 Skeleton/Bands。要求整个导入环境绝无占位声明，与同时使用这些冻结模块、保持定义和现有文件的要求不相容。此处逐条检验**实际定理的传递公理依赖**；Lake 重放旧骨架时仍可显示旧声明的告警。
- 目前的 40 接缝独立于别处正在抬高的有限前缀。将来若新前缀只到某行内部，可以从该行左端启用 `main_at_seam`；已越过的整行会从 `RemainingFrom first` 的量化域消失。无需改 130 以上的结构或行覆盖证明。
