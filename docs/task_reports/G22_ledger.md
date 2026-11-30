# G22 外层格、Abel 冻结与逐格装配

## 1. 结论

交付 T1a、T2b、L8、T1b、U2k 五条 Lean 证明，命名空间为 `LegendreP2.Proofs.G22`。  
五条定理与冻结骨架的同名声明逐字相同。每条只需原声明中的前件，新增显式假设为零。  
五条均通过 Lean、nanoda 和 con-ron 内核核验，公理闭包只含 `propext`、`Classical.choice`、`Quot.sound`。  
逐格装配使用半开素数格，共享结点按高度跳差计费，有符号余项按同一模型在整块支付一次。

## 2. 依据

### 原声明与证明

下列陈述在 `namespace LegendreP2.Proofs.G22` 中，打开 `LegendreP2.Skeleton`。五条都是带原有前件的蕴含，调用所需的每项证明参数如下。

| 编号 | 文件 | 骨架原有的证明参数 | 逐字相同 | 新增假设 |
|---|---|---|---|---|
| T1a | [T1a.lean](lean/LegendreP2/Proofs/G22/T1a.lean) | `hbase` 底数大于一，`hf` 块列拼合，`hb` 各块的真实扣款界 | 是 | 无 |
| T2b | [T2b.lean](lean/LegendreP2/Proofs/G22/T2b.lean) | `hbase` 底数大于一，`hf` 块列拼合，`hr` 末端误差预算非负，`hk` 全部结点及对数上界 | 是 | 无 |
| L8 | [L8.lean](lean/LegendreP2/Proofs/G22/L8.lean) | `base` 底数大于一，`mass` 单位质量非负，`hf` 细格拼合，`hfee` 整块费用非负，`hs` 各格逐素数扣款界 | 是 | 无 |
| T1b | [T1b.lean](lean/LegendreP2/Proofs/G22/T1b.lean) | `hbase` 底数大于一，`hf` 细格拼合，`hpay` 同一模型的逐素数扣款界，`hosc` 该模型的整块余项上界 | 是 | 无 |
| U2k | [U2k.lean](lean/LegendreP2/Proofs/G22/U2k.lean) | `h` 素数估计，`hr` 行可用，`ck` 有理结点检查通过 | 是 | 无 |

**T1a。** 由 $D>1$ 得切点保序。对于固定窗口整数，任一中间切点将整段素因子集合精确分成两个半开集合。对块列归纳，每取一个块，加一次该块的 `Sound` 界。空块列由 `blocksFit` 强制左右端相同，扣款为零。全段的 `outerDebit r n r.b r.U` 按定义即 `negativeTotal`。[S5 §4](../S5_greaves_end_to_end/ASSEMBLY.md)

```lean
theorem combineOuter (p : NegativeReceipt) (r : BandRow) (n : ℕ)
    (hbase : 1 < (r.kernel n).D) (hf : blocksFit r.b p.blocks r.U = true)
    (hb : ∀ s ∈ p.blocks, s.Sound r n) :
    negativeTotal n r.delta (r.kernel n) ≤ r.unitMass n *
      (((p.blocks.flatMap OuterBlock.steps).map (stepCost r n)).sum +
        ((p.blocks.map OuterBlock.oscillation).sum : ℚ))
```

**T2b。** 令 $E(e)=H_-(D^e)-\log\log(D^e)-M$。对从 $a$ 开始的连续细格链归纳，证明余链真实费用加上 $h_{\rm prev}E(a)$ 小于等于余链预算。处理高度 $h$ 的格时，共享左端的系数为 $h_{\rm prev}-h$，右端的 $hE(b)$ 传给下一格。起始高度为零，空尾以最后高度的绝对值乘末端预算收束。主项使用 $\log\log(D^b)-\log\log(D^a)=\log(b/a)$，乘高度时的非负性来自 `stepsFit`。末端绝对值界 `hk.2` 已蕴含 `hr`，故原签名中的 `hr` 可由前件推出。[S5 §4](../S5_greaves_end_to_end/ASSEMBLY.md) · [V6 §3](../V6_review_S7/certificate_audit.md)

```lean
theorem freezeAbel (p : NegativeReceipt) (r : BandRow) (n : ℕ)
    (hbase : 1 < (r.kernel n).D) (hf : blocksFit r.b p.blocks r.U = true)
    (hr : 0 ≤ p.lastError) (hk : p.Knots r n) :
    ((p.blocks.flatMap OuterBlock.steps).map (stepCost r n)).sum ≤
      (abelCharge p.lastError 0 (p.blocks.flatMap OuterBlock.steps) : ℝ)
```

**L8。** 窗口整数满足 $m>n^2\ge0$，故 `q ∈ m.primeFactors` 等价于 $q$ 是素数且 $q\mid m$。交换两个有限和后，每个 $q$ 的内和恰是 `outerCharge r n q`。严格素数前缀之差给出 $[D^a,D^b)$ 上的和。格内逐项应用 `hs`，消去内部前缀，再由 `mass`、`hfee` 加上非负整块费用。[有限和换序](lean/LegendreP2/Proofs/G22/OuterSums.lean) · [S9 §5](../S9_below_130/PROOF.md)

```lean
theorem block_of_singletons (r : BandRow) (n : ℕ) (b : OuterBlock)
    (base : 1 < (r.kernel n).D) (mass : 0 ≤ r.unitMass n)
    (hf : stepsFit b.lo b.steps b.hi = true) (hfee : 0 ≤ b.oscillation)
    (hs : ∀ s ∈ b.steps, singletonPaid r n s) : b.Sound r n
```

**T1b。** 在共用引理 `assembleOuterSteps` 中取 `E := model.remainderAt r n`。逐格累加 `outerCharge r n q - E q` 的界，格间消去相同的前缀。最后用 `hosc` 支付全块的 $\sum_q E(q)$。这保留了余项的符号，允许不同素数的贡献相消。[S8 §3](../S8_close_seam/CERT_S8.md) · [V10 审阅](../V10_review_skeleton/REPORT.md)

```lean
theorem block_of_signed (r : BandRow) (n : ℕ) (b : OuterBlock) (model : OuterKernel)
    (hbase : 1 < (r.kernel n).D) (hf : stepsFit b.lo b.steps b.hi = true)
    (hpay : ∀ s ∈ b.steps, model.paysStep r n s) (hosc : model.paysOscillation r n b) :
    b.Sound r n
```

**U2k。** 对行内 $n$，令 $t=r.lo\cdot r.tau\cdot e$。行下端、$r.tau>0$ 和 $e>0$ 给出 $t\le\log(\mathrm{cut}(e))$，有理检查另给 $t\ge7$。按 $t\ge23$、$11\le t<23$、$7\le t<11$ 选 `h.h23`、`h.h11`、`h.h7`，单端常数分别为 $21/100,1,5/2$。有理检查 $c\le\mathrm{err}\,t^3$ 给出该真实端点的误差界。细格对数界由 `Real.sum_le_exp_of_nonneg` 及正左端推出。计划没有细格时，`knotCheck` 仍独立核验末端 `r.U`。骨架源码的注释标签写作 U2a，派工索引将同一个 `highKnotSound` 列为 U2k。[S5 §4](../S5_greaves_end_to_end/ASSEMBLY.md) · [派工索引](../F1_lean_design/SKELETON_INDEX.md)

```lean
theorem highKnotSound (h : LegendreInputs.PrimeEstimates) (r : BandRow) (hr : r.Admissible)
    (p : OuterPlan) (ck : p.knotCheck r = true) : KnotJob r p
```

### 复现与核验

**端点算例。** 复算 V10 的有理例：取 $n=3$、窗口 $m=10,\ldots,15$，在 $q\mid m$ 时用示例费用 $q+m/q$ 乘梯形权。两格 $[3/2,3)$ 与 $[3,9)$ 的小计为 $56/3$、$53/3$，直接换序也是 $109/3$。取高度 2、3，严格前缀的加权差为 $2(1/2)+3(1/3+1/5+1/7)=106/35$。素数 3 只由右格领取。一般的 Lean 定理使用骨架定义的真实 `markCharge`。[算例代码](../V10_review_skeleton/audit_bands.py) · [审阅输出](../V10_review_skeleton/audit_bands.log)

**串行编译。** 使用工程锁定的 Lean 4.35.0 和 Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`。续做时首次编译定位到 `outerDebit_eq_sum` 的一次改写失败。在局部目标中显式写出加权素因子和，再对 `primeBand` 换序，复编通过。下表是每次成功调用 `lake build` 的墙钟秒数，含 Lake 加载依赖的开销。[首次诊断](build_G22.log) · [串行编译日志](build.log)

| 模块 | OuterSums | L8 | T1b | T1a | T2b | U2k | Audit |
|---|---:|---:|---:|---:|---:|---:|---:|
| 秒 | 38.55 | 42.77 | 41.06 | 37.74 | 37.45 | 40.17 | 38.72 |

在 G22 任务目录运行下列 PowerShell 命令。每个模块构建结束后才开始下一个。

```powershell
Push-Location lean
foreach ($mod in 'OuterSums','L8','T1b','T1a','T2b','U2k','Audit') {
    lake build "LegendreP2.Proofs.G22.$mod"
    if ($LASTEXITCODE -ne 0) { throw "Build failed for $mod" }
}
Pop-Location
& 'D:\UGit\AI4S\.venv\Scripts\python.exe' -X utf8 -B verify_g22.py
```

**公理与签名。** 核验脚本统一源文件换行，从 `theorem` 到证明体前逐字比较五组声明，再用 `lake env lean -j1 LegendreP2/Proofs/G22/Audit.lean` 执行五次 `#print axioms`。五条均只出现 `propext`、`Classical.choice`、`Quot.sound`。[核验脚本](verify_g22.py) · [原始公理输出](AXIOMS.txt)

**独立内核。** `leanexport` 用 26.65 秒导出五个定理的联合依赖闭包。脚本在导出文件中逐个查到五个目标的定理声明。文件共 178,460,737 字节，SHA-256 为 `64001fce43ba41fcf835e34cfcd6342e3a937b31704d70e34dbb1ca80e235977`。两次重放使用同一文件和单线程设置，均以 0 退出。[逐条声明与核验日志](verification.log)

| 工具 | 耗时 | 原始关键输出 |
|---|---:|---|
| nanoda，启用三项公理白名单 | 20.59 秒 | `Checked 34626 declarations with no errors` |
| con-ron，`--verified --jobs=1` | 12.87 秒 | `con-ron: accepted 32874 declarations (--verified)` |

## 3. 证据等级

| 编号 | 等级 | 已核验的结论 |
|---|---|---|
| T1a | 严格 | 对任意符合原前件的块列，真实全段扣款满足合并界。 |
| T2b | 严格 | 对任意符合原前件的格链，有限 Abel 恒等式给出含首尾及内部跳差的冻结上界。 |
| L8 | 严格 | 从各格的 `singletonPaid` 及预算非负推出整块 `Sound`。 |
| T1b | 严格 | 从同一模型的逐素数界、整块有符号余项界推出整块 `Sound`。 |
| U2k | 严格 | 给定原有 `PrimeEstimates` 和通过检查的可用行计划，对每个行内窗口都满足 `Knots`。 |

## 4. 未完成与风险

G22 五条引理均已完成，无待证子引理，也无需修正骨架陈述。构建日志会重放导入骨架中原有的占位警告；五个交付定理各自的公理输出和独立导出闭包均已核验。T2b 对原签名中冗余的 `hr` 有一条未使用参数提示。

低段调用者 L9 仍须对实际窗口和素数提供 `Knots` 与 `singletonPaid`。高段调用者 U2t 仍须为固定计划提供逐素数的 `PrimeHeightJob` 和相同模型的整块 `OscillationJob`。U2k 的三个解析档来自骨架原参数 `PrimeEstimates`。这些前件的构造属于相应任务组。总装配时可在 T1n、L11、U2 的原调用位置使用同签名的 G22 定理。[V10 整体缺口](../V10_review_skeleton/REPORT.md)
