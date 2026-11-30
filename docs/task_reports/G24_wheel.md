# G24 小轮与坏平方

## 1　结论

F1a、F1b、L3、L4、L6 均已编译通过。五个交付定理的源签名均与骨架逐字一致，全部使用骨架原定义。  
F1a 和 L3 可直接使用。F1b 的 `hm` 由本组 F1a 给出，L4 的 `wheel` 由本组 L3 给出，L6 的 `split` 由保留 `wheel` 参数的 L4 整条给出。  
L6 的 31 个全标签行覆盖 `75/4 ≤ logX n ≤ 105`。Lean 已核验 248 个子格的覆盖、整数端点、筛阈和轮素因子条件。  
外部逐格重放在 170 个小轮子格和 78 个有限子格上均通过。最紧的一格是第 15 行第 1 格，归一化有理余量为 `8551819301/1778738790400000000`。  
五条定理的 `#print axioms` 均仅列出 `propext`、`Classical.choice`、`Quot.sound`。独立内核 `con-ron` 接受了联合证明闭包的全部 31960 个声明，Lean 默认内核也接受了同一份导出。

## 2　依据

### 交付接口与前件

以下定理均在 `LegendreP2.Proofs.G24` 命名空间中。逐字核对的范围从 `theorem` 开始，至证明体的 `:= by` 之前，保留参数名、参数顺序和结论。表中“无额外假设”指没有增加项目引理或文献假设，陈述内原有的数据条件仍按原文保留。五条均不需要 Dusart56、RH 或 GRH。

| 编号 | 与骨架逐字相同 | 原有前件及其来源 | 证明文件 |
|---|---|---|---|
| F1a | 是 | `h : r.primalOK = true` 检查轮模为正、附加素数与轮互素、各项支撑及每个因子掩码的不等式。无额外假设。 | [WheelMask.lean](lean/LegendreP2/Proofs/G24/WheelMask.lean) |
| F1b | 是 | `hm : type_of% wheelMask_bound` 为 F1a。`h` 验证掩码，`hb` 验证每项除数为正及每个轮相位的两个计数端点。F1a 已证，本组可消去 `hm`。 | [WheelLP.lean](lean/LegendreP2/Proofs/G24/WheelLP.lean) |
| L3 | 是 | `hM : 0 < M` 保证 `s % M` 属于所枚举的相位。无额外假设。 | [WheelCap.lean](lean/LegendreP2/Proofs/G24/WheelCap.lean) |
| L4 | 是 | `wheel : type_of% wheelCap_sound` 为 L3。保留 `hn`、`hM`、`hk`、轮的每个素因子严格小于 `k.z` 的 `hp`、梯形参数范围 `hd`。L3 已证，本组可消去 `wheel`。 | [SquareSplit.lean](lean/LegendreP2/Proofs/G24/SquareSplit.lean) |
| L6 | 是 | `split : type_of% squareSplit_sound` 为含有原 `wheel` 形参的完整 L4。保留行成员 `hs`、全标签方法的四个参数及等式 `hf`、`hn`、行内条件 `hc`。最终源码在内部应用 L3、覆盖、几何与两类付款证书。 | [TagBadCap.lean](lean/LegendreP2/Proofs/G24/TagBadCap.lean) |

L6 内部调用 `split wheelCap_sound …` 时填入 L3。F1a、F1b 来自 `Skeleton/Wheel.lean`，其余三条来自 `Skeleton/Low.lean`。[Wheel 骨架](lean/LegendreP2/Skeleton/Wheel.lean) · [Low 骨架](lean/LegendreP2/Skeleton/Low.lean)

```lean
theorem wheelMask_bound (r : WheelLP) (h : r.primalOK = true) (m : ℕ) :
    (if m.Coprime (∏ p ∈ r.extra, p) then 1 else 0 : ℚ) ≤
      (r.terms.map fun t => if t.divisor ∣ m then t.coeff else 0).sum

theorem wheelLP_bound (hm : type_of% wheelMask_bound) (r : WheelLP)
    (h : r.primalOK = true) (hb : r.boundsOK = true) (start : ℕ) :
    wheelCount (r.W * ∏ p ∈ r.extra, p) start r.width ≤ ⌊r.cap⌋₊

theorem wheelCap_sound (M B s : ℕ) (hM : 0 < M) :
    ((Finset.range B).filter fun i => (i+s).Coprime M).card ≤ wheelCap M B

theorem squareSplit_sound (wheel : type_of% wheelCap_sound)
    (n M T : ℕ) (hn : 1 ≤ n) (hM : 0 < M) (k : Greaves) (hk : k.Valid)
    (hp : ∀ p : ℕ, p ∈ M.primeFactors → (p : ℝ) < k.z) (δ : ℝ) (hd : 0 ≤ δ ∧ δ ≤ 1/2) :
    badTotal n δ k ≤ squareSplitCap n M T k

theorem allTagBadCap (split : type_of% squareSplit_sound)
    (s : LowRow) (hs : s ∈ lowRows) (sm : Bool) (x y b : ℚ)
    (hf : s.method = .allTags sm x y b) (n : ℕ) (hn : 1 ≤ n)
    (hc : s.band.Contains (logX n)) :
    badTotal n s.band.delta (s.band.kernel n) ≤ s.band.unitMass n * b
```

### 轮计数与真实坏平方和

F1a 在 `r.extra` 中取恰好整除 `m` 的那些素数。每项支撑是无重复素数集，支撑乘积整除 `m` 等价于支撑包含在该掩码里。掩码为空等价于 `m` 与全部附加素数之积互素。因此可以直接应用 `primalOK` 对这一掩码的有理不等式。此推导也覆盖 `m = 0`、空支撑及负系数。[WheelMask.lean](lean/LegendreP2/Proofs/G24/WheelMask.lean)

F1b 取一项的除数 `d`，把窗内 `d` 的倍数映为商。起点为 `⌈start/d⌉`，长度在 `⌊width/d⌋` 与 `⌈width/d⌉` 之间。两端的自然数注入同时给出计数的下界和上界。`d` 与 `r.W` 互素，商是否与轮互素可直接用于计数。轮的相位可模 `r.W` 归约。对非负系数使用上界，对负系数使用下界，再将 F1a 对窗内各位置求和。左边是自然数，故末步可将有理上界下取整。[WheelLP.lean](lean/LegendreP2/Proofs/G24/WheelLP.lean)

L3 利用加上轮模的整数倍保持最大公因数，把起点换成 `s % M`，再用有限上确界覆盖该相位。L4 先由定义证出 `0 ≤ windowWeight n δ m ≤ 1`。对真实开窗中已过筛且含中段平方素因子的每个 `m`，选其中一个素数 `p`，用 `max 0 (k.w m.minFac)` 盖住该窗项。若 `p ≤ T`，`m / p²` 落在至多 `⌈2n/p²⌉` 个连续位置。过筛条件和 `hp` 给出商与 `M` 互素，L3 控制其个数，`m.minFac ≤ p` 控制其价格。若 `p > T`，令 `j = m/p²`。开窗排除了纯平方，故 `2 ≤ j ≤ (n²+2n)/(T+1)²`。固定 `j` 后，两个不同的 `p` 无法同时让 `j*p²` 位于这一开窗。于是 `m ↦ j` 为单射，可对 `j.minFac` 各收费一次。此证明允许 `T=0`、`M=1` 以及同一 `m` 有多个重复素因子。[小平方计数](lean/LegendreP2/Proofs/G24/SmallSquares.lean) · [大平方单射](lean/LegendreP2/Proofs/G24/LargeSquares.lean) · [L4 组装](lean/LegendreP2/Proofs/G24/SquareSplit.lean)

### L6 的 248 个子格

每格记录有理对数端点、整数 `minN` 和 `maxN`、筛阈下方的整数 `cut`、轮 `M` 及切点 `T`。Lean 用 `expPoint 24` 的有理 Taylor 包络和 `n` 的整性，推出 `minN ≤ n ≤ maxN` 以及 `cut < z`。几何检查同时保证轮的每个素因子都不超过 `cut`。行的 `Admissible` 给出有效的 Greaves 核，闭格两端给出正数 `log D` 的上下界。这些条件使 L4 对行内每个实际 `n` 成立。格的有理验收式是

```lean
c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*b
```

将左边的费用上界与 `unitMass n = (1-δ)·2n/log D` 合并，即得真实 `badTotal` 的目标上界。行的 `grant` 和 `x+y-b` 均未参与付款。低段另七行的 `.hybrid` 与 L6 的前提 `hf` 不相容。[几何转换](lean/LegendreP2/Proofs/G24/TagGeometry.lean) · [行覆盖](lean/LegendreP2/Proofs/G24/TagSetup.lean) · [收费用的精确不等式](lean/LegendreP2/Proofs/G24/TagPaymentDefs.lean) · [装配](lean/LegendreP2/Proofs/G24/TagAssembly.lean)

| 行与范围 | 计费方法 | 子格逐格有理复算的最小余量 |
|---|---|---|
| 1–16，`[75/4,40]`，170 格 | 每格在 S9 的至多 11 个切点候选中固定总费最小者。模 2310 的完整周期含 480 个互素位置，余段用两个周期的累计计数比较。固定小素数平方按商窗付费。大平方余因子上限 `J` 满足 `J < (cut+1)³`，过筛余因子只能是素数或 `p*q`，其中 `p≤q`，平方 `p=q` 计一次。在共用的 4630 段上，以计数前缀差上估素数个数，按格的对数上界及 `2⁻²⁰` 计价单位向上取整。 | 第 15 行第 1 格，`8551819301/1778738790400000000` |
| 17–31，`[40,105]`，78 格 | 固定模 30，每个完整周期含 8 个互素位置。直接计价至 `P=16384` 的素数平方，对 `P<p≤T` 用整数平方倒数的望远镜上界 `∑_{p>P}1/p² ≤ 1/P`，另付逐素数向上取整和至多 `J` 个大平方余因子。每项统一上界为 `max 0 (U-V)+2⁻²⁰`，合计尾价至多 `(2*maxN/P+T+1+J)·(max 0 (U-V)+2⁻²⁰)`。 | 第 31 行第 14 格，`10289593727267101295776769417469087/2015749302675110919771005963468800000000` |

小轮外部重放先按整数 `j` 的最小因子直接累计，再用素数及两个素数乘积的分解独立计价，170 格的两种整数合计逐一相等。小轮公共分段表有 4631 个端点，最后一个为 907063。Lean 的候选素数前缀只凭经核验的真因子排除合数，故每个实际素数都进入其所在段。上界方向允许候选表多收。有限行的有理前缀使用素数对数的包络，按同一格的权和宽度计价。两类付款最终均与 `LowData.lean` 该行的 `b` 比较。[小轮格、切点与两笔整数账](small_cells.tsv) · [小轮分段付款](small_segment_payments.tsv) · [独立商侧核验](small_cofactor_segments.log) · [有限行前缀与尾账](finite_cells.tsv) · [原行预算](lean/LegendreP2/Skeleton/LowData.lean)

### 复现命令与构建证据

候选素数表分为 28 块，每块 32768 位。对每个试除数，先用等比和标出它的真倍数，再取各掩码的并。Lean 验证候选位与合数位的并覆盖全块，所以每个真素数都在候选表中。逐段计数使用同一张表两个端点之间的置位数。每次查一个字节所用的 256 项计数表也经过内核核验。[倍数掩码](lean/LegendreP2/Proofs/G24/PrimeMaskSound.lean) · [各块位图](lean/LegendreP2/Proofs/G24/PrimeMasks.lean) · [字节计数](lean/LegendreP2/Proofs/G24/PrimeBitCount.lean)

生成内核所读数据的脚本包括 `generate_wheel2310.py`（轮表）、`generate_prime_masks.py` 和 `generate_small_prime_data.py`（候选素数位图与计数前缀）、`small_segment_data.py`（公共段）、`make_finite_prefix.py`（有限行前缀与付款）、`small_payment_trace.py`（小轮付款）。其 Lean 输出已随证明源文件交付。

工作区使用 Lean 4.35.0 和 Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`。从任务根运行下列 PowerShell 命令可重放数值、逐模块构建并审计五个证明。脚本为每次构建指定单个目标，设置 `LEAN_NUM_THREADS=1`，审计时使用 `lean -j1`。

```powershell
$py = 'D:\UGit\AI4S\.venv\Scripts\python.exe'
& $py -X utf8 certify_small_cells.py
& $py -X utf8 certify_finite_cells.py
& $py -X utf8 small_prime_queries.py
& $py -X utf8 check_small_cofactors.py
& $py -X utf8 small_payment_trace.py
& $py -X utf8 verify_g24.py --build-all
& $py -X utf8 verify_g24.py
```

`verify_g24.py --build-all` 依本组源文件的 import 顺序调用 `lake build LegendreP2.Proofs.G24.<模块>`。日志保留历史试编记录。下表中的墙钟耗时包括 Lake 启动和依赖检查，括号内是 Lake 打印的目标编译耗时。[原始构建日志](build.log) · [验收脚本](verify_g24.py)

| 目标 | 构建结果与耗时 |
|---|---|
| F1a，`WheelMask` | 退出码 0，63.840 s（34 s） |
| F1b，`WheelLP` | 退出码 0，59.303 s（32 s） |
| L3，`WheelCap` | 退出码 0，55.946 s（31 s） |
| L4，`SquareSplit` | 退出码 0，62.249 s（33 s） |
| L6 的几何与覆盖，`TagSetup` | 退出码 0，68.990 s（29 s） |
| L6 的 78 笔有限行付款，`FinitePayments` | 退出码 0，85.574 s（69 s） |
| L6 的 2310 轮计数，`Wheel2310` | 退出码 0，265.275 s（249 s） |
| L6 的 28 块素数位图，`PrimeMasks` | 退出码 0，32.356 s（含通用倍数掩码引理，目标本身 13 s） |
| L6 的 4631 个计数端点，`SmallPrimeData` | 退出码 0，42.576 s（含通用前缀引理，目标本身 21 s）。末端点 907063 的严格前缀计数为 71788。 |
| L6 的 1305 个非空分段，`SmallSegmentData` | 退出码 0，84.416 s（67 s） |
| L6 的 170 笔小轮付款，`SmallPayments` | 退出码 0，350.820 s（含两项依赖，目标本身 268 s） |
| L6 原签名，`TagBadCap` | 退出码 0，242.650 s（含重建有限行分支，目标本身 27 s） |
| 五个接口和公理检查，`Audit` | 退出码 0，45.467 s（24 s）。两个组合实例另核对 `WheelAPI` 及以本组 L4 填入 L6 的完整调用。 |

五个公开定理的 `#print axioms` 原始输出逐条列出 `propext`、`Classical.choice`、`Quot.sound`。`Audit.lean` 的独立运行耗时 30.961 s。`leanexport` 在 29.561 s 内导出五者的合并证明闭包，共 170321747 字节，含 24137 个定理。验收脚本逐条辨认全部五个目标的证明体，同时检查导出中的所有公理。导出文件的 SHA-256 为 `38be54c9ae9f2f5934440c1e163939d2f7970fa34f2d5aa3b9717889a0cc72bf`。[公理原始输出](AXIOMS.txt) · [校验命令和日志](verification.log)

`con-ron --verified --jobs=1` 接受 31960 个声明，退出码 0，耗时 810.630 s。`leanchecker --from-export` 用 Lean 默认内核重放同一文件，输出 `Lean default kernel accepts the solution`，退出码 0，耗时 767.357 s。[原始复核日志](verification.log)

## 3　证据等级

| 对象 | 等级与范围 |
|---|---|
| F1a、F1b、L3、L4 | **严格**。本地 Lean 内核与独立内核 `con-ron` 均已接受四个证明，四个签名与骨架逐字相同。 |
| L6 的覆盖与几何 | **严格**。`tagCover_checked` 和 `tagSetup_checked` 覆盖全部 31 个全标签行的 248 格，`TagSetup` 已通过本地 Lean 构建。 |
| L6 的逐格数值 | **严格**。Lean 已核验 170 个小轮子格和 78 个有限子格的付款定理 `smallPayments_checked` 与 `finitePayments_checked`。独立的整数、有理数与 Arb 区间程序逐格重放，表内最小余量以精确有理数给出。 |
| L6 原签名 | **严格**。Lean 核验完整的两个付款定理并将 L4 应用于实际的行和整数。独立内核 `con-ron` 验证了整个公开证明，包括其中的数值证书。 |

## 4　未完成与风险

五条叶子均已闭合，没有新增的外部假设或待填的有限检查。L6 内部所需的 `tagPaymentsOK = true` 由 `smallPayments_checked`、`finitePayments_checked` 和 `tagPayments_of_parts` 直接推出。下游按原签名传入本组 `squareSplit_sound` 即可。

冻结预算按原行逐项比较。特别是 `[32,35]` 行使用自身坏平方价，本组未以较松价格替换该项。没有发现上述五条目标需要反例、修正陈述或下游签名修改。本组负责的范围是这五条叶子，项目主定理还涉及其余任务组的证明。[骨架独立审阅的 G24 记录](../V10_review_skeleton/REPORT.md) · [任务索引](../F1_lean_design/SKELETON_INDEX.md)
