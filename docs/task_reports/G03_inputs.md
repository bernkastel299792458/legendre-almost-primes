# G03　素数估计与接缝

## 1　结论

A2、I1–I6 及汇总入口 `derive` 均已通过 Lean 编译。八个声明的类型表达式逐一与冻结骨架相同。
I1 无条件证明全部七个字段，包括 M 定标、两个闭端点档和 `π(2278383) = 168064`。
I6 只用二十三档，覆盖左闭右开半盒及 `b = 23`。汇总的九个估计只接收骨架的 `LegendreInputs.Dusart56`。
Lean、con-ron 和 nanoda 均通过。34 个公开定理的公理审计只见 `propext`、`Classical.choice`、`Quot.sound`。[原始公理清单](AXIOMS.txt)

## 2　依据

下表列出骨架的原签名参数。“无条件”表示不接收任何待证的解析或数表命题。源码均在 [G03](lean/LegendreP2/Proofs/G03/)。

|编号|定理与位置|原签名中的前件|
|---|---|---|
|A2|[seam_bounds](lean/LegendreP2/Proofs/G03/Seam.lean)|无条件|
|I1|[finitePrimeChecks](lean/LegendreP2/Proofs/G03/Finite.lean)|无条件|
|I2|[endpointTiers](lean/LegendreP2/Proofs/G03/Estimates.lean)|`h : Dusart56`、`f : FinitePrimeChecks`|
|I3|[productCorrection](lean/LegendreP2/Proofs/G03/ProductCorrection.lean)|实变量 `x` 与定义域 `1 < x`，无外部假设|
|I4|[productEstimates](lean/LegendreP2/Proofs/G03/Estimates.lean)|`h`、`f`、I3 的全称修正尾估计 `corr`，完整类型见下文|
|I5|[globalPrimeCount](lean/LegendreP2/Proofs/G03/Estimates.lean)|保留骨架的 `h`、`f`，证明直接使用 F8 的无条件计数定理|
|I6|[halfBoxEstimate](lean/LegendreP2/Proofs/G03/HalfBox.lean)|`h : endpointBudget 23 (21/100)`|
|I7（装配）|[derive](lean/LegendreP2/Proofs/G03/All.lean)|只有 `h : Dusart56`|

**完整 Lean 陈述。** 以下定理均交付在 `LegendreP2.Proofs.G03`。与骨架一样，A2 的 `logX` 指 `LegendreP2.Skeleton.logX`，I1–I7 的输入定义全部指 `LegendreInputs`。

```lean
theorem seam_bounds : logX 11789 < 75/4 ∧ 75/4 ≤ logX 11790

theorem finitePrimeChecks : FinitePrimeChecks

theorem endpointTiers (h : Dusart56) (f : FinitePrimeChecks) :
    endpointBudget 7 (5/2) ∧ endpointBudget 11 1 ∧ endpointBudget 23 (21/100)

theorem productCorrection (x : ℝ) (hx : 1 < x) :
    let q := Real.log (productNorm x) + (Hleft x - center x)
    0 ≤ q ∧ q ≤ 1 / (2 * (x-1))

theorem productEstimates (h : Dusart56) (f : FinitePrimeChecks)
    (corr : ∀ x : ℝ, 1 < x →
      0 ≤ Real.log (productNorm x) + (Hleft x - center x) ∧
      Real.log (productNorm x) + (Hleft x - center x) ≤ 1 / (2 * (x-1))) :
    productUpper ∧ productLower ∧
    (∀ x : ℝ, 1 < x → Real.exp (-|Hleft x - center x|) ≤ productNorm x) ∧
    dimension 463181 (100027/100000)

theorem globalPrimeCount (h : Dusart56) (f : FinitePrimeChecks) : countUpper

theorem halfBoxEstimate (h : endpointBudget 23 (21/100)) : halfBoxBound

theorem derive (h : Dusart56) : PrimeEstimates
```

**接缝与截点。** A2 用 F4 的两个有理对数盒检验相邻整数平方，严格证明左侧，右侧也先证严格不等式。F8 的闭前缀与 `Nat.primesLE` 定义相等。对严格前缀逐素数外延，用 `p < ⌈x⌉₊ ↔ (p : ℝ) < x` 消去严格取整，再用 `p ≤ ⌊x⌋₊` 对接 F8 的过滤。由此得到两个倒数和、欧拉积、M、归一化乘积和两版 Dusart 输入的对应关系。该证明覆盖所有实数及素数跳点。[Seam.lean](lean/LegendreP2/Proofs/G03/Seam.lean) · [Bridge.lean](lean/LegendreP2/Proofs/G03/Bridge.lean)

**I1 的 M 定标。** 取 `T = 2278383`。在 `x = T+1` 应用 F8 的乘积对数恒等式，得
`M = γ + log(V(T+1)) + primeH(T) − q(T+1)`。严格前缀到下一整数正好等于原整数的闭前缀，且 `0 ≤ q(T+1) ≤ 1/(2T)`。γ 的两条定义序列在 $2^{20}$ 项处给出界；将每个倒数乘 $2^{60}$ 向下取整，32 个分块的整数总和是 16648370709119440695，每项误差至多 1。合并 F8 在 T 的倒数和界与最后一个乘积格的上下界，得到 `261496/10^6 ≤ M ≤ 261626/10^6`。这个定标给 F8 的两个有限闭格覆盖提供所需的常数，尾端直接包含 T。[Gamma.lean](lean/LegendreP2/Proofs/G03/Gamma.lean) · [FiniteRecip.lean](lean/LegendreP2/Proofs/G03/FiniteRecip.lean)

**I1 的积与计数。** F8 维数扫描末行的 `past` 与 `dim350` 都包含 T。用 `past` 和 `exp γ` 上界得 `maxF`，再用 `dim350` 和 `463181 ≥ 350000` 得两端可变的严格比值。小端用 F8 的独立乘积证书，下界在 `x ≥ 1100` 处接七档误差与 `1−δ ≤ exp(−δ)`。有限计数上界为 F8 全域计数上界的限制。精确计数从 F8 的 `π(65536)=6542` 开始，用 `gcd(n,lcm(1,…,1510))=1` 分类后续整数，适用条件 `n ≤ 1510²` 覆盖 T。第一块到 69632 得 6906，此后 135 块接到 T，末块从 167127 增加 937。[FiniteProducts.lean](lean/LegendreP2/Proofs/G03/FiniteProducts.lean) · [ThresholdCount.lean](lean/LegendreP2/Proofs/G03/ThresholdCount.lean) · [ThresholdCountRows.lean](lean/LegendreP2/Proofs/G03/ThresholdCountRows.lean)

**I2–I5。** I2 把有限七档和十一档接到 Dusart 尾部，二十三档直接来自 F8；T 为合数，尾界也覆盖 T。I3 将骨架的 `q` 化为 F8 的欧拉修正尾，对全部 `x > 1` 使用整数列的望远镜上界。I4 由 I3 的下界得 `−|Hleft x − center x| ≤ log(productNorm x)`，取指数即得 `expLower`。乘积上下界和维数估计对接 F8，包含 `u < T ≤ v` 的混合区间。I5 使用 `π(⌊x⌋₊)`，包含整数素数处的跳跃。[ProductCorrection.lean](lean/LegendreP2/Proofs/G03/ProductCorrection.lean) · [Estimates.lean](lean/LegendreP2/Proofs/G03/Estimates.lean)

**I6。** 对 $e^b ≤ t ≤ U$ 的素数子集，把倒数和夹在严格前缀差中，再用两端各 $0.21/b^3$ 的费用及对数凹性，得到 `Σ(1/p) ≤ (log U − log t)/b + 0.42/b³`。按最小素数对有限集归纳，控制余项 `#S − t Σ(1/p)`。取 `t = U/2` 后与 `t Σ(1/p)` 的界相加，对数项相消，得到骨架要求的 `U/(2b) + 0.42U/b³`。集合差始终表示 `[U/2,U)`，下端素数计入，上端素数排除，允许 `b = 23`。[HalfBox.lean](lean/LegendreP2/Proofs/G03/HalfBox.lean)

**复现。** 在任务根目录运行以下命令。脚本依次构建每个模块，核对声明类型及公理，导出证明闭包并顺序交给两个独立内核。

```powershell
& 'D:\UGit\AI4S\.venv\Scripts\python.exe' -X utf8 -B verify_g03.py
```

本次从重启前的六份源文件续编，依次执行 `lake build LegendreP2.Proofs.G03.<模块名>`。按各模块最终成功调用的墙钟时间计，Bridge 65.36 秒、Seam 8.98 秒、HalfBox 48.86 秒、ProductCorrection 41.31 秒、Estimates 63.65 秒、ThresholdCount 23.80 秒、Gamma 89.81 秒、FiniteProducts 54.27 秒、FiniteRecip 50.14 秒、ThresholdCountRows 309.34 秒、Finite 54.31 秒、All 60.41 秒、Audit 53.57 秒，合计 923.79 秒。Seam 复用了已有的构建产物。原始记录保留了修复前的失败和后续成功重编。[构建耗时](build_times.log) · [汇总构建](build_All.log)

审计直接比较 Lean 环境中八对声明的类型表达式，八对全部相等。另对八个交付定理及 26 个公开辅助定理逐条运行 `#print axioms`，其中 `derive` 的输出为 `[propext, Classical.choice, Quot.sound]`。[审计源码](lean/LegendreP2/Proofs/G03/Audit.lean) · [编译审计输出](build_Audit.log)

`verify_g03.py --built` 从已编译的 G03 模块重跑审计，核查 34 个目标全数出现在导出流中。本次流长 298218552 字节，SHA-256 为 `5e6953068b9a69de7a1b05b228fdde4b073689124d929e9d7b35eb68dbf54eec`。两个独立内核读取这同一份文件，nanoda 的配置将额外公理设为硬错误。[原始公理输出](AXIOMS.txt) · [复验脚本](verify_g03.py) · [导出与核验记录](cross_g03.log)

## 3　证据等级

- **严格**　A2、I1–I6、I7 及声明类型核对均通过 Lean。有限算术由内核核准，I1 的七个字段均无外部前件。
- **严格**　`threshold_count_rows.py --check` 用独立埃氏筛重建 135 块，逐字核对表源文件，输出 `135 blocks, pi(2278383) = 168064`。[数据生成器](threshold_count_rows.py)
- **严格**　con-ron 对完整导出流返回 `accepted 48513 declarations (--verified)`，`--jobs=1`，退出码 0，耗时 2014.555 秒。[con-ron 原始日志](cross_g03_conron.log)
- **严格**　nanoda 返回 `Checked 50453 declarations with no errors`，退出码 0，耗时 534.018 秒。首次单线程调用在 15.557 秒后报告 Windows 主线程栈溢出。重试沿用 F8 的四工作线程配置，核对了同一证明流的 SHA-256，三项公理白名单及对额外公理的硬错误配置均保留。两个独立检查器先后运行，声明数按各自的输出口径记录。[首次日志](cross_g03_nanoda.log) · [通过日志](cross_g03_nanoda_retry.log)

## 4　未完成与风险

本组七条引理及 I7 的证明和多内核验收均已完成，未发现须修正的冻结陈述。交付范围内没有待补前件。总装可导入 `LegendreP2.Proofs.G03.All` 并调用 `LegendreP2.Proofs.G03.derive h`。[汇总入口](lean/LegendreP2/Proofs/G03/All.lean)

结论以 Dusart 5.6 为唯一外部输入，未使用 RH 或 GRH。原骨架文件按派工约定保留，项目主定理的替换接线及全项目验收由总装任务负责。
