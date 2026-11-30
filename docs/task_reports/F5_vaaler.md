# F5 · Vaaler 锯齿逼近（B1）

## 1. 结论

对每个 `K ≥ 1`，系数界 `norm_coeff_le` 与全实数逐点误差界 `pointwise_bound` 均已在 Lean 4 + Mathlib 中无条件证明。

每个整数点的误差恰为 `1/2`，等号见 `pointwise_integer_eq`。

三角多项式为实值，Fejér 核为实值非负，其平方模表示已证明。

## 2. 依据

陈述和记号定义在 [Basic.lean](lean/LegendreP2/Vaaler/Basic.lean)。`K : ℕ`，`N = (K : ℝ) + 1`。每个 `j ∈ Finset.range K` 对应两项 `k = ±(j+1)`，Fejér 核另有常数项 1。因而求和各覆盖题定的频率一次。`saw t = Int.fract t - 1/2`，其中 Mathlib 的 `Int.fract t` 为 `t - ↑⌊t⌋`。定理左侧使用复数范数，核的右侧取实部。`hk` 和 `hK` 正是系数的非零频率范围。

**证明。**

1. 在 `0 < s ≤ 1/2` 上用 `Real.le_tan`、正弦和余弦的符号得到 `0 ≤ πs cot(πs) ≤ 1`，在右端单独用 `cos(π/2)=0`。由 `weight (1-s) = 1-weight s` 得整个开区间上 `0 ≤ weight s ≤ 1`，再取复范数得到系数界。[Coefficients.lean](lean/LegendreP2/Vaaler/Coefficients.lean)
2. 正负频率的系数互为共轭，配对后 `poly` 为实值奇函数。把有限几何和乘以其共轭，同频差项合并得到核的平方模公式。几何和在内部网格点消失，非负核在那里取局部极小值且导数为零。[Symmetry.lean](lean/LegendreP2/Vaaler/Symmetry.lean) · [Fejer.lean](lean/LegendreP2/Vaaler/Fejer.lean)
3. 将 `k` 与 `k-N` 在网格上的相位合并。其导数系数之和为 `-1`，其函数值系数之和乘以 `e(k/N)-1` 为 `-(e(k/N)+1)/(2N)`。两个恒等式配合有限几何和分别给出内部网格上的导数 `1` 和数值 `j/N-1/2`。[Aliasing.lean](lean/LegendreP2/Vaaler/Aliasing.lean) · [Grid.lean](lean/LegendreP2/Vaaler/Grid.lean)
4. 令 `g(t) = t-1/2-P(t)+F_K(t)/(2N)`。其导数的常数项为 1，乘以 `e(t)^K` 后成为关于 `e(t)` 的次数至多 `2K` 的多项式，次数 `K` 的系数为 1。在开区间 `(0,1)` 上相位单射，多项式根的重数计数给出最多 `2K` 个不同临界点。达到上界时每个根的重数均为 1，通过链式法则得到对应的二阶导数非零。[ZeroCount.lean](lean/LegendreP2/Vaaler/ZeroCount.lean)
5. 内部 `K` 个网格点均为驻点。对包含左端点的 `K+1` 个零点逐段应用 Rolle 定理得到另外 `K` 个临界点。若再有零点，此计数会超出上界。每个内部零点的二阶导数非零，故其邻域中符号固定。由连通性及 `g(1)>0` 得闭区间上 `g ≥ 0`。在 `1-t` 处使用同一个下界，并用奇偶性、周期性和小数部分得到上下两界。整数点用 `P(m)=0`、`F_K(m)=N` 直接算出等号。[Rolle.lean](lean/LegendreP2/Vaaler/Rolle.lean) · [Envelope.lean](lean/LegendreP2/Vaaler/Envelope.lean) · [Main.lean](lean/LegendreP2/Vaaler/Main.lean)

上述证明采用 [R4 的逐点证明](../R4_vaaler_sources/VAALER_PROOF.md) 与 [R1 的网格并频及反射论证](../R1_review_repair/audit_lemma_b.md)。有限差分给出插值函数值，未使用无限级数或数值抽查。

**完整 Lean 陈述。** 下列声明均在 `namespace LegendreP2.Vaaler` 中。

[Coefficients.lean](lean/LegendreP2/Vaaler/Coefficients.lean)

```lean
theorem norm_coeff_le (K : ℕ) (k : ℤ) (hk : 1 ≤ |(k : ℝ)|) (hK : |(k : ℝ)| ≤ (K : ℝ)) :
    ‖coeff K k‖ ≤ 1 / (2 * Real.pi * |(k : ℝ)|)
```

[Main.lean](lean/LegendreP2/Vaaler/Main.lean)

```lean
theorem pointwise_bound (K : ℕ) (_hK : 1 ≤ K) (t : ℝ) :
    ‖(saw t : ℂ) - poly K t‖ ≤ (fejer K t).re / (2 * ((K:ℝ)+1))

theorem pointwise_integer_eq (K : ℕ) (m : ℤ) :
    ‖(saw (m:ℝ) : ℂ) - poly K (m:ℝ)‖ = (fejer K (m:ℝ)).re / (2 * ((K:ℝ)+1))
```

[Fejer.lean](lean/LegendreP2/Vaaler/Fejer.lean)

```lean
theorem fejer_eq_norm_sq (K : ℕ) (t : ℝ) :
    fejer K t = ((‖geom (K+1) t‖ ^ 2 / ((K:ℝ)+1) : ℝ) : ℂ)

theorem fejer_real (K : ℕ) (t : ℝ) : ((fejer K t).re : ℂ) = fejer K t

theorem fejer_nonneg (K : ℕ) (t : ℝ) : 0 ≤ (fejer K t).re
```

[Symmetry.lean](lean/LegendreP2/Vaaler/Symmetry.lean)

```lean
theorem poly_real (K : ℕ) (t : ℝ) : ((poly K t).re : ℂ) = poly K t
```

**构建与复核。** 工具链为 Lean `v4.35.0`，Mathlib 固定于 `56a005855ea17e0b0958f73ec801ae140b0a1679`。在本任务的 `lean` 目录执行下列命令。

~~~powershell
& "$env:USERPROFILE/.elan/bin/lake.exe" build LegendreP2.Vaaler.Main
~~~

构建完成，退出码 0，Lake 显示 `3268/3268`。依赖模块已分别编译时，最终命令的墙钟耗时为 119.99 秒。Lake 记录的成功模块编译时间为 Basic 32 秒、Coefficients 71 秒、Symmetry 98 秒、Fejer 61 秒、Aliasing 35 秒、Grid 204 秒、CriticalBound 55 秒、Rolle 97 秒、ZeroCount 90 秒、Envelope 79 秒、Main 62 秒。各模块并行开发、分别编译，以上耗时不宜相加。 `Main` 的传递导入覆盖本任务全部 11 个 Lean 文件。

在 `lean` 目录通过标准输入读取七个定理的公理输出。命令中 `$OutputEncoding` 设为 UTF-8。

~~~powershell
@'
import LegendreP2.Vaaler.Main
#print axioms LegendreP2.Vaaler.norm_coeff_le
#print axioms LegendreP2.Vaaler.pointwise_bound
#print axioms LegendreP2.Vaaler.pointwise_integer_eq
#print axioms LegendreP2.Vaaler.fejer_eq_norm_sq
#print axioms LegendreP2.Vaaler.fejer_nonneg
#print axioms LegendreP2.Vaaler.fejer_real
#print axioms LegendreP2.Vaaler.poly_real
'@ | & "$env:USERPROFILE/.elan/bin/lake.exe" env lean --stdin
~~~

本次公理检查用时 130.96 秒。原始输出见 [AXIOMS.txt](AXIOMS.txt)。在任务目录用项目指定的 Python 复核同七个定理的证明依赖闭包。

~~~powershell
& 'D:\UGit\AI4S\.venv\Scripts\python.exe' -X utf8 replay.py Main pointwise_bound pointwise_integer_eq norm_coeff_le poly_real fejer_real fejer_nonneg fejer_eq_norm_sq
~~~

`leanexport` 用时 102.03 秒，导出 167,363,863 字节。Nanoda 用时 25.36 秒，输出 `Checked 30403 declarations with no errors`，七个指定名称均已由检查器打印。两个进程的退出码均为 0。[重放脚本](replay.py) · [原始重放日志](replay-Main.log)

## 3. 证据等级

- **严格**。系数界、所有实数处的逐点界、整数处等号，以及 Fejér 核平方模公式、实值性、非负性与多项式实值性均经 Lean 内核检查和 Nanoda 独立复核。
- **严格**。七个声明的公理依赖均限于 `propext`、`Classical.choice`、`Quot.sound`。本节点没有 RH、GRH、Dusart 或其他数论输入。

## 4. 未完成与风险

B1 的两个目标定理及所列辅助结论均已完成，待传递的辅助假设清单为空。此处的交付范围为蓝图节点 B1。
