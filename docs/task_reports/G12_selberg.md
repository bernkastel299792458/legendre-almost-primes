# G12 · Selberg 最优平方权与单素数标记

## 1. 结论

G1 `optimal_square` 给出 Selberg 系数的归一化、单位绝对值界、平方型的精确值以及与所有满足 `f 1 = 0` 的扰动的正交性。  
G3 `joint_singleton` 给出固定外素数的点态上界，保留支撑内外所有标记的剩余正部。  
两条定理均采用骨架原陈述，只用原陈述中已有的参数和条件。没有使用 Dusart56、RH 或 GRH。

## 2. 依据

**G1 | 最优平方权。** 以下是 [OptimalSquare.lean](lean/LegendreP2/Proofs/G12/OptimalSquare.lean) 中的完整陈述。命名空间为 `LegendreP2.Proofs.G12`，以下两个陈述中的筛法定义均来自 `LegendreP2.Skeleton`。

```lean
theorem optimal_square (S : Finset ℕ) (hS : divClosed S) :
    selbergCoeff S 1 = 1 ∧ (∀ d ∈ S, |selbergCoeff S d| ≤ 1) ∧
    gramForm S (selbergCoeff S) (selbergCoeff S) = 1/gram S ∧
    (∀ f : ℕ → ℝ, f 1 = 0 → gramForm S (selbergCoeff S) f = 0)
```

`divClosed S` 包含 `1 ∈ S`，并要求支撑由平方自由正整数组成且对取因子封闭。骨架的 `gram` 和 F6 的 `gram` 分别写成逆元和倒数，系数求和项仅在分母与乘积的结合顺序上不同。将两种定义对齐后，用 F6 的 `weight_one`、`abs_weight_le_one`、`quadratic_eq` 得到前三项。对第四项，记双线性型为 (B)，(Q(f)=B(f,f))。由最小公倍数的对称性，(B) 对称。若 (f(1)=0)，则对任意实数 (t)，权 (lambda+tf) 仍然归一化。F6 的 `quadratic_min` 给出

\[
0\le Q(\lambda+tf)-Q(\lambda)=2t B(\lambda,f)+t^2Q(f).
\]

右端在 (t=0) 取零，故一次项系数为零。小支撑 (S=\{1,2\}) 的手算检验给出 (lambda_1=1, \lambda_2=-1, G=2)，代入亦得 (Q(\lambda)=1/2)。[F6 报告](../F6_selberg_square/REPORT.md) · [V3 审核 §3](../V3_review_lowest/R3_AUDIT.md)

**G3 | 单素数标记。** 以下是 [JointSingleton.lean](lean/LegendreP2/Proofs/G12/JointSingleton.lean) 中的完整陈述。

```lean
theorem joint_singleton (k : Greaves) (hk : k.Valid) (q b : ℕ) (hb : 0 < b)
    (hq : q.Prime ∧ k.z ≤ q ∧ (q : ℝ) < k.y)
    (R C K : ℝ) (hr : 1 < R) (hc : 0 < C ∧ C ≤ k.cut q)
    (hK : k.W - k.w q ≤ K) :
    let S := gramSupport R C
    let w := selbergCoeff S
    markCharge k q b ≤ K * (divisorPoly S w b)^2 +
      ∑ p ∈ primeBand b k.z (k.cut q),
        max 0 (k.w p - K * (1 + (if p ∈ S then w p else 0))^2) * siftIndicator (b/p) q
```

令 (m=k.\mathrm{cut}(q))。由 (z\le q) 得 (C\le m\le q)，由 (w(q)\le W) 得 (K\ge0)。条件 (R>1) 保证支撑含 1。若 (b) 的素因子全都至少为 (m)，其支撑约数只有 1，平方项直接支付 (W-w(q))。若存在标记 (p\mid b)、(z\le p<m) 且 (b/p) 无小于 (q) 的素因子，则 (p) 是唯一可能的标记，粗筛指示为零。每个支撑约数 (d\mid b) 的素因子都小于 (C)，故 (d) 与 (b/p) 互素，由 (d\mid p(b/p)) 得 (d\mid p)。多项式于是等于 (1+\lambda_p)（(p\in S)）或 1（(p\notin S)），差额由对应的正部支付。两种事件都不发生时，左端为零。[支撑与约数和证明](lean/LegendreP2/Proofs/G12/Support.lean) · [S1《WEIGHTS》§4](../S1_greaves_explicit/WEIGHTS.md) · [S5《ASSEMBLY》§§1–2](../S5_greaves_end_to_end/ASSEMBLY.md)

端点检验中，(b=1) 时粗筛指示为 1，标记和为空。若 (p^2\mid b) 且 (p<m)，则 (p\mid b/p) 且 (p<q)，对应的标记指示为零。若 (p=C) 或 (p=R)，严格支撑截断会排除 (p)，此时若标记指示为 1，平方仍为 1。[骨架原文](lean/LegendreP2/Skeleton/SieveSquare.lean)

## 3. 证据等级

## 4. 未完成与风险
