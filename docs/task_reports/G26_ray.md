# G26 · S5 射线引理 T2c

## 1. 结论

T2c 给出整个闭射线上的上界：若 `k ≤ d * L₀`，则对每个 `L ≥ L₀ > 0`，费用 `C * L^k * exp (-d*L)` 至多为其在左端的值。  
证明保留了骨架的完整签名，只用 Mathlib，无新增假设参数，无需 Dusart56、RH 或 GRH。  
S5 末行取 `L₀ = 950`。取等的阈值 `k = d * L₀`、左端点 `L = L₀` 和零幂隙 `d = 0` 均在证明范围内。

## 2. 依据

文件为 [TailPower.lean](lean/LegendreP2/Proofs/G26/TailPower.lean)，命名空间为 `LegendreP2.Proofs.G26`。完整 Lean 陈述如下。

```lean
theorem tail_power (C d L₀ L : ℝ) (k : ℕ) (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hL : 0 < L₀) (ht : L₀ ≤ L) (hgap : (k : ℝ) ≤ d * L₀) :
    C * L^k * Real.exp (-d*L) ≤ C * L₀^k * Real.exp (-d*L₀)
```

令 \(u=(L-L₀)/L₀\ge0\)。由 \(1+u\le e^u\) 得 \(L\le L₀ e^u\)，而阈值条件给出 \(ku\le dL₀u=d(L-L₀)\)。取自然数次幂，乘上非负因子并合并指数，即得

\[
C L^k e^{-dL}\le C L₀^k e^{ku-dL}\le C L₀^k e^{-dL₀}.
\]

这也给出通常的两点单调性：若 \(L₀\le s\le t\)，则 \(k\le dL₀\le ds\)，可把同一定理应用于起点 \(s\) 和终点 \(t\)。当 \(L=L₀\) 时两边相等；当 \(d=0\) 时前件强制 \(k=0\)，两边都等于 \(C\)。

对照 S5 装配 §4 和 V5 的半直线审计，零幂隙时另带的 \(1/L\) 因子满足 \(1/L\le1/L₀\)。受限平方分母若满足 \(G\ge g\ell+b\)、\(\ell=\tau L>0\)、\(g>0\) 且 \(b\ge0\)，则整条射线上 \(G/\ell\ge g\)。因此末段可以舍去正截距；把左端较大的 \(g+b/\ell₀\) 当作全段下界则缺少依据。这两处是应用 T2c 时另外使用的初等比较。[S5 装配](../S5_greaves_end_to_end/ASSEMBLY.md) · [V5 审计](../V5_review_greaves/CERTIFICATE_AUDIT.md)

## 3. 证据等级

## 4. 未完成与风险

本任务的交付边界是 T2c。各个 S5 费用的具体指数是否满足 `hgap`，以及相应的分母下界，属于使用 `TailControl` 的下游价格引理与外层登记引理。
