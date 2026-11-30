# G17 · Vaaler 逐点误差界（B1）

## 1. 结论

B1 的目标陈述为 `theorem vaalerBound : VaalerBound`，其中 `VaalerBound` 就是骨架中的定义。
证明直接使用 F5 已形式化的权函数界和逐点误差界，没有附加假设参数。
误差界对每个 `K ≥ 1` 和每个实数 `t` 成立，整数跳点也包含在内。

## 2. 依据

**完整 Lean 陈述**（定理名与类型和 [Oscillation.lean](lean/LegendreP2/Skeleton/Oscillation.lean) 中的 B1 逐字一致）。交付文件为 [B1.lean](lean/LegendreP2/Proofs/G17/B1.lean)。

```lean
namespace LegendreP2.Proofs.G17
open Skeleton

theorem vaalerBound : VaalerBound

end LegendreP2.Proofs.G17
```

**接口换算。** 记 $N=K+1$、$e(x)=\exp(2\pi i x)$。F5 与骨架对锯齿函数都使用 `Int.fract t - 1/2`。两份权函数定义只交换了加法的次序，故 F5 的 `Vaaler.weight_bounds` 直接给出 $0<z<1$ 时的 $0\le W(z)\le1$。将 `j ∈ Finset.range K` 换成 `k = j+1 ∈ Finset.Icc 1 K`，恰好覆盖每个正频一次。[Frequencies.lean](lean/LegendreP2/Proofs/G17/Frequencies.lean)

对 $1\le k\le K$，有 $a_{-k}=-a_k$ 且 $a_k=-W(k/N)/(2\pi i k)$。两项之和为

$$
a_k\bigl(e(kt)-e(-kt)\bigr)
= -\frac{W(k/N)}{\pi k}\sin(2\pi kt).
$$

Fejér 核的同一对频率之和为 $2(1-k/N)\cos(2\pi kt)$，另有零频常数项 $1$。将这两个恒等式代入 `Vaaler.pointwise_bound`，使用实数嵌入复数后的范数等于绝对值，即得骨架要求的右端 `fejerPoly K t / (2*(K+1 : ℝ))`。[Sine.lean](lean/LegendreP2/Proofs/G17/Sine.lean) · [B1.lean](lean/LegendreP2/Proofs/G17/B1.lean)

**端点核对。** 在整数 $m$ 处，锯齿函数取 $-1/2$，正弦和为零，Fejér 核取 $N$，两边均为 $1/2$。F5 也单独证明了 `Vaaler.pointwise_integer_eq`。最小允许阶数 $K=1$ 在 $t=0$ 时给出这个等号，在 $t=1/2$ 时锯齿、正弦和与核均为零。[F5 的逐点定理](lean/LegendreP2/Vaaler/Main.lean) · [R4 非形式证明](../R4_vaaler_sources/VAALER_PROOF.md)

## 3. 证据等级

## 4. 未完成与风险

骨架 B1 的陈述无需修正。下游 B5a（`originalHard_bound`）和 B5b（`hardFourier_bound`）所需的参数类型均为同一个 `Skeleton.VaalerBound`，可以直接传入本任务的 `vaalerBound`。
