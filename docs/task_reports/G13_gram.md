# G13　完整与受限 Selberg Gram 和

## 1. 结论

G2a `full_gram` 已按原签名证明。三条界同时对全部实数 `R ≥ 1` 成立。  
G2b `restricted_gram` 已按原签名证明，覆盖所有 `1 < C ≤ R`。  
两条声明逐字匹配骨架，没有附加假设参数。证明均未使用 Dusart56、RH 或 GRH。  
另证 `R ≤ C²` 时扣款为等式，且 `R ≤ 2C` 时每个禁用素数恰扣 `1/(p−1)`。

四个定理均通过默认 Lean 内核和独立内核 Nanoda 的证明闭包重放，使用的公理只有 `propext`、`Classical.choice`、`Quot.sound`。

## 2. 依据

**最终陈述。** 两条引理均在命名空间 `LegendreP2.Proofs.G13`，以下标识符使用 `LegendreP2.Skeleton` 的 `gram`、`gramSupport`。

```lean
theorem full_gram (R : ℝ) (h : 1 ≤ R) :
    let G := gram (gramSupport R R)
    Real.log R ≤ G ∧ G ≤ Real.log R + 1.48 ∧
      Real.log R + 1.332 - 12 * R ^ (-(1/3 : ℝ)) ≤ G

theorem restricted_gram (R C : ℝ) (hc : 1 < C) (hr : C ≤ R) :
    gram (gramSupport R R) -
      (∑ p ∈ (Finset.range ⌈R⌉₊).filter (fun p : ℕ => p.Prime ∧ C ≤ (p : ℝ)),
        gram (gramSupport (R/p) (R/p)) / (p-1 : ℝ)) ≤ gram (gramSupport R C)
```

G2a 的装配在 [FullGram.lean](lean/LegendreP2/Proofs/G13/FullGram.lean)，G2b 在 [G2b.lean](lean/LegendreP2/Proofs/G13/G2b.lean)。[Verify.lean](lean/LegendreP2/Proofs/G13/Verify.lean) 用两个 `type_of%` 检查实际定理可直接填入原字段。[verify.py](verify.py) 另作逐字符签名比对。

**G2a 的严格端点与对数下界。** 正整数条件是 `d < R`，因此在 `R = 1` 时支撑为空。令 `N = ⌈R⌉₊ − 1`，将从 1 到 N 的调和项按不同素因子构成的集合分组。对于固定的平方自由核 d，逐次移除一个素因子所得的纤维不等式将组内倒数和上界为 `1/φ(d)`。结合 `log(N+1) ≤ H_N` 即得第一式。[LogLower.lean](lean/LegendreP2/Proofs/G13/LogLower.lean)

**G2a 的截距与误差。** 令 `κ(p) = 1/(p(p−1))`。从严格截断调和和开始，加入一个新素数 p 后，旧质量函数 M 在 x 处增加 `κ(p)(M(x/p) − M(x/p²))`。素数筛到任意整数 `N ≥ R`，所得系数在平方自由整数上恰为 `1/φ(d)`，其余为零。逐次使用该递推，得到

\[
|G(R)-\log R-C_N|\le E_N R^{-1/3},\qquad
C_N=\gamma+\sum_{p\le N}\kappa(p)\log p,\quad
E_N=\frac3e\prod_{p\le N}\bigl(1+\kappa(p)(p^{1/3}+p^{2/3})\bigr).
\]

对每个 R 可取 `N = max 8000 ⌈R⌉₊`，因此有限中心足以给出骨架里的下截距。[G2a.lean](lean/LegendreP2/Proofs/G13/G2a.lean)

| 核验项 | 有理界或计价方式 | 证明文件 |
|---|---|---|
| Euler 常数 | 对 F8 已证的 `exp γ` 区间取有理对数包络，得 `0.57709 ≤ γ ≤ 0.57734` | [EulerGamma.lean](lean/LegendreP2/Proofs/G13/EulerGamma.lean) |
| 截至 8000 的素数对数和 | 在每个素数的对数区间乘以 κ，并在十亿分之一网格双侧取整。80 块合计给出区间 `[0.755241417, 0.755242570]` | [EulerCenterChecker.lean](lean/LegendreP2/Proofs/G13/EulerCenterChecker.lean) · [EulerCenter.lean](lean/LegendreP2/Proofs/G13/EulerCenter.lean) |
| 截至 8000 的绝对矩乘积 | 以含全部素数的 19 轮筛支撑放大正积，立方根向上包到 0.001，乘积逐项向上包到 0.000001，终值 8.046196 | [EulerProduct.lean](lean/LegendreP2/Proofs/G13/EulerProduct.lean) |
| 从 B 到任意有限上端的尾 | 对数和增量至多 `(log(B+1)+2)/B`，绝对矩乘积的增长因子至多 `exp(4/B^(1/3))`，后一式取 `B ≥ 8000` | [EulerTail.lean](lean/LegendreP2/Proofs/G13/EulerTail.lean) |

**G2a 的全域上界。** 对 `1 ≤ R ≤ 2048`，逐整数向上计入 `1/φ(d)`，对数增量用 `log 2 ≥ 0.693147` 和 `log n − log(n−1) ≥ 2/(2n−1)`（n ≥ 3）向下计入。检查器用十亿分之一为单位，2048 个端点分成 16 块，每步检查累计差不超过 1480000000。独立整数重算的最大累计差为 1479918831，出现在 n=7。对严格实数半径，在 `⌈R⌉₊−1` 处取已证前缀，再用对数单调性。[GramPrefix.lean](lean/LegendreP2/Proofs/G13/GramPrefix.lean) · [整数复算脚本](gram_prefix_data.py)

对更大半径，先使用调和误差 `2/x` 筛入 2、3、5，其绝对误差至多 `60/R`。对 `p>5`，在 `R/p` 处调用较小半径的上界，在 `R/p²` 处使用对数下界，从而把新增质量控制在 `κ(p)(log p+1.48)` 以内。逐素数累加后，所有 `κ(p)log p` 已计入中心。显式计算至 64，再用 `1/(n(n+1))=1/n−1/(n+1)` 盖尾，得到余下的 `∑κ(p) ≤ 0.07`。因此 `1.334 + 60/2048 + 1.48·0.07 < 1.48` 闭合对 `⌈R⌉₊` 的强归纳。[ShortPrefix.lean](lean/LegendreP2/Proofs/G13/ShortPrefix.lean)

**G2b 的扣款。** 对从完整支撑中排除的每个 d 选一个禁用素数 `C ≤ p < R`，写 `d = pm`。平方自由性给出 `p ∤ m`，以及 `1/φ(d) = (1/φ(m))/(p−1)`。乘积恢复 d，故所选表示不会在不同 d 之间碰撞。把表示扩充到所有平方自由的 `m < R/p` 只增加非负扣款。若 `C = R`，禁用素数集为空。若 `R ≤ C²`，则每个这样的 m 都小于 C，不含第二个禁用素数，表示与被扣项构成双射。在 `R ≤ 2C` 时严格不等号给 `m < 2`。两个加强结论均在 [G2b.lean](lean/LegendreP2/Proofs/G13/G2b.lean)。

```lean
theorem restricted_gram_exact (R C : ℝ) (hc : 1 < C) (hshort : R ≤ C^2) :
    gram (gramSupport R R) -
      (∑ p ∈ (Finset.range ⌈R⌉₊).filter (fun p : ℕ => p.Prime ∧ C ≤ (p : ℝ)),
        gram (gramSupport (R/p) (R/p)) / (p-1 : ℝ)) = gram (gramSupport R C)

theorem restricted_gram_twice (R C : ℝ) (hc : 1 < C) (hshort : R ≤ 2*C) :
    gram (gramSupport R R) -
      (∑ p ∈ (Finset.range ⌈R⌉₊).filter (fun p : ℕ => p.Prime ∧ C ≤ (p : ℝ)),
        1 / (p-1 : ℝ)) = gram (gramSupport R C)
```

**本地复现。** 在本任务目录的 PowerShell 中执行以下两行。第一行只做整数复算，第二行按依赖顺序一次构建一个 G13 模块，检查签名与公理，导出四个定理的证明闭包，再用两个内核读取同一个文件。

```powershell
& 'D:\UGit\AI4S\.venv\Scripts\python.exe' -X utf8 -B gram_prefix_data.py
& 'D:\UGit\AI4S\.venv\Scripts\python.exe' -X utf8 -B verify.py
```

复核使用固定工程的 Lean 4.35.0 和 Mathlib `56a00585…`。本轮有源码编译的实测包括 G2a 有限 Euler 筛 44.70 秒、对数下界 37.24 秒、对数矩检查器与数据合计 66.51 秒、绝对矩数据 32.07 秒、Euler 常数装配 40.11 秒、2048 项前缀 49.76 秒及其全域延拓 51.06 秒。最终 G2a 模块用时 42.23 秒，含两条精确式的 G2b 模块用时 43.86 秒。墙钟时间包含 Lake 开销，受共享机器负载影响。

`leanexport` 用时 39.61 秒。导出文件包含上述四个目标的证明体，共 265007522 字节，SHA-256 为 `e66d3e5a835b57c8beffbfa0ee1f17133bceabb0ee64ce65e920fd19914e5040`。`leanchecker --from-export` 用时 110.18 秒，返回 `Lean default kernel accepts the solution`。[证明闭包](proofs.ndjson) · [验证日志](verification.log)

Nanoda 单线程读取同一文件，配置将任何白名单外的公理视为硬错误，68.24 秒后退出码为 0。14 个本组 Lean 模块均已构建通过。[Nanoda 配置](nanoda.json) · [构建与重放原始日志](verification.log)

## 3. 证据等级

- **严格**。G2a、G2b 及两条精确扣款式均已通过 Lean 内核。Verify 模块验证了两个骨架字段的类型匹配，四条定理的实际公理闭包均为 `[propext, Classical.choice, Quot.sound]`。[原始公理输出](AXIOMS.txt)
- **严格**。从导出文件逐名找到了四个定理的证明体，Lean 默认内核和 Nanoda 均接受同一闭包。[验证日志](verification.log)
- **严格**。有理截距、绝对矩及有限前缀的每次取整均由 Lean 证明包络方向并核验数值。非形式依据见 [S1 SINGLETON (1)](../S1_greaves_explicit/SINGLETON.md) 与 [V10 独立审阅](../V10_review_skeleton/REPORT.md)。

## 4. 未完成与风险

G13 的两个派工引理均已完成，未发现需要修正的骨架陈述。整编时可直接把两个同名证明填入 `SelbergAPI.full`、`SelbergAPI.restricted`。依照 V10 的审阅，使用精确扣款时须在相应格证明半径条件，使用受限 Gram 作数值分母时须将该格的下界与实际预算对接。[V10 审阅“整体缺口”](../V10_review_skeleton/REPORT.md)
