# F3　Greaves 修正权的点态归约

## 1. 结论

对每个满足严格端点 `m < D^g` 的过筛正整数，W1 给出 $H_{\rm corr}(m)\le W\mathbf1_{\Omega(m)\le 2}$，其中 $W>0$。Ω 按重数计。
原始双素数对权与扣项展开逐点相等，包括预筛失败的整数。
W2 给出两次 Buchstab 展开的精确对角差，W4 给出每个外标记的联合平方上界。
A1 从非负窗权的正加权和推出原开平方窗内的见证。它仅要求端点覆盖该窗权的整数支撑。
在 V7 的冻结参数下，`1000000000009` 过筛且有三个素因子，却取得严格正的修正权。改用 $10^{-6}$ 的裕量后，同一整数满足端点及 W1。
11 个 Lean 模块通过构建，32 条公开定理及其依赖通过独立内核 nanoda 的重放。

## 2. 依据

|节点|陈述与原文的对应|
|---|---|
|权|取 S5《ASSEMBLY》§1 的三重取小。以 S1《WEIGHTS》(3) 定义原权，严格筛端为 `max z (min q (sqrt (D/q)))`，以商的不同素因子枚举标记。预筛幸存且含中段坏平方时，扣最小素因子的权，见 S1 §3 式 (6a) 之前的证明。|
|W1|对合格参数、正整数、严格端点 `(m : ℝ) < D ^ g` 及预筛，`Hcorr m ≤ W * (if ArithmeticFunction.cardFactors m ≤ 2 then 1 else 0)`，且 `0 < W`。对应 S1 §3、S5 §1、V5 项 1。|
|W2|对正整数及 `u ≤ v`，`I m u = I m v + ∑ p ∈ factorsBetween m u v, I (m/p) p`。在根及一素数商各用一次，`Hcorr m = Hstar m + diagonal m`，故 `Hstar m ≤ Hcorr m`。对应 S1 (4a)，平方对角使用 `I (m/p²) p`，允许再含 p。|
|W4|对一个固定标记 q 的商 v，至多一枚较小的标记 p 能令 `I (v/p) q = 1`，它和 `I v (cut q) = 1` 互斥。对 λ₁=1 且非零系数只支撑在筛限内素数组成的约数上的平方权，证明单标记加正部剩余的联合上界。对应 S1 §4 的 T_q 不等式。|
|A1|非负有限支撑窗权的正整数支撑在两平方严格之间，且在支撑上满足端点。若 `∑ w(m) Hstar(m) > 0`，则原开窗内有 Ω≤2 的整数。对应蓝图 §2 A1 和 V7《window_notes》的整数支撑推论。|
|数值检查|V7 的三素数乘积，分别检查原端点失败、修正端点成立时的点态结论。|

[S1 权定义与证明](../S1_greaves_explicit/WEIGHTS.md) · [S5 装配 §1](../S5_greaves_end_to_end/ASSEMBLY.md) · [V5 逐项审阅](../V5_review_greaves/REPORT.md) · [V7 窗口反例](../V7_review_S8/window_notes.md) · [V8 点态及端点复审](../V8_review_S9/REPORT.md) · [L0 蓝图 §2](../L0_lean_blueprint/BLUEPRINT.md)

**定义与假设。** 对 `P : Params`，写 $y=D^U, W=U-V, t_p=\log p/\log D$。`factorsBetween m u v` 在 Mathlib 的 `m.primeFactors` 中选 $u\le p<v$，每枚素数只标记一次。`Rough m u` 要求每枚素因子都至少为 $u$，故 $I(1,u)=1$。$w(p)=\min(t_p-V,9(U-1/3)t_p^2,W)$ 是实际在标记区查询的分支。大因子的次数取自 `Nat.factorization`。`Params.Admissible` 的全部字段为

$$
 1<D,\quad 0<V<U,\quad 1/3<U,\quad g=2U+V,\quad 2V+U=1,
 \quad D^V\le z\le Z\le y,\quad Z^3<D.
$$

S5 取 $z=D^{a_0},\ Z=D^b, V<a_0<b<1/3$。这里让两个实筛限直接作参数，亦允许无标记的空区间。上述假设都可从 S5 的参数条件推出。指数和端点在 Lean 中都使用实数幂，平方整除条件使用自然数幂。

令 $J(v,u,b)=\{p\mid v : p\text{ 素},~u\le p<b\}$，$s_q=\max(z,\min(q,\sqrt{D/q}))$，$C_q=W-w(q)$。`Defs.lean` 中实际用的扣项和权是

$$
 T_q(v)=C_q I(v,s_q)+\sum_{p\in J(v,z,s_q)} w(p)I(v/p,q),\qquad
 H(m)=W I(m,z)-\sum_{q\in J(m,z,y)}T_q(m/q).
$$

坏事件是存在 $p\in J(m,z,y)$ 使 $p^2\mid m$。细修正 `Hcorr` 从 $H$ 中扣 $w(\operatorname{minFac}(m))$，粗修正 `Hcoarse` 扣 $W$，两者都仅在过筛的坏事件中扣一次。账本权 `Hstar` 与细修正使用同一笔坏平方扣款。原有序素数对定义 `Hraw` 中严格测试 $p<q,~p^2q<D$。每个商只除掉一个素因子。

**W1 的三个分支。** 在坏事件上，最小素因子 $p\in J(m,z,y)$ 的单标记扣款一定发生，因此 $H\le W-C_p=w(p)$。在没有坏平方且所有单标记扣款都发生时，中段因子的重数为一，而 $r\ge y$ 时 $U-t_r\le0$。对数质量恒等式给出

$$
 \sum_{q\in J(m,z,y)} C_q\ge \sum_{r\mid m,\ r\ {\rm prime}} v_r(m)(U-t_r)
 = U\Omega(m)-\log_D m .
$$

结合严格端点和 $W+g=3U$ 即得所需符号。若某个单标记扣款缺失，则有合格对。取 $p=\operatorname{minFac}(m),\ q=\operatorname{minFac}(m/p)$，二者也合格，无中段坏平方保证 $p<q$。直接在式 (3) 找到两笔不同的扣款 $C_p,w(p)$，合计 $W$。这与 S1 §3 补齐再删去所有不合格对的证明得到同一上界。对 Ω≤2，只用全部扣项非负。

**W2、W4 与 A1。** Buchstab 的差恰由最小素因子的一项给出。因 $I(\cdot,p)$ 只筛严格小于 $p$ 的素数，连续分配两次时 $p=q$ 的项是 $w(p)I(m/p^2,p)$，仅要求 $p^2\mid m$。删去非负对角后，余下外部仍逐 $q\ge Z$ 支付全部 $T_q$。W4 在过筛商上把约数系数和化为 1，在唯一小标记事件上化为 $1+\lambda_p$。此时其余非零支撑约数只能是 1 或 $p$，即使原整数有平方因子亦然。因此补付的正部为 $[w(p)-K(1+\lambda_p)^2]_+$。W4 只用 $\lambda_1=1$ 及非零系数的约数仅含小于 $c\le s_q$ 的素因子，涵盖文稿的平方自由、半径截断系数。A1 对有限支撑函数 `w : ℕ →₀ ℝ` 求和。若支撑内所有整数的 Ω 都大于 2，则每项 $w(m)H_*(m)\le0$，与正和矛盾。

**数值证据。** V7 用 $x=10^{12},\tau=103/200,\ D=x^\tau,\ a_0=17/250,\ b=49/250,\ g=(1+\epsilon)/\tau$，每次用同一个 $g$ 重算 $U,V,W$。Lean 证明 $m=29\cdot66413\cdot519217$ 且三枚因子均为素数。两组参数下，这三枚因子均在标记区且位于权的线性分支，权恰为 $\log_D(m)-g$。端点符号由 $1-1/t\le\log t\le t-1$ 与有理运算严格判定。另在 $D=16,z=2,U=3/4,Z=9/4$ 上得到 $H_{\rm corr}(2)=1/8, H_{\rm corr}(8)=0,\ \Omega(8)=3, \mathrm{diagonal}(8)=1/8$。最后两式也检验 $2^3\mid8$ 时商中保留的 2。

**完整 Lean 陈述。** 以下按文件列出所有公开定理的签名。省略证明体，命名空间均以 `LegendreP2.Greaves` 为根。每个参数条件都在签名或上列结构字段中给出。W1、W2、W4、A1 的证明均由本项目文件与 Mathlib 给出。V7 与三个小例子均为无假设的闭命题。

[Defs.lean](lean/LegendreP2/Greaves/Defs.lean)

```lean
theorem Params.W_pos (P : Params) (h : P.Admissible) : 0 < P.W

theorem Params.w_le_W (P : Params) (p : ℕ) : P.w p ≤ P.W

theorem Params.w_le_linear (P : Params) (p : ℕ) : P.w p ≤ P.t p - P.V

theorem Params.C_nonneg (P : Params) (p : ℕ) : 0 ≤ P.C p

theorem Params.w_nonneg (P : Params) (h : P.Admissible) {p : ℕ} (hp : P.z ≤ p) : 0 ≤ P.w p

theorem Params.cut_le (P : Params) {q : ℕ} (hz : P.z ≤ q) : P.cut q ≤ q

theorem Params.lt_cut_iff (P : Params) (_h : P.Admissible) {p q : ℕ} (hp : P.z ≤ p) (hq : 0 < q) :
    (p : ℝ) < P.cut q ↔ p < q ∧ (p : ℝ)^2*q < P.D

theorem Params.cut_eq_of_lt_Z (P : Params) (h : P.Admissible) {q : ℕ} (hz : P.z ≤ q) (hq : (q : ℝ) < P.Z) :
    P.cut q = q
```

[FactorMass.lean](lean/LegendreP2/Greaves/FactorMass.lean)

```lean
theorem factor_mass (m : ℕ) (D U : ℝ) :
    ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * (U - Real.log p / Real.log D) =
      (ArithmeticFunction.cardFactors m : ℝ) * U - Real.log m / Real.log D

theorem first_two_factors {m a b : ℕ} (ha : a ∈ m.primeFactors)
    (hb : b ∈ m.primeFactors) (hab : a < b) :
    m.minFac ∈ m.primeFactors ∧
    (m / m.minFac).minFac ∈ (m / m.minFac).primeFactors ∧
    m.minFac ≤ a ∧ (m / m.minFac).minFac ≤ b
```

[Pointwise.lean](lean/LegendreP2/Greaves/Pointwise.lean)

```lean
theorem charge_nonneg (P : Params) (h : P.Admissible) (v q : ℕ) : 0 ≤ P.charge v q

theorem hcorr_nonpos_of_not_rough (P : Params) (h : P.Admissible) {m : ℕ}
    (hs : ¬ Rough m P.z) : P.Hcorr m ≤ 0

theorem hcorr_le (P : Params) (h : P.Admissible) {m : ℕ} (hm : 0 < m)
    (hend : (m : ℝ) < P.D ^ P.g) (hs : Rough m P.z) :
    P.Hcorr m ≤ P.W * (if ArithmeticFunction.cardFactors m ≤ 2 then 1 else 0)
```

[Coarse.lean](lean/LegendreP2/Greaves/Coarse.lean)

```lean
theorem hcoarse_le_hcorr (P : Params) (m : ℕ) : P.Hcoarse m ≤ P.Hcorr m

theorem hcoarse_le (P : Params) (h : P.Admissible) {m : ℕ} (hm : 0 < m)
    (hend : (m : ℝ) < P.D ^ P.g) (hs : Rough m P.z) :
    P.Hcoarse m ≤ P.W * (if ArithmeticFunction.cardFactors m ≤ 2 then 1 else 0)
```

[Buchstab.lean](lean/LegendreP2/Greaves/Buchstab.lean)

```lean
theorem buchstab {m : ℕ} (hm : 0 < m) {u v : ℝ} (huv : u ≤ v) :
    I m u = I m v + ∑ p ∈ factorsBetween m u v, I (m / p) p

theorem buchstab_twice (P : Params) (h : P.Admissible) {m : ℕ} (hm : 0 < m) :
    P.Hcorr m = P.Hstar m + P.diagonal m

theorem hstar_le_hcorr (P : Params) (h : P.Admissible) {m : ℕ} (hm : 0 < m) :
    P.Hstar m ≤ P.Hcorr m
```

[Expansion.lean](lean/LegendreP2/Greaves/Expansion.lean)

```lean
theorem raw_eq_debits (P : Params) (h : P.Admissible) {m : ℕ} (hm : 0 < m) :
    P.Hraw m = P.H m
```

[Singleton.lean](lean/LegendreP2/Greaves/Singleton.lean)

```lean
theorem mark_exclusive (P : Params) {v q p : ℕ}
    (hp : p ∈ factorsBetween v P.z (P.cut q)) : ¬ Rough v (P.cut q)

theorem mark_unique (P : Params) {v q p r : ℕ} (hz : P.z ≤ q)
    (hp : p ∈ factorsBetween v P.z (P.cut q))
    (hr : r ∈ factorsBetween v P.z (P.cut q)) (hs : Rough (v/p) q) : p = r

theorem charge_le_square (P : Params) (v q : ℕ) (hv : 0 < v) (hz : P.z ≤ q)
    (K : ℝ) (hK : P.C q ≤ K) (c : ℝ) (hc : c ≤ P.cut q) (l : ℕ → ℝ) (h1 : l 1 = 1)
    (hl : ∀ d, l d ≠ 0 → ∀ r ∈ d.primeFactors, (r : ℝ) < c) :
    P.charge v q ≤ K * (∑ d ∈ v.divisors, l d)^2 +
      ∑ p ∈ factorsBetween v P.z (P.cut q), max 0 (P.w p - K * (1 + l p)^2) * I (v/p) q
```

[Window.lean](lean/LegendreP2/Greaves/Window.lean)

```lean
theorem hstar_le (P : Params) (h : P.Admissible) {m : ℕ} (hm : 0 < m)
    (hend : (m : ℝ) < P.D ^ P.g) :
    P.Hstar m ≤ P.W * (if ArithmeticFunction.cardFactors m ≤ 2 then 1 else 0)

theorem exists_in_window (P : Params) (h : P.Admissible) (n : ℕ) (w : ℕ →₀ ℝ)
    (hnonneg : ∀ m, 0 ≤ w m)
    (hsupport : ∀ m ∈ w.support, n^2 < m ∧ m < (n+1)^2)
    (hend : ∀ m ∈ w.support, (m : ℝ) < P.D ^ P.g)
    (hpos : 0 < ∑ m ∈ w.support, w m * P.Hstar m) :
    ∃ a : ℕ, n^2 < a ∧ a < (n+1)^2 ∧ ArithmeticFunction.cardFactors a ≤ 2
```

[Examples.lean](lean/LegendreP2/Greaves/Examples.lean)

```lean
theorem V7.omega_m : ArithmeticFunction.cardFactors V7.m = 3

theorem V7.frozen_endpoint : V7.level ^ V7.exponent V7.frozen < (V7.m : ℝ)

theorem V7.adjusted_endpoint : (V7.m : ℝ) < V7.level ^ V7.exponent V7.adjusted

theorem V7.frozen_counterexample :
    let P := V7.params V7.frozen
    P.Admissible ∧ Rough V7.m P.z ∧ P.D ^ P.g < (V7.m : ℝ) ∧
    ArithmeticFunction.cardFactors V7.m = 3 ∧
    P.W * (if ArithmeticFunction.cardFactors V7.m ≤ 2 then 1 else 0) < P.Hcorr V7.m

theorem V7.adjusted_check :
    let P := V7.params V7.adjusted
    P.Admissible ∧ Rough V7.m P.z ∧ (V7.m : ℝ) < P.D ^ P.g ∧
    P.Hcorr V7.m ≤ P.W * (if ArithmeticFunction.cardFactors V7.m ≤ 2 then 1 else 0)

theorem Examples.small_prime : Examples.toy.Hcorr 2 = 1/8

theorem Examples.small_cube : Examples.toy.Hcorr 8 = 0 ∧ ArithmeticFunction.cardFactors 8 = 3

theorem Examples.small_diagonal : Examples.toy.diagonal 8 = 1/8
```

**复现。** 环境为 Lean 4.35.0，Mathlib 固定于 `56a005855ea17e0b0958f73ec801ae140b0a1679`，使用任务工程原有的依赖。在本任务目录运行

```powershell
& 'D:\UGit\AI4S\.venv\Scripts\python.exe' -B -X utf8 verify.py
```

脚本从 `lean` 目录执行 `lake build LegendreP2.Greaves.Contracts LegendreP2.Greaves.Audit`，其中后者导入全部证明模块。单独复核某一模块时可执行 `lake build LegendreP2.Greaves.Pointwise` 等对应目标。随后执行 `lake env lean LegendreP2/Greaves/Audit.lean`，保留原始公理输出，并按同一目标清单运行 `leanexport` 和独立的 Rust 内核 `nanoda_bin`。重放使用显式的三项公理白名单，遇到不允许的公理即报错。命令、退出码、墙钟耗时和导出散列记录在验证日志。[复现脚本](verify.py) · [构建输出](build.log) · [公理原始输出](AXIOMS.txt) · [验证日志](verification.log)

分模块构建时 Lake 报告的实际编译时间如下。共享 Mathlib 的依赖检查、缓存重放及并发等待不计入这些单模块数字。

|模块|Defs|Contracts|FactorMass|Pointwise|Coarse|Buchstab|Expansion|Singleton|Window|Examples|Audit|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|秒|95|28|25|31|115|38|64|40|44|63|140|

集成构建耗时 294.944 秒，Lake 返回 `Build completed successfully (3149 jobs)`。其中已完成的模块使用缓存，新编译的粗修正与公理审计包含在总耗时内。单独采集 `#print axioms` 耗时 114.049 秒。32 条公开定理的原始输出均为 `[propext, Classical.choice, Quot.sound]`。[原始输出](AXIOMS.txt)

证明闭包导出耗时 115.549 秒，共 81,132,033 字节。按导出文件内部的名称索引逐一找到全部 32 个目标的定理声明及证明体。独立的 nanoda 按白名单重放同一文件，耗时 41.814 秒，退出码为 0。导出文件 SHA-256 为 `19d5c4660b4c92b01d0a412524054c39e4f461a4fc47da6d0242ae4d8b3d6a1f`。[目标清单与散列](closure.log) · [命令与退出码](verification.log)

## 3. 证据等级

- **严格**。W1、两种坏平方扣款、W2 的原始展开及对角恒等式、W4 的约数平方上界、A1 的整数见证由 Lean 证明。源文件的依赖均为本任务模块及 Mathlib。
- **严格**。全部 32 个公开定理均通过 Lean 4.35.0 内核及独立 nanoda 内核检查。公理审计覆盖全部目标。
- **严格**。V7 两组符号判定和三个小例子均由内核可核验的证明给出，涉及的素性、整除及有理比较也进入证明项。没有把浮点或外部数值程序的结果作为前提。

## 4. 未完成与风险

后续在具体窗口应用 A1 仍须给出同一套参数的端点界与该窗口的严格正和。这里没有复跑 V5、V7、V8 的全窗口枚举及各高度段的解析账本。这些估计属于后续装配，本次的点态定理、同一反例的两组闭命题均独立于它们。全篇未用 Dusart、RH 或 GRH。
