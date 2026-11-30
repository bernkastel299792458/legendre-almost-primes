# F7 · 带标签的 Rosser 上、下界筛（蓝图 R1）

## 1. 结论

- 固定标签后，上、下支撑均对降序前缀封闭，首个失败位置在上筛为奇数、下筛为偶数。自然数权取值于 `{0, 1, −1}`。
- 对每个正整数 $a$，两组实际约数的权和分别从下、上夹住 $[\gcd(a,P)=1]$，其中 $P$ 是全体筛素数之积。
- 任意乘性实密度的主项都是 $V$ 加上（上筛）或减去（下筛）首败边界质量之和。$0\le g(p)\le1$ 即能保证各项非负，尾积严格取实际素数 $p<p_{\min}(b)$。
- 在 $D>0$、标签支配真对数的条件下，全支撑满足 $d<D$ 的充要条件为：上筛 $1<D$，下筛 $1<D$ 且每个筛素数 $p<D$。非空筛集上，题给的两个最大素数条件分别充分，都允许等号。
- 这些是有限组合定理，无外部数论假设。点态和首败分解对任意固定实标签都成立；尺寸结论只再使用 $t_p\ge\log p$。因此覆盖题设所有严格递增的标签。

## 2. 依据

**表示与前缀。** Lean 中 `P : Finset ℕ` 表示素数集，正文中的筛积写成 `∏ p ∈ P, p`。`t : ℕ → ℝ` 只在筛集上取值，给定子类型上的标签可在其外任意延拓。对一个素因子集 $s$，`above s p` 取其中严格大于 $p$ 的素数。所以 $p$ 的降序位次是 `(above s p).card + 1`。若 $b$ 是 $s$ 的前缀，则 $b\subseteq s$，且保留 $p$ 时也保留所有较大素数。由此两者在 $p$ 的前驱集相等，检验中的奇偶、和与严格端点全部保留。首败边界明确要求非空，且去掉最小元后的父节点通过。若最后一位未经检验，父节点通过的每个检验会使子节点也通过，故边界长度必属相应奇偶。[手稿 §4.1，式 (4.1)](../P2_manuscript_v2/MANUSCRIPT_v2.md)

**首败分解。** 完整容斥中，沿每个被剔除的降链，从最大素数开始读取，首个失败前缀 $b$ 唯一。其后可任取小于末素数的筛素数组成尾部，带符号的尾和为 $V(p_{\min}(b))$。Lean 用等价的有限归纳实现此分组：加入一个最小新素数 $q$，把每个旧子集 $s$ 与 $s\cup\{q\}$ 配对。旧首败的尾积多出因子 $1-g(q)$，在 $q$ 新发生的首败尾积为 $1$；已失败父节点的子节点继续失败。合并时完整容斥正好多出因子 $1-g(q)$。从完整和扣掉失败子树时，奇数首败给正修正，偶数首败给负修正。边界求和只对父节点通过的首败本身计一次。此归纳是关于素数密度值的多项式恒等式。[R1 固定标签与主项](../R1_review_repair/audit_hybrid.md) · [R1 保住原阈值的修补](../R1_review_repair/REPORT.md) · [V2 §§1–2](../V2_review_hybrid/REPORT.md)

**算术与点态。** 不同筛素数的积平方自由；其约数与素数子集一一对应，Mathlib 的 Möbius 函数在子集积上的值是 $(-1)^{|s|}$。对乘性 `ArithmeticFunction ℝ`，在这样的积上 $g(\prod p)=\prod g(p)$，所以算术恒等式直接以自然数约数 $d,b$ 为指标，显式使用 `b.minFac`。对固定 $a$，改取每个素数的值 $g_a(p)=[p\mid a]$。子集上的积是 $[\prod_{p\in s}p\mid a]$，全 Euler 积是 $[\gcd(a,P)=1]$。密度端点 $0,1$ 仍使各边界质量非负，立即得到两边的点态不等式。重复整除 $a$ 的素因子不改变该指标。[手稿 §4.1，引理 4.1 与式 (4.2)](../P2_manuscript_v2/MANUSCRIPT_v2.md)

**尺寸与量词。** 末位受检时，真对数和逐项受最后一个立方检验控制；末位未受检而长度至少为二时，前一位受检，最后两项的真对数之和至多为前一标签的三倍。取指数得到严格 $d<D$。空链和下筛单点均自动通过，分别给出必要条件 $1<D$ 和 $p<D$。反之这两项连同长度至少二的估计覆盖每条链。若筛集非空，记 $m=\max\mathcal P\ge2$，上筛 $D\ge m$ 即保证 $D>1$，下筛 $D\ge m^2$ 即保证 $p\le m<m^2\le D$。手稿用严格的筛顶 $p<z_j\le\sqrt D$ 处理下筛单点，R1 §3 用 $p<z\le D$，两者均符合精确条件。V1 指出的固定外端与递推子上端的量词差异发生在后续的维数估计；本节点对每个有限筛集直接作分解。[R1 §3](../R1_review_repair/audit_hybrid.md) · [V1 共同密度补证](../V1_bjs_gap_check/common_density.md) · [V1 量词审阅](../V1_bjs_gap_check/REPORT.md)

把未加尺寸条件的读法单独写出，原式为「$D>0\Longrightarrow \forall d\in\mathcal D^\pm,\ d<D$」。其最小空链反例为 $D=1,\ \mathcal P=\varnothing,\ d=1$。即使 $D>1$，若只要求下筛 $D\ge\max\mathcal P$，取 $D=2,\ \mathcal P=\{2\},\ t_2=\log 2$，单点 $d=2$ 仍通过。修正版为下列 `support_level_iff`；题给的充分条件为 `support_level_of_max`。

在这些签名里，令 $A_s(p)=\{r\in s:p<r\}$。上筛取 $\epsilon=1$，下筛取 $\epsilon=0$，则支持条件逐字展开为

$$
\forall p\in s,\quad
(|A_s(p)|+1)\bmod 2=\epsilon
\ \Longrightarrow\ 
\sum_{r\in A_s(p)}t_r+3t_p<L .
$$

这里严格小于使等号属于失败。自然数权在素因子全来自筛集且通过检验时取 Mathlib 的 $\mu(d)$，其余情形取零。平方因子由 $\mu(d)=0$ 自动处理。

### 最终 Lean 陈述

均在 `namespace LegendreP2.Rosser` 中。签名中的 `L` 是任意实数截点，数论用法取 `L = Real.log D`。所有列明的前件都是对象自身的性质，无待证引理参数。

[Basic.lean](lean/LegendreP2/Rosser/Basic.lean)

```lean
theorem supported_prefix {u : Bool} {t : ℕ → ℝ} {L : ℝ} {s b : Finset ℕ} (h : IsPrefix b s) (hs : supported u t L s) :
    supported u t L b

theorem boundary_parity {u : Bool} {t : ℕ → ℝ} {L : ℝ} {b : Finset ℕ} (hb : boundary u t L b) : checked u b.card

theorem boundary_sign {u : Bool} {t : ℕ → ℝ} {L : ℝ} {b : Finset ℕ} (hb : boundary u t L b) :
    (-1 : ℝ) ^ b.card = (if u then -1 else 1)
```

[Divisors.lean](lean/LegendreP2/Rosser/Divisors.lean)

```lean
theorem squarefree_prime_prod (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    Squarefree (∏ p ∈ s, p)

theorem prod_dvd_iff (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (a : ℕ) :
    (∏ p ∈ s, p) ∣ a ↔ ∀ p ∈ s, p ∣ a

theorem sum_divisors_eq_powerset (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (f : ℕ → ℝ) :
    (∑ d ∈ (∏ p ∈ P, p).divisors, f d) = ∑ s ∈ P.powerset, f (∏ p ∈ s, p)

theorem moebius_prime_prod (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    (ArithmeticFunction.moebius (∏ p ∈ s, p) : ℝ) = (-1 : ℝ) ^ s.card

theorem rosserWeight_prod (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (upper : Bool) (t : ℕ → ℝ) (L : ℝ) {s : Finset ℕ} (hs : s ⊆ P) :
    rosserWeight P upper t L (∏ p ∈ s, p) = weight upper t L s

theorem rosserWeight_values (P : Finset ℕ) (upper : Bool) (t : ℕ → ℝ) (L : ℝ) (d : ℕ) :
    rosserWeight P upper t L d = 0 ∨ rosserWeight P upper t L d = 1 ∨
    rosserWeight P upper t L d = -1
```

[Boundary.lean](lean/LegendreP2/Rosser/Boundary.lean)

```lean
theorem boundaryMass_eq_min (S b : Finset ℕ) (g : ℕ → ℝ) (hb : b.Nonempty) :
    boundaryMass S b g = (∏ q ∈ b, g q) *
      ∏ p ∈ S.filter (· < b.min' hb), (1 - g p)

theorem boundaryMass_nonneg {S b : Finset ℕ} {g : ℕ → ℝ} (hb : b ⊆ S)
    (h0 : ∀ p ∈ S, 0 ≤ g p) (h1 : ∀ p ∈ S, g p ≤ 1) :
    0 ≤ boundaryMass S b g

theorem first_failure (upper : Bool) (t : ℕ → ℝ) (L : ℝ) (S : Finset ℕ) (g : ℕ → ℝ) :
    (∑ b ∈ S.powerset, weight upper t L b * ∏ p ∈ b, g p) =
      (∏ p ∈ S, (1 - g p)) + (if upper then 1 else -1) *
        ∑ b ∈ S.powerset.filter (boundary upper t L), boundaryMass S b g
```

[Sieve.lean](lean/LegendreP2/Rosser/Sieve.lean)

```lean
theorem pointwise_sieve (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (t : ℕ → ℝ) (D : ℝ) (a : ℕ) :
    (∑ d ∈ (∏ p ∈ P, p).divisors.filter (· ∣ a), rosserWeight P false t (Real.log D) d) ≤
      (if Nat.gcd a (∏ p ∈ P, p) = 1 then (1 : ℝ) else 0) ∧
    (if Nat.gcd a (∏ p ∈ P, p) = 1 then (1 : ℝ) else 0) ≤
      ∑ d ∈ (∏ p ∈ P, p).divisors.filter (· ∣ a), rosserWeight P true t (Real.log D) d

theorem first_failure_divisors (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (upper : Bool) (t : ℕ → ℝ) (D : ℝ) (g : ArithmeticFunction ℝ) (hg : g.IsMultiplicative) :
    (∑ d ∈ (∏ p ∈ P, p).divisors, rosserWeight P upper t (Real.log D) d * g d) =
      (∏ p ∈ P, (1 - g p)) + (if upper then 1 else -1) *
        ∑ b ∈ (∏ p ∈ P, p).divisors.filter (fun b => boundary upper t (Real.log D) b.primeFactors),
          g b * ∏ p ∈ P.filter (· < b.minFac), (1 - g p)
```

[Level.lean](lean/LegendreP2/Rosser/Level.lean)

```lean
theorem support_level_iff (upper : Bool) (P : Finset ℕ) (t : ℕ → ℝ) (D : ℝ)
    (hprime : ∀ p ∈ P, Nat.Prime p) (htag : ∀ p ∈ P, Real.log p ≤ t p) (hD : 0 < D) :
    (∀ s ⊆ P, supported upper t (Real.log D) s → ((∏ p ∈ s, p : ℕ) : ℝ) < D) ↔
      1 < D ∧ (upper = false → ∀ p ∈ P, (p : ℝ) < D)

theorem support_level_of_max (upper : Bool) (P : Finset ℕ) (t : ℕ → ℝ) (D : ℝ)
    (hprime : ∀ p ∈ P, Nat.Prime p) (htag : ∀ p ∈ P, Real.log p ≤ t p) (hP : P.Nonempty)
    (hmax : (if upper then (P.max' hP : ℝ) else (P.max' hP : ℝ) ^ 2) ≤ D)
    {s : Finset ℕ} (hs : s ⊆ P) (h : supported upper t (Real.log D) s) :
    ((∏ p ∈ s, p : ℕ) : ℝ) < D

theorem rosserWeight_ne_zero_lt_of_max (upper : Bool) (P : Finset ℕ) (t : ℕ → ℝ) (D : ℝ)
    (hprime : ∀ p ∈ P, Nat.Prime p) (htag : ∀ p ∈ P, Real.log p ≤ t p) (hP : P.Nonempty)
    (hmax : (if upper then (P.max' hP : ℝ) else (P.max' hP : ℝ) ^ 2) ≤ D)
    (d : ℕ) (hd : rosserWeight P upper t (Real.log D) d ≠ 0) : (d : ℝ) < D
```

### 复现与输出

工程固定 Lean v4.35.0、Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`。从本任务目录执行：

```powershell
& 'D:\UGit\AI4S\.venv\Scripts\python.exe' -B -X utf8 verify_rosser.py
```

脚本在 `lean` 目录内调用下列命令。导出命令中 `<声明列表>` 取自审计模块里 17 条完整限定名，`<证明闭包>` 是该导出产生的 NDJSON 文件。脚本会核实每个名字在导出中都有定理记录。[复验脚本](verify_rosser.py) · [审计模块](lean/LegendreP2/Rosser/Verification.lean)

```text
lake build LegendreP2.Rosser.Verification
lake env lean LegendreP2/Rosser/Verification.lean
lake env leanexport LegendreP2.Rosser.Verification -- <声明列表>
lake env leanchecker --from-export <证明闭包>
lake env con-ron --verified <证明闭包>
```

最终汇总构建 `lake build LegendreP2.Rosser.Verification` 用时 134.60 秒，输出 `Build completed successfully (3142 jobs).`。这是共享已编译 Mathlib 并复用已建模块的用时。单独构建 `LegendreP2.Rosser.Sieve` 时，Lake 报告该模块用时 38 秒。

直接运行审计模块用时 156.97 秒。17 个声明逐一打印的公理集合均为 `[propext, Classical.choice, Quot.sound]`。导出用时 107.27 秒，合并闭包含 17 个目标及其依赖，大小为 78,298,468 字节，SHA-256 为 `b6657a96de17b05ca60383abeea9664582ca91e757ef72b1b5ed8f945ba349bc`。[逐条公理原始输出](AXIOMS.txt) · [验证日志](verification.log)

同一导出文件的两次重放均以退出码 0 结束。Lean 默认内核用时 83.61 秒，独立的 con-ron 用时 32.04 秒。关键原始输出如下。

```text
Lean default kernel accepts the solution
con-ron: accepted 17411 declarations (--verified)
```

## 3. 证据等级

| 结论 | 证据等级 | 对应声明 |
| --- | --- | --- |
| 前缀封闭、首败奇偶与对应符号 | 严格（Lean） | `supported_prefix`、`boundary_parity`、`boundary_sign` |
| 自然数 Möbius 权三值与整数点态界 | 严格（Lean） | `rosserWeight_prod`、`rosserWeight_values`、`pointwise_sieve` |
| 首败恒等式、真实最小素因子截点、逐边界项非负 | 严格（Lean） | `first_failure`、`first_failure_divisors`、`boundaryMass_eq_min`、`boundaryMass_nonneg` |
| 尺寸的充要条件、含等号的最大素数充分条件 | 严格（Lean） | `support_level_iff`、`support_level_of_max`、`rosserWeight_ne_zero_lt_of_max` |

## 4. 未完成与风险

F7 的四项均已证明。应用尺寸推论时，空筛集应使用 `support_level_iff` 并单独检查 $1<D$，非空筛集可直接用 `support_level_of_max`。本节点按固定标签陈述，无需 RH、GRH、Dusart56 或其他蓝图节点的结论。
