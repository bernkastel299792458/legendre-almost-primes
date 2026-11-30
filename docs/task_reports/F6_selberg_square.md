# F6 · 有限支撑上的最优 Selberg 平方权

## 1. 结论

在非空、对取因子封闭的有限平方自由支撑 $D$ 上，蓝图 G1 的五条结论均已在 Lean 4 中无条件证明。  
指定系数满足 `weight D 1 = 1`，筛余整数处的平方为 1，每个支撑系数的绝对值至多为 1。  
归一化实权的二次型最小值恰为 $1/G$，题定系数达到该值。  
计数界适用于任意有限整数集，因此包括任意端点约定的有限整数区间。每个最小公倍数的余项保留原符号。  
证明只用 Mathlib 的有限和、整除与算术函数理论。RH、GRH 和 Dusart 估计均未使用。

## 2. 依据

**支撑与模数。** 题面写的是“对取因子封闭的有限平方自由正整数集合”，单凭这句话允许空集。若 $D=\varnothing$，则 $G=0$、$\lambda_1=0$，原第 1 条失败。精确版取 $1\in D$，在因子封闭条件下这等价于非空。原第 2、5 条的 $P$ 取为支撑元素的公倍数。若把 $P$ 读成完全任意，取 $D=\{1,2\},\ P=1,\ m=2$，有 $G=2,\ \lambda_1=1,\ \lambda_2=-1$，第 2 条将要求 $1\le 0$，单点区间 $I=\{2\}$ 也使第 5 条失效。对实际支撑 $D=\{d\mid P(z):d<R\}$，平方自由的筛积 $P(z)$ 及 $R>1$ 自动给出上述条件。任取 $k\in D$ 和 $d\mid k$，都有 $d\le k<R$ 且 $d\mid P(z)$。[蓝图 §2，G1](../L0_lean_blueprint/BLUEPRINT.md)

**定义与完整陈述。** 以下常量均在命名空间 `LegendreP2.Selberg` 内。实数除法表示密度 $1/d$，`μ` 是 Mathlib 的整数值 Möbius 函数，`Nat.totient` 是欧拉函数。所有显式参数都是集合、模数、任意竞争权及其题设条件。平方自由的自然数自动为正。

统一入口只用 Mathlib 定义，在定理内以 `let` 展开四个量。下文分定理中的 `gram`、`dual`、`weight`、`countRemainder` 依次是这里的 `G`、`y`、`w`、`r`。[FiniteSquare.lean](lean/LegendreP2/Selberg/FiniteSquare.lean)

```lean
theorem finite_selberg_square (D : Finset ℕ) (hn : D.Nonempty)
    (hclosed : ∀ k ∈ D, ∀ d, d ∣ k → d ∈ D) (hsq : ∀ k ∈ D, Squarefree k)
    (P : ℕ) (hP : ∀ d ∈ D, d ∣ P) :
    let G : ℝ := ∑ k ∈ D, 1 / (k.totient : ℝ)
    let y : ℕ → ℝ := fun k => (μ k : ℝ) / (G * (k.totient : ℝ))
    let w : ℕ → ℝ := fun d =>
      (d : ℝ) * ∑ k ∈ D with d ∣ k, (μ (k / d) : ℝ) * y k
    let r : Finset ℤ → ℕ → ℝ := fun I d =>
      ((I.filter fun m => (d : ℤ) ∣ m).card : ℝ) - (I.card : ℝ) / (d : ℝ)
    w 1 = 1 ∧
    (∀ m : ℕ, (if Nat.Coprime m P then (1 : ℝ) else 0) ≤
      (∑ d ∈ D with d ∣ m, w d) ^ 2) ∧
    (∑ a ∈ D, ∑ b ∈ D, w a * w b / (Nat.lcm a b : ℝ)) = 1 / G ∧
    (∀ d ∈ D, |w d| ≤ 1) ∧
    ∀ I : Finset ℤ, ((I.filter fun m => Nat.Coprime m.natAbs P).card : ℝ) ≤
      (I.card : ℝ) / G + ∑ a ∈ D, ∑ b ∈ D, w a * w b * r I (Nat.lcm a b)
```

**第 1、2 条与 Mathlib 的上筛接口。** $k=1$ 给 $G$ 贡献 1。利用平方自由时 $\mu(k)^2=1$，得到 $\lambda_1=G/G=1$。共同整除互素的 $m,P$ 的支撑元素只能是 1，因此幸存处的和为 1。其余位置用实数平方非负。这个证明连 $m=0$ 也涵盖。`upperMoebius` 把同一权直接交给 Mathlib 的 `BoundingSieve.upperMoebius_lambdaSquared`。[R3 审核 §3](../V3_review_lowest/R3_AUDIT.md) · [Basic.lean](lean/LegendreP2/Selberg/Basic.lean)

```lean
theorem gram_pos (D : Finset ℕ) (h1 : 1 ∈ D) : 0 < gram D

theorem weight_one (D : Finset ℕ) (h1 : 1 ∈ D) (hsq : ∀ k ∈ D, Squarefree k) :
    weight D 1 = 1

theorem pointwise (D : Finset ℕ) (h1 : 1 ∈ D) (hsq : ∀ k ∈ D, Squarefree k)
    (P : ℕ) (hP : ∀ d ∈ D, d ∣ P) (m : ℕ) :
    (if Nat.Coprime m P then (1 : ℝ) else 0) ≤ (∑ d ∈ D with d ∣ m, weight D d) ^ 2

theorem upperMoebius (D : Finset ℕ) (h1 : 1 ∈ D) (hsq : ∀ k ∈ D, Squarefree k) :
    BoundingSieve.IsUpperMoebius (BoundingSieve.lambdaSquared (weight D))
```

**第 3 条。** 因子闭性保证 $n\in D$ 的每个正因子都在 $D$ 内。交换有限和后，反演的内核为 $\sum_{k\mid d\mid n}\mu(n/d)=[n=k]$，故 $\sum_{k\mid d,\ d\in D}\lambda_d/d=y_k$。对角化采用 Mathlib Selberg 筛的约数和推导，直接适配受限支撑。由 $\gcd(a,b)\operatorname{lcm}(a,b)=ab$ 及 $\sum_{k\mid\gcd(a,b)}\varphi(k)=\gcd(a,b)$，任意实权的二次型等于 $\sum_k\varphi(k)(\sum_{k\mid d} w_d/d)^2$。代入 $y_k$ 给 $G/G^2=1/G$。[R3 审核 §3](../V3_review_lowest/R3_AUDIT.md) · [Quadratic.lean](lean/LegendreP2/Selberg/Quadratic.lean)

```lean
theorem weight_transform (D : Finset ℕ)
    (hclosed : ∀ k ∈ D, ∀ d, d ∣ k → d ∈ D) (hsq : ∀ k ∈ D, Squarefree k)
    {k : ℕ} (hk : k ∈ D) :
    (∑ d ∈ D with k ∣ d, weight D d / (d : ℝ)) = dual D k

theorem quadratic_diagonal (D : Finset ℕ)
    (hclosed : ∀ k ∈ D, ∀ d, d ∣ k → d ∈ D) (hpos : ∀ k ∈ D, k ≠ 0)
    (w : ℕ → ℝ) :
    (∑ a ∈ D, ∑ b ∈ D, w a * w b / (Nat.lcm a b : ℝ)) =
      ∑ k ∈ D, (k.totient : ℝ) * (∑ d ∈ D with k ∣ d, w d / (d : ℝ)) ^ 2

theorem quadratic_eq (D : Finset ℕ) (h1 : 1 ∈ D)
    (hclosed : ∀ k ∈ D, ∀ d, d ∣ k → d ∈ D) (hsq : ∀ k ∈ D, Squarefree k) :
    (∑ a ∈ D, ∑ b ∈ D, weight D a * weight D b / (Nat.lcm a b : ℝ)) = 1 / gram D
```

**第 4 条。** 三角不等式给 $G|\lambda_d|\le \sum_{d\mid k,\ k\in D}d/\varphi(k)$。对每个 $k$，用 $d=\sum_{a\mid d}\varphi(a)$ 和平方自由性给出的 $\gcd(a,k/a)=1$，把 $d/\varphi(k)$ 拆成 $\sum_{a\mid d}1/\varphi(k/a)$。每一项的指标 $j=k/a$ 都在 $D$ 中，而且固定 $d$ 时可由 $j$ 唯一恢复 $k=\operatorname{lcm}(d,j)$ 和 $a=k/j$。故总质量至多为 $G$。此界逐个用于系数，与 R3 对按最小公倍数合并系数的说明相符。[R3 审核 §3](../V3_review_lowest/R3_AUDIT.md) · [S1 的单素数特例](../S1_greaves_explicit/SINGLETON.md) · [WeightBound.lean](lean/LegendreP2/Selberg/WeightBound.lean)

```lean
theorem abs_weight_le_one (D : Finset ℕ) (hclosed : ∀ k ∈ D, ∀ d, d ∣ k → d ∈ D)
    (hsq : ∀ k ∈ D, Squarefree k) {d : ℕ} (hd : d ∈ D) : |weight D d| ≤ 1
```

**第 5 条。** 在 $I$ 上对点态界求和。展开平方后，$a,b$ 同时整除 $m$ 等价于 $\operatorname{lcm}(a,b)\mid m$。每对的倍数个数写为 $|I|/[a,b]+r([a,b])$，前者由第 3 条合成 $|I|/G$。这里 $|I|$ 表示整数点个数，`m.natAbs` 将整数 $m$ 的互素条件写成 $\gcd(|m|,P)=1$，而余项直接用整数整除。取 `I = Finset.Icc L U` 即得闭区间，换成 `Ioc`、`Ico`、`Ioo` 同理。[S5 接合 §2–3](../S5_greaves_end_to_end/ASSEMBLY.md) · [Counting.lean](lean/LegendreP2/Selberg/Counting.lean)

```lean
theorem sifted_card_le (I : Finset ℤ) (D : Finset ℕ) (h1 : 1 ∈ D)
    (hclosed : ∀ k ∈ D, ∀ d, d ∣ k → d ∈ D) (hsq : ∀ k ∈ D, Squarefree k)
    (P : ℕ) (hP : ∀ d ∈ D, d ∣ P) :
    ((I.filter fun m => Nat.Coprime m.natAbs P).card : ℝ) ≤
      (I.card : ℝ) / gram D +
      ∑ a ∈ D, ∑ b ∈ D, weight D a * weight D b * countRemainder I (Nat.lcm a b)
```

**最优性。** 对任意 $w_1=1$，记 $v_k=\sum_{k\mid d}w_d/d$。交换约数和给出 $\sum_k\mu(k)v_k=w_1=1$。将 Engel 形式的 Cauchy–Schwarz 不等式用于分子 $\mu(k)v_k$ 和正分母 $1/\varphi(k)$，得到 $1/G\le\sum_k\varphi(k)v_k^2=Q(w)$。与第 1、3 条合用即得最小值及达到它的显式系数。[Optimal.lean](lean/LegendreP2/Selberg/Optimal.lean)

```lean
theorem quadratic_min (D : Finset ℕ) (h1 : 1 ∈ D)
    (hclosed : ∀ k ∈ D, ∀ d, d ∣ k → d ∈ D) (hsq : ∀ k ∈ D, Squarefree k)
    (w : ℕ → ℝ) (hw : w 1 = 1) :
    1 / gram D ≤ ∑ a ∈ D, ∑ b ∈ D, w a * w b / (Nat.lcm a b : ℝ)
```

**构建与重放。** 工程固定 Lean 4.35.0 和 Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`。任务根目录中执行下列命令可构建全部模块，逐项生成原始公理清单，导出十一个具名定理的公共依赖闭包，核对导出中每个目标有证明体，再用两个内核重放。[复验脚本](verify.py) · [审计入口](lean/LegendreP2/Selberg/Verify.lean)

```powershell
& 'D:\UGit\AI4S\.venv\Scripts\python.exe' -X utf8 verify.py
```

各正式构建均在任务的 `lean` 目录执行。下表为首次成功编译时的 Lake 模块用时与完整命令的实测墙钟用时。并行编译的两份模块共享一次墙钟计时。

| 命令 | Lake 报告的模块用时 | 墙钟用时 |
|---|---:|---:|
| `lake build LegendreP2.Selberg.Basic` | 43 秒 | 55.35 秒 |
| `lake build LegendreP2.Selberg.Quadratic` | 40 秒 | 83.57 秒 |
| `lake build LegendreP2.Selberg.WeightBound` | 60 秒 | 91.95 秒 |
| `lake build LegendreP2.Selberg.Counting LegendreP2.Selberg.Optimal` | 各 24 秒 | 59.87 秒 |
| `lake build LegendreP2.Selberg.FiniteSquare` | 37 秒 | 129.02 秒 |
| `lake build LegendreP2.Selberg.Verify` | 23 秒 | 51.65 秒 |

`lake env lean LegendreP2/Selberg/Verify.lean` 用时 90.91 秒。11 次 `#print axioms` 的输出均为 `[propext, Classical.choice, Quot.sound]`，原始标准输出按字节保留。[AXIOMS.txt](AXIOMS.txt)

`leanexport` 在 97.37 秒内导出 53,853,962 字节的证明闭包。脚本逐一核对其中 11 个目标均有带证明体的定理声明。导出文件的 SHA-256 为 `cff5213cadb70097ee7cbecea810a2c018f3873b497e52c255a806e506527469`。独立实现 Nanoda 使用上述三项公理白名单重放同一闭包，38.07 秒，退出码 0。[证明闭包](proofs.ndjson) · [Nanoda 配置](nanoda.json) · [运行日志](verification.log)

同一导出还经 `leanchecker --from-export` 从空环境重放，48.73 秒，退出码 0，原始输出为 `Lean default kernel accepts the solution`。下表各项均包含在这次 Lean 内核与 Nanoda 的交叉验证中。[运行日志](verification.log)

## 3. 证据等级

| 结果 | 等级 | 对应定理 |
|---|---|---|
| 1. 归一化 | 严格，Lean 内核通过 | `weight_one` |
| 2. 点态平方上界 | 严格，Lean 内核通过 | `pointwise` |
| 3. 二次型精确值 | 严格，Lean 内核通过 | `quadratic_eq` |
| 4. 单个系数绝对值界 | 严格，Lean 内核通过 | `abs_weight_le_one` |
| 5. 有限整数集的带符号余项界 | 严格，Lean 内核通过 | `sifted_card_le` |
| 任意归一化实权的最小值 | 严格，Lean 内核通过 | `quadratic_min` 与 `quadratic_eq` |
| 用 Mathlib 定义展开的五项合取 | 严格，Lean 内核通过 | `finite_selberg_square` |

## 4. 未完成与风险

五项结论、最优性及公理审计均已完成。使用本结论时须核对支撑非空且各元素整除筛模数。系数的单位界只证明到单个 $\lambda_d$，若将相同最小公倍数的系数合并，合并系数须另行估计。[R3 审核 §3 的合并系数反例](../V3_review_lowest/R3_AUDIT.md)

