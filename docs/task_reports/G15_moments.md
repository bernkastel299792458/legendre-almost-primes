# G15　Selberg 权的有符号 lcm 矩（G5）

## 1. 结论

- `LegendreP2.Proofs.G15.signed_moments` 证明 G5 的零阶与一阶矩界。定理头与骨架逐字相同，只有原有的 `hS : divClosed S` 和 `hj : j ≤ 1`，没有新增前件。
- 固定两个反演指标后，先在同一个 lcm 内合并符号，再取绝对值。共有素数 2 的一次系数恰为零。
- 对 `gramSupport R C`，只要 $R>1$，`signed_moments_price` 给出由两个严格端点和矩阶确定的有理上界。另交 16 类周期前缀及三个 Euler 尾引理。
- 独立有理证书重放了 44,100 个剩余类、两种矩的 Euler 常数和 37 个二进前缀最大值。G5 的 Lean 证明不使用这份数值证书，也不使用 Dusart、RH 或 GRH。

## 2. 依据

**骨架与真伪检查。** 对应 `Skeleton/SieveSquare.lean` 第 111 行，直接下游为 `SelbergAPI.moments`。V10 的 G5 行核对了 174 个约数闭支撑；其「整体缺口」指出从双有限和到 S7/S8 的实际计价还需周期表和 Euler 尾。本任务按 S7《JOINT_PROOF》§一、S8《SMOOTH_PROOF》「按最小公倍数的一阶矩收费」分别核对。对 $S=\{1\}$ 两侧恒为 1；对 $S=\{1,2\}$，$G=2,\lambda_1=1,\lambda_2=-1,A_1=1,A_2=-1$，两侧在 $j=0,1$ 时分别为 8 和 12。若先对三个含 2 的配对各取模，共有 2 的局部抵消会丢失。[骨架](lean/LegendreP2/Skeleton/SieveSquare.lean) · [审阅](../V10_review_skeleton/REPORT.md) · [S7 原证明](../S7_close_to_130/JOINT_PROOF.md) · [S8 原证明](../S8_close_seam/SMOOTH_PROOF.md)

直接用有理数从骨架的 Möbius 反演式重算，在 $R=17,C=11$ 时，零阶实际矩与轮上界为 $32527/144\le317$，一阶为 $79475/12\le62951/8$；两处实际矩均已乘 $G^2$。这组严格端点同时剔除了 11 和 17。[算例](moment_certificate.py)

**证明链。**

1. 平方自由的 $u$ 及其约数 $a$ 满足 $\mu(u/a)\mu(u)=\mu(a)$。将 $G\lambda_a$ 写成 $\sum_{a\mid u,\ u\in S}\mu(a)a/\varphi(u)$，展开两个系数，利用约数闭性把两个内层求和域写为 $u,v$ 的所有约数。在每个 $m$ 上保留整个有符号纤维，再对 $u,v$ 使用三角不等式。这一步直接使用了已证 Selberg 库的约数筛选等式。[Expansion.lean](lean/LegendreP2/Proofs/G15/Expansion.lean)
2. 先求纤维系数在 $m\mid n$ 上的总和，两轴各给一个 $\prod_{p\mid\gcd(u,n)}(1-p)$ 型因子。候选局部乘积的约数总和与它一致，Möbius 反演给出逐 $m$ 的等式。单属素数的局部系数为 $-p$，共有素数为 $p(p-2)$，$m\nmid[u,v]$ 时系数为零。$m=0$ 单独验证。[Local.lean](lean/LegendreP2/Proofs/G15/Local.lean)
3. 对 $[u,v]$ 的约数按素因子子集求和。带 $m^j$ 后，独有因子为 $1+p^{j+1}$，共有因子为 $1+(p-2)p^{j+1}$；分母 $\varphi(u)\varphi(v)$ 给出 `classWeight`，共有因子相对于两份独有因子的比值给出 `sharedDiscount`。扩到所有 lcm 约数只增加非负项。由此拼接 G5，无须假设 G1 或 G4a 的骨架占位。[Products.lean](lean/LegendreP2/Proofs/G15/Products.lean) · [Moments.lean](lean/LegendreP2/Proofs/G15/Moments.lean)
4. `wheel_classes` 证明每个素数的折扣都在 $[0,1]$，删去 $p>7$ 的折扣可取上界。以 $d=(u,210),e=(v,210)$ 分组，保留 $(d,e)$ 上的全部共有折扣。`wheelPrice N K j` 对 `priceSupport N K` 用有理数计算同一矩阵。对实端点取 $N=\lceil R\rceil_+, K=\lceil C\rceil_+$，保持严格条件 $u<R,p<C$，包括整数端点。它上盖的是 **乘过 $G^2$** 的矩。[Wheel.lean](lean/LegendreP2/Proofs/G15/Wheel.lean) · [Price.lean](lean/LegendreP2/Proofs/G15/Price.lean)

**周期与 Euler 尾。** 令 $w_j(p)=(1+p^{j+1})/(p-1)$，$w_j(d)=\prod_{p\mid d} w_j(p)$。小素数的类函数在 $(n,210)=d$ 且 $4,9,25,49$ 均不整除 $n$ 时取 $w_j(d)$，其余处取零。其周期为 $210^2$。整周期加余前缀把一段内的最大均值、最大线性偏差推广到每个整数端点。互素计数密度为 $8/35$，跳点两侧的差值振幅为 $106/35$。[Period.lean](lean/LegendreP2/Proofs/G15/Period.lean)

两个矩的大素数额外因子分别为 $b_0(p)=2/(p-1)$、$b_1(p)=(p+1)/(p(p-1))$。写 $H_{j,t}=\prod_{p>7}(1+b_j(p)p^{-t})$，取 $B=10080$、$\alpha=1/4$。Lean 中三个上界均量化**任意有限尾集合**，因而可以直接用于有限支撑，界与尾集合的上端无关。零阶 $t=1$ 用望远镜和，尾积至多 $\exp(2/B)$；零阶 $t=\alpha$ 以每段 210 中至多 48 个互素整数，将尾积上盖为 $\exp(2(1+1/B)(48/210)(B-210)^{-\alpha}/\alpha)$。一阶两种 $t$ 均由 $b_1(p)\le(1+2/B)/p$ 和递减积分得到 $\exp((1+2/B) B^{-t}/t)$。[Euler.lean](lean/LegendreP2/Proofs/G15/Euler.lean)

对每个 $d\mid210$，写 $C(N)=\#\{1\le k\le N:(k,210)=1\}$。Lean 证明类前缀恰等于 $w_j(d)C(\lfloor N/d\rfloor)$。完整周期均值为 $8w_j(d)/(35d)$，最大前缀均值为 $w_j(d)/d$，在 $N=d$ 达到；最大超额为 $53w_j(d)/35$，在 $N=199d$ 达到。两者的上界和等号见证均已形式化。由此只须在核内检查 210 个余数和空前缀即可解释 44,100 项表。[Classes.lean](lean/LegendreP2/Proofs/G15/Classes.lean)

**由类和取得归一化价格。** 对零阶类 $d$，记周期计数带权均值为 $a_d$，最大前缀超额为 $b_d$。放宽大素数平方自由限制并展开乘积，每个新约数 $h$ 与 210 互素，类函数在自变量乘 $h$ 后不变。先求 $k<R/h$ 的类前缀，主项至多 $a_dR/h$，误差至多 $b_d(R/h)^\alpha$。于是每类质量除以 $R$ 至多 $a_d H_{0,1}+b_d H_{0,\alpha}R^{-3/4}$。一阶写 $u=di$，按 $F(i)\le i\sum_{h\mid i}b_1(h)$ 展开，$b_1(h)$ 在平方自由数上乘性延拓，其余取零。令 $y=R/(dh)$；互素计数的分部求和给 $\sum_{k<y,(k,210)=1}k\le (8/35)y^2/2+(106/35)y$。代入并在误差中用 $1\le y^\alpha$，每类质量除以 $R^2$ 至多
$$
\frac{w_1(d)}{d^2}\left(\frac{4}{35}H_{1,1}+\frac{106}{35}H_{1,\alpha}(d/R)^{3/4}\right).
$$
严格端点也满足上述估计。零阶对 $Y>0$ 取 $N=\lceil Y\rceil-1$，再用非负斜率把 $N$ 放大到 $Y$。一阶令 $E(s)=C(\lfloor s\rfloor)-(8/35)s$，在两个整数之间它线性下降，故其两侧极值都由跳点界控制。分部求和的误差是 $yE(y^-)-\int_0^y E(s)\,ds$，至多为 $y(\sup E-\inf E)$；使用左极限正好对应 $k<y$。两种公式都只对有贡献的 $h$ 使用 $y\ge1$ 型的放大，随后以非负性延长 Euler 积。把各类界放入 16×16 折扣矩阵，令 $z=R^{-3/4}$，可得 $G^2\sum_m m^j|A_m|/R^{2j+2}\le A+B'z+Dz^2$。下列小数均以整数算术向上取至九位小数。

| $j$ | $A$ | $B'$ | $D$ |
|---|---:|---:|---:|
| 0 | 1.421242683 | 397.835578434 | 20195.630041298 |
| 1 | 0.219136539 | 88.446825890 | 6977.679978254 |

脚本枚举 $7<p\le10080$ 的 1233 个素数，以整数四次根向下夹住分母，用有理 Taylor 余项上盖指数，乘积逐步向上取整。较小半径的二进块按每个整数前缀比较，零阶用 $2^{-28}$、一阶用 $2^{-24}$ 向上取整正权。在 $N\le R<N+1$ 用含 $N$ 的分子与 $N^{2j+2}$ 的分母。给定单一半径的限制支撑价与对所有更大半径有效的价格分别由 `--radius`、`--from-radius` 调用。后者对整段的例子 $R\ge148$ 给出零阶 1.455733024026、一阶 0.232123132247（向上取十二位小数，对任意 $C$ 通用）。[有理检查器](moment_certificate.py) · [精确分数与达点](moment_certificate.json)

归一化分母随 $j=0,1$ 分别为 $R^2,R^4$。按 $q$ 与 $m$ 分轴时，硬窗误差付零阶矩，梯形误差另可付 $q/(4\delta h)$ 乘一阶矩。按 $g,e$ 分轴时，S7 §四几何项的指数为 $g^{-(P+Q+\phi)} e^{-(P+Q+2\phi)}$，其中 $P,Q$ 为该项的两个轴指数。这些不同的乘子在调用 G5 时应随原来的误差项保留。[S7 原证明 §一、四](../S7_close_to_130/JOINT_PROOF.md)

**复现。** 下列命令均在任务根目录执行。

```powershell
& 'D:\UGit\AI4S\.venv\Scripts\python.exe' -X utf8 -B verify.py
& 'D:\UGit\AI4S\.venv\Scripts\python.exe' -X utf8 -B moment_certificate.py --check
& 'D:\UGit\AI4S\.venv\Scripts\python.exe' -X utf8 -B moment_certificate.py --from-radius 148 --order 1
```

工程版本为 Lean 4.35.0。单模块构建命令为在 `lean` 下运行 `lake build LegendreP2.Proofs.G15.Moments`，验收入口为 `lake build LegendreP2.Proofs.G15.Verify`。逐模块串行编译，Lake 报告的成功构建耗时依次为 Common 52 秒、Expansion 29 秒、Local 30 秒、Products 28 秒、Moments 27 秒、Wheel 24 秒、Price 28 秒、Period 38 秒、Classes 28 秒、Euler 32 秒、Verify 26 秒。公理原始输出覆盖本目录全部 25 条公开定理。[构建及复核日志](verification.log) · [AXIOMS.txt](AXIOMS.txt)

本次在上述串行构建后运行 `verify.py --audit-built`。验收入口含 Lake 开销共用 50.69 秒，读取公理输出用 43.59 秒，导出证明用 45.24 秒。同一份 264,320,643 字节的闭包经 Nanoda 和 `leanchecker --from-export` 顺序重放，后者用 66.00 秒，返回 `Lean default kernel accepts the solution`。两者退出码均为 0。导出的 SHA-256 为 `d4eaef195da0b9975c8c85c946cef7998080ec5d62c1cf917b800820f23b499f`。[证明闭包](kernel/proofs.ndjson) · [Nanoda 白名单配置](kernel/nanoda.json)

**G5 的完整 Lean 陈述。**

以下声明均在 `namespace LegendreP2.Proofs.G15` 内，`gram`、`classWeight`、`sharedDiscount` 等沿用 `LegendreP2.Skeleton` 定义。装配时可把 `LegendreP2.Proofs.G15.signed_moments` 直接填入 `SelbergAPI.moments`；`Verify.lean` 已按原定理类型检查此赋值。

[Moments.lean](lean/LegendreP2/Proofs/G15/Moments.lean)

```lean
theorem signed_moments (S : Finset ℕ) (hS : divClosed S) (j : ℕ) (hj : j ≤ 1) :
    (gram S)^2 * (∑ m ∈ lcmSupport S, (m:ℝ)^j * |lcmCoeff S (selbergCoeff S) m|) ≤
      ∑ u ∈ S, ∑ v ∈ S, classWeight j u * classWeight j v *
        ∏ p ∈ (Nat.gcd u v).primeFactors, sharedDiscount j p
```

<details>
<summary>补充引理的完整 Lean 陈述（按公理审计顺序）</summary>

[Expansion.lean](lean/LegendreP2/Proofs/G15/Expansion.lean)

```lean
theorem moment_expansion_le (S : Finset ℕ) (hS : divClosed S) (j : ℕ) :
    (gram S)^2 * (∑ m ∈ lcmSupport S, (m : ℝ)^j * |lcmCoeff S (selbergCoeff S) m|) ≤
      ∑ u ∈ S, ∑ v ∈ S, (∑ m ∈ lcmSupport S, (m : ℝ)^j * |localFiber u v m|) /
        ((u.totient : ℝ) * v.totient)
```

[Local.lean](lean/LegendreP2/Proofs/G15/Local.lean)

```lean
theorem local_fiber (u v m : ℕ) (hu : Squarefree u) (hv : Squarefree v) :
    localFiber u v m = if m ∣ Nat.lcm u v then ∏ p ∈ m.primeFactors,
      (if p ∈ u.primeFactors ∩ v.primeFactors then (p : ℝ) * (p-2) else -(p : ℝ)) else 0
```

[Products.lean](lean/LegendreP2/Proofs/G15/Products.lean)

```lean
theorem local_moment (u v j : ℕ) (hu : Squarefree u) (hv : Squarefree v) :
    (∑ m ∈ (Nat.lcm u v).divisors, (m : ℝ)^j * |∏ p ∈ m.primeFactors, localMark u v p|) /
        ((u.totient : ℝ) * v.totient) = classWeight j u * classWeight j v *
        ∏ p ∈ (Nat.gcd u v).primeFactors, sharedDiscount j p
```

[Wheel.lean](lean/LegendreP2/Proofs/G15/Wheel.lean)

```lean
theorem wheel_residue (u d : ℕ) (hd : d ∣ 210 ^ 2) :
    d ∣ u % (210 ^ 2) ↔ d ∣ u
```

[Wheel.lean](lean/LegendreP2/Proofs/G15/Wheel.lean)

```lean
theorem wheel_classes (S : Finset ℕ) (hS : divClosed S) (j : ℕ) :
    (∑ u ∈ S, ∑ v ∈ S, classWeight j u * classWeight j v *
      ∏ p ∈ (Nat.gcd u v).primeFactors, sharedDiscount j p) ≤
    ∑ d ∈ (210 : ℕ).divisors, ∑ e ∈ (210 : ℕ).divisors, classMass S j d * classMass S j e *
      ∏ p ∈ (Nat.gcd d e).primeFactors, sharedDiscount j p
```

[Period.lean](lean/LegendreP2/Proofs/G15/Period.lean)

```lean
theorem periodic_prefix_bound (f : ℕ → ℝ) (M : ℕ) (hM : 0 < M)
    (hf : Function.Periodic f M) (a b : ℝ)
    (hfull : positivePrefix f M ≤ a * M)
    (hpart : ∀ k ≤ M, positivePrefix f k ≤ a * k + b) (n : ℕ) :
    positivePrefix f n ≤ a * n + b
```

[Period.lean](lean/LegendreP2/Proofs/G15/Period.lean)

```lean
theorem periodic_prefix_le_excess (f : ℕ → ℝ) (M : ℕ) (hM : 0 < M)
    (hf : Function.Periodic f M) (n : ℕ) :
    positivePrefix f n ≤ periodMean f M * n + maxPrefixExcess f M
```

[Period.lean](lean/LegendreP2/Proofs/G15/Period.lean)

```lean
theorem periodic_prefix_le_mean (f : ℕ → ℝ) (M : ℕ) (hM : 0 < M)
    (hf : Function.Periodic f M) (n : ℕ) :
    positivePrefix f n ≤ maxPrefixMean f M * n
```

[Period.lean](lean/LegendreP2/Proofs/G15/Period.lean)

```lean
theorem wheelValue_periodic (j d : ℕ) : Function.Periodic (wheelValue j d) (210 ^ 2)
```

[Period.lean](lean/LegendreP2/Proofs/G15/Period.lean)

```lean
theorem wheel_prefix_bounds (j d n : ℕ) :
    positivePrefix (wheelValue j d) n ≤ min
      (maxPrefixMean (wheelValue j d) (210 ^ 2) * n)
      (periodMean (wheelValue j d) (210 ^ 2) * n + maxPrefixExcess (wheelValue j d) (210 ^ 2))
```

[Period.lean](lean/LegendreP2/Proofs/G15/Period.lean)

```lean
theorem positivePrefix_coprime (n : ℕ) :
    positivePrefix (fun k => if k.Coprime 210 then 1 else 0) n = (coprimePrefix n : ℝ)
```

[Period.lean](lean/LegendreP2/Proofs/G15/Period.lean)

```lean
theorem coprimePrefix_period (n : ℕ) : coprimePrefix (n + 210) = coprimePrefix n + 48
```

[Period.lean](lean/LegendreP2/Proofs/G15/Period.lean)

```lean
theorem coprimePrefix_band (n : ℕ) :
    35 * coprimePrefix n ≤ 8 * n + 53 ∧ 8 * n ≤ 35 * coprimePrefix n + 45
```

[Period.lean](lean/LegendreP2/Proofs/G15/Period.lean)

```lean
theorem wheelJumpError_bounds (n : ℕ) (after : Bool) :
    -53 ≤ wheelJumpError n after ∧ wheelJumpError n after ≤ 53
```

[Period.lean](lean/LegendreP2/Proofs/G15/Period.lean)

```lean
theorem wheelJumpError_oscillation (n m : ℕ) (s t : Bool) :
    |wheelJumpError n s - wheelJumpError m t| ≤ 106
```

[Period.lean](lean/LegendreP2/Proofs/G15/Period.lean)

```lean
theorem wheelJumpError_extrema : wheelJumpError 199 true = 53 ∧ wheelJumpError 11 false = -53
```

[Classes.lean](lean/LegendreP2/Proofs/G15/Classes.lean)

```lean
theorem wheelValue_dilate (j d n : ℕ) (hd : d ∣ 210) :
    wheelValue j d n = if d ∣ n ∧ (n/d).Coprime 210 then classWeight j d else 0
```

[Classes.lean](lean/LegendreP2/Proofs/G15/Classes.lean)

```lean
theorem wheel_prefix_count (j d n : ℕ) (hd : d ∣ 210) :
    positivePrefix (wheelValue j d) n = classWeight j d * (coprimePrefix (n/d) : ℝ)
```

[Classes.lean](lean/LegendreP2/Proofs/G15/Classes.lean)

```lean
theorem wheel_prefix_explicit (j d n : ℕ) (hd : d ∣ 210) :
    positivePrefix (wheelValue j d) n ≤ classWeight j d *
      min ((n : ℝ)/d) ((8*((n : ℝ)/d)+53)/35)
```

[Classes.lean](lean/LegendreP2/Proofs/G15/Classes.lean)

```lean
theorem wheel_class_values (j d : ℕ) (hd : d ∣ 210) :
    periodMean (wheelValue j d) (210^2) = classWeight j d * 8 / (35*d) ∧
    positivePrefix (wheelValue j d) d = classWeight j d ∧
    positivePrefix (wheelValue j d) (199*d) = classWeight j d * 47
```

[Price.lean](lean/LegendreP2/Proofs/G15/Price.lean)

```lean
theorem signed_moments_price (R C : ℝ) (hR : 1 < R) (j : ℕ) (hj : j ≤ 1) :
    let S := gramSupport R C
    (gram S)^2 * (∑ m ∈ lcmSupport S, (m : ℝ)^j * |lcmCoeff S (selbergCoeff S) m|) ≤
      (wheelPrice ⌈R⌉₊ ⌈C⌉₊ j : ℝ)
```

[Euler.lean](lean/LegendreP2/Proofs/G15/Euler.lean)

```lean
theorem zeroth_moment_euler_one (T : Finset ℕ) (B : ℕ)
    (hB : 0 < B) (hT : ∀ p ∈ T, B < p) :
    (∏ p ∈ T, (1 + 2 / ((p : ℝ) * (p-1)))) ≤ Real.exp (2 / (B : ℝ))
```

[Euler.lean](lean/LegendreP2/Proofs/G15/Euler.lean)

```lean
theorem zeroth_moment_euler_wheel (T : Finset ℕ) (K : ℕ) (t : ℝ)
    (hK : 0 < K) (ht : 0 < t) (hT : ∀ p ∈ T, 210*(K+1) < p)
    (hcop : ∀ p ∈ T, Nat.Coprime 210 p) :
    (∏ p ∈ T, (1 + 2 / (((p : ℝ)-1) * (p : ℝ)^t))) ≤
      Real.exp ((2*(1+1/(210*(K+1) : ℝ))) * ((48/210 : ℝ) * ((210*K : ℝ)^(-t)/t)))
```

[Euler.lean](lean/LegendreP2/Proofs/G15/Euler.lean)

```lean
theorem first_moment_euler_tail (T : Finset ℕ) (B : ℕ) (t : ℝ)
    (hB : 0 < B) (ht : 0 < t) (hT : ∀ p ∈ T, B < p) :
    (∏ p ∈ T, (1 + ((p : ℝ)+1) / (p*(p-1)) / (p : ℝ)^t)) ≤
      Real.exp ((1 + 2/(B : ℝ)) * ((B : ℝ)^(-t) / t))
```

</details>

## 3. 证据等级

- **严格，Lean 与 Nanoda**　已核对骨架的定理头、`SelbergAPI.moments` 的类型，以及本目录 25 条公开定理的逐条公理输出。G5 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。构建日志会回放只读骨架中的占位警告，验收脚本单独导出了已交付定理实际使用的闭包，确认 25 个目标均有证明体。单线程 Nanoda 以三项公理白名单检查了 45,007 个声明，原始结果为 `Checked 45007 declarations with no errors`，用时 41.74 秒。[公理输出](AXIOMS.txt) · [验收日志](verification.log)
- **严格，整数／有理计算**　44100 项周期枚举、两阶四个 Euler 上包及 37 个二进块的精确分数可由脚本重放。证书输出为 `Verified 16 periodic classes, both Euler quadratics and 37 dyadic maxima.`
- **书面证明未复核**　从大素数约数卷积、实端点分部求和到快速价格程序的整条语义连接见第 2 节。已核对舍入方向及冻结数值；这条连接仍缺独立的端到端 Lean 复核。它不在 G5 的假设中。

## 4. 未完成与风险

G5 没有遗留假设。有限半径的 `signed_moments_price` 可直接在 Lean 使用。较大半径的快速多项式与二进表通过有理脚本复核，其中从类质量的卷积估计到表内具体有理系数及二进最大值的整条证书尚未装成 Lean 定理。G25/G28 若在核内使用这些快速价格，还需完成该连接。G4c 的精细 $L^2$ 盒界、实际 $q$ 格的其他收费及总装配由相应任务负责。
