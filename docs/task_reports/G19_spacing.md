# G19　离散倒数相位间距与加权 Cauchy 不等式

## 1. 结论

- B3b 的 `spacing_bound` 给出整个整数区间 $(U,R]$ 上的倒数相位和估计，保留骨架的常数及两项取小。该定理没有外部假设参数。
- B4a 的 `weightedSingle_bound` 保留骨架的唯一显式前件 `h : Spacing`。代入本组 B3b 就得到对任意复权成立的 `weightedSingle`。
- 两个声明均沿用骨架定义、名称和参数顺序。数学核对未发现需要修改的陈述，证明均未使用 RH、GRH 或 Dusart。
- 六个模块全部串行构建通过。两条定理均通过 Lean、Nanoda 与 `con-ron --verified` 核验，公理依赖仅为 `propext`、`Classical.choice`、`Quot.sound`。

## 2. 依据

**最终声明。** 两个文件均在命名空间 `LegendreP2.Proofs.G19` 中，且 `open LegendreP2.Skeleton`。下列为逐字对照的完整声明头。`Spacing` 与 `weightedSingle` 直接取自原骨架。[骨架](lean/LegendreP2/Skeleton/Oscillation.lean)

| 编号 | 完整 Lean 声明 | 文件 | 显式假设参数 |
| --- | --- | --- | --- |
| B3b | `theorem spacing_bound : Spacing` | [Spacing.lean](lean/LegendreP2/Proofs/G19/Spacing.lean) | 无 |
| B4a | `theorem weightedSingle_bound (h : Spacing) : weightedSingle` | [Weighted.lean](lean/LegendreP2/Proofs/G19/Weighted.lean) | 仅 `h : LegendreP2.Skeleton.Spacing`，由本组 B3b 消去 |

为便于核对作用域和求和端点，两条声明使用的原骨架命题展开如下。

```lean
def Spacing : Prop := ∀ U R G : ℝ, 0 < U → 2*U ≤ R → 0 < G →
  ‖∑ j ∈ fullAxis U R, fourierE (-G/j)‖ ≤ spacingPrice U R G

def weightedSingle : Prop := ∀ (U R Y : ℝ) (I J : Finset ℕ) (a b : ℕ → ℂ),
  0 < U → 2*U ≤ R → 0 < Y → I ⊆ fullAxis U R → (∀ v ∈ J, 0 < v) →
  ‖singleSum I J a b Y‖^2 ≤ (∑ u ∈ I, ‖a u‖^2) *
    ∑ v ∈ J, ∑ w ∈ J, ‖b v‖ * ‖b w‖ *
      (if v = w then ((fullAxis U R).card : ℝ)
       else spacingPrice U R (Y*|(v : ℝ)⁻¹-(w : ℝ)⁻¹|))
```

**B3b 的离散间距。** 记 $e(t)=\exp(2\pi it)$、$a=G/R^2$、$b=G/U^2$、$\lambda=2G/R^3$，取 $p=\lfloor U\rfloor+1$、$q=\lfloor R\rfloor$。若 $p>q$，和为空。若 $p\le q$，先在 $p\le n<q$ 上取增量，再单独计入末项 $e(-G/q)$ 的模 1。因此每个增量的两个端点都落在原轴。增量 $g(n)=G/[n(n+1)]$ 属于 $[a,b]$。对 $p\le i<j<q$，恒等式

$$
g(i)-g(j)=G(j-i)\left(\frac{1}{ij(i+1)}+\frac{1}{j(i+1)(j+1)}\right)
\ge \lambda(j-i)
$$

给出严格递减性和间距。这里每个分母都是三个正数的乘积，三个因子都不超过 $R$。若 $\sqrt\lambda\ge1/10$，由 $R/U\ge2$ 得 $5b/\sqrt\lambda=(5/2)(R/U)^2R\sqrt\lambda\ge R$，足以支付区间项数。[增量与常数估计](lean/LegendreP2/Proofs/G19/Reciprocal.lean) · [S2 §1 引理 1](../S2_bilinear_upgrade/TYPE_II.md)

若 $\sqrt\lambda<1/10$，取 $\delta=\sqrt\lambda/\sqrt\pi$。按 $j=\lfloor g(n)+1/2\rfloor$ 分带，恰为半整数的增量归入较大中心。每一带是连续整数段。离中心至少 $\eta>0$ 的半带上，用 $c(t)=(1-e(t))^{-1}=1/2+(i/2)\cot(\pi t)$ 作分部求和。$c$ 的实部恒定，虚部单调，总变差等于两端虚部之差的绝对值。两端模与变差之和至多 $1/2+1/(\pi\eta)$，另一侧由共轭得到同界。[半带分部求和](lean/LegendreP2/Proofs/G19/HalfBand.lean) · [整数平移和共轭](lean/LegendreP2/Proofs/G19/Strips.lean)

零号带既可整体取 $\eta=a$，也可按 $g(n)<\delta$ 切出至多 $1+\delta/\lambda$ 项。取小后零号带代价至多 $3/2+\min(1/(\pi a),2/\sqrt{\pi\lambda})$。正整数带的中心区至多 $1+2\delta/\lambda$ 项，加上两侧半带，每带至多 $2+4/\sqrt{\pi\lambda}\le(5/2)/\sqrt\lambda$。正整数带至多 $\lfloor b+1/2\rfloor\le2b$ 条。最后加回末项的 1，就得到 `spacingPrice` 中的 $5/2$、取小项及 $5b/\sqrt\lambda$。[分带计数](lean/LegendreP2/Proofs/G19/Bands.lean) · [末项装配](lean/LegendreP2/Proofs/G19/Spacing.lean)

**B4a 的外轴与内轴。** 置 $T=\mathrm{fullAxis}(U,R)$，$S_u=\sum_{v\in J} b_v e(Y/(uv))$。Cauchy–Schwarz 给出 $|\sum_{u\in I}a_u S_u|^2\le(\sum_{u\in I}|a_u|^2)(\sum_{u\in I}|S_u|^2)$。只有第二个因子利用非负性和 $I\subseteq T$ 扩到 $T$。展开模平方后，第 $(v,w)$ 对的系数是 $b_v\overline{b_w}$，相位为 $Y(v^{-1}-w^{-1})/u$。对角 $v=w$ 给 $|T|$。异点由正数 $G=Y|v^{-1}-w^{-1}|$ 调用 B3b，必要时取共轭。逐对取模即得骨架中的 $|b_v||b_w|$，允许合并系数大于 1。V5 给出了 $A_{21}=9072/9025$ 的例子。[B4a 证明](lean/LegendreP2/Proofs/G19/Weighted.lean) · [S2 §1 引理 2](../S2_bilinear_upgrade/TYPE_II.md) · [V5 最小公倍数权的二次矩](../V5_review_greaves/BILINEAR_AUDIT.md)

**两个手算核对。** B3b 取 $U=1/4,R=1/2,G=1$。满足 $2U=R$，两端向下取整均为 0，$(U,R]$ 没有自然数，故左端为 0，右端各项非负。B4a 取 $U=1,R=2,Y=2,I=\{2\},J=\{1\},a_2=2,b_1=3$。此时整轴恰为 $I$，相位为 $e(1)=1$，左端为 $6^2=36$，右端唯一的对角项给 $2^2\cdot3^2\cdot1=36$。第二例同时核对左开右闭、对角项和模大于 1 的权。

V10 的 B3b、B4a 两行分别指出末项须单付、扩轴须在展开二阶矩以前执行。上述证明逐项落实了这两点。V10 的「整体缺口」还要求后续整块振荡与逐窗收据在同一模型计价，属于下游应用。[V10 独立审阅](../V10_review_skeleton/REPORT.md)

**串行复验。** 使用本工程固定的 Lean 4.35.0 和 Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`。从任务根运行下列命令。前六次 Lake 调用逐个构建本组模块。随后审计脚本逐字比较声明，检查与骨架的 Lean 类型相等，检验 `weightedSingle_bound spacing_bound` 的装配，并将两个最终声明分别导出给 Nanoda 与 `con-ron --verified`。[验收脚本](verify_g19.py)

```powershell
$env:LEAN_NUM_THREADS = '1'
Push-Location lean
foreach ($module in 'Reciprocal','Bands','HalfBand','Strips','Spacing','Weighted') {
  & "$env:USERPROFILE\.elan\bin\lake.exe" build "LegendreP2.Proofs.G19.$module"
  if ($LASTEXITCODE -ne 0) { throw "Build failed for $module" }
}
Pop-Location
& 'D:\UGit\AI4S\.venv\Scripts\python.exe' -X utf8 -B verify_g19.py
```

| 复验项目 | 关键输出与耗时 |
| --- | --- |
| 六个模块的串行构建 | 上述六个 `lake build` 目标均退出 0。Lake 报告的模块编译耗时依次为 Reciprocal 37 秒、Bands 43 秒、HalfBand 31 秒、Strips 34 秒、Spacing 40 秒、Weighted 36 秒。 |
| 声明对照、装配与 `#print axioms` | 声明头逐字相同。Lean 的两个类型相等检查及 B4a 装配检查均通过，`lake env lean -j1 --stdin` 退出 0，耗时 42.792 秒。两条声明均仅依赖 `[propext, Classical.choice, Quot.sound]`。[原始输出](AXIOMS.txt) |
| B3b 导出、Nanoda、con-ron | 导出耗时 33.612 秒。Nanoda 检查 28,135 条声明，耗时 18.202 秒。con-ron 接受 26,624 条声明，耗时 3.248 秒。三步均退出 0。 |
| B4a 导出、Nanoda、con-ron | 导出耗时 27.794 秒。Nanoda 检查 17,026 条声明，耗时 7.336 秒。con-ron 接受 15,802 条声明，耗时 1.862 秒。三步均退出 0。 |

两个导出的证明闭包分别以本组命名空间下的最终定理为根。审计日志记录了完整根名、SHA-256、核验器输出及各步退出码。[逐根核验日志](verification.log)

## 3. 证据等级

- **严格（手算）**　两个小实例只用了有理运算、整数端点及 $e(1)=1$。
- **严格（B3b）**　`spacing_bound : Spacing` 的完整证明通过 Lean 及两个外部内核。公理审计通过。
- **严格（B4a）**　`weightedSingle_bound (h : Spacing) : weightedSingle` 的完整证明通过同样三重核验。Lean 另行检查了将 B3b 传给 B4a 后所得的无条件 `weightedSingle`。

## 4. 未完成与风险

本组两条引理均已完成，唯一显式前件由本组 B3b 提供。下游 B7 在整合时使用 `LegendreP2.Proofs.G19.weightedSingle_bound LegendreP2.Proofs.G19.spacing_bound` 即可取得 `FourierAPI.weighted` 所需的证明。原骨架仍保有占位声明，本次交付在指定的 G19 命名空间中。
