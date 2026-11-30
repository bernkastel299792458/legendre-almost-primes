# G06　Greaves 权的非负性与点态上界

## 1. 结论

- W0 `greaves_nonneg` 对每个满足 `p ≥ k.z` 的自然数成立，包括筛限等号和零曲率。
- W1 `greaves_pointwise` 对每个满足 `0 < m`、`(m : ℝ) < k.D ^ k.g` 的整数成立。若按重数计的 `Ω(m) ≥ 3`，修正权至多为零。
- 两个定理使用骨架原定义，保留原签名及原有参数，均无附加假设。W1 使用行自身的曲率和坏平方扣款。
- Lean 编译及公理审计通过，两个证明均无 `sorryAx`。独立内核 nanoda 重放了证明闭包中的 18,048 个声明，报告零错误。

## 2. 依据

**陈述与交付位置。** 下列声明位于命名空间 `LegendreP2.Proofs.G06`，其中 `Greaves`、`correctedWeight` 均来自 `LegendreP2.Skeleton`。[骨架原文](lean/LegendreP2/Skeleton/SieveWeight.lean)

**W0** 的全部前提是 `hk` 与 `hp`。由 \(D^V\le z\le p\) 及 \(D>1\) 得 \(t_p=\log p/\log D\ge V\)。三个候选 \(U-V\)、\(t_p-V\)、\(9\,\mathrm{curve}\,(U-1/3)t_p^2\) 均非负，取最小值后仍非负。[W0.lean](lean/LegendreP2/Proofs/G06/W0.lean)

```lean
theorem greaves_nonneg (k : Greaves) (hk : k.Valid) (p : ℕ)
    (hp : k.z ≤ (p : ℝ)) : 0 ≤ k.w p
```

**W1** 的全部前提是 `hk`、`hm` 与 `hdeg`，预筛成功与否在证明体内分情况处理。[W1.lean](lean/LegendreP2/Proofs/G06/W1.lean)

```lean
theorem greaves_pointwise (k : Greaves) (hk : k.Valid) (m : ℕ)
    (hm : 0 < m) (hdeg : (m : ℝ) < k.D ^ k.g) :
    correctedWeight k m ≤ k.W * (if ArithmeticFunction.cardFactors m ≤ 2 then 1 else 0)
```

F3 的 `Params.w` 将二次项的曲率系数固定为 1。骨架有独立的 `k.curve`，仅要求其非负。为覆盖该参数域，证明沿用 F3 的 `factor_mass`、`first_two_factors` 和严格筛限判据 `Params.lt_cut_iff`，直接在骨架的 `markCharge` 上计费。写 \(C_q=W-w(q)\)。由三重最小值可得 \(w(q)\le W\)、\(w(q)\le t_q-V\)，W0 又给出标记区内 \(w(q)\ge0\)，故每笔扣款非负。[F3 定义](lean/LegendreP2/Greaves/Defs.lean) · [F3 因子引理](lean/LegendreP2/Greaves/FactorMass.lean) · [S1 权的展开与修正](../S1_greaves_explicit/WEIGHTS.md)

1. 未过预筛时，根项和坏平方扣款均为零，修正权至多为零。过筛且存在标记坏平方时，最小素因子 \(p\) 也在 \([z,y)\)。由于 \(\mathrm{cut}(p)\le p\)，商 \(m/p\) 通过该筛限，故至少扣 \(C_p\)。再扣骨架指定的 \(w(p)\)，两笔之和正好为 \(W\)。[W1.lean](lean/LegendreP2/Proofs/G06/W1.lean)
2. 过筛且没有标记坏平方时，若 \(\Omega(m)\le2\)，扣款非负即给出上界 \(W\)。若 \(\Omega(m)\ge3\) 且每个外标记的商都通过筛限，中段素因子恰出现一次，\(r\ge y\) 的素因子则以真实重数贡献非正的 \(v_r(m)(U-t_r)\)。F3 的因子质量恒等式给出总扣款至少为 \(U\Omega(m)-\log_D m\)。严格端点与 \(W+g=3U\) 使此数大于 \(W\)。[Mass.lean](lean/LegendreP2/Proofs/G06/Mass.lean)
3. 若某个外标记的商未通过筛限，则从其中的较小素因子得到严格合格对。取 \(p=\operatorname{minFac}(m)\)、\(q=\operatorname{minFac}(m/p)\)，无标记坏平方保证 \(p<q\)，F3 的首两因子界保证 \(p^2q<D\)。外标记 \(p\) 至少扣 \(C_p\)，外标记 \(q\) 的内和至少扣 \(w(p)\)，因为再除掉 \(p,q\) 后剩余素因子都至少为 \(q\)。这两项属于不同的外标记，总扣款至少为 \(W\)。[Pair.lean](lean/LegendreP2/Proofs/G06/Pair.lean)

**V7 的冻结参数。** 在缩小窗口 \(n=10^6\)，\(m=10^{12}+9=29\cdot66413\cdot519217\)。取 \(D=(10^{12})^{103/200}\)、\(g=(1+\varepsilon)/(103/200)\) 时，\(\varepsilon=10^{-24}\) 给出 \(D^g<m\) 且修正权为正，故该整数违反 W1 的 `hdeg`。改用试验裕量 \(10^{-6}\)，同时重算 \(g,U,V,W,w\)，则同一个 \(m\) 满足严格端点与点态界。在正式调用链上，T2a、T1c 提供同一行的 \(n^2+2n<D^g\)，A1b 用 A0 从 \(m<(n+1)^2\) 得到 \(m\le n^2+2n\)，继而调用 W1。[V7 窗口审阅](../V7_review_S8/window_notes.md) · [F3 两组精确实例](lean/LegendreP2/Greaves/Examples.lean) · [V10 整体缺口审阅](../V10_review_skeleton/REPORT.md)

**复现。** 在 G06 任务目录运行以下命令。脚本逐个构建模块，比较两个源声明头，检查 Lean 类型并原样保存 `#print axioms`，随后只导出这两个目标的证明闭包，按导出文件中的名称索引检查两个证明体，并交给 nanoda。[verify.py](verify.py)

```powershell
& 'D:\UGit\AI4S\.venv\Scripts\python.exe' -B -X utf8 verify.py
```

Lean 4.35.0，Mathlib 固定于 `56a005855ea17e0b0958f73ec801ae140b0a1679`。脚本在 `lean` 目录下依次执行 `lake build LegendreP2.Proofs.G06.<模块>`，设置 `LEAN_NUM_THREADS=1`。下表墙钟时间包含 Lake 的依赖检查。W0、Pair 在首次核查遗留文件时已构建成功，故验收脚本重用其缓存。[完整命令与原始输出](verification.log)

| 模块 | Lake 显示的实际编译时间 | 验收构建墙钟时间 | 退出码 |
|---|---:|---:|---:|
| W0 | 47 秒 | 21.117 秒（缓存） | 0 |
| Pair | 31 秒 | 23.584 秒（缓存） | 0 |
| Mass | 31 秒 | 55.786 秒 | 0 |
| W1 | 33 秒 | 57.040 秒 | 0 |

声明头逐字匹配，Lean 的两次类型比对均通过。类型比对和公理审计共耗时 38.895 秒。两个目标的原始公理输出均为 `[propext, Classical.choice, Quot.sound]`。构建日志中原骨架的占位提示来自被导入的模块，目标定理的证明依赖由各自的公理输出和独立内核重放核实。[AXIOMS.txt](AXIOMS.txt)

`leanexport` 在 22.037 秒内导出 76,032,200 字节，SHA-256 为 `a0a09989df08a4fd8a687d4437d588595fdd06ca047c6cab1e82ea7360bc88cf`。在同一文件内按全名找到 W0、W1 两个定理的证明体。nanoda 使用上述三项公理白名单，遇到额外公理即报错。首次重放通过类型检查，另提示公理打印缺少输出位置；指定标准输出后重放同一文件，得到 `Checked 18048 declarations with no errors`，耗时 7.478 秒，退出码 0。[核验日志](verification.log)

## 3. 证据等级

**严格（W0、W1）**。两个目标均以骨架原陈述在 Lean 内核中证明，并通过 nanoda 独立复核。非负曲率、严格端点、素因子重数与最小素因子坏平方修正均在证明内处理。没有附加的待证参数。[公理输出](AXIOMS.txt) · [核验日志](verification.log)

**严格（既有 F3 验证）**。两组 V7 实例的端点及修正权比较见 F3 的 `V7.frozen_counterexample` 与 `V7.adjusted_check`，其整数分解、素性及符号判定均有 Lean 证明。G06 的全称证明不以实例为前件。[F3 报告](../F3_greaves_pointwise/REPORT.md)

## 4. 未完成与风险

G06 的 W0、W1 均已交付，无待证子引理，也无需修改下游签名。整合时可按上述原签名接入这两个证明。下游对每个具体窗口仍须提供同一套行参数的严格上端界。仓内 `Skeleton/SieveWeight.lean` 的原占位按派工要求保留。本组证明未使用 Dusart、RH 或 GRH。
