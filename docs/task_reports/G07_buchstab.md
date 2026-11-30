# G07　Buchstab 对角项与坏平方扣费

## 1. 结论

- W2 `buchstab_diagonal` 给出逐整数的精确恒等式。两次 Buchstab 分解后，重复素因子留下系数为 `k.w p` 的对角项，商为 `m / p^2`，筛端为 `p`。
- W3 `bad_square_bound` 对真实平方窗内的 `badTotal` 给出上界，取常数权估计和带曲率的对数平方估计中较小者，覆盖硬窗和梯形窗。
- 两条定理的名字、参数和结论均与骨架逐字一致。两条均无新增假设参数，无须 Dusart56、RH 或 GRH。
- Lean 默认内核与独立内核 con-ron 均接受了同一份导出证明。闭包含两条定理及其依赖，共 27,355 个声明。

## 2. 依据

**W2 的完整 Lean 陈述**　声明位于命名空间 `LegendreP2.Proofs.G07`。[SieveWeight.lean](lean/LegendreP2/Proofs/G07/SieveWeight.lean)

```lean
theorem buchstab_diagonal (k : Greaves) (hk : k.Valid) (m : ℕ) (hm : 0 < m) :
    correctedWeight k m = lowerWeight k m +
      ∑ p ∈ (primeBand m k.z k.Z).filter (fun p => p ^ 2 ∣ m),
        k.w p * siftIndicator (m / p ^ 2) p
```

在 `[k.z,k.Z)` 上由 `hk.cube` 和 F3 的截点引理得到 `k.cut q = q`。第一次对 `m` 用 F3 的 `Greaves.buchstab`，第二次对正商 `m/p` 用同一恒等式。对于 `p<q`，两个标记换序后得到相同的商和筛端，逐项抵消。对于 `p=q`，只有 `p²∣m` 时商还含素因子 `p`。例如 `p=11` 时，若标记带包含 11，则在 `m=121` 和 `m=1331` 上该项的筛指示都为 1，对应的商分别为 1 和 11。左端取等、右端不取等也适用于空带 `z=Z`。两次分解全程使用行参数给出的 `k.w`。[F3 Buchstab 库](lean/LegendreP2/Greaves/Buchstab.lean) · [S1《WEIGHTS》§2，式 (4a)](../S1_greaves_explicit/WEIGHTS.md)

**W3 的完整 Lean 陈述**　声明位于同一命名空间。[SieveSquare.lean](lean/LegendreP2/Proofs/G07/SieveSquare.lean)

```lean
theorem bad_square_bound (n : ℕ) (δ : ℝ) (k : Greaves) (hk : k.Valid)
    (hn : 0 < n) (hδ : 0 ≤ δ ∧ δ ≤ 1/2) (hz : Real.exp 1 ≤ k.z-1)
    (hcut : k.z ≤ ((n:ℝ)^2) ^ (1/3:ℝ)) :
    let x := (n:ℝ)^2
    let tail := k.W * (1 + 1/(n:ℝ)) * x ^ (-(1/6:ℝ))
    let t := Real.log (k.z-1)
    badTotal n δ k ≤ 2*(n:ℝ) * (tail +
      min (k.W/(k.z-1)) (9*k.curve*(k.U-1/3)/(Real.log k.D)^2 *
        (t^2 + 2*t + 2)/(k.z-1)))
```

写 $x=n^2$、$h=2n$、$T=x^{1/3}$、$C=9\,k.\mathrm{curve}\,(k.U-1/3)/(\log k.D)^2$。每个坏整数选一枚带内的平方素因子 $p$。因最小素因子不超过 $p$，费用可用非负的 $\min(k.W,C\log^2 p)$ 控制。窗权在 $\delta=0$ 时是硬窗指示，在 $\delta>0$ 时也介于 0 和 1 之间，因此可直接对硬窗求和。费用的非负上界只用行参数性质推出，W0 无须作为假设传入。[逐整数扣费](lean/LegendreP2/Proofs/G07/SieveSquare.lean) · [S8 曲率修正](../S8_close_seam/CERT_S8.md)

- **小平方 $k.z\le p\le T$**。当 $p^2\mid m$ 时，商落在 $(\lfloor x/p^2\rfloor,\lfloor(x+h)/p^2\rfloor]$ 内。每个平方至多贡献 $h/p^2+1$ 个倍数。把每个 $+1$ 按 $k.W$ 计费，总共至多 $T\,k.W$。主项放大至所有满足该截点的整数，分别用 $1/t^2$ 和 $(\log t)^2/t^2$ 的尾和界。条件 $k.z-1\ge e$ 保证后一个函数在所用区间上递减。Lean 对有限集按最小元归纳，以中值定理比较每项与尾积分函数的下降量，得出骨架中的两项上界。[平方计数](lean/LegendreP2/Proofs/G07/SquareCount.lean) · [有限尾和](lean/LegendreP2/Proofs/G07/SquareTail.lean)
- **大平方 $p>T$**。给每个含大平方的窗口整数 $m$ 选一枚这样的素数，令 $j=m/p^2$。若 $n^2<jp^2$ 且 $q>p$，则 $j q^2\ge(n+1)^2$，故同一 $j$ 在开窗内至多对应一个整数。由 $1\le j\le(x+h)/T^2$ 得到个数上界，按 $k.W$ 支付。它与小平方的取整损失合并后，用恒等式 $T+(x+2n)/T^2=2n(1+1/n)x^{-1/6}$ 得到共同的尾项。[商的单射](lean/LegendreP2/Proofs/G07/SquareCount.lean) · [幂恒等式](lean/LegendreP2/Proofs/G07/SquareScale.lean) · [S1《WEIGHTS》§3，式 (6)、(6a)](../S1_greaves_explicit/WEIGHTS.md)

**复现与运行时间**　使用本工程固定的 Lean 4.35.0 和 Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`。从任务目录运行以下 PowerShell 命令。每次 Lake 调用只构建一个目标，依赖使用现有本地缓存。[逐次编译耗时](build-times.log)

```powershell
Push-Location lean
foreach ($module in 'SquareCount','SquareTail','SquareScale','SieveWeight','SieveSquare','Audit') {
    lake build "LegendreP2.Proofs.G07.$module"
    if ($LASTEXITCODE -ne 0) { throw "Build failed for $module" }
}
Pop-Location
& 'D:\UGit\AI4S\.venv\Scripts\python.exe' -B -X utf8 verify_kernels.py
```

`Audit.lean` 用两条 `type_of%` 检查把新定理直接用在骨架原类型上。脚本还逐字比较两份源码声明，将两次 `#print axioms` 的标准输出原样写入 `AXIOMS.txt`，再定点导出同一份含两条证明体的依赖闭包。导出时逐一检查两条目标的证明记录和所用公理。[类型审计](lean/LegendreP2/Proofs/G07/Audit.lean) · [复核脚本](verify_kernels.py)

本次成功构建的墙钟耗时为 W2 的 `SieveWeight` 39.85 秒、W3 的 `SieveSquare` 41.70 秒、`Audit` 38.51 秒。W3 的三个辅助模块 `SquareCount`、`SquareTail`、`SquareScale` 分别耗时 40.84、23.67、21.92 秒。[W2 编译日志](SieveWeight-build.log) · [W3 编译日志](SieveSquare-build.log) · [汇总编译日志](Audit-build.log)

## 3. 证据等级

| 引理 | 证据等级 | 骨架原有前提 | 新增假设 |
|---|---|---|---|
| W2 | 严格，Lean 证明，源码逐字相同 | `hk`、`hm` | 无 |
| W3 | 严格，Lean 证明，源码逐字相同 | `hk`、`hn`、`hδ`、`hz`、`hcut` | 无 |

两个最终声明的传递公理集合均为 `[propext, Classical.choice, Quot.sound]`，均无 `sorryAx`。单独运行 `#print axioms` 用时 33.11 秒。定点导出用时 25.65 秒，含两个目标的证明体，共 156,844,883 字节，SHA-256 为 `bd1465d02513713fe8f0086bfe0b74b4d6676d03f7609158003e3ac43a0862df`。con-ron 单线程重放用时 13.60 秒，返回 `con-ron: accepted 27355 declarations (--verified)`，退出码为 0。[逐条公理原始输出](AXIOMS.txt) · [重放日志](verification.log)

Lean 默认内核随后用 `leanchecker --from-export` 重放同一文件，用时 26.60 秒，返回 `Lean default kernel accepts the solution`，退出码为 0。[双内核重放记录](verification.log)

## 4. 未完成与风险

G07 两条引理均已完成，均可按骨架原类型接入。W2 供 `lower_le_corrected` 使用，W3 对应 `SelbergAPI.bad` 字段。W3 给出通用坏平方上界，冻结账本中每行的 `badCap` 仍需下游以该行的参数核算。V10 指出了低段部分行使用更细估计。[V10 审阅报告](../V10_review_skeleton/REPORT.md)
