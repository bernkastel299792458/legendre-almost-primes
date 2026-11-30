# G10 · R23 连续标签与混合首败边界

## 1　结论

R23 的交付入口是 `LegendreP2.Proofs.G10.averaged_boundary`，适用于上下两棵树、任意有限筛顶与全部首败深度。
它保留骨架的全部原前件，包括内部端点的 `PositiveRatio`。没有附加子引理参数。
另给出纯连续模型的全深度 `averaged_boundary_continuous`，其中 $K=1$ 的端点比值由显式势函数证明。
两个声明及 12 项中间结果的公理闭包只含 `propext`、`Classical.choice`、`Quot.sound`。Lean 默认内核与独立 con-ron 均接受导出的证明。[主证明](lean/LegendreP2/Proofs/G10/AveragedBoundary.lean) · [公理原始输出](AXIOMS.txt) · [双内核日志](verification.log)

## 2　依据

**最终定理。** 命名空间为 `LegendreP2.Proofs.G10`，下列两个声明均位于同一文件。第一个声明与冻结骨架从 `theorem` 至结论逐字相同，另有 Lean 类型一致性检查。证明只从骨架取定义。R1b 用来将筛主项改写为边界质量。R23 的起点已经是 `boundaryMass`，因此本证明可直接从那一项展开。[原始骨架](lean/LegendreP2/Skeleton/SieveRosser.lean) · [交付定理](lean/LegendreP2/Proofs/G10/AveragedBoundary.lean)

```lean
theorem averaged_boundary (side : TreeSide) (c B z Y K : ℝ)
    (hc : 0 < c) (hB : 3 ≤ B) (hz : 3 ≤ z) (hK : 1 ≤ K)
    (hglue : B < z → c = Real.log B * oddEuler B)
    (hdom : ∀ p ∈ oddPrimes (min B z), Real.log p ≤ c/oddEuler p)
    (hratio : PositiveRatio (if z ≤ B then fun t => min 1 (c/t)
                               else tagPotential c B) K (tagTop c B z))
    (hs : (if side = .upper then 1 else 2 : ℝ) ≤ Real.log Y / tagTop c B z) :
    tagMean c B z (fun t => boundaryMass side (oddPrimes z) t Y) ≤
      oddEuler z * layerSum side K (Real.log Y / tagTop c B z) (oddPrimes z).card

theorem averaged_boundary_continuous (side : TreeSide) (c B z Y : ℝ)
    (hc : 0 < c) (hz : 3 ≤ z) (hzb : z ≤ B)
    (hs : (if side = .upper then 1 else 2 : ℝ) ≤ Real.log Y / tagTop c B z) :
    tagMean c B z (fun t => boundaryMass side (oddPrimes z) t Y) ≤
      oddEuler z * layerSum side 1 (Real.log Y / tagTop c B z) (oddPrimes z).card
```

**假设。** R23 的 `hc,hB,hz,hK` 给正性及参数域，`hglue` 固定混合接点，`hdom` 是原签名的标签下界，`hratio` 是实际模型在所有内部端点的比值界，`hs` 给上树或下树的起始域。R23 只估计标签首败质量，故本证明也适用于没有使用 `hdom` 的更大参数族。纯连续推论只需其声明中的四项假设。没有把 P4b、R1b、Dusart、RH 或 GRH 作为额外输入。一般混合模型的调用者仍需给出原前件 `hratio`。

**证明分解。**

1. 把每个子集的首败贡献写为有界可测函数。按基数把实际迭代积分分层，借已证的 Rosser 边界奇偶性消去不受检的层。删除最大素数 $p$ 会交换上下树，把对数预算 $d$ 变为 $d-t_p$，并提取系数 $1/p$。有限和、独立坐标换序及无关坐标消去给出对子筛顶 $p$ 的精确递推。[分层](lean/LegendreP2/Proofs/G10/Layers.lean) · [最大素数拆分](lean/LegendreP2/Proofs/G10/Peel.lean) · [坐标换序](lean/LegendreP2/Proofs/G10/Depends.lean) · [实际递推](lean/LegendreP2/Proofs/G10/Recurrence.lean)
2. 记 $V_p=V_o(p)$。连续坐标越过阈值 $a>0$ 的加权质量恰为 $\min(V_p,c/a)-\min(V_p(1-1/p),c/a)$。这些差沿素数望远镜相加，再并入高区真对数原子。所得有限测度为 $\nu=\sum_{p<z}(V_p/p)\,\mathrm{law}(t_p)$（只取奇素数）。对 $0<a\le b\le\mathrm{top}$ 恰有 $\nu([a,b))=W(a)-W(b)$。这保留了等号失败的原子。[连续坐标](lean/LegendreP2/Proofs/G10/TagMass.lean) · [拼接和区间](lean/LegendreP2/Proofs/G10/TerminalHybrid.lean) · [首层](lean/LegendreP2/Proofs/G10/FirstLayer.lean)
3. 对每个最大素数，子筛顶满足 $0<\mathrm{top}_p\le t_p$，父端点比值也在子筛顶成立。先在子链用归纳假设产生真实因子 $V_p$，然后用层函数的反单调性，将 $(d-t_p)/\mathrm{top}_p$ 放宽为 $d/t_p-1$。这样外层求和正好是上一步的有限测度。对每一层分别证明了适用半轴上的非负性、反单调性、有限支撑和平移后的可积性。[子端点](lean/LegendreP2/Proofs/G10/Subcut.lean) · [各层正则性](lean/LegendreP2/Proofs/G10/LossRegularity.lean)
4. 偶层取 $b=\mathrm{top}$，奇层深度至少三时取 $b=\min(\mathrm{top},d/3)$。令 $r=d/b$，以 $W(b)$ 归一化并反演 $y=d/t$，闭区间 $[r,T]$ 的质量至多 $KT/r-1$。递减非负函数的超水平集是初区间，对这些区间的质量作比较，得到原子系数 $K-1$ 和连续密度 $K/r$，即骨架中的 `rosserStep`。奇短段再用 $W(d/3)/W(\mathrm{top})\le 3K/s$。最后按正确奇偶求和。[反演测度](lean/LegendreP2/Proofs/G10/TerminalMeasure.lean) · [积分换元](lean/LegendreP2/Proofs/G10/LayerIntegral.lean) · [正算子](lean/LegendreP2/Proofs/G10/Operator.lean) · [一步比较](lean/LegendreP2/Proofs/G10/StepBound.lean) · [全深度归纳](lean/LegendreP2/Proofs/G10/LayerInduction.lean)

**端点核对。** 全连续例 $B=z=4, c=2, d=15/2, K=1$ 只有素数 3。上树首次失败等价于 $v\ge 3/5$，首败质量为 $2/15$，与上盖相等。混合例 $B=3,z=4,Y=27,c=\log 3,K=3/2$ 的末位条件恰取等号，故整个原子 $1/3$ 计入。若 $d/3=\mathrm{top}$，半开区间为空。连续标签在顶端可能出现的单点是零测集。直接由 `Real.log_exp` 将任意原始水平转成 $d=\log Y$ 的预算，未要求 $Y>0$。[单素数积分](lean/LegendreP2/Proofs/G10/OnePrime.lean) · [V10 审阅](../V10_review_skeleton/audit_sieve.md)

**复现。** 在任务目录运行以下命令。第一条逐模块串行构建。第二条核对冻结签名、运行公理查询、导出公用证明闭包，并依次交给 Lean 与 con-ron 检查。固定版本是 Lean v4.35.0 和 Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`。[串行构建](verify_modules.py) · [签名、公理与内核复核脚本](verify_r23.py)

```powershell
& 'D:\UGit\AI4S\.venv\Scripts\python.exe' -X utf8 -B verify_modules.py
& 'D:\UGit\AI4S\.venv\Scripts\python.exe' -X utf8 -B verify_r23.py
```

在 `lean` 目录运行 `lake build LegendreP2.Proofs.G10.AveragedBoundary` 得到 `Build completed successfully (9065 jobs).`。主模块本身耗时 112 秒，该次 Lake 调用墙钟 127.46 秒。17 个 G10 模块全部由单模块调用串行构建，成功日志中的模块时间合计 646 秒（不含试编失败与 Lake 启动开销）。审计模块构建为 `Build completed successfully (9067 jobs).`，这里的 jobs 包含既有依赖缓存。[主模块日志](build-logs/AveragedBoundary.log) · [验收模块日志](build-logs/Verification.log)

单独执行 `lake env lean -j1 LegendreP2/Proofs/G10/Verification.lean` 耗时 33.32 秒。对 14 项实际声明导出同一个 212,368,051 字节证明闭包，用时 31.79 秒，SHA-256 为 `5f9f8bc0aabbf68c29c9b7d43b8d0f587a92e6b3b9bd9c654e8af53c6d77f012`。Lean 重放返回 `Lean default kernel accepts the solution`（27.87 秒），con-ron 返回 `con-ron: accepted 36512 declarations (--verified)`（5.11 秒），退出码均为 0。[公理原始输出](AXIOMS.txt) · [完整验收日志](verification.log)

## 3　证据等级

- **严格（形式证明）**　R23 冻结陈述及全深度纯连续推论通过签名核对、公理审计与双内核重放。14 项声明均无 `sorryAx`。Lake 重放冻结依赖时打印的 `sorry` 提示属于原骨架，单独导出 G10 定理可核实其实际依赖。[公理原始输出](AXIOMS.txt) · [复核日志](verification.log)
- **严格（手算）**　全连续单素数例的 $2/15$ 与混合等号例的原子质量 $1/3$ 都由首检阈值直接计算。一般端点与层界已分别在 Lean 内证明。[单坐标积分](lean/LegendreP2/Proofs/G10/OnePrime.lean) · [半开区间恒等式](lean/LegendreP2/Proofs/G10/TerminalHybrid.lean)
- **书面来源**　R1 给出混合测度，V2 检查端点和独立性，M1 给出拼接，S5 记录证书中的使用方式。[R1 §2](../R1_review_repair/audit_hybrid.md) · [V2](../V2_review_hybrid/REPORT.md) · [M1](../M1_merge_repair_into_R3/integration.md) · [S5](../S5_greaves_end_to_end/MAIN_S5.md)

## 4　未完成与风险

R23 本身已完成，无待消除的临时前件，原陈述无需修正。V10 指出的两种 $K$ 的第 64 层数值范数、网格外推及几何尾属于后续证书。R23 的 `layerSum` 保留实际有限深度。按照派工约定保留冻结骨架。整编时用 G10 的同签名定理填入 `RosserAPI.averaged`，再复核主定理的证明闭包。[V10 对 G10/G11 的审阅](../V10_review_skeleton/REPORT.md)
