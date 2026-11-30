# G20　原支撑、硬窗与梯形窗的 Fourier 估计

## 1　结论

- B5a `originalHard_bound` 的前件是 B1。两个端点合计的常频费用为原支撑模质量除以 `K+1`。
- B5b `hardFourier_bound` 的前件是 B1。硬窗的有限频和同时保留端点差分折扣与两个 Fejér 端点项。
- B6 `smoothFourier_bound` 的定理签名无额外参数。`SmoothBound` 自身要求整盒单频上界及费用级数可和。
- 三条定理的声明头均与骨架逐字一致，八个证明模块已逐个编译通过。
- 三条证明均通过 Lean、Nanoda 与 con-ron 核验，公理仅有 `propext`、`Classical.choice`、`Quot.sound`。

## 2　依据

所有定理在命名空间 `LegendreP2.Proofs.G20` 中，下面的标识符来自 `open LegendreP2.Skeleton`。三个最终定理的完整 Lean 陈述为

```lean
theorem originalHard_bound (h : VaalerBound) : OriginalHard
theorem hardFourier_bound (h : VaalerBound) : HardBound
theorem smoothFourier_bound : SmoothBound
```

逐条与 [Oscillation.lean](lean/LegendreP2/Skeleton/Oscillation.lean) 的声明头核对，命题使用同一批定义。B5a、B5b 的唯一额外输入均为签名列出的 `h : VaalerBound`，包含 Vaaler 权在开区间 (0,1) 上的界和覆盖所有实数（含整数跳点）的逐点误差界。

端点与系数可在单位单点盒手算校对。取两轴权均为 1，X=θ=0，l=1/2，K=1，单频价取 1。B5a、B5b 左端都是 1/2，常频为 1/2，Fejér 非零频两端合计 1/2，正弦项为 1/π。B6 再取 s=1/2，几乎处处的锯齿差为 −1/2，故左端为 1/2。每个正频的最小折扣为 2/(πk)，右端为 (4/π²)Σₖ₌₁^∞ 1/k² = 2/3。

**B5a**　[OriginalHard.lean](lean/LegendreP2/Proofs/G20/OriginalHard.lean) 展开 Vaaler 多项式，频率 k 的正弦差是原实权两个复变换之差的虚部。两端的近似误差用 B1 分别乘原权绝对值，展开后得到绝对权变换的实部，每端的常数项为 Σ|w|/(2(K+1))。取模后合并，保留了原支撑上的常频。

**B5b**　[HardFinite.lean](lean/LegendreP2/Proofs/G20/HardFinite.lean) 对复权估计两端误差，并在正弦主项取模前作差。[Frequency.lean](lean/LegendreP2/Proofs/G20/Frequency.lean) 用共轭权控制负频率，公共平移只贡献单位模因子。两个端点直接相加给出两倍单频价，沿长度 l 对相位求导则多出 πkl/(u₀v₀) 的折扣。权分别乘 u₀/u、v₀/v 后仍满足原控制条件。[HardFourier.lean](lean/LegendreP2/Proofs/G20/HardFourier.lean) 在笛卡尔积上调用有限和估计，把常频的模质量化成两轴模质量的乘积。

**B6**　[SmoothSeries.lean](lean/LegendreP2/Proofs/G20/SmoothSeries.lean) 使用周期原函数 P(x) = ({x}²−{x}+1/6)/2。端点 0 和 1 处的多项式值相同，所以 P 连续。它的右导数在整数处也等于骨架选定的锯齿值。Mathlib 的二阶 Bernoulli 余弦级数给出 P 在每个端点的值，两端相减得到单模数的积分正弦级数。[SmoothBoxSeries.lean](lean/LegendreP2/Proofs/G20/SmoothBoxSeries.lean) 将该等式乘分离复权，交换有限盒求和与积分，再对两个平移作差。

[SmoothFrequency.lean](lean/LegendreP2/Proofs/G20/SmoothFrequency.lean) 在每个平移位置沿用 B5b 的单频差分估计，得到前两种折扣。对正弦项沿平移方向取原函数后，出现四个余弦端点 X、X+s、X+l、X+l+s，均在上盖的相位区间中。权分别乘 u/u₁、v/v₁ 后仍受原模控制，给出第三种折扣 u₁v₁/(πks)。[SmoothFourier.lean](lean/LegendreP2/Proofs/G20/SmoothFourier.lean) 用命题已有的 `Summable` 对每频的最小费用求和，最后除以正的平均长度 s。l=0、空支撑和任意实平移均在陈述范围内。三条证明均无需 RH、GRH 或 Dusart56。

非形式证明对应 [S7 §1](../S7_close_to_130/FOURIER_PROOF.md) 与 [S8 §1](../S8_close_seam/CERT_S8.md)。审阅所指出的全相位与两轴重新加权要求保留在骨架的 `FrequencyMajorant` 定义中。[V10 审阅](../V10_review_skeleton/REPORT.md)

从本任务目录执行下列 PowerShell 命令可复现。第一条对每个模块单独运行 `lake build LegendreP2.Proofs.G20.<模块名>`，记录实际墙钟耗时与退出码。第二条重新执行三条 `#print axioms`，按定理名导出证明闭包并串行重放。[编译脚本](build.py) · [核验脚本](verify.py)

```powershell
& 'D:\UGit\AI4S\.venv\Scripts\python.exe' -X utf8 -B build.py
& 'D:\UGit\AI4S\.venv\Scripts\python.exe' -X utf8 -B verify.py
```

使用 Lean 4.35.0 与 Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`。下表为本次各模块最终成功构建的墙钟秒数，含 Lake 启动与导入检查，退出码均为 0。

| 证明模块 | 秒 | 原始日志 |
|---|---:|---|
| OriginalHard（B5a） | 53.28 | [构建](build_OriginalHard.log) |
| HardFinite | 55.68 | [构建](build_HardFinite.log) |
| Frequency | 64.63 | [构建](build_Frequency.log) |
| HardFourier（B5b） | 64.30 | [构建](build_HardFourier.log) |
| SmoothSeries | 60.18 | [构建](build_SmoothSeries.log) |
| SmoothFrequency | 62.22 | [构建](build_SmoothFrequency.log) |
| SmoothBoxSeries | 58.92 | [构建](build_SmoothBoxSeries.log) |
| SmoothFourier（B6） | 63.70 | [构建](build_SmoothFourier.log) |
| Audit（三个公理清单） | 54.35 | [构建](build_Audit.log) |

对三个最终定理逐一执行 `#print axioms`，结果均为 `[propext, Classical.choice, Quot.sound]`。依赖闭包中没有 `sorryAx`。编译导入的原骨架含占位声明，故 Lake 日志会重放其警告；上面的依赖检查针对 G20 最终证明本身。[原始公理输出](AXIOMS.txt)

`leanexport` 用 129.41 秒导出三个具名定理的合并闭包，共 289,632,038 字节，SHA-256 为 `acbb3566dfc22b80c60f86d141f785aa7623a13ed79b8eaa5bad87b8ca9e8b5b`。Nanoda 启用三项公理白名单，53.54 秒后输出 `Checked 47503 declarations with no errors`，输出中核到了全部三个定理名。con-ron 用同一份导出文件，以 `--verified --jobs=1` 重放，27.46 秒后输出 `accepted 45525 declarations`。两次退出码均为 0。[完整核验日志](verify.log)

## 3　证据等级

| 编号 | 证据等级 | 假设范围 |
|---|---|---|
| B5a | 严格，Lean 内核证明 | 显式 B1 |
| B5b | 严格，Lean 内核证明 | 显式 B1；`HardBound` 内含单频上界 |
| B6 | 严格，Lean 内核证明 | 无额外参数；`SmoothBound` 内含单频上界和 `Summable` |

## 4　未完成与风险

G20 三条引理均已完成，未发现需要修改的骨架陈述。整合 B5a、B5b 时须传入 B1。将 B5b 或 B6 用于具体证书行时，调用方仍需为该布局的所有正频率、整个相位区间和允许的分离权证明 `FrequencyMajorant`。B6 的具体可和性与数值尾界还需由调用方给出。
