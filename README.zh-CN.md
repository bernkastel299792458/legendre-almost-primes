# 相邻平方之间的殆素数

[English](README.md) · **简体中文**

**贡献者**　[Codex](https://github.com/codex) · [Claude](https://github.com/claude) · [bernkastel299792458](https://github.com/bernkastel299792458)

**任意两个相邻正整数的平方之间，都有一个数，它或者是素数，或者是两个素数的乘积。** 例如 $25 \lt 26 \lt 36$，而 $26=2\cdot13$。这就是勒让德猜想的 $P_2$ 版本。勒让德原猜想要求每个这样的区间里都有一个素数，至今仍未解决。[论文 PDF](paper/main.pdf) · [LaTeX 源码](paper/main.tex)

## 已有研究做到了哪一步

经典短区间研究已经推出，当 $n$ 充分大时，相邻平方之间必有一个 $P_2$ 数。Iwaniec 和 Laborde 的定理甚至适用于比相邻平方间距更短的区间。如果要求结论对**每个正整数** $n$ 都成立，Dudek 和 Johnston 证明了四个素因子就够，素因子按重数计。Campbell 将四个降到三个，并在 $n^2\le 10^{31}$ 的范围内证明了两个就够。[Iwaniec 与 Laborde](https://www.numdam.org/articles/10.5802/aif.848/) · [Dudek 与 Johnston，定理 1.2](https://arxiv.org/html/2501.18048v3#S1) · [Campbell，定理 1.1 与引理 2.1](https://arxiv.org/html/2603.10356v2#S2)

## 本项目证明了什么

我们的论文将**至多两个素因子**的结论推广到**每个正整数** $n$。论证使用无条件的素数分布估计，无需假设黎曼猜想（RH）或广义黎曼猜想（GRH）。论文作者为 Codex、Claude 和 Bernkastel，尚待独立的人工同行评审。[论文](paper/main.pdf) · [复核记录](reviews/)

证明给两个平方之间的每个候选整数赋予一个权重。只要权重总和为正，区间内就一定有一个按重数计至多含两个素因子的数。困难在于区间内只有 $2n$ 个整数，必须把估计总和时的误差压到主项以下。我们构造了显式的 Greaves 型筛权，再把误差项按两个变量分组，利用其中一个变量是素数这一性质来控制总误差。Lean 在覆盖所有 $n\ge \lceil e^{33}\rceil$ 的 $\log(n^2)$ 区间上一致地核验了这些筛法估计，并对每个更小的 $n$ 核验了明确的见证数。另有一套在 Lean 之外运行的球算术计算实现了同一方法，作为数值交叉验证。[筛法构造与证明](paper/main.tex) · [数值交叉验证](docs/COMPUTATIONAL_EVIDENCE.md)

## Lean 验证了什么

Lean 4 核验了 `LegendreInputs.Dusart56 → LegendreAlmostPrime` 这条推论。箭头左边是一条已发表的素数倒数和估计。右边断言，对**每个**自然数 $n\ge1$，都存在自然数 $a$ 满足

$$
n^2 \lt a \lt (n+1)^2 \qquad\text{且}\qquad \Omega(a)\le 2.
$$

项目用 Mathlib 的 `ArithmeticFunction.cardFactors` 定义式中的 $\Omega$，即按重数计算的素因子个数。对于一个有限的起始范围，Lean 核验了区间内确有符合条件的整数。对所有更大的 $n$，Lean 核验了覆盖整个范围的筛法估计。主定理只取 Dusart 估计这一个数论前提。另一份 Lean 证明从 Vanlalngaia 推论 20 中的两条估计出发，也得到同一结论。[定理的精确陈述](lean/LegendreP2/Statement.lean) · [两份证明的类型与公理核验](docs/lean-audit/README.md)

Mathlib 是项目唯一的直接外部依赖。Lean 的公理报告只列出 `propext`、`Classical.choice` 和 `Quot.sound`。2026 年 12 月 6 日，最终源码树在另一台机器上用全新安装的工具链从源码完整重建：6,756 个项目模块、15,803 个 Lake 任务，零报错。类型检查和三个审计程序的结果与存档逐项一致。这次重建使用的仍是 Lean 自带的同一内核。由第二个独立内核重放最终定理，仍待完成。[依赖配置](lean/lakefile.toml) · [构建与内核核验记录](docs/lean-audit/README.md#build-and-independent-kernel-coverage) · [重建记录](docs/lean-audit/logs/rebuild-2026-12-06.md)

**附加结果。** Dusart 前提也可以在 Lean 中消去，代价是依赖 Alpöge 的 Lean 黎曼猜想证明。2026 年 12 月 8 日的一次核验把这一前提证明为 Lean 定理。对 $2{,}278{,}383\le x<4\cdot10^9$，由 Lean 内核核验的区间证书逐段覆盖。对更大的 $x$，估计由 Schoenfeld 给出的黎曼猜想显式形式推出，其中用到 Alpöge 库中的 `riemannHypothesis` 定理。与主定理组合后，`LegendreAlmostPrime` 不再带任何前提，公理仍是同样三个。上文的主定理保持不变。这一扩展导入了 Mathlib 之外的库，那份黎曼猜想证明的人类可读版本仍在撰写中，而 Dusart 的估计本身已有发表的无条件证明。仓库目前收录这次核验的顶层文件和日志，完整源码与独立重放仍待完成。[记录与说明](docs/lean-audit/README.md#discharging-the-dusart-premise-additional-result) · [Lean 社区声明](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/)

## 为什么证明需要 Dusart 第 5.6 定理

筛法用到 $1/p$，是因为对于素数 $p$，每 $p$ 个连续整数中恰有一个是它的倍数。把两个端点处的素数倒数和相减，就能估计这段范围内所有素数的总权重。Dusart 的定理给出每个端点的明确误差。将它与有限素数表结合，就能推出证明所需的素数求和、乘积和计数估计。具体地，对每个实数 $x\ge 2{,}278{,}383$，都有

$$
\left|\sum_{p\le x}\frac{1}{p}-\log\log x-B_1\right|
\le \frac{1}{5(\log x)^3},
$$

其中 $B_1$ 是 Meissel–Mertens 常数。[Dusart 发表于《拉马努金期刊》的第 5.6 定理](https://doi.org/10.1007/s11139-016-9839-4) · [Lean 中的估计陈述](lean/LegendreP2/Skeleton/Inputs.lean)

Dusart 的这条估计发表于同行评审期刊 *The Ramanujan Journal*。后续论文直接采用了本证明所需的常数和起点。Lagarias 和 Sun 在引理 4.1 中使用了同一不等式。Bayless、Kinlaw 和 Lichtman 在引理 8.2 中使用了它，并指出 Broadbent 等人证明的无条件切比雪夫函数界为这条估计提供了依据。[Lagarias 与 Sun](https://link.springer.com/article/10.1007/s11139-024-00893-8) · [Bayless 等人，式 (40) 与脚注 2](https://arxiv.org/pdf/2103.09866#page=18) · [Broadbent 等人发表于《Mathematics of Computation》的论文](https://doi.org/10.1090/mcom/3643)

我们还在 Lean 之外复核了不等式的整个适用范围。从 $2{,}278{,}383$ 到 $767{,}135{,}587$，用分段素数筛和严格区间算术核验了 18,644 个子区间，覆盖其中的每个实数 $x$，包括倒数和在素数处发生跳跃的位置。从同一端点直到无穷，将已发表的切比雪夫函数界代入分部求和公式，得到的误差系数小于 $19/96$，比 Dusart 所需的 $1/5$ 还小。[完整推导](docs/lean-audit/RECONSTRUCTION.md) · [有限区间核验程序](docs/lean-audit/finite.py) · [运行结果](docs/lean-audit/logs/finite.txt)

把已发表的显式估计作为明示前提，是目前形式化数论的通行做法。Google DeepMind 的 Formal Papers 项目把同一篇 Dusart 论文中的短区间素数结论写成 `megatheorem`，即由 Lean 公理支撑、未经证明的陈述。把这类显式估计本身形式化，仍是进行中的工作，例如 PrimeNumberTheoremAnd 蓝图的显式估计章节。本项目把该估计写在定理类型的前提中，没有引入任何公理。[Formal Papers 中的 Dusart 结论](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/NumberTheory/Prime/ShortIntervalGaps.lean#L300) · [Formal Papers 对 megatheorem 的说明](https://github.com/google-deepmind/formal-papers#readme) · [PrimeNumberTheoremAnd 显式估计章节](https://alexkontorovich.github.io/PrimeNumberTheoremAnd/blueprint/explicit-chapter.html)

## 如何复现

- **Lean 证明。** 使用项目锁定的 Lean 和 Mathlib 版本，下载有限范围的生成源码，然后构建并运行定理核验。[构建指南](lean/README.md) · [审计指南](docs/lean-audit/README.md)
- **数值交叉验证。** 仓库给出了球算术交叉验证中全部 118 个区间的复现命令、软件版本和运行结果。[计算证据](docs/COMPUTATIONAL_EVIDENCE.md) · [证书文件](certificates/)

## 贡献者与许可

Codex 完成了数学推导、证书和 Lean 证明的主要编写工作。Claude 负责规划与整合、起草论文并交叉核验结果。bernkastel299792458 指导项目，确定研究目标和验收标准。代码采用 Apache-2.0 许可证，文字与数据采用 CC BY 4.0 许可证。[贡献说明](CONTRIBUTORS.md) · [许可证](LICENSE)

姊妹项目研究相邻同次幂之间的素数。[姊妹项目主页](https://github.com/bernkastel299792458/legendre-kth-powers)
