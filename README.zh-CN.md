# 相邻平方之间的殆素数

[English](README.md) · **简体中文**

**贡献者**　[Codex](https://github.com/codex) · [Claude](https://github.com/claude) · [bernkastel299792458](https://github.com/bernkastel299792458)

对每个正整数 $n$，开区间 $(n^2,(n+1)^2)$ 中都存在一个整数 $a$，满足 $\Omega(a)\le 2$。这里 $\Omega$ 按重数计算素因子个数。这是勒让德猜想的 $P_2$ 版本。数学证明使用无条件的素数分布估计，无需假设黎曼猜想（RH）或广义黎曼猜想（GRH）。[论文 PDF](paper/main.pdf) · [LaTeX 源码](paper/main.tex)

**形式化进展（2026 年 12 月 3 日）**　Lean 4 已验证，从 Dusart 已发表的第 5.6 定理可以推出上述结论对**所有正整数**成立。此前待证的五个 S8 窗口均已闭合，最终定理只保留 Dusart 估计这一个显式数学前提。项目与论文迄今由 AI 系统在人类指导下复核，仍待独立的人工同行评审。[Lean 主定理](lean/LegendreP2/Final/S8Progress.lean) · [核验记录](docs/lean-audit/README.md)

```lean
import LegendreP2

#check LegendreP2.S8Progress.main
-- LegendreP2.S8Progress.main : LegendreInputs.Dusart56 → LegendreAlmostPrime
```

项目用 Mathlib 的 `ArithmeticFunction.cardFactors` 定义了 `LegendreAlmostPrime`。声明中可以直接核对正整数条件 $n\ge 1$、开区间两端的严格不等式，以及按重数计算素因子的约定。Lake 配置中唯一的直接外部依赖是 Mathlib。[定理陈述](lean/LegendreP2/Statement.lean) · [依赖配置](lean/lakefile.toml)

## Lean 验证了什么

| 核验项目 | 结果 |
|---|---|
| 总定理 | 审计遍历了 1,423,725 个可达声明。公理报告只列出 `propext`、`Classical.choice` 和 `Quot.sound`。Dusart 估计作为参数写在定理类型中。 |
| 五个 S8 窗口 | 以 $L=\log(n^2)$ 为坐标，$[161,184]$、$[190,198]$、$[200,230]$、$[232,254]$、$[258,265]$ 五个闭区间均已覆盖，包含两端点。每个窗口都有单独的审计日志。 |
| S8 以外的范围 | 有限范围内逐窗给出的整数见证、其余筛法区间，以及最后延伸至无穷的区间，均已接入同一总定理。 |
| 备选证明 | 另一个入口用 Vanlalngaia 推论 20 的第三、第四式推出相同结论。审计遍历 1,423,699 个可达声明，项目中两处 `Dusart56` 定义的引用次数均为零。 |
| 源码构建 | 本次复用了已编译的依赖，重新编译了发布的证明入口。最终源码树从空缓存开始的全量构建仍待核验。 |
| 独立内核复核 | 部分早期证明已有独立内核的复核记录。最终总定理仍待第二个独立内核完整重放。 |

[审计源码、输出与逐窗日志](docs/lean-audit/README.md) · [形式化状态](docs/LEAN_STATUS.md) · [备选证明入口](lean/LegendreP2/Final/Vanlalngaia.lean)

## 为什么采用 Dusart 第 5.6 定理

对每个实数 $x\ge 2{,}278{,}383$，Dusart 的估计为

$$
\left|\sum_{p\le x}\frac{1}{p}-\log\log x-B_1\right|
\le \frac{1}{5(\log x)^3},
$$

其中 $B_1$ 是 Meissel–Mertens 常数。当 $x$ 本身是素数时，求和包含 $p=x$ 这一项。Lean 声明采用相同的起点、端点约定和常数。[Lean 中的输入定义](lean/LegendreP2/Skeleton/Inputs.lean) · [Dusart 第 5.6 定理](https://doi.org/10.1007/s11139-016-9839-4)

Dusart 原证明引用的一条估计有误。Broadbent、Kadiri、Lumley、Ng 和 Wilk 后来证明了所需的无条件切比雪夫函数界。Bayless、Kinlaw 和 Lichtman 在引理 8.2 的式 (40) 及脚注 2 中明确说明了这个问题，以及后续结果如何恢复素数倒数和的估计。[Broadbent 等人的期刊论文](https://doi.org/10.1090/mcom/3643) · [Bayless 等人的引理与脚注](https://arxiv.org/pdf/2103.09866#page=18)

本项目还给出了独立于 Dusart 原证明的复核。从 $2{,}278{,}383$ 到 $767{,}135{,}587$，用分段素数筛、倒数和的整数上下界以及 Arb 区间算术，验证了区间内的每个实数。从上端点起，将已发表的切比雪夫函数界代入分部求和公式，可得误差项 $1/(\log x)^3$ 的系数严格小于 $19/96<1/5$。这两段复核均在 Lean 外完成。[推导与复现说明](docs/lean-audit/README.md) · [有限区间核验程序](docs/lean-audit/finite.py)

## 如何复现

1. **构建 Lean 证明。** 使用项目锁定的 Lean 4.35.0 和 Mathlib 修订版本，先下载有限区间的生成源码，再按说明构建证明入口并运行审计。[Lean 构建指南](lean/README.md) · [审计指南](docs/lean-audit/README.md)
2. **复核数值证书。** 原筛法分四个阶段，118 个区间的 Python/Arb 核验全部通过。仓库保留了 2026 年 11 月 30 日重跑时使用的命令、软件版本、日志和逐区间结果。[计算证据](docs/COMPUTATIONAL_EVIDENCE.md) · [证书与数据](certificates/)
3. **阅读数学证明。** 从论文开始。工作报告记录了筛法的构造、早期使用的阈值、复核意见，以及后来放弃的证明路线。[论文](paper/main.pdf) · [工作报告](docs/task_reports/) · [复核报告](reviews/)

## 贡献者与许可

Codex 完成了数学推导、证书和 Lean 证明的主要编写工作。Claude 负责规划与整合、起草论文并交叉核验结果。bernkastel299792458 指导项目，确定研究目标和验收标准。代码采用 Apache-2.0 许可证，文字与数据采用 CC BY 4.0 许可证。[贡献说明](CONTRIBUTORS.md) · [许可证](LICENSE)

姊妹项目研究[相邻同次幂之间的素数](https://github.com/bernkastel299792458/legendre-kth-powers)。
