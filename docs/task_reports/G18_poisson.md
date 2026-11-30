# G18　奇格 Poisson、驻相与奇轴单频界

## 1　结论

- B2 的 `oddPoisson_bound` 无条件证明了右闭时间盒、严格开频带的 Poisson 估计，余差常数为 $4+(3/\pi)\log(\beta-\alpha+2)$。
- B3a 的 `oddStationary_bound` 无条件证明了零频的一阶导数界，以及对每个整数频率都成立的二阶导数界。
- B4b 的 `oddSingle_bound` 保留骨架参数 `hp : oddPoisson` 和 `hs : oddStationary`。代入本组前两条定理即得到闭合的 `oddSingle` 证明。
- 三条定理的名字和签名均与骨架逐字相同。证明只使用项目已有定义、F5 的 Vaaler 叶子库和 Mathlib，无 Dusart、RH、GRH 或外部 Poisson 假设。
- Lean 和 Nanoda 均接受同一份证明闭包。三条定理的公理记录只含 `propext`、`Classical.choice`、`Quot.sound`，均无 `sorryAx`。

## 2　依据

### 陈述与文件

以下是命名空间 `LegendreP2.Proofs.G18` 中三条最终定理的完整签名。`oddPoisson`、`oddStationary`、`oddSingle` 均直接引用 [Skeleton/Oscillation.lean](lean/LegendreP2/Skeleton/Oscillation.lean) 的定义。

```lean
theorem oddPoisson_bound : oddPoisson
theorem oddStationary_bound : oddStationary
theorem oddSingle_bound (hp : oddPoisson) (hs : oddStationary) : oddSingle
```

| 编号 | 最终文件 | 假设参数 | 与骨架逐字一致 |
|---|---|---|---|
| B2 | [B2Full.lean](lean/LegendreP2/Proofs/G18/B2Full.lean) | 无 | 是 |
| B3a | [B3a.lean](lean/LegendreP2/Proofs/G18/B3a.lean) | 无 | 是 |
| B4b | [B4b.lean](lean/LegendreP2/Proofs/G18/B4b.lean) | `hp` 为 B2 的结论，`hs` 为 B3a 的结论 | 是 |

### B2 的开频带与余差

令 $a=(U/2-1)/2, b=(U-1)/2, \alpha=2G/U^2, \beta=8G/U^2$。Euler 求和对 $a<j\le b$ 给出两个端点和一个锯齿积分。两端的锯齿绝对值均至多 $1/2$，合计至多 1。若 $G\le U/8$，频带恰为 $\{0\}$，积分余差至多 $\pi/4$，总误差至多 2。[B2.lean](lean/LegendreP2/Proofs/G18/B2.lean)

一般情形选 $m=\lfloor\alpha+1/2\rfloor$，设 $A=\alpha-m, B=\beta-m$。于是 $-1/2\le A<1/2$，中心频率确在原开带中。去掉 $m$ 后，剩余频率恰为 $m+r$，其中 $r$ 是满足 $1\le r<B+1/2$ 的整数。例如 $U=6,G=9$ 给出 $a=1,b=5/2$，时间盒只含 $j=2$，频带恰含 $k=1,2$。Patel–Yang v1 的引理 2.1 陈述采用同样的两个端点约定。原稿第 219、335 行选择 $-1/2< A\le1/2$ 后比较两个频带，在 $A=1/2$ 时两者的零频归属不同。这里的移频直接处理了该等号情形。[整数频带重排](lean/LegendreP2/Proofs/G18/B2Band.lean) · [Patel–Yang v1 源文件，第 212–219、335 行](../T4_literature_check/lit/Patel-Yang-v1__main.tex)

用 Vaaler 有限多项式逼近锯齿。除整数外逐点收敛，整数集为零测集；区间上的一致模界允许对连续权取支配收敛极限。有限级数的正负频逐对展开。带外以实权 $d/(d-k)$ 分部积分，其导数符号固定；带内抽出未加权积分，剩下的积分等于相位指数的端点差除以 $2\pi i$。对每个固定正频，Vaaler 权趋于 1。[积分收敛](lean/LegendreP2/Proofs/G18/PoissonApprox.lean) · [有限展开](lean/LegendreP2/Proofs/G18/B2Finite.lean) · [分部积分](lean/LegendreP2/Proofs/G18/B2Modes.lean) · [逐频费用](lean/LegendreP2/Proofs/G18/B2ModeCost.lean)

乘以 $\pi$ 后估计余差。两端的基本项为 $c(s,r)=|s|/(r|r+s|)$。当 $|s|\le1/2$ 时，$c(s,r)$ 由 $1/(r-1/2)-1/(r+1/2)$ 控制，总和至多 2。若 $B\ge0$，含 $B$ 的一侧至多 $H_{\lceil B\rceil}$，另一侧至多 $2+H_{\lceil B\rceil}$，带内余差至多 $H_{\lceil B+1/2\rceil}$。三处调和数均至多 $1+\log(B-A+2)$。总费用至多 $9+3\log(B-A+2)\le3\pi+3\log(B-A+2)$。若 $B<0$，四组费用之和至多 8。除以 $\pi$，再加上 Euler 端点的 1，即得 B2 的常数。所有有限截断共用同一预算，可传到积分极限。[调和和预算](lean/LegendreP2/Proofs/G18/PoissonCosts.lean) · [极限](lean/LegendreP2/Proofs/G18/B2Limit.lean) · [倒数相位特化](lean/LegendreP2/Proofs/G18/B2Full.lean)

### B3a 与 B4b

B3a 对 $f_k(t)=-G/(2t+1)-kt$ 处理实变量积分。若单调导数保持在 $[s,\infty)$ 或 $(-\infty,-s]$，对 $1/f'_k$ 分部积分得 $1/(\pi s)$。零频取 $s=2G/U^2$。所有频率都有 $f''_k\le-\lambda, \lambda=8G/U^3$。把区间按 $f'_k=s,-s$ 分成三段，切点超出区间时取相应端点。中段长度至多 $2s/\lambda$，两侧各付 $1/(\pi s)$。取 $s=\sqrt{\lambda}/\sqrt\pi$ 得 $4/\sqrt{\pi\lambda}$。[B3a.lean](lean/LegendreP2/Proofs/G18/B3a.lean)

B4b 先在第一轴用 Cauchy–Schwarz，把非负平方和放宽到整盒奇数，再展开为第二轴的有序对。对角用实际奇轴基数；异点令 $G=Y|1/v-1/w|$。B2 给出 Poisson 余差，B3a 给出零频界及正频积分界。正频个数至多 $2\beta$。因 $V/2<v,w\le V$，有 $1/V\le1/v,1/w\le2/V$，每对均满足 $G\le Y/V$。这直接给出原式第四项所需的常数。零频按每行分别向左右枚举奇点，两侧第 $i$ 个点的距离均至少为 $2i$，故每行的倒数距离和至多 $1+\log V\le L$。分别对对角、Poisson 余差、零频、正频四项开方后得到骨架原式。空支撑和半开区间都包含在有限和证明中。[二阶矩](lean/LegendreP2/Proofs/G18/B4bMoment.lean) · [奇轴换元与频数](lean/LegendreP2/Proofs/G18/B4bPairs.lean) · [调和行和](lean/LegendreP2/Proofs/G18/OddHarmonic.lean) · [四项开方](lean/LegendreP2/Proofs/G18/B4bAlgebra.lean) · [S2 原推导](../S2_bilinear_upgrade/PRIME.md)

### 构建与复核

在任务根目录运行以下命令。脚本按依赖次序逐个执行 `lake build LegendreP2.Proofs.G18.<模块>`，再检查三个签名与 B4b 的闭合实例，导出三个具名定理的证明闭包。[verify.py](verify.py) · [Audit.lean](lean/LegendreP2/Proofs/G18/Audit.lean)

```powershell
& 'D:\UGit\AI4S\.venv\Scripts\python.exe' -X utf8 -B verify.py
```

使用 Lean 4.35.0，Mathlib 提交为 `56a005855ea17e0b0958f73ec801ae140b0a1679`。16 个本组模块逐个构建，退出码均为 0，墙钟耗时合计 1103.20 秒。下表是各最终模块在辅助依赖已经构建后的实测耗时。三个签名的源文本比较全部返回 `MATCH`。[签名比对](logs/signatures.txt)

| 验收对象 | 单模块构建秒数 | 原始日志 |
|---|---:|---|
| B2，`B2Full` | 62.32 | [构建记录](logs/build-B2Full.txt) |
| B3a，`B3a` | 71.98 | [构建记录](logs/build-B3a.txt) |
| B4b，`B4b` | 144.93 | [构建记录](logs/build-B4b.txt) |
| 三条接口与 B4b 闭合实例，`Audit` | 71.73 | [构建记录](logs/build-Audit.txt) |

单独执行 `lean -j1 LegendreP2/Proofs/G18/Audit.lean`，37.50 秒得到三条 `#print axioms` 原始记录。按三个全限定名导出闭包用时 26.80 秒，检查器在 274,464,927 字节的导出中定位到三个含证明体的定理。SHA-256 为 `5935e467defe2f83abf1b5582134af9e714eb2f24b919be19bf9c245b8e6a45b`。[公理原始输出](AXIOMS.txt) · [导出记录](logs/export.txt) · [证明体清单与散列](logs/export-targets.txt)

对同一导出，`leanchecker --from-export` 用时 40.34 秒，输出 `Lean default kernel accepts the solution`。独立 Rust 内核 Nanoda 以单线程和三项公理白名单重放，用时 25.71 秒，输出 `Checked 44920 declarations with no errors`。两者退出码均为 0。[Lean 重放日志](logs/leanchecker.txt) · [Nanoda 重放日志](logs/nanoda.txt) · [Nanoda 输出的公理](logs/nanoda-axioms.txt)

## 3　证据等级

- **B2：严格。** 无条件。两个端点约定、半整数移频、有限 Fourier 逼近、统一尾和预算和常数均经 Lean 与 Nanoda 核验。
- **B3a：严格。** 无条件。零频及任意整数频率的估计，连同切点落在端点的情形，均经两内核核验。
- **B4b：严格。** 骨架所列两个前件显式保留，定理证明体经两内核核验。同时，`Audit.lean` 已类型检查无参数实例 `oddSingle_bound oddPoisson_bound oddStationary_bound`。

## 4　未完成与风险

G18 三条引理均已完成。整编时在 `fourierAPI` 的调用处选用本组命名空间中的三条证明。骨架仍在原命名空间保留三个占位；支撑计数作为 `oddSingle` 的显式前件由调用方提供。若用素数密度估计提供计数，须对齐 $(V/2,V]$ 的端点，V10 已记录左闭盒的转换方法。[独立审阅及整体缺口](../V10_review_skeleton/REPORT.md)
