# S3　现有筛权与引理 B 的账本工程

## 1. 结论

混合筛认证到 **$L_0=994$**，即对每个整数 $n\ge\lceil e^{497}\rceil$，开区间 $(n^2,(n+1)^2)$ 内都有一个按重数计 $\Omega(a)\le2$ 的整数。相对 V3 降低 **296**。  
纯 Rosser 筛认证到 **$L_0=1302$**，即 $n\ge\lceil e^{651}\rceil$，相对 V3 降低 **317**。两条结论均不使用 RH 或 GRH。  
全半直线归一化余量分别大于 **$2.9824\times10^{-5}$** 和 **$6.6355\times10^{-5}$**。同一配方在 993 和 1301 的余量分别小于 **$-3.5584\times10^{-5}$** 和 **$-1.2081\times10^{-5}$**。[混合证书](certificates/hybrid_all.log) · [纯筛证书](certificates/pure_all.log)  
孤立改动中，混合筛收益最大的是按真实 $q,d$ 矩形计数（44）；纯筛收益最大的是沿 $mn<AD$ 的双曲线求和（61）。最低值是本次搜索中通过的充分阈值，全参数空间的最优值未知。

## 2. 依据

### 单项消融与叠加

每一行只开启所列改动。基准为 V3 的独立包络、壳及原 492 行配方。数值列的链接各含一对端点的球、主项、三类余项、坏平方、导数富余和最终符号断言。降幅统一相对同族基准。平方权专有的三个开关在纯筛上也有独立重放。

| 改动及单文件开关 | 混合 $L_0$ | 降幅 | 纯 Rosser $L_0$ | 降幅 |
|---|---:|---:|---:|---:|
| V3 独立全账基准 `base` | [1290](certificates/hybrid_base.log) | 0 | [1619](certificates/pure_base.log) | 0 |
| 每个 $q$ 盒用 16 段倒数素数和数支撑 `prime` | [1256](certificates/hybrid_prime.log) | 34 | [1591](certificates/pure_prime.log) | 28 |
| 直接 Rosser 用两个实轴及奇整数计数 `direct` | [1246](certificates/hybrid_direct.log) | 44 | [1594](certificates/pure_direct.log) | 25 |
| 分盒 Rosser 按双曲线求正项和 `support` | [1281](certificates/hybrid_support.log) | 9 | [1558](certificates/pure_support.log) | 61 |
| Fejér 三角系数与 $K$ 的上整 `frequency` | [1278](certificates/hybrid_frequency.log) | 12 | [1608](certificates/pure_frequency.log) | 11 |
| 恢复 R1 正驻相项的原分母 `stationary` | [1279](certificates/hybrid_stationary.log) | 11 | [1609](certificates/pure_stationary.log) | 10 |
| 常数频直接在未分片的原支撑计数 `fejer` | [1284](certificates/hybrid_fejer.log) | 6 | [1614](certificates/pure_fejer.log) | 5 |
| Selberg 分母计调和常数与素数计数尾 `harmonic` | [1270](certificates/hybrid_harmonic.log) | 20 | [1619](certificates/pure_harmonic.log) | 0 |
| Selberg 分母按小素数和根基分组 `radical` | [1260](certificates/hybrid_radical.log) | 30 | [1619](certificates/pure_radical.log) | 0 |
| Selberg 权幅计 $(k,d)=1$，前 16 盒显式求和 `coprime` | [1272](certificates/hybrid_coprime.log) | 18 | [1619](certificates/pure_coprime.log) | 0 |
| 导数不利时支付单项解析峰值 `slope` | [1290](certificates/hybrid_slope.log) | 0 | [1619](certificates/pure_slope.log) | 0 |
| 只重新搜索参数与逐块筛种 `tune` | [1277](certificates/hybrid_tune.log) | 13 | [1589](certificates/pure_tune.log) | 30 |
| 只优化非等宽 $q$ 块边界 `partition` | [1286](certificates/hybrid_partition.log) | 4 | [1615](certificates/pure_partition.log) | 4 |
| **全部叠加并重新选参** `all` | **[994](certificates/hybrid_all.log)** | **296** | **[1302](certificates/pure_all.log)** | **317** |

相互作用在常数频上尤其明显。固定旧 $\kappa$ 时，直接支付 Fejér 常数频只省 6 或 5 个单位；重新选参后，分盒行可在原支撑支付该项，同时用更小的 $\kappa$ 降低驻相项。两种 Selberg 分母下界则逐块取大。依据这些依赖关系，孤立降幅不能相加。[逐项证明 §§4–8](PROOFS.md)

### 端点全账与单调性

令 $x=n^2, h=2n, L=\log x$，令 $M$ 为除以 $hV(x^\alpha)$ 的 Richert 余量。受审不等式为 $2\#\{a\in(x,x+h]:\Omega(a)\le2\}\ge hV(x^\alpha)M$。$x+h=(n+1)^2-1$，所以 $M>0$ 即给所需开区间结论。下表为首段端点的近似预算，最后一列对整条半直线给严格下界。上下文中的“分盒上块”只计上筛，下筛另列。

| 最终账本 | $\alpha,\beta$ | 上块数（直接 / 分盒 / 平方） | 已计壳的主项差 | 下筛余项 | 直接上块 | 分盒上块 | 平方上块 | 全域 $M>$ |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| 混合 | .1185, .4818 | 172（98 / 1 / 73） | .00513459 | .00026303 | .00321320 | .00003491 | .00159363 | .000029824 |
| 纯筛 | .116, .484 | 176（96 / 80 / 0） | .00471872 | .00017297 | .00229743 | .00218196 | 0 | .000066355 |

混合筛的 $G/L$ 有有限尺度增益。证书把 $[L_0,\infty)$ 分在偏移 $0,1,5,16,40,80,160,320$ 处分段，最后区间延伸到无穷。每段以左端冻结递减误差，以右端计算正的逆尺度增益；无穷尾将该正增益置零。纯筛直接用一个无限区间。秩乘子的对数次数、Poisson 根号对数、盒数、归一化与净指数在每个正单项上共同检验。最终首段最低导数富余分别约 2.135 和 2.609，单调性判据在这两本上仍有余地。[混合精确参数](parameters/hybrid_all.json) · [纯筛精确参数](parameters/pure_all.json) · [半直线证明](PROOFS.md)

### 搜索范围和复算

筛权只从受审的标签 Rosser 与原 Selberg 平方权中选择，双线性估计使用原引理 B。先尝试改变 $\alpha,\beta$ 和等宽块数；直接与平方候选逐块扫描总水平、内轴及 $\kappa$，再局部加细。随后用分盒候选库调整 $\sigma,\mu,\zeta,\Delta$ 和抽取幂，在原边界的四分之一网格上以最短路选非等宽块，最后用有理坐标搜索和逐行比选定表。试过的等宽网格从 80 至 400 个上块，部分 $\beta$ 接近 $1/2$ 的组合因末块没有可用配方出局。搜索打分用于选见证；证书从选定有理数重新计算，既不读浮点成本，也不信任预存壳质量。各个工程变更的公式、使用位置与证明逐条列在附录。[搜索器](optimizer.py) · [分盒搜索](refine.py) · [块边界](partition.py) · [逐行选参](assemble.py) · [证明附录](PROOFS.md)

在本任务目录执行。只需指定环境中的 NumPy 与 python-flint；下列前两条各自验证通过点、相邻失败点与全半直线。替换 `all` 为表中的开关可重放单项。带 `--dump` 输出参数列名和精确有理行。归档的最终日志由隔离模式从空工作目录调用同一文件生成。

~~~powershell
$py = 'D:\UGit\AI4S\.venv\Scripts\python.exe'
& $py -I -B -X utf8 .\certificate.py hybrid all
& $py -I -B -X utf8 .\certificate.py pure all
& $py -I -B -X utf8 .\certificate.py pure support 1558 --pair
& $py -I -B -X utf8 .\certificate.py hybrid all --dump
& $py -B -X utf8 .\regression.py
& $py -B -X utf8 .\sensitivity.py
~~~

[单文件证书](certificate.py) · [所有成对日志](certificates/) · [可读参数](parameters/) · [搜索数据与运行记录](search_runs/) · [独立有限检查输出](regression.log)

## 3. 证据等级

| 等级 | 范围 |
|---|---|
| **严格** | 在 V3 已审解析输入下，两族所有表列方案的有理参数、标签纪录、向上定点壳及包络、Arb 余量符号和全半直线覆盖。每项新不等式另有书面推导，尚待独立审阅。相邻负球只说明相同配方和计费方法在该整数失效。 |
| **严格** | 小规模有理枚举另核小素数容斥、根基分组、平方权互素排除和双曲线正项和；这些有限检查是回归检验，普遍性由证明附录给出。[检查脚本](regression.py) |
| **书面证明未复核** | 继承 V3 对外部素数积、倒数素数和及 Patel–Yang 积分/Poisson 输入的审阅范围。本次未重建外部论文的全部证明与作者计算，也未做形式化验证。 |
| **浮点** | 参数搜索排名、上面的近似预算以及下面的局部灵敏度外推。[灵敏度输出](sensitivity.log) |
| **未核实** | 全部 Richert 参数、所有可能的分盒或记账方式下的最优阈值。 |

## 4. 未完成与风险

**工程极限的判断。** 冻结最终参数，以首段的余项总额与主项差之比，在 $L_0$ 与 $L_0+8$ 测得对数下降率约 .01261（混合）、.01633（纯筛）。按这段局部斜率外推，若能把**所有**余项再除以 2，约再省 55、42 个单位；除以 10 的乐观外推约为 183、141。混合筛在这个尺度下的主要开销仍是直接上块和平方上块。我把混合筛再到约 $9\times10^2$ 量级视为有条件的工程目标；现有测算没有支持继续大幅下降的确定系数来源。[模型脚本](sensitivity.py)

纯筛的直接与分盒上块费用已接近。其最终表第 105 行 $\zeta=.0102$，必须有 $\zeta L>\log463181$；这张表的标签门槛单独就要求整数尺度至少 1280。混合表相应门槛为 814（第 163 行筛限）。因此纯筛仅靠原表缩减系数，连上述两倍外推都将先碰到适用域；我对继续进入 $1.2\times10^3$ 量级的判断取决于重新布置分盒参数。两个域门槛只约束各自表，全框架的硬下界仍未知。

本次候选采用零频一阶形式，未穷举零频两种形式、所有实参数、微格深度或任意多块的分割。盒型矩阵使用已审的 $\min(P,\sqrt{3P})$ 分离；秩、Möbius 和等损失只按现有有证公式计费。这里没有对任意分片和额外取得一个 $\sqrt{T'}$ 节省。最值得独立复核的是原支撑 Fejér 常数项与非零频绝对权的衔接，以及有限区间 Selberg 分母在最后无穷尾的处理。
