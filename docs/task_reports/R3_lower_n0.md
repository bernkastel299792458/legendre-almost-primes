# R3　平方窗口中两个素因子的显式阈值

## 1. 结论

在题设接受 T1 解析修补的前提下，保留上下两侧 Rosser 权，得到 **$L_0=1777$、$n_0=\lceil e^{888.5}\rceil$**，认证余量大于 $1.0797\times10^{-5}$。
允许在部分上筛块改用显式 Selberg 平方权，最好通过的结果是 **$L_0=1385$、$n_0=\lceil e^{692.5}\rceil\approx5.61\times10^{300}$**，认证余量大于 $2.18184\times10^{-5}$。
对每个 $n\ge n_0$，结论是开区间 $(n^2,(n+1)^2)$ 中存在 $\Omega(a)\le2$ 的整数，素因子按重数计。两份证书都覆盖整个半直线，均未使用 RH/GRH。
这些阈值是本次搜索得到的充分条件。整数二分检验了选定参数附近的相邻整数；参数空间仍有其他选择。

## 2. 依据

### 通过的认证

取 $x=n^2$、$h=2n$、$L=\log x$。整数区间 $(x,x+h]$ 与题目开区间中的整数完全相同。表中 $n_0$ 一律是 $\lceil\exp(L_0/2)\rceil$，十进指数列显示舍入前的对数。余量是 Richert 不等式右端除以 $hV(x^\alpha)$ 后的**保守下界**，所列正数均向下截断。

| $L_0$ | 精确的 $n_0$ | $\log_{10}\exp(L_0/2)$ | 认证余量 $>$ | 使用的杠杆和输出 |
|---:|---:|---:|---:|---|
| 20000 | $\lceil e^{10000}\rceil$ | 4342.945 | 0.00694094 | T1 原认证、80 个上筛块、全局盒型数。[T1 输出](../T1_review_stageD/certify_ledger.txt) |
| 8516 | $\lceil e^{4258}\rceil$ | 1849.226 | 0.00032269 | 沿用四个 T1 秩乘子，按本块水平数完整盒型，重选上下水平、分块与离散壳层。[参数](cert_original.json) · [输出](cert_original.log) |
| 1777 | $\lceil e^{888.5}\rceil$ | 385.871 | 0.000010797 | 上下均为 Rosser 权。单侧盒型平方根、三个秩乘子、奇数支撑、外素数稀疏、逐块选参。[参数](pure_final.json) · [输出](certified_pure.log) |
| **1385** | **$\lceil e^{692.5}\rceil$** | **300.749** | **0.0000218184** | 250 个上筛块中 99 个采用双线性 Selberg 平方权，计入权在二进盒中的衰减；对保留的分盒 Rosser 块细分壳层。[参数](final_params.json) · [逐块认证输出](certified_final.log) |

最后一行取 $\alpha=0.1185,\ \beta=0.4818$。13 个分盒 Rosser 项含下筛在内。下界主项为 $0.91614293253629\ldots$，上界主项为 $0.91264036543375\ldots$；两者已计加权壳层损失 $0.00064071144477\ldots$。余项合计小于 $0.003480748631$，坏平方与末端点小于 $2.853\times10^{-69}$。共有 2132 个选中正单项，双线性与平方项所需的最大充分单调性阈值为 242。相同选参规则在相邻整数 1384 的账本为 $-0.00002323686747\ldots$；这只说明该次计算的下界无法保证正性。[最终二分日志](final_integer_search.log)

### 保留 T1 权时如何减少损失

1. **只固定一侧的盒型。** 左右大素数计数向量 $i,j$ 确定整条圆整序列。检查 Rosser 条件和贪心分配，再赋予盒内对称化系数，得到元素介于 0 与 1 的矩阵 $B_{ij}$。任选较小的一侧，其非空类型和空类型合计至多 $P$，由容量 $\min(\mu,\sigma-\mu)$ 的整数背包计出。独立随机符号将整个矩阵**精确**分解成单侧模至多 1 的乘积，总系数质量至多 $\min(P,\sqrt{3P})$。这保留了可供引理 B 使用的双线性结构，且不需要枚举随机符号。完整证明包括总奇偶及共同大素数因子的处理。[矩阵证明](pattern_proof.md) · [有理检验](check_patterns.log)
2. **用一次区间条件处理两个比较。** 小前后缀都非空时，极大性与排序合起来就是 $\lfloor M/m\rfloor < P^+(n_S)\le P^-(m_S)-1$。两个阈值指示之差只付一次秩模和的次数。两个剩余 Rosser 比较照旧。按非空与奇偶分类后总变差上界为 $2+4V+2vV+8vV^2$。其增长次数从四降到三，且小素数比较所需的秩还受 $z_0$ 限制。[秩界及分类](cert_proof.md)
3. **在分离之前利用真实支撑。** 奇筛中若末位受约束，则 $d\,p_{\rm last}^2<D$。若倒数第二位受约束，则 $d\,p_{\rm prev}^2/p_{\rm last}<D$。后一比值至少为 $25/3$，因为前一个奇素数为 5、7 或至少为 11。单素数下筛由 $z\le\sqrt D$ 另处理。因此 $d<3D/25$。这同时缩小双曲线 $mn$ 和末轴 $n$ 的上限。对奇倍数用 $\lfloor X/(2qd)+1/2\rfloor$ 精确计数，平移只给 Fourier 字符乘 $(-1)^k$。把 $q$ 并入一侧时，其可能取值数还节省至多比例 $\min(1,1.26/(t_0L_0))$，其中 $t_0$ 是本块 $q$ 指数的左端。账本分别处理 Cauchy–Schwarz 的对角、非对角和 Fejér 常数项。[单项推导](cert_proof.md)
4. **只为实际新增的第一失效边界付壳层。** 对较早的约束要求圆整后仍通过，在最后一个受约束素数处同时要求真值通过、圆整失败。每个素数盒作离散 Mertens 上界，截短末盒按实际宽度计。同盒出现 $j$ 次可用 $1/j!\le2^{1-j}$，程序在整数动态规划中保留后一因子。截尾使用真素数的严格降序。盒宽按 $\theta L/L_0$ 增大，同一有理上界对所有 $L\ge L_0$ 有效。上筛可选 $z_j\le z$，必要时在 $\sigma/3$ 下方截断首层。直接块使用原权，壳质量为零。[壳层证明](shell_proof.md) · [实现](shell_cert.py) · [小例和 T1 对照](shell_checks.log)

### 上筛块的 Selberg 备选

下筛和 Richert 权保持上述构造。上筛每块仍可选择 Rosser。另一选择是用 $\big(\sum_{d\mid a}\lambda_d\big)^2$，其中 $d<R=x^r$，$d$ 的素因子均小于 $z=x^\alpha$，$\lambda_1=1$。主项为 $h/(qG)$，$G=\sum_{d<R,\ d\mid P(z)}\mu^2(d)/\varphi(d)$。按 $\operatorname{rad}(n)$ 收集 $1/n$ 给出 $r\le\alpha$ 时 $G\ge rL$。在 $r>\alpha$ 时减去带有 $z\le p<R$ 因子的调和质量，并按块内真实端点作 Mertens 分部求和，得到 $G/L$ 的统一正下界。

写 $g=(d_1,d_2)$，对除 $g$ 后的互素条件再作 Möbius 展开，写成 $d_1=gea,\ d_2=geb$。相位尺度成为 $X/(ge^2)$，两个因子轴分别除以 $ge$。引理 B 的每个正单项按各自的 $g,e$ 指数求和；最慢者也有 $g^{-5/4}e^{-3/2}$。在原始 $d_i$ 的二进盒内先提出 $\lambda_{d_i}$ 的显式模上界，这利用了权在截点 $R$ 附近减小的事实。所有缩放仍在同一原盒内进行。完整论证及独立小例见[双线性 Selberg 证明](selberg_bilinear.md)和[核验输出](selberg_bilinear_checks.log)。另有按绝对值求和的[直接 Selberg 备选](selberg_proof.md)。

### 单调性与复算

每个候选文件给定有理参数和完整相邻端点。程序验证对 $[\alpha,\beta]$ 无缝覆盖、筛函数适用范围、素数界起点、双线性内轴及相位尺度。对正单项 $CL^k e^{\rho L}$，除以 $hV(z)\ge c e^{L/2}/L$ 后，逐项要求 $L_0(1/2-\rho)\ge k+1+b$；$b$ 为所选分离项额外的增长次数。直接计数、平方整除以及 $y=(x+h)^\beta$ 的最末端点分别处理。壳表、允许的盒型计数、外素数密度、Selberg 主项和权幅界都已在全域取保守一侧。不同估计的选择可以由浮点数或球中值决定，入账使用所选有效上界的整个 Arb 球。

在本任务目录运行下列 PowerShell 命令。认证依赖项目环境的 python-flint、NumPy 和只读交接包中的 `k2/p2_explicit/p2_n0_certify.py`。搜索另外使用 SciPy。输入文件 SHA-256 与实际运行秒数在认证输出首尾。

```powershell
$py = 'D:\UGit\AI4S\.venv\Scripts\python.exe'
& $py -B -X utf8 cert_ledger.py cert_original.json
& $py -B -X utf8 cert_ledger.py pure_final.json
& $py -B -X utf8 cert_ledger.py final_params.json
& $py -B -X utf8 check_patterns.py
& $py -B -X utf8 shell_checks.py
& $py -B -X utf8 selberg_bilinear_checks.py
& $py -B -X utf8 ablation.py final_params.json
& $py -B -X utf8 limit_model.py
```

三份 R3 正式证书单次运行约 10–20 秒，取决于并行负载。在同一目录可从头重做最低点的参数选择。前两条产生相同 250 个区间的六组浮点候选；接下来的三条分别在可证账项上逐块择优、微调筛水平与 Selberg 截点、细分保留的壳层并二分。最后一条再独立读取参数文件。一次实测各阶段依次约为 18、71、100、80 秒，加上最后的独立认证。

```powershell
& $py -B -X utf8 opt_pool.py 1400 --alpha .1185 --beta .4818 -n 250 --z .013 .019 --theta .5 1.15 --shrink --balanced --weighted
& $py -B -X utf8 opt_pool.py 1400 --alpha .1185 --beta .4818 -n 250 --z .016 --theta .75 --offset .55 1.7 --shrink --balanced --weighted
$pool = (Get-ChildItem -Name -Filter 'opt_pool_1400_*.json')
& $py -B -X utf8 -u merge_cert.py @pool --L 1400 --auto --out weighted_pool_best.json
& $py -B -X utf8 -u tune_local.py weighted_pool_best.json --L 1375 --radius --out tuned_selberg.json
& $py -B -X utf8 -u merge_cert.py tuned_selberg.json --L 1385 --auto --selected-shell 4 --out final_params.json
& $py -B -X utf8 cert_ledger.py final_params.json --verbose
```

日志保留了负余量及候选的选择记录。两份对照证书可直接使用已保存参数。原四秩乘子的二分约 91 秒；纯 Rosser 路线的最终二分约 46 秒，1776 的同组余量为负。[浮点池](opt_pool_1400.log) · [预算变体](opt_pool_1400_offsets.log) · [逐块合并](weighted_pool_search.log) · [局部搜索](tune_selberg.log) · [原四秩对照](cert_original_search.log) · [纯 Rosser 二分](pure_final_search.log)

### 浮点搜索与路线尺度估计

以下是选参时的单组**浮点**结果。搜索使用近似壳层、建议的 Vaaler 截断与余项预算。各行都和最终合并的参数有别。

| 浮点试点 $L$ | $\alpha,\beta$ | 浮点 margin | 搜索输出 |
|---:|---|---:|---|
| 1550 | .117, .482 | +0.00311048 | 双线性 Selberg，余项只用单位权幅。[日志](opt_1550_balanced.log) |
| 1450 | .1185, .482 | +0.00184275 | 加入 Selberg 二进盒权幅。[日志](opt_1450_weighted.log) |
| 1400 | .1185, .4818 | −0.00052606 | 单组 $\zeta=.016,\theta=.75$、预算倍数 1.7；随后逐块比较所有候选。[日志](opt_pool_1400_offsets.log) |

为估计路线的潜力量级，另把所有块理想化为同一总水平 $T$，允许任意比例分解，去掉分盒和分离损失。引理 B 中三个基本幂指数为 $T-\kappa$、$T-v/2$、$(1+T+\kappa)/4+v/2$；在最优内轴 $v$ 与截断 $\kappa$ 处三者相等，给出模型节省 $c=1/2-(6T+1)/9$。用连续 Richert 主项和**一个假设的总误差** $C L^p e^{-cL}$ 估计交点。下面全部是**浮点情景**；$C,p$ 既未从实际账本拟合，也不构成路线下界。[模型脚本](limit_model.py) · [输出](limit_model.log)

| 模型 $(C,p)$ | $(1,0)$ | $(1,1)$ | $(10,2)$ | $(100,3)$ |
|---|---:|---:|---:|---:|
| 交点的 $\log_{10} n$（浮点） | 32.5 | 83.5 | 159.0 | 236.8 |

保留这条振荡和估计和 Richert 权，我估计继续优化后，**$n$ 仍在十的几百次方这一尺度**。带两、三次对数损失的示例给 $10^{159}$ 至 $10^{237}$；假设只有一次且 $C=1$，才降至约 $10^{83}$。计算覆盖的原文口径为 **$n^2\le10^{31}$，即 $n\le10^{15.5}$**。两、三次对数损失的示例在 $n$ 上还差约 144–221 个数量级。目前最强证书的实际差距是 $300.749-15.5=285.249$ 个数量级；在 $x=n^2$ 上则是 $601.498-31=570.498$ 个数量级。若将题中的 $10^{31}$ 直接当作 $n$ 的比较刻度，差约 269.749 个数量级。[Campbell，Lemma 2.1](https://arxiv.org/html/2603.10356v1)

## 3. 证据等级

- **严格**。上表各行的有理分块、整数动态规划、200 位 Arb 数值不等式与全区间单调性；R3 新增的矩阵恒等式、秩比较、奇数支撑界及 Selberg 分解有随附推导。有限枚举另用于检验实现。
- **书面证明未复核**。依任务前提采用 T1 解析修补、交接引理 B 与其中引用的线性筛、Vaaler 及振荡积分估计。原作者计算与整个外部解析证明链未在 R3 独立重证。壳层素数输入使用 Vanlalngaia 两个推论；Corollary 20 的强常数只在其适用区间使用。[T1 解析输入](../T1_review_stageD/evidence_support.md) · [Vanlalngaia，Corollaries 1、20](https://math.colgate.edu/~integers/r11/r11.pdf)
- **浮点**。网格推荐、候选优劣搜索和路线极限情景。每个声称通过的最终参数文件可以单独认证。
- **未核实**。全参数族的最优阈值、负余量以下的不可达性，以及这些文献结论的端到端形式化。

## 4. 未完成与风险

**下一步最值得做的是给直接 Rosser 上筛的每个二进模数区间做支撑计数。** 最终 139 个直接块贡献约 0.0022491 的余项，占总余项约 65%；99 个双线性 Selberg 块约为 0.0009364，剩余上、下分盒块合计约 0.0002953。当前直接块仅用了全局 $d<3D/25$ 和外素数 $q$ 的密度。可按最小的一个或两个奇素因子分类，用末位或倒数第二位的 Rosser 不等式分别限制每个 $d$ 区间中真正出现的模数数目，再把该计数送入引理 B 的对角项与 Fejér 常数项，重选各块水平。这针对目前最大的实测扣减。[逐块账本](certified_final.log)

固定最终参数做过一个对照：让 Selberg 余项只使用 $|\lambda_d|\le1$，归一化余量变为 $-0.0186841$；禁用全部 Selberg 块则为 $-0.0236474$。这些是冻结参数后的账本差异。精确优化权的全域极限仍无下界证明。[对照脚本](ablation.py) · [对照输出](ablation.log)

保留了 T1 的 $Q=2$、$\varepsilon=2.8\times10^{-4}$。仅用大筛限处更紧的 Mertens 比值替换整个 BJS 归纳常数，涉及对中间筛限的适用性，本次结果未依赖此替换。这里的“认证”指在任务指定的解析输入上通过完整数值账本。
