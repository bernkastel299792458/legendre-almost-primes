# T4 文献原文核对

## 1. 结论

- BJS v6 的 $109,110$ 和三段 $h(s)$ 核对一致。筛权须注明有限例外素数集 $\mathbb Q$。固定 $\mathbb Q=\{2\}$ 后，同块可共用普通 BJS 筛权。
- Iwaniec 1980 原扫描件已取得。Theorem 1 给出带符号余项、严格分界 $m<M,n<N$ 和片数 $<\exp(8\varepsilon^{-3})$，主项误差含 $e^{K+L}$，上下界均要求 $s\ge2$。前提 W 仍待证明，文献核对未建立无条件 $n_0$。
- Rosser–Schoenfeld (3.6) 原常数为 $1.25506$，认证所用 $1.2601$ 有余量。Vanlalngaia 的原推论是单端点估计，JSTW 所用区间界可直接推出。
- Patel–Yang 的三个常数照录正确。一阶积分界需要补上 Rogers 的单调性条件，交接的相位满足该条件。
- Campbell 确证的有限 $P_2$ 覆盖为 $n^2\le10^{31}$，即 $n\le3\,162\,277\,660\,168\,379$。Chen 正文、Nathanson 定理页、Vaaler 原定理页及 Graham–Kolesnik A.6 尚未取得。

## 2. 依据

对照 [P2_EXPLICIT_N0.md §3、§8](../../handoff/k2/p2_explicit/P2_EXPLICIT_N0.md) 及 [HANDOFF_P2.md](../../handoff/HANDOFF_P2.md)。arXiv 页码从该版 PDF 首页算起，旧刊按印刷页码。RH/GRH 未用于本次核对及下文推导。

| 条目 | 交接材料的写法 | 原文的写法 | 是否一致 | 原文是否取得 |
|---|---|---|---|---|
| 1a BJS Theorem 6、Table 1、(4)、$h$ | $g=1/p,\ D\ge z,z^2$，$C_1\le109,C_2\le110$，三段 $h$ | v6 pp. 4–5，见下列完整假设及 (3)–(11)。表中 $\varepsilon^{-1}=2000$ 一行为 $109,110$，随 $\varepsilon^{-1}$ 递减 | 数值和应用形式一致，原定理允许 $g_n$ 依赖 $n$ | 已取得 [arXiv v6](https://arxiv.org/abs/2207.09452v6) 的 [源码包](lit/BJS-v6.tar.gz) 与 [PDF](lit/BJS-v6.pdf) |
| 1b BJS 权、(28)、Lemma 11 | 权只依赖 $(D,z,\mathbb P)$，可用于 §7 分裂 | (28) 和 Lemma 11 在 pp. 10–11，Prop. 13 在 p. 14。奇偶边界展开及剔除例外素数后的权见下 | 普通权一致，带例外素数时缺 $\mathbb Q$ | 同 1a |
| 1c BJS Lemmas 16–17、38 | §3 无逐条陈述，交接导览提到 Lemma 11 的递推 | Lemmas 16–17 在 pp. 16–17，是素数倒数和。Lemma 38 在 p. 36，是 Chen 筛的 $g(p)=1/(p-1)$ 乘积 | 补录，适用对象见下 | 同 1a |
| 2a JSTW Lemmas 3.3、3.4 | $p<z$ 的 Mertens 双界，$z\ge10^5,\mathbb Q=\{2\},\varepsilon=2.8\cdot10^{-4}$ | v2 p. 7，3.3 给上界 $z>1$、下界 $z\ge285$。3.4 是 (3.9)，证明限于 $3\le u\le z$，p. 8 明说可取 $Q=2$ | 交接应用一致，3.4 字面漏写 $u\le z$ | 已取得 [arXiv v2](https://arxiv.org/abs/2601.15564v2) 的 [源码包](lit/JSTW-v2.tar.gz) 与 [PDF](lit/JSTW-v2.pdf) |
| 2b JSTW Lemmas 3.5–3.6 | $k=2$，权与 (R) | pp. 8–10，3.5 为 $r_k(\mathcal A)\ge W(\mathcal A',\mathcal P,z)/k$，3.6 在 $Q_0(c,\delta)$ 下给 (3.21) | (R) 可由原权推出，原证明有一行涉及带符号权的重计数，见下 | 同 2a |
| 2c JSTW Lemma 3.8 | 半开区间素数倒数和用 $5/(\log a)^3$ | p. 11，$b>a>1000$ 时 $\sum_{a\le p<b}1/p<\log\log b-\log\log a+5/(\log a)^3$ | 一致 | 同 2a |
| 2d JSTW 文献缺口 | 尚无显式良分解筛 | p. 3 §1.1 末，语境是立方窗口从 $P_2$ 到素数。两条备选筛法及原话见下 | 缺口描述有据，推论语境须注明 | 同 2a |
| 3 Campbell | 全部 $n$ 有 $P_3$，历史估算计算覆盖约 $10^{33}$。$P_2$ 超出框架 | v2 Theorem 1.1 p. 2，对每个整数 $n\ge1$，开区间内有 $\Omega(a)\le3$。Lemma 2.1 pp. 3–4 覆盖 $n^2\le10^{31}$ 且给 $P_2$。作者对全范围 $P_2$ 的措辞见下 | 主定理一致，已证明覆盖范围及措辞须更正 | 已取得 [arXiv v2](https://arxiv.org/abs/2603.10356v2) 的 [源码包](lit/Campbell-v2.tar.gz) 与 [PDF](lit/Campbell-v2.pdf) |
| 4 Dudek–Johnston | JNT 278 (2026)，全 $n$ 有 $P_4$ | 作者稿 v3 Theorem 1.2 p. 2，对整数 $n\ge1$，存在 $a\in(n^2,(n+1)^2)$ 使 $\Omega(a)\le4$，重数计。刊本 pp. 726–745 的摘要独立确认结论 | 一致 | 已取得 [arXiv v3](https://arxiv.org/abs/2501.18048v3) 的 [源码包](lit/Dudek-Johnston.tar.gz) 与 [PDF](lit/Dudek-Johnston.pdf)。[期刊页面](https://doi.org/10.1016/j.jnt.2025.05.009) 可读摘要，刊本 PDF 下载返回 403，定理页码采用作者稿 |
| 5 Iwaniec 1980 | 带符号双线性余项，片数 $T(\varepsilon')$，误差 $\ll\varepsilon'+\varepsilon'^{-8}e^K(\log D)^{-1/3}$ | Theorem 1 p. 309，(1)–(2) 在 p. 308，(7)–(9) 见下。$e^{K+L}$，$\ell<\exp(8\varepsilon'^{-3})$，$M,N>1$，上下界均 $2\le z\le\sqrt D$ | 部分一致，适用范围、误差与片数须改 | 已取得 [Mathematical Library 扫描件](https://matwbn.icm.edu.pl/ksiazki/aa/aa37/aa37127.pdf?download=1)，另从 [IMPAN 下载端](https://impan.pl/shop/en/publication/transaction/download/product/102638) 取得 [本地 PDF](lit/Iwaniec-1980.pdf)，目读印刷页 |
| 6 Vaaler、Graham–Kolesnik | $\lvert a_k\rvert\le1/(2\pi\lvert k\rvert)$，误差核 $\mathcal F_K/(2K+2)$ | Vaaler 原定理页及 A.6 未取得。可读的后续论文给出相同公式和整数点的处理，并定位 Vaaler Theorem 18、(7.14) 及 Theorem 6 | 公式获转引支持，原文未核实 | 未取得所需原文，详见 §4 |
| 7 Patel–Yang | 截断 Poisson 误差 $(3/\pi)\log(\beta_f-\alpha_f+2)+4$，一阶 $1/(\pi\lambda_1)$，二阶 $1.343/\sqrt{\lambda_2}$ | v1 Lemma 2.1 p. 6，(2.1)、(2.2) p. 5，精确条件见下 | 常数一致，(2.1) 使用时需恢复 Rogers 的单调假设 | 已取得 [arXiv v1](https://arxiv.org/abs/2302.13444v1) 的 [源码包](lit/Patel-Yang-v1.tar.gz) 与 [PDF](lit/Patel-Yang-v1.pdf)，另读 [Rogers 作者稿](lit/Rogers-preprint.pdf) |
| 8 Rosser–Schoenfeld 1962 | $V(w)=\prod_{p<w}(1-1/p)$ 双界。将 $1.26$ 归于 (3.6)，认证用 $1.2601$ | Theorem 7 p. 70，(3.25)–(3.26) 用 $p\le w$，下界 $w\ge285$，上界 $w>1$。Cor. 1 p. 69 (3.6) 为 $\pi(y)<1.25506\,y/\log y,\ y>1$ | 原常数及端点写法不同，交接数值上界可用 | 已取得 [期刊扫描件镜像](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf) 的 [本地 PDF](lit/Rosser-Schoenfeld-1962.pdf) |
| 9 Vanlalngaia 2017 Cor. 1 | $b>a>1000$ 及 $5/(\log a)^3$ 直接归于 Cor. 1 | Integers 17 #A11 p. 1 是 $\sum_{p\le t}1/p=\log\log t+B+O^*(c/\log^3t)$，$(t_{\min},c)=(2,4),(1000,2.3),(24284,1)$ | 应用一致，区间形式归 JSTW Lemma 3.8 | 已取得 [Integers 官网 PDF](https://math.colgate.edu/~integers/r11/r11.pdf) 的 [本地副本](lit/Vanlalngaia-2017.pdf) |
| 10 Chen 1975 | 充分大 $n$ 的平方窗口 $P_2$，无显式 $n_0$ | J.-R. Chen, *On the distribution of almost primes in an interval*, *Scientia Sinica* **18**(5), 611–627 (1975)。仅取得书目信息及转载摘要，正文定理号、原公式和完整条件未核实 | 与作者稿转引相符，原文未核实 | 未取得正文，详见 §4 |
| 11 Nathanson Theorem 9.3 | BJS 引用的 $\lambda^\pm$ 及立方支撑 | Springer 章为 *The linear sieve*, pp. 231–270。预览仅 pp. 231–232。BJS Prop. 13 明引 Theorem 9.3，(28) 与其证明可重构 $\beta=2$ 的支撑 | BJS 引用关系已核。原书定理页、完整参数及符号未核实 | 已取得 [Springer 章预览](lit/Nathanson-ch9-preview.pdf)，未取得定理页 |

### BJS v6 的陈述、边界与筛权

**Theorem 6，pp. 4–5。** $A=\{a(i)\}_{i\ge1}$ 非负且 $\sum_i a(i)<\infty$。任意素数集 $\mathbb P$，$z\ge2$，$P(z)=\prod_{p\in\mathbb P,\ p<z}p$，$S=\sum_{(i,P(z))=1}a(i)$。对各 $i$，令 $g_i$ 为乘性函数，$0\le g_i(p)<1$ 对 $p\in\mathbb P$。式 (3) 定义 $r(d)=\sum_{d\mid i}a(i)-\sum_i a(i)g_i(d)$。取 $\mathbb Q\subseteq\mathbb P$，$Q=\prod_{q\in\mathbb Q}q$，$0<\varepsilon\le1/74$，对所有 $i$ 及 $1<u<z$ 要求
$$
 \prod_{\substack{u\le p<z\\ p\in\mathbb P\setminus\mathbb Q}}(1-g_i(p))^{-1}
 <(1+\varepsilon)\frac{\log z}{\log u}. \tag{4}
$$
设 $s=\log D/\log z$，$X_A=\sum_i a(i)\prod_{p\mid P(z)}(1-g_i(p))$，$R=\sum_{d\mid P(z),\,d<QD}|r(d)|$。式 (5) 在 $D\ge z$ 给 $S<X_A(F(s)+\varepsilon C_1e^2h(s))+R$。式 (6) 在 $D\ge z^2$ 给 $S>X_A(f(s)-\varepsilon C_2e^2h(s))-R$。式 (7) 的 $h(s)$ 依次为 $e^{-2}$（$1\le s\le2$）、$e^{-s}$（$2\le s\le3$）、$3e^{-s}/s$（$s\ge3$）。式 (8) 的初值为 $F(s)=2e^\gamma/s,\ f(s)=0$（$0<s\le2$），延迟方程为 $(sF(s))'=f(s-1),\ (sf(s))'=F(s-1)$（印作 $s\ge2$，在接点取右导数）。若 $g_i=g$，式 (11) 为 $X_A=|A|V(z)$ 且 $V(z)=\prod_{p\mid P(z)}(1-g(p))$。因此交接的 $\varepsilon^{-1}=25000/7>2000$ 合格，$\varepsilon C_1\le0.03052,\ \varepsilon C_2\le0.03080$。[BJS v6，pp. 4–5](https://arxiv.org/pdf/2207.09452v6#page=4)

**原文的字面差异。** (9) 在上述求和之后还印了 $=|A|\prod_{p\mid P(z)}(1-g_i(p))$，一般的 $g_i$ 不能移出求和。取 $P(z)=3,\ a(1)=a(2)=1,\ g_1(3)=0,\ g_2(3)=1/2$，左式为 $3/2$，右式随 $i$ 为 2 或 1。另全零的 $A$ 使 (5)–(6) 的严格号退化成 $0<0$、$0>0$，空 $A_q$ 应使用弱号。此外，§2.1 的 (14) 还把 $f(s)=1-\sum f_j(s)$ 印成奇数 $j$。由 (8)、(15)–(17) 与 Prop. 13 的边界奇偶性，(14) 应为偶数 $j$。在 $s=2$，奇数和由 (13) 等于 $F(2)-1=e^\gamma-1$，而 $f(2)=0$。交接固定 $g=1/p$，认证用 (8) 所对应的闭式，三处均无需改输入常数。[BJS v6，pp. 4–6、14](https://arxiv.org/pdf/2207.09452v6)

**(28) 与 Proposition 13，pp. 10、14。** 设 $y_j=(D/(p_1\cdots p_j))^{1/2}$。$T_j(D,z)$ 是对 $\mathbb P$ 中 $p_1>\cdots>p_j,\ p_1<z$ 的 $g(p_1\cdots p_j)V(p_j)$ 之和，其中 $p_j\ge y_j$，且所有 $i<j,\ i\equiv j\bmod2$ 满足 $p_i<y_i$。亦即本层 $p_1\cdots p_{j-1}p_j^3\ge D$，同奇偶的前层严格小于 $D$。在 Prop. 13 证明中，$G^\pm=\sum_{d\mid P(z)}\lambda^\pm(d)g(d)$，$G^+=V(z)+\sum_{j\ {\rm odd}}T_j$，$G^-=V(z)-\sum_{j\ {\rm even}}T_j$。(28) 定义边界和，两个等号写在 Prop. 13 的证明中。Lemma 11 的 $j=1$ 情形另有 $T_1=V(D^{1/3})-V(z)$（$1\le s\le3$），$s>3$ 时 $T_1=0$。[BJS v6，pp. 10–11、14](https://arxiv.org/pdf/2207.09452v6#page=10)

**Lemma 11，pp. 10–13。** 实数 $z\ge2,D>0$，奇 $j$ 时 $s\ge1$、偶 $j$ 时 $s\ge2$，$g$ 乘性且 $0\le g(p)<1$。若对 $1<u<z$ 有 $V(u)/V(z)\le K\log z/\log u$，某个 $\varepsilon>0$ 使 $1<K<1+\varepsilon$，则
$$
 T_j(D,z)<V(z)(f_j(s)+\varepsilon\tau_j e^2h(s)).
$$
$sf_1(s)=\max(3-s,0)$（$s\ge1$）。偶 $j\ge2,s\ge2$ 或奇 $j\ge3,s\ge3$ 时 $sf_j(s)=\int_s^\infty f_{j-1}(t-1)\,dt$。奇 $j\ge3,1\le s\le3$ 时为 $3f_j(3)$。式 (31) 令 $\tau_1=3$，后续为 $\tau_{j-1}$ 乘 $\max_{v\in\{2,2.2,2.4,2.6,2.8,3\}}\xi_v$（偶）或 $\max(\xi_3,\tilde\xi)$（奇）。这里
$$
 \xi_v=\kappa_v+(\gamma_v+\kappa_v)\varepsilon
 +2\gamma_v c_{j-1}^{j-2}/\tau_{j-1}+2c_j^{j-1}/\tau_{j-1},
$$
$$
 \tilde\xi=\tilde\kappa+(5+4\varepsilon)\varepsilon
 +6(1+\varepsilon)c_{j-1}^{j-2}/\tau_{j-1}
 +2(2+\varepsilon)c_j^{j-1}/\tau_{j-1}.
$$
$\gamma_v,\kappa_v,\tilde\kappa,c_j$ 见 Lemmas 7–10 和 §2.1。递推只控制边界主项之和。由它推出 §7 分盒的主项损失仍需额外论证。[BJS v6，pp. 6–13](https://arxiv.org/pdf/2207.09452v6#page=10)

**普通权和例外素数。** 按 BJS (28) 的组合边界可重构 $\beta=2$ 权。对 $d=p_1\cdots p_r\mid P(z)$ 按 $p_1>\cdots>p_r$ 排序，通过所有奇数位置（上界）或偶数位置（下界）$i\le r$ 的 $p_1\cdots p_{i-1}p_i^3<D$ 检查时取 $\mu(d)=(-1)^r$，否则取零，$\lambda^\pm(1)=1$。从 Buchstab 恒等式按最大素因子展开，在该符号对应的首个失败节点停止，未展开的后缀对 $G^\pm$ 贡献 $\pm g(p_1\cdots p_i)V(p_i)$，得到 (28) 与 Prop. 13 的边界式。普通权只依赖 $D,z,\mathbb P$。为使用 (4)，先在 $\mathbb P\setminus\mathbb Q$ 构造上述权，再在逐点筛不等式两边乘 $1_{(a,Q_z)=1}=\sum_{c\mid(a,Q_z)}\mu(c)$，其中 $Q_z=\prod_{p\in\mathbb Q,p<z}p$。所得系数为 $\mu(c)\lambda^\pm_*(b)$（$d=cb,\ c\mid Q_z,\ b\mid P(z)/Q_z$），模至多 1，且 $d<QD$。这就给出 $|\sum_d\lambda^\pm(d)r(d)|\le R$。例如 $D=z=6,\mathbb P=\{3\},g(3)=1/3$，$3^3>6$，故普通上界权在 $3$ 处为零，取 $\mathbb Q=\{3\}$ 后为 $-1$。因此 §3.1 的依赖还应列 $\mathbb Q$，同块的 $\mathbb P,\mathbb Q$ 都固定时，§5.2 要求的普通权共用成立。这一构造未给出 W 所需的良分解。[BJS v6，pp. 4–5、10、14–15](https://arxiv.org/pdf/2207.09452v6)

**Lemmas 16–17，pp. 16–17。** 记 $M=\lim_{x\to\infty}(\sum_{p\le x}1/p-\log\log x)=0.261497212847643\ldots$。Lemma 16 对 $2\le x\le10^{12}$ 给
$$
 \log\log x+M<\sum_{p\le x}1/p<\log\log x+M+\frac{2}{\sqrt{x}\log x}.
$$
Lemma 17 的 (48) 对 $x\ge2$ 给下界 $\log\log x+M-2.964\cdot10^{-6}/\log x$，(49) 对 $x>\exp(4000)$ 给上界 $\log\log x+M+1.436\cdot10^{-16}/\log x$，两式均为弱不等式。Lemma 16 用作者的有限枚举，Lemma 17 下界也调用了它。§5.2 的倒数素数区间和使用第 9 项，尤其 $L_0=2200$ 时不能直接调用 (49)。[BJS v6，pp. 16–17](https://arxiv.org/pdf/2207.09452v6#page=16)

**Lemma 38，p. 36，证明 pp. 37–38。** 在 BJS 的偶数 $N$ 与 §5.1 记号下，$m_j$ 是所列例外模的前 $j$ 个素因子之积，$m_0=1$，$P^{(j)}(x)=\prod_{p<x,\,p\nmid Nm_j}p$。对 $x\ge285,\ 0\le j\le\ell$，原文 (112)–(113) 为
$$
 V^{(j)}(x)=\frac{U_N^{(j)}}{\log x}
 \left[1+1.45\,\theta_1(x)\frac{\log N}{x-1}
 \left(1+\frac{10\log\log N}{\log N}\right)\right]
 \left(1+\frac{1.002\,\theta_2(x)}{x-3}\right)
 \left(1+\frac{\theta_3(x)}{2\log^2 x}\right),
$$
其中 $V^{(j)}(x)=\prod_{p\mid P^{(j)}(x)}(1-1/(p-1))$，$|\theta_i|\le1$，
$$
 U_N^{(j)}=2e^{-\gamma}\prod_{p>2}\left(1-\frac{1}{(p-1)^2}\right)
 \prod_{\substack{p>2\\p\mid Nm_j}}\frac{p-1}{p-2}.
$$
当 $x=N^{1/8}\ge e^{20}$ 或 $x=N^{1/3}\ge e^{20}$，(114)–(115) 分别把 $V^{(j)}$ 严格夹在 $U_N^{(j)}(1\pm32.02/\log^2N)/\log x$ 或 $U_N^{(j)}(1\pm4.51/\log^2N)/\log x$ 之间。平方窗口的 $g(p)=1/p$ 乘积适用下文第 8 项。[BJS v6，p. 36](https://arxiv.org/pdf/2207.09452v6#page=36)

### JSTW 的范围、Richert 权及原话

**Lemma 3.4。** (3.9) 精确所需形式为 $z\ge10^5,\ 3\le u\le z$ 时
$$
 \prod_{u\le p<z}(1-1/p)^{-1}<(1+2.8\cdot10^{-4})\log z/\log u.
$$
字面只写 $u\ge3,\ z\ge10^5$。取 $z=10^5,\ u=z^2$，空乘积为 1，右端为 $(1+0.00028)/2<1$。BJS (4) 的 $1<u<3$ 且去除 2 时，左端等于 $u=3$ 的值，右端更大。论文证明分 $10^5\le z<3.5\cdot10^5$（有限计算）、$3.5\cdot10^5\le z<4\cdot10^9$（Dudek–Johnston (A.1) 给的 $2/(\sqrt z\log z)$）、$z\ge4\cdot10^9$（Dudek–Johnston Prop. A.2 Case 3）。第三段可直接核对引用常数。设 $d=0.841/22^3$。用 Vanlalngaia Theorem 5 的 $\alpha=-1$ 和 (A.1)，左边除以 $\log z/\log u$ 至多 $(1+d)/(1-d)<1.00016$。若 $u\le4\cdot10^9$，用 (A.1) 下界，所得更小。半开端点从左极限得到。交接的上界和下界 $z$ 远在第三段，无需重跑 9 小时的小区间枚举来检查其适用范围。[JSTW v2，pp. 7–8](https://arxiv.org/pdf/2601.15564v2#page=7) · [Dudek–Johnston v3，Appendix A](https://arxiv.org/pdf/2501.18048v3#page=14) · [Vanlalngaia，Theorem 5](https://math.colgate.edu/~integers/r11/r11.pdf#page=3)

**Lemmas 3.5–3.6。** $\mathcal A$ 为有限正整数集，$\mathcal P$ 须含其元素的所有素因子。$X=\max\mathcal A>1,\ k_1\ge k_2\ge1,\ k\in\mathbb N,\ k+1>k_2$，$z=X^{1/k_1},y=X^{1/k_2},\lambda=k+1-k_2$。令 $w(a)=\lambda-\sum_{z\le p<y,\,p\in\mathcal P,\,p\mid a}(1-\log p/\log y)$，$W$ 为通过筛的 $w$ 之和，$\mathcal A'=\mathcal A\setminus\bigcup_{z\le p<y,\,p\in\mathcal P}\mathcal A_{p^2}$。Lemma 3.5 的不等式如表。Lemma 3.6 假设 $\sum_p|\mathcal A_{p^2}|\le c|\mathcal A|^{1-\delta}$，$c>0,\ 0<\delta<1$，并给
$$
 kr_k(\mathcal A)\ge \lambda S(\mathcal A,\mathcal P,z)-
 \sum_{\substack{z\le p<y\\p\in\mathcal P}}
 (1-\log p/\log y) S(\mathcal A_p,\mathcal P,z)-\lambda c|\mathcal A|^{1-\delta}.
$$
在 (3.18) 之前，关于 $p^2\mid a'$ 则 $p\ge y$ 的判断只适用于通过筛的 $a'\in\mathcal A'$。在 p. 10 的 (3.22)，交集元素的负权可能被减两次，原证明该行的比较没有普遍依据。例如取 $\mathcal A=\{36,101\},\mathcal P$ 为全体素数，$k=2,k_2=2.9,z=2$，则 $y=101^{1/2.9}>4$，$36$ 同时被 $2^2,3^2$ 整除且 $w(36)=0.1-2+\log 6/\log y<0$，故重减后右端大于 $W(\mathcal A')$。直接对并集内通过筛的元素用 $w(a)\le\lambda$，得 $W(\mathcal A',\mathcal P,z)\ge W(\mathcal A,\mathcal P,z)-\lambda\sum_p|\mathcal A_{p^2}|$。再用 Lemma 3.5 即得交接 (R)。它适用于交接的 $X=x+h,\ k_2=1/\beta,\ k_1=\log X/\log z$。这处修正保留 $\Lambda$、误差预算和 (R)，无需改 $n_0$ 的数值输入。[JSTW v2，pp. 8–10](https://arxiv.org/pdf/2601.15564v2#page=8)

**文献缺口。** JSTW §1.1 p. 3 讨论检测立方窗口素数，列出显式 Harman 素数筛或显式 Iwaniec 线性筛两种备选。原文关键片段是 “an explicit version of Iwaniec's linear sieve with a well-factorable remainder term … neither of which have been established in the literature.” 这段论述的目标是 $\Omega=1$，平方窗口 $P_2$ 的具体表述见 Campbell。[JSTW v2，p. 3](https://arxiv.org/pdf/2601.15564v2#page=3)

### Campbell 的计算范围与原话

Lemma 2.1 在最小范围 $n\le7.05\cdot10^{13}$ 使用 Sorenson–Webster 的素数验证。在其余 $n^2\le10^{31}$ 的范围，用起点低于 $6.8\cdot10^{19}$ 的相邻素数间距 $\le1724$，以一个固定素数 $p$ 缩放平方窗口再找 $q$。$n^2<10^{30}$ 用 $p=14706000011$，$10^{30}\le n^2\le10^{31}$ 用 $p=147058823551$。较大范围用解析筛给 $P_3$。因此交接中的 $10^{33}$ 估算不能当作已证覆盖，亦须区分 $n$ 与 $n^2$。这不影响只证明 $n\ge n_0$ 的目标。作者先说 $P_2$ 超出本文框架，继而写道 “We are not aware of an explicit version of this form of the linear sieve that is suitable for the present problem.” 作者接着说全 $n$ 的 $P_2$ 仍需大幅优化。[Campbell v2，pp. 2–4](https://arxiv.org/pdf/2603.10356v2#page=2)

### Iwaniec Theorem 1 与前提 W 的区别

印刷页 307–308 设有限整数序列 $\mathcal A$、$P(z)=\prod_{p<z,p\in\mathcal P}p$、$|\mathcal A_d|=(\omega(d)/d)X+r(\mathcal A,d)$，$X>0$ 与 $d$ 无关，$\omega$ 乘性且 $0\le\omega(p)<p$。在线性筛维数 $\kappa=1$ 下，要求有 $K,L>1$，对一切 $z>w\ge2$ 有
$$
 \prod_{\substack{w\le p<z\\p\in\mathcal P}}(1-\omega(p)/p)^{-1}
 \le(\log z/\log w)(1+K/\log w),\qquad
 \sum_{\substack{w\le p<z\\p\in\mathcal P}}\sum_{a\ge2}\frac{\omega(p^a)}{p^a}
 \le\frac{L}{\log(3w)}.
$$
用 $0<\varepsilon'<1/3,\ M,N>1,\ D=MN,\ 2\le z\le D^{1/2}$，令 $s=\log D/\log z$、$V(z)=\prod_{p\mid P(z)}(1-\omega(p)/p)$。印刷页 309 (7)–(9) 给
$$
 \begin{aligned}
 S&\le XV(z)\{F(s)+E\}+R^+,\\
 S&\ge XV(z)\{f(s)-E\}-R^-,\\
 E&\ll\varepsilon'+\varepsilon'^{-8}e^{K+L}(\log D)^{-1/3},\\
 R^\nu&=\sum_{\ell<\exp(8\varepsilon'^{-3})}
 \sum_{\substack{m<M\\m\mid P(z)}}\sum_{\substack{n<N\\n\mid P(z)}}
 a_{m,\ell}^{\nu}(M,N,\varepsilon')b_{n,\ell}^{\nu}(M,N,\varepsilon')r(\mathcal A,mn).
 \end{aligned}
$$
原文称系数至多依赖 $M,N,\varepsilon'$（另有 $\nu,\ell$ 指标），模至多 1，且可要求 $mn\mid P(z)$ 而 (7)–(8) 仍成立。上式的三处关键字符经放大扫描目读，自动提取会漏读片数指数中的 8、误读变量界与指数 $e^{K+L}$。[Iwaniec 原扫描，印刷 pp. 308–309，PDF 第 2 张](https://matwbn.icm.edu.pl/ksiazki/aa/aa37/aa37127.pdf?download=1#page=2)

对证明链有四个影响。第一，定理上下界同为 $s\ge2$，交接 §5.2 的 $1\le s<2$ 包括 $s=1$ 回退块，须另给带符号余项或更换参数。第二，$E$ 的隐常数绝对但数值未明，故 §8 的 $\log x\gtrsim10^{50}$ 只能作为原交接估计，无法从原定理得出该显式门槛。第三，片数上限明确但很大。即使只取 $\varepsilon'=0.002$，$\log T$ 的原文上限也是 $10^9$，原定理无从保证 $T=1$ 或 $10^6$。第四，原文允许用 $mn\mid P(z)$。若选择这一带联合支撑的形式，$(m,n)=1$ 约束须在调用当前矩形双线性界时处理。Theorem 4 在 $z\le D$ 有上界，但 p. 311 的余项仍按盒型和筛项组织，不能把其适用范围直接转给 Theorem 1 的尺度与系数。交接 W 的 $\eta,T$、全上界范围和 $M=1$ 均须独立交代。[Iwaniec 原扫描，印刷 pp. 309–313](https://matwbn.icm.edu.pl/ksiazki/aa/aa37/aa37127.pdf?download=1)

### 指数和、素数乘积和倒数和的引文修正

**Vaaler。** 所需两式可在后续论文的证明中完整定位。以 $e(t)=e^{2\pi it}$，$\mathcal F_K=\sum_{|k|\le K}(1-|k|/(K+1))e(kt)$，取 $a_k=-(2\pi i k)^{-1}\widehat J(k/(K+1))$。该文引 Vaaler Theorem 6 给 $|\widehat J|\le1$，引 Theorem 18 (7.14) 给 $|\psi-\psi^*|\le\mathcal F_K/(2K+2)$。这里 Vaaler 的规范化锯齿在整数处取 0，交接取 $-1/2$。因 $\widehat J$ 偶、$a_{-k}=-a_k$，在整数 $t$ 有 $\psi^*(t)=0,\ \mathcal F_K(t)=K+1$，误差恰等于 $1/2$，故改用交接约定不改变常数。后续论文直接陈述 $K\ge2$。对 $K=1$ 可给一个独立证明。取 $\psi^*(t)=-\sin(2\pi t)/(2\pi)$，故 $|a_{\pm1}|=1/(4\pi)$。由周期性和非整数点的奇性，只须验 $0<t\le1/2$。设 $d=\pi-2\pi t$，则误差为 $(d-\sin d)/(2\pi)$，核为 $(1-\cos d)/4$。函数 $q(d)=\pi(1-\cos d)-2(d-\sin d)$ 在 $0,\pi$ 均为零，导数 $2\sin(d/2)(\pi\cos(d/2)-2\sin(d/2))$ 在 $(0,\pi)$ 恰从正变负一次，故 $q(d)\ge0$。整数点按前述直接代入。这给出 $K=1$ 的全部所需断言。Vaaler 页码定位见 §4，未作为直接阅读记录。[后续论文 Lemma 2.1 的证明](https://arxiv.org/html/2609.01847v1) · [Matomäki–Shao 的用法](https://www.utupub.fi/bitstream/handle/10024/191958/1512.03213.pdf?sequence=1)

**Patel–Yang。** Lemma 2.1 对实值 $f$，$f'$ 在 $(a,b)$ 连续严格递减，$\alpha_f=f'(b),\beta_f=f'(a)$，给
$$
 \left|\sum_{a<n\le b}e(f(n))-
 \sum_{\alpha_f-1/2<m<\beta_f+1/2}\int_a^b e(f(t)-mt)\,dt\right|
 \le\frac3\pi\log(\beta_f-\alpha_f+2)+4.
$$
式 (2.1) p. 5 字面只列 $f'$ 连续、$|f'|\ge\lambda_1>0$，但 Rogers 作者稿 Corollary 5 p. 5（期刊为 Patel–Yang 所引 Lemma 3）加了 $f'$ 单调。对连续 $f'$ 其必要性可从反例看出。取 $t=x+\sin(2\pi x)/(4\pi)$，令 $f(t)=x$，在整数 $0\le x\le m$ 对应的区间 $[0,m]$ 上 $f'\ge 2/3$，而 $\int_0^m e(f(t))dt=m/4$。$m=2$ 已超过 $3/(2\pi)$。交接 §4 的 $f=-G/u$ 满足 $f'=G/u^2$ 递减，故可原样使用 $1/(\pi\lambda_1)$。(2.2) 对连续 $f''$ 且 $|f''|\ge\lambda_2>0$ 给 $1.343/\sqrt{\lambda_2}$。原文脚注给了 Kershner 1935 数字的数值校正，认证上调到 1.344。此处核对的是 Patel–Yang (2.2)，未独立认证 Kershner 最优常数的 Fresnel 数值或证明。[Patel–Yang v1，pp. 5–6](https://arxiv.org/pdf/2302.13444v1#page=5) · [Rogers 作者稿](https://arxiv.org/pdf/math/0311013#page=5)

**Rosser–Schoenfeld。** 写 $V_{\le}(w)=\prod_{p\le w}(1-1/p)$。Theorem 7 (3.25) 给 $V_{\le}(w)>e^{-\gamma}(1-1/(2\log^2w))/\log w$（$w\ge285$）。(3.26) 给 $V_{\le}(w)<e^{-\gamma}(1+1/(2\log^2w))/\log w$（$w>1$）。用 $t\uparrow w$ 得 JSTW Lemma 3.3 对 $V(w)=\prod_{p<w}(1-1/p)$ 的弱不等式，$w=285$ 可直接用 285 为合数处理。式 (3.6) 系数是 $1.25506$，因此保留 $1.2601$ 安全。具体到认证把 $y=(x+h)^\beta$ 的素数项写成 $x^\beta/(\beta\log x)$，只需 $n\ge1000,\ h/x=2/n,\ 0<\beta<1/2$，就有
$$
 \pi(y)<\frac{1.25506(1+1/n)}{\beta}\frac{x^\beta}{\log x}
 \le\frac{1.2601}{\beta}\frac{x^\beta}{\log x}.
$$
此外，§5.2 的 $\sum_{m\mid P(z)}1/m=\prod_{p<z}(1+1/p)\le V(z)^{-1}$ 后的 $e^\gamma\log z(1+1/(2\log^2z))$ 可直接引同页 Theorem 8 (3.29)（对 $\le z$ 版本 $z\ge286$），也可先用 $\prod_{p<z}$ 小于等于 $\prod_{p\le z}$。这两处均不要求重定阈值。[Rosser–Schoenfeld，pp. 69–70](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=6)

**Vanlalngaia。** Cor. 1 的 $O^*$ 表示绝对误差上界，$B$ 为素数倒数和常数。分别取 $t\uparrow a,b$，在 $b>a>1000$ 下
$$
 \left|\sum_{a\le p<b}\frac1p-(\log\log b-\log\log a)\right|
 \le\frac{2.3}{\log^3a}+\frac{2.3}{\log^3b}
 <\frac{4.6}{\log^3a}<\frac5{\log^3a}.
$$
交接的 $5$ 合法，且对半开端点无需额外添加 $1/a$。[Vanlalngaia Cor. 1，p. 1](https://math.colgate.edu/~integers/r11/r11.pdf) · [JSTW Lemma 3.8，p. 11](https://arxiv.org/pdf/2601.15564v2#page=11)

### 复查方式

在任务目录运行，下载日志和输入文件均在 [lit/](lit/)。arXiv 源码为首选，PDF 用于定版本、页码与扫描公式。下载走公开 URL，Windows TLS 证书错误时在这组公开文件请求中绕开本地证书验证，并检查文件签名和正文。Iwaniec 扫描的 PDF 第 2 张含印刷 pp. 308–309，普通文本抽取为空，使用 PyMuPDF 渲染并目读。[定理原页图](lit/Iwaniec-Theorem1.png)

~~~powershell
& 'D:/UGit/AI4S/.venv/Scripts/python.exe' -X utf8 fetch_lit.py
& 'D:/UGit/AI4S/.venv/Scripts/python.exe' -X utf8 fetch_more_lit.py
& 'D:/UGit/AI4S/.venv/Scripts/python.exe' -X utf8 fetch_alternates.py
& 'D:/UGit/AI4S/.venv/Scripts/python.exe' -X utf8 fetch_final_lit.py
& 'D:/UGit/AI4S/.venv/Scripts/python.exe' -X utf8 extract_lit.py
& 'D:/UGit/AI4S/.venv/Scripts/python.exe' -X utf8 -c "from math import isqrt; print(isqrt(10**31))"
~~~

抽取关键输出为 BJS、JSTW、Campbell、Dudek–Johnston 和 Patel–Yang 均有作者 TeX，Iwaniec PDF 为 613790 字节、8 个双页扫描，$\lfloor\sqrt{10^{31}}\rfloor=3162277660168379$。原出处与失败响应详见 [download.log](lit/download.log)。

## 3. 证据等级

| 条目 | 等级与依据 |
|---|---|
| 1 BJS | **书面证明未复核**，已对 v6 源码、页码、表格和边界公式。关于 (9)、(14)、空集、例外权和 $R$ 的修正为 **严格**，见 §2 的反例或推导。 |
| 2 JSTW | **书面证明未复核**，原文已核，作者的有限枚举未复跑。3.4 的范围反例、$u<3$ 转换、第三段常数及 (R) 的并集修正为 **严格**。 |
| 3 Campbell | **书面证明未复核**，主定理、范围及作者措辞已对原文。换算 $n$ 的整数端点为 **严格**。 |
| 4 Dudek–Johnston | **书面证明未复核**，作者稿和期刊摘要一致。刊本定理页为 **未核实**。 |
| 5 Iwaniec | **书面证明未复核**，假设、片数、符号、分段范围和误差经扫描核对。与 W 的直接适用性比较为 **严格**。 |
| 6 Vaaler / Graham–Kolesnik | 原定理页 **未核实**，已区分转引及整数点延拓。整数点计算和 $K=1$ 的补证为 **严格**。 |
| 7 Patel–Yang | **书面证明未复核**，三式和 Rogers 作者稿已对原文。一阶无单调假设的反例及本相位的单调性为 **严格**。Patel–Yang 脚注复算为原作者的 **浮点**，本报告未复跑。 |
| 8 Rosser–Schoenfeld | **书面证明未复核**，原扫描已核。严格端点转半开端点和 $1.2601$ 的余量为 **严格**。 |
| 9 Vanlalngaia | **书面证明未复核**，Cor. 1 扫描及 JSTW 公式已核。区间差分及其常数为 **严格**。 |
| 10 Chen | 出处已定位，正文定理、完整条件和精确陈述 **未核实**。 |
| 11 Nathanson | BJS 的引用关系已核，第 9.3 定理页 **未核实**。 |

## 4. 未完成与风险

- **Vaaler 原文所需页未取得。** 已试 [AMS DOI](https://doi.org/10.1090/S0273-0979-1985-15349-2) 的正文及多个 PDF URL，返回 403。[Project Euclid 原刊链接](https://projecteuclid.org/journals/bulletin-of-the-american-mathematical-society-new-series/volume-12/issue-2/Some-extremal-functions-in-Fourier-analysis/bams/1183552525.full) 与下载端返回访问验证。[SciSpace](https://scispace.com/papers/some-extremal-functions-in-fourier-analysis-1fijhvmlkp) 有论文开头的片段，未显示目标定理。后续转引定位 Theorem 18、(7.14) 在 p. 210，Theorem 6 在 p. 192，待核。这项涉及引理 B 的输入。
- **Graham–Kolesnik Theorem A.6 未取得。** [Cambridge Appendix](https://www.cambridge.org/core/books/abs/van-der-corputs-method-of-exponential-sums/appendix/22BA621A84A47F2A030EBF1A8424B5FF) 显示 1991 年版附录 pp. 111–116，正文要求访问权限。Google Books 及 [书商样张](https://api.pageplace.de/preview/DT0400.9780511892295_A23680355/preview-9780511892295_A23680355.pdf) 未取得所需页。
- **Chen 1975 正文未取得。** [SciEngine 期刊端](https://www.sciengine.com/Math%20A0/doi/10.1360/ya1975-18-5-611) 返回空应用壳或 403，DOI 的 PDF 端返回 “No Fund Article”，PDF 阅读端返回访问验证。试过 [SciSpace](https://scispace.com/papers/on-the-distribution-of-almost-primes-in-an-interval-3cmpucc2wv) 的转载摘要与论文下载入口、[图书馆卷册入口](https://archive.org/details/scientiasinica18peki) 及 [中科院书目](https://www.amss.cas.cn/ryszl/cjr/lwzz/) 所列中文刊 1976(1), 7–20，未取得定理正文。转载摘要中的根号和端点有 OCR 损失，故不据此确定精确陈述。作者稿 Dudek–Johnston §1.1 只用来核对平方窗口的历史归属。这一缺件影响历史引文，不进入交接 $n_0$ 的解析不等式链。[Dudek–Johnston v3，pp. 1–2](https://arxiv.org/pdf/2501.18048v3)
- **Nathanson Theorem 9.3 未取得。** [Springer 章](https://link.springer.com/chapter/10.1007/978-1-4757-3845-2_9) 的全文需订阅，公开预览只有 pp. 231–232。[Google Books](https://books.google.com/books?id=nbjVBwAAQBAJ) 与 [Academia 书目页](https://www.academia.edu/167893559/Additive_number_theory_the_classical_bases) 未提供定理页。另一个可检索的书籍镜像只读到第 7 章，下载端返回 403。BJS (28) 的同奇偶立方条件可供检查 §7 的分裂构造，不能据此给原定理补页码。Zotero 本地 API 读探测超时，未从本地库取得上述缺件。
- **阈值状态。** 未重跑交接的全套球算术认证，也未认证 W 或 W′ 的主项损失及片数。引用修正给出了可直接补入证明链的适用条件，$n_0=\lceil e^{1100}\rceil$ 仍依赖 W(0,1) 及其余书面证明。
