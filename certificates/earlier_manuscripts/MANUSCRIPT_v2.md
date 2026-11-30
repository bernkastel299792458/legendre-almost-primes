# 相邻平方数之间二殆素数的显式阈值 $\lceil e^{645}\rceil$

**作者**　

**单位**　

**摘要**　对每个整数 $n\ge\lceil e^{645}\rceil$，开区间 $(n^2,(n+1)^2)$ 内有一个整数至多含两个素因子，按重数计。令 $x=n^2$。我们用 Richert 权把问题化为一次下筛和分块的上筛。下筛和部分上块用带小素数随机标签的 Rosser 权，其余 98 个上块用显式 Selberg 平方权。两种权的整除余项均在窗口的真实端点上作双线性估计。经整数和区间算术认证，归一化余量在 $\log x\ge1290$ 上严格大于 $5.68797\cdot10^{-5}$。全部上块改用 Rosser 权，另得从 $\lceil e^{809.5}\rceil$ 起的证明。两项结论均无条件。

**Abstract.** For every integer $n\ge\lceil e^{645}\rceil$, the interval $(n^2,(n+1)^2)$ contains an integer with at most two prime factors counted with multiplicity. We bound a Richert-weighted sum using a Rosser lower sieve and a choice of Rosser or Selberg upper weights on each prime block. An exact gcd decomposition of the Selberg square permits separate bilinear estimates with bounded coefficients. A standalone certificate proves a normalized margin greater than $5.68797\cdot10^{-5}$ throughout $\log(n^2)\ge1290$. A second proof using only Rosser sieve weights gives a margin greater than $2.10450\cdot10^{-5}$ throughout $\log(n^2)\ge1619$. Neither proof assumes RH or GRH.

## 1　定理与计算覆盖范围

称 $\Omega(a)\le r$ 的正整数为 $P_r$，其中 $\Omega(\prod p^{v_p})=\sum_p v_p$。Chen 于 1975 年得到充分大参数的 $P_2$ 短区间结论。按 Iwaniec–Laborde 1981 年第 37 页式 (1)–(2) 的转述，充分大 $X$ 的 $(X-\sqrt X,X]$ 含 $P_2$。取 $X=n^2+2n$，因 $\sqrt X<2n$，该区间包含于所需开窗口。所核转述给出的是存在一个阈值。Chen 原刊正文未取得，原定理号、原文端点及计数常数待核。[Chen，Sci. Sinica 18 (1975), 611–627](https://doi.org/10.1360/ya1975-18-5-611) · [Iwaniec–Laborde，Ann. Inst. Fourier 31 (1981), p. 37](https://aif.centre-mersenne.org/item/10.5802/aif.848.pdf)

对每个 $n\ge1$，Dudek–Johnston 的 Theorem 1.2 给出平方窗口中的 $P_4$，Campbell 的 Theorem 1.1 给出 $P_3$。此外 Campbell 的 Lemma 2.1 在 $n^2\le10^{31}$ 的有限范围已给出 $P_2$。相邻立方数的窗口较长，Johnston–Sorenson–Thomas–Webster（下称 JSTW）的 Theorem 1.4 给出每个 $n\ge1$ 的 $(n^3,(n+1)^3)$ 中有 $P_2$。这些定理的量词和重数约定已核作者原稿。[Dudek–Johnston，Theorem 1.2](https://arxiv.org/pdf/2501.18048v3#page=2) · [Campbell，Theorem 1.1 及 Lemma 2.1](https://arxiv.org/pdf/2603.10356v2#page=2) · [Campbell 刊本](https://doi.org/10.1016/j.jnt.2026.07.014) · [JSTW，Theorem 1.4](https://arxiv.org/pdf/2601.15564v2#page=2)

**定理 1（混合筛）。** 对每个整数 $n\ge\lceil e^{645}\rceil$，存在整数 $n^2<a<(n+1)^2$ 满足 $\Omega(a)\le2$。第 3 节 (R) 的右端除以 $2nV((n^2)^{0.1185})$ 后严格大于 $5.68797\cdot10^{-5}$。阈值的十进数量级约为 $10^{280.1}$。

**定理 2（纯 Rosser 筛）。** 对每个整数 $n\ge\lceil e^{809.5}\rceil$，开区间 $(n^2,(n+1)^2)$ 含有 $P_2$。采用 $\alpha=0.115$，(R) 的右端除以 $2nV((n^2)^\alpha)$ 后严格大于 $2.10450\cdot10^{-5}$。这给定理 1 的存在性结论提供了一个从较大起点成立的第二证明。

在小端，G1 的局部素数链覆盖每个 $1\le n\le2^{72}$，外部计算输入只取两项已发表的期刊结果。X2 另采用 Prime Gap Searches（PGS）间隔表的扫描完备性声明，覆盖扩大至 $10^{23}$。前者是相对于期刊计算的严格有限证书，后者的有限推导在给定 PGS 表时严格，但其超出期刊范围的全域扫描完备性，X2 标为“未核实”。两者均无须 RH。关于剩余区间的密度，G1 **用了经典 RH**，证明当 $N\ge5\cdot10^{12}$ 时，$[N,2N]$ 内无 $P_2$ 的平方窗口数严格小于 $18\log^2(4N)/V$，其中在等权选择下 $V=1+\sum_{p\le N^{1/3}}1/p$。G1 将此界列为在 RH 和所引显式定理下的严格书面推导。$10^{23}$ 与本文的大端阈值之间仍可能有例外。上述三项仅交代全局范围，其论证和复核等级见各自报告；两条大端定理都不使用它们。[G1 的计算链与 RH 例外界](../G1_long_gap_lemma/REPORT.md) · [X2 的 PGS 输入与覆盖范围](../X2_compute_frontier/REPORT.md)

这里的“混合筛”指逐块选用两类上筛权。两个证明均在小奇素数处使用随机标签，故“纯 Rosser”仍有标签期望。第一版的两套保守参数及完全确定性的预筛另列附录 A。以下先构造带符号的权和平均主项，再分离整除余项，最后证明证书给出的界对整个半直线一致有效。两个新起点是固定参数和指定估计得到的充分阈值，全参数最优性未知。

## 2　记号与外部输入

以下 $\log$ 为自然对数，$\gamma$ 是 Euler 常数，$p,q$ 总表示素数（下筛的哑指标 $q=1$ 除外）。置

$$
x=n^2,\quad L=\log x,\quad h=2\sqrt{x},\quad
\mathcal A=\mathbb Z\cap(x,x+h],\qquad N_2=\#\{a\in\mathcal A:\Omega(a)\le2\}.
$$

记 $\omega(d)$ 为不同素因子的个数，$(a,b)$ 为最大公因数。设 $\mathcal A_d=\{a\in\mathcal A:d\mid a\}$，$P(w)=\prod_{p<w}p$，$V(w)=\prod_{p<w}(1-1/p)$。下标 $o$ 限于奇素数，因而 $V_o(w)=2V(w)$ 对 $w>2$ 成立。$S_q(w)=\#\{a\in\mathcal A_q:(a,P(w))=1\}$，$S(w)=S_1(w)$。定义 $z=x^\alpha$、$Z=x^{\zeta_j}$（本块的大素数起点）、$y=(x+h)^\beta$、$\Lambda=3-1/\beta$。参数取值及每块的筛限 $z_j$、水平 $D_j$、容量指数统一见第 8 节。用 $\mu(d)$ 表示 Möbius 函数，用不带自变量的 $\mu$ 表示容量指数。$e(t)=\exp(2\pi it)$，$\psi(t)=t-\lfloor t\rfloor-1/2$。包括取整端点在内，恒有

$$
|\mathcal A_d|=\lfloor(x+h)/d\rfloor-\lfloor x/d\rfloor=h/d+E(d),\qquad
E(d)=\psi(x/d)-\psi((x+h)/d),\qquad |E(d)|<1. \tag{2.1}
$$

本证明在初等容斥、分部求和、有限 Fourier 反演及通常实分析之外，调用以下带常数的外部估计。定理号据注明的版本。

1. **Euler 乘积。** 对 $w>1$ 有 $V(w)\le e^{-\gamma}(1+1/(2\log^2 w))/\log w$；对 $w\ge285$ 有 $V(w)\ge e^{-\gamma}(1-1/(2\log^2 w))/\log w$。JSTW v2 Lemma 3.3 已用严格上端 $p<w$ 陈述。源于 Rosser–Schoenfeld (1962), Theorem 7, (3.25)–(3.26)，原刊用 $p\le w$，取左极限即得本文所用大端点的版本。Rosser–Schoenfeld 的推论 1 式 (3.6) 还给出 $\pi(w)<1.25506w/\log w$（$w>1$），下文放宽到 $1.26w/\log w$。[JSTW，Lemma 3.3](https://arxiv.org/pdf/2601.15564v2#page=7) · [Rosser–Schoenfeld，p. 70](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf)
2. **各上端的局部乘积。** 对 $3\le u\le v,\ v\ge10^5$，记 $D(u,v)=\prod_{u\le p<v}(1-1/p)^{-1}\log u/\log v$。则 $D(u,v)<1.00028$。在 $350000\le v<4\cdot10^9$ 有 $D(u,v)\le1+2/(\sqrt v\log v)<1.00027$。在 $v\ge4\cdot10^9$，若 $u\le4\cdot10^9$ 可取 $D(u,v)<1.0001$，若 $u>4\cdot10^9$ 可取 $D(u,v)<1.00016$。第一项见 JSTW v2 Lemma 3.4，第二项取其证明 Case 2，后两项取 Dudek–Johnston v3 Proposition A.2 证明 Case 3。半开端点及 $u\le v$ 已对作者原文核查。第 4 节和附录 A 另补小上端。[JSTW，Lemma 3.4 及其证明](https://arxiv.org/pdf/2601.15564v2#page=7) · [Dudek–Johnston，Appendix A](https://arxiv.org/pdf/2501.18048v3#page=14)
3. **半开区间素数倒数和。** 对 $b>a>1000$，有 $\sum_{a\le p<b}1/p<\log\log b-\log\log a+5/(\log a)^3$。见 JSTW v2 Lemma 3.8；Vanlalngaia (2017), Corollary 1 给出 $\sum_{p\le t}1/p=\log\log t+B_1+O^*(2.3/\log^3t)$（$t\ge1000$，$O^*(A)$ 表示绝对值至多 $A$）。两端取左极限后相减，$2(2.3)<5$。推论 1 在 $t\ge24284$ 的单端系数降为 $1$；推论 20 在 $t\ge2\cdot10^6$ 且 $t\notin[10^8,e^{22}]$ 给 $0.210$。因此以 $u=\log a$ 记，半开段的累积误差上界可取 $E_M(u)=C(u)/u^3$，依次用 $C=0.42$（$u\ge23$）、$2$（$11\le u<23$）或 $5$（$\log1000<u<11$）。每档的系数已支付两个端点，且在本档左端之外一直有效。[JSTW，Lemma 3.8](https://arxiv.org/pdf/2601.15564v2#page=11) · [Vanlalngaia，*Explicit Mertens sums*, Corollary 1](https://math.colgate.edu/~integers/r11/r11.pdf)
4. **截断 Poisson 求和。** 对实函数 $f$，若 $f'$ 连续单调递减，区间端点导数为 $f'(A)=b,\ f'(B)=a$，则 $\sum_{A<j\le B}e(f(j))$ 与 $\sum_{a-1/2<k<b+1/2}\int_A^B e(f(t)-kt)\,dt$ 之差的绝对值至多 $3\log(b-a+2)/\pi+4$。这是 Patel–Yang v1 Lemma 2.1，两个求和均在整数上。原文已核。第 6 节检验导数及端点条件，其中的一、二阶积分估计均给出手证。[Patel–Yang，Lemma 2.1](https://arxiv.org/pdf/2302.13444v1#page=6)

Richert 权参照 JSTW Lemmas 3.5–3.6，第 3 节从逐点权给出所需形式。立方端点检验与 Nathanson, *Additive Number Theory: The Classical Bases*, Theorem 9.3（$\beta_{\rm sieve}=2$，pp. 238–239）及 Bordignon–Johnston–Starichkova（BJS）v6 式 (28) 相应；项目已读这两处原文，本文给带标签的树另作证明。Vaaler 原论文 Theorems 6、18 和 Graham–Kolesnik Theorem A.6 的定理页仍属转引；Spiegelhofer, Lemma 12, (45) 的原刊已核。第 6 节对所有截断次数以及整数跳点自证所需公式。新阈值直接计算第 4 节的边界包络。[Nathanson，第 9 章](https://link.springer.com/chapter/10.1007/978-1-4757-3845-2_9) · [BJS v6](https://arxiv.org/pdf/2207.09452v6) · [Spiegelhofer，Lemma 12](https://www.impan.pl/shop/en/publication/transaction/download/product/81902) · [Vaaler，原刊书目信息](https://doi.org/10.1090/S0273-0979-1985-15349-2)

## 3　Richert 权和基本不等式

**引理 3.1。** 对第 8 节参数，令 $c_q=1-\log q/\log y$。有

$$
 2N_2\ \ge\ \Lambda S(z)
       -\sum_{z\le q<y} c_q S_q(z)
       -\Lambda\sum_{z\le q<y}|\mathcal A_{q^2}| .                 \tag{R}
$$

**证明。** 在 $(a,P(z))=1$ 的整数上取 $w(a)=\Lambda-\sum_{z\le q<y,\ q\mid a}c_q$。其和正好是 (R) 前两项。令坏集由至少被一个 $q^2\ (z\le q<y)$ 整除的筛后整数构成。在其补集，每个中等大小的素因子只出现一次，$p\ge y$ 的 $1-\log p/\log y\le0$。于是

$$
\sum_{\substack{z\le q<y\\q\mid a}}c_q
\ge\sum_{p^v\parallel a}v(1-\log p/\log y)
=\Omega(a)-\log a/\log y\ \ge\ \Omega(a)-1/\beta .
$$

故好集上 $w(a)\le3-\Omega(a)$。所有筛后整数均满足 $w(a)\le\Lambda$，而 $0<\Lambda<2$。好集中 $\Omega(a)\ge3$ 的项非正，其余项总和至多 $2N_2$。在整个坏集上先用 $w(a)\le\Lambda$，再对坏集的基数用并集界，得其总权至多 $\Lambda\sum_q|\mathcal A_{q^2}|$。这也处理一个整数含多个坏平方且带负权的情形。移项得 (R)。$\square$

**引理 3.2（坏平方与最后一个端点）。** 两个扣项在未归一化前可分别取 $\Lambda(4x^{1/2-\alpha}+3x^{1/3})$ 与 $2x^{1/2-\beta}+1$。

**证明。** 对 $z\le q\le x^{1/3}$，用 $|\mathcal A_{q^2}|\le h/q^2+1$。整数倒数平方尾和至多 $1/(z-1)$（逐项以相邻区间的积分上界），单位误差合计至多 $x^{1/3}$。对 $q>x^{1/3}$ 改为固定 $b=a/q^2$。有 $1\le b<(x+h)x^{-2/3}<2x^{1/3}$，而 $q$ 的可能区间长 $(\sqrt{x+h}-\sqrt x)/\sqrt b<1$，所以每个 $b$ 至多贡献一对。用 $z\ge2$ 即得第一界。由 $1/3<\beta<1/2$ 及凹性，$0<y-x^\beta\le2\beta x^{\beta-1/2}<1$。分块只铺到 $x^\beta$，右侧 $[x^\beta,y)$ 至多有一个额外素数，其加权筛和至多 $h/x^\beta+1$。□

## 4　筛权及主项

### 4.1　对每组标签成立的点态不等式

本块筛顶记作 $z_j=x^{a_j}$，第 0 块下筛有 $a_0=\alpha$；$D=x^\sigma$，$s=\sigma/a_j$。上筛 $s\ge1$，下筛 $s\ge2$。奇素数的实标签 $t_p$ 严格保序且 $t_p\ge\log p$。分盒行取 $Z=x^{\zeta_j}$、固定指数宽 $\Delta_j$，在 $[\zeta_j,a_j)$ 上从左向右构造宽 $\Delta_j$ 的半开盒，末盒截于 $a_j$。对落在盒内的 $p$，记 $t_p^+$ 为该盒指数右端乘 $L$，且 $t_p=\log p$。

对 $d\mid P_o(z_j)$ 写 $d=p_1\cdots p_r,\ p_1>\cdots>p_r$。上筛检查奇数位，下筛检查偶数位，奇偶总从 $p_1$ 起数。普通支撑 $\mathcal D^\pm$ 要求每一受约束位 $i$ 的前缀满足

$$
 \sum_{\ell<i}t_{p_\ell}+3t_{p_i}<\log D. \tag{4.1}
$$

分盒支撑 $\mathcal D_*^\pm$ 在 $p_i\ge Z$ 时将本式中**每个**标签换为上端 $t^+$。在 $p_i<Z$ 时用 (4.1) 原式，包括所有较大前驱在内。两支撑都含空链。对所选树 $\mathcal D$，设 $\lambda(d)=\mu(d)\mathbf1_{d\in\mathcal D}$，$W_{\mathcal D}(a)=\sum_{d\mid a}\lambda(d)$。直接 Rosser 块用普通树，分盒 Rosser 块用圆整树。

**引理 4.1（首个失败前缀）。** 对任何标签样本、每个 $a\ge1$，相应树满足 $W^-(a)\le\mathbf1_{(a,P_o(z_j))=1}\le W^+(a)$。设 $\partial\mathcal D$ 由末位首次失败的前缀组成，记 $r(b)=\omega(b)$、$p_b=P^-(b)$。若 $G_{\mathcal D}=\sum_d\lambda(d)/d$，则

$$
 G_{\mathcal D}
 =V_o(z_j)-\sum_{b\in\partial\mathcal D}(-1)^{r(b)}\,V_o(p_b)/b. \tag{4.2}
$$

**证明。** 完整容斥中每个未通过的约数都有唯一首失前缀 $b$。固定 $b\mid a$，尾链可取 $(a/b,P_o(p_b))$ 的任一约数，故完整容斥等于

$$
 W_{\mathcal D}(a)+\sum_{\substack{b\in\partial\mathcal D\\ b\mid a}}
 (-1)^{r(b)}\mathbf1_{(a/b,P_o(p_b))=1}.
$$

上树边界项非正，下树边界项非负。再独立地以概率 $1/p$ 选择每个 $p\mid P_o(z_j)$，取 $a$ 为被选素数之积。期望 $\mathbb P(d\mid a)=1/d$。$b\mid a$ 与小于 $p_b$ 的素数全部未选是独立事件，故前式给出 (4.2)。这里的期望始终固定标签。对支撑内非空链，末位受约束时由 (4.1) 及 $t_p\ge\log p$ 得 $d<D$；无约束且有前驱时用前一受约束位及 $p_r<p_{r-1}$ 得同结论。下筛单点用 $p_1<z_j\le\sqrt D$。分盒检验更强，结论同样成立。□

### 4.2　小素数的连续标签

对固定筛顶的积界作 Rosser 递推时，上端会从 $z_j$ 降至首素数 $p$。例如 $[3,5)$ 的奇素数逆积为 $3/2>1.00028\log 5/\log 3$。高筛顶的范围条件在此子端点失效。以下直接控制标签化树的正边界，关于 BJS 原文量词的审阅范围见第 9 节。

取素数 $B=463181$，$c=(\log B)V_o(B)$。按升序对 $3\le p<B$ 更新乘积 $v\leftarrow v(p-1)/p$，初值 $v=1$，每次**更新前**比较 $v\log p$。枚举 38683 个奇素数，最大值取于 $p=302831$，与 $c$ 之差满足

$$
 c-\max_{3\le p<B}(\log p)V_o(p)>9.89544\,10^{-7}. \tag{4.3}
$$

这是枚举至 $B$ 的全部素数并以 Arb 球逐次严格比较，二者的球心分别为 $1.12288287526428491$、$1.12288188571958495$，显示值舍入到末位。独立抽取 $p<B$ 的标签，令

$$
 a_p=c/V_o(p),\quad b_p=a_p/(1-1/p),\qquad
 d\mathbb P_p(t)=p\,a_p\,\mathbf1_{[a_p,b_p)}(t)\,dt/t^2 .
$$

积分为 1，由 (4.3) 有 $a_p\ge\log p$。相邻区间首尾相接，全部覆盖 $[c,\log B)$。在 $p\ge B$ 固定 $t_p=\log p$。右开端点保证整个样本空间上标签严格保序。在分盒行 $B<Z$，全部大盒标签等于真对数。一个上筛块内所有 $q$ 共用同一组标签。对每组固定样本应用引理 4.1 并估计其余项后，可对独立标签取期望。

**引理 4.2（混合测度的维数与边界）。** 在对数坐标上定义左连续函数

$$
 W(t)=\begin{cases}1&0<t\le c,\\ c/t&c<t<\log B,\\
 V_o(e^t)&t\ge\log B,\end{cases}
 \qquad \nu([u,v))=W(u)-W(v),\qquad d\vartheta=d\nu/W .
$$

任意 $0<u<v$ 有 $W(u)/W(v)\le K v/u,\ K=1.00027$。对 $d_*=\log D,\ v=\log z_j$，设 $U_r(d_*,v)$ 为域 $v>t_1>\cdots>t_r>0$ 上的正积分，奇偶条件取与 $r$ 同奇偶的位，先前各受约束位通过 (4.1)，末位取反向非严格不等式。前 $r-1$ 因子用 $d\vartheta$，末因子用 $d\nu$。普通树的主项满足

$$
 \mathbb E G^+\le V_o(z_j)+\sum_{r\ {\rm 奇}}U_r(d_*,v),
 \qquad
 \mathbb E G^-\ge V_o(z_j)-\sum_{r\ {\rm 偶}}U_r(d_*,v). \tag{4.4}
$$

**证明。** 在 $0<u<v\le\log B$ 分两段直接得 $W(u)/W(v)\le v/u$。若 $\log B\le u<v$ 且 $e^v<4\cdot10^9$，JSTW Lemma 3.4 证明 Case 2 对外端 $\ge350000$ 给出相对因子 $1+2/(e^{v/2}v)<K$；若 $e^v\ge4\cdot10^9$，Dudek–Johnston Proposition A.2 证明 Case 3 给出至多 $1.00016<K$。跨接点时将两个界相乘，低段因子为 1，且 $W(\log B)=V_o(B)$。[JSTW v2，Lemma 3.4](https://arxiv.org/pdf/2601.15564v2#page=7) [Dudek–Johnston v3，Appendix A](https://arxiv.org/pdf/2501.18048v3#page=14)

低连续区间上 $d\nu=c\,dt/t^2,\ d\vartheta=dt/t$。一条固定素数链中，非末位低素数给

$$
 p^{-1}d\mathbb P_p(t)=(a_p/t)d\vartheta(t)\le d\vartheta(t),
 \qquad p^{-1}V_o(p)d\mathbb P_p(t)=d\nu(t)
$$

（后一式用于低素数末位）。高素数的相应原子质量恰为 $1/p,\ V_o(p)/p$。每条不同实素数的降链对应一块互不相交的乘积区域，独立标签给乘积测度。移去“每个低素数区间至多出现一次”的限制，仍保持严格降序与首失条件，就得到 $U_r$ 的域。增加的质量非负，故每层真实边界质量的标签期望至多为 $U_r$。所有初始筛顶均满足 $\log z_j>\log B$（第 8 节），用 (4.2) 及两种符号即得 (4.4)。□

### 4.3　一维正包络

**引理 4.3。** 设 $W,\nu,\vartheta$ 有引理 4.2 的半开增量关系和全子端点维数界。对奇数 $r$ 在 $s\ge1$、偶数 $r$ 在 $s\ge2$ 上，有 $U_r(d_*,v)\le W(v)B_r(s)$，$s=d_*/v$。递推为

$$
 B_1(s)=\mathbf1_{[1,3)}(s)(3K/s-1),\qquad
 (\mathcal R b)(s)=(K-1)b(s-1)+\frac K s\int_s^\infty b(t-1)\,dt .
$$

对偶数 $r$ 或 $s\ge3,\ r\ge3$ 的奇数 $r$，取 $B_r(s)=(\mathcal R B_{r-1})(s)$；对奇数 $r\ge3,\ 1\le s<3$ 取 $B_r(s)=(3K/s)(\mathcal R B_{r-1})(3)$。

**证明。** 第一层在 $s<3$ 时为 $\nu([d_*/3,v))$，其余为零。$r\ge2$ 时，剥去最大坐标 $t$。若 $r$ 偶，则首位无约束，设 $b_0=v$。若 $r$ 奇，则必须 $3t<d_*$，设 $b_0=\min(v,d_*/3)$。余下各约束的位次翻转，Tonelli 定理给

$$
 U_r(d_*,v)=\int_{0<t<b_0} U_{r-1}(d_*-t,t)\,d\vartheta(t).
$$

子参数为 $d_*/t-1$，偶层转奇层时大于 1，奇层转偶层时大于 2。令 $s_0=d_*/b_0$。在 $y=d_*/t$ 坐标中，$d\nu/W(b_0)$ 在 $(s_0,Y]$ 的质量为 $\nu([d_*/Y,b_0))/W(b_0)\le KY/s_0-1$。因而对任意非负递减测试函数，它的积分不超过在 $s_0$ 放质量 $K-1$ 再于其右放常密度 $K/s_0$ 的积分。对此只需对测试函数各超水平集的初区间比较累积质量，开端点取极限。以 $B_{r-1}(y-1)$ 测试，归纳即得直接分支；在 $b_0=d_*/3<v$ 再乘 $W(b_0)/W(v)\le3K/s$。由式归纳，所有 $B_r$ 非负递减（奇层在 3 处只可能向下跳跃），且在 $s\ge r+2$ 为零。此论证同时适用于纯离散的保留素数集，只需 $W(t)$ 改为其 $\prod_{p<e^t}(1-1/p)$，在 $\log p$ 处 $d\vartheta$ 的质量为 $1/p$。□

为控制无限层，置

$$
 h_0(s)=\begin{cases}e^{-2}&1\le s\le2,\\ e^{-s}&2<s\le3,\\
 3e^{-s}/s&s>3,\end{cases}\quad H(s)=\int_s^\infty h_0(t-1)\,dt.
$$

对相应奇偶定义域以 $\|b\|=\sup |b|/h_0$ 度量。一步递推的范数小于 $0.99$。证明如下。三次分部积分给 $3\int_3^\infty e^{-u}du/u\le(8/9)e^{-3}$，余项为负。$s\ge4$ 时 $H(s)\le3e^{1-s}/(s-1)$；$3\le s\le4$ 时 $H(s)\le e^{1-s}$，两种情况均有 $H(s)/(s h_0(s))\le e/3$。$2\le s\le3$ 时 $H(s)\le(4-s)e^{-2}-e^{-3}/9$，$(4-s)e^{s-2}/s$ 由求导不增且在 2 等于 1，$e^{s-2}/s\ge1/2$。故对 $s\ge2$ 有 $H(s)/(s h_0(s))\le1-1/(18e)$。再用 $H(3)\le e^{-2}-e^{-3}/9$ 及 $s h_0(s)\ge e^{-2}\ (1\le s\le3)$，得短分支的 $H(3)/(s h_0(s))\le1-1/(9e)$。逐段相除有 $h_0(s-1)/h_0(s)\le4e/3\ (s\ge2)$。因此直接分支的范数至多 $(K-1)4e/3+K(1-1/(18e))<0.981$，短分支至多 $3K(K-1)+K^2(1-1/(9e))<0.961$。

### 4.4　正包络的全参数证书

**引理 4.4（整数上和）。** 下述算法分别返回普通上筛因子的上界 $C_+(s)$ 和普通下筛因子的下界 $C_-(s)$，对给定有理 $s$ 与任意 $L\ge L_0$ 同时适用。

**证明。** 取 $Q=2^{240}$、$g=6144$，格点 $u_j=3\lfloor j/2\rfloor+(j\bmod2)$ 表示 $s_j=u_j/g$。每单位有 4096 格，平移 1 对应下标平移 4096。整数 $P_{r,j}$ 代表 $QB_r(s_j)$ 的上界。第一层用 $Q(3K/s_j-1)$ 向上取整于 $1\le s_j<3$，支撑以外为零。若直接递推，令 $P=P_{r-1,j-4096}$，$T_j=\sum_{i\ge j}P_{r-1,i-4096}(u_{i+1}-u_i)$，取
$$
 P_{r,j}=\lceil(K-1)P\rceil+\lceil K T_j/u_j\rceil .
$$
因被积函数非负递减，左矩形上和覆盖积分。奇数短分支在 $1\le s_j<3$ 取 $\lceil3K gP_{r,3\cdot4096}/u_j\rceil$。每层保留到支撑端 $r+2$，给定 $s$ 向下定位格点才取同奇偶各层之和。程序还逐层验上和递减。

用引理 4.3 末尾两个算子范数界的较大者 $q_*<0.980806$。第 72 层的范数上界取
$$
 D_{72}=\max_{2\le i\le73}\frac{P_{72,4096i}}{Q h_0(i+1)}.
$$
每一单位区间左端控制分子、右端控制分母，区间外该偶层为零。故遗漏的所有层合计至多 $h_0(s)D_{72}q_* /(1-q_*)$，尾系数严格小于 $5.166\cdot10^{-8}$。把该尾加到选定奇偶和上，再对上筛加 1、下筛从 1 减去，得 $C_+,C_-$。例如两册的第 0 块普通下筛因子分别严格大于 $0.99264210599293$ 和 $0.99558132357752$。这些是相对 $V_o(z_j)$ 的因子，尚未计分盒损失。参数 $s$、测度常数和算法均与 $L$ 无关。□

### 4.5　构造盒与首个新增失败的壳

以下固定一个 Rosser 块。筛顶记为 $z_j=x^a$，下筛的 $a=\alpha$。大素数起点记为 $Z=x^\zeta$，$D=x^\sigma$。构造盒在指数轴 $(\log p)/L$ 上从 $\zeta$ 起，以固定步长 $\Delta=\theta/L_0$ 排列，末盒在 $a$ 截断。所有盒左闭右开。受约束的末位为大素数时，圆整检验把整个前缀各项换成所属构造盒的右端。末位为小素数时，整个前缀都用原标签。直接块自始至终只用原标签。设 $C_-(s),C_+(s)$ 为上节直接由正包络所得的普通树主项因子，$s=\sigma/a$。

**引理 4.5（新增边界）。** 在大盒起点 $Z\ge B$、筛顶 $z_j\ge B$ 的分盒块中，设 $\eta$ 为以下正和的任一上界。对所有递减奇素数链 $z_j>p_1>\cdots>p_r\ge Z$，要求此前各受约束位置皆圆整通过，末位 $r$ 受约束、真值通过且圆整失败。每链计
$$
 \frac{1}{p_1\cdots p_r}\frac{V_o(p_r)}{V_o(z_j)} .
$$
分盒下筛的平均主项因子至少是 $C_-(s)-\eta$，分盒上筛的平均主项因子至多是 $C_+(s)+\eta$。直接块可取 $\eta=0$。

**证明。** 固定标签，由首失边界公式，每棵树同一侧的所有边界质量同号。如果一个分盒首失前缀在末位的原标签检验也失败，它的先前圆整检验蕴含先前标签检验，所以同一前缀也属于普通边界。只需给边界集合之差中新增的正质量作上界。新增失效不能出现在小素数末位，因为此时两种末位检验完全一致。末位及更大的前驱均在 $p\ge Z\ge B$ 的真对数段，故新增项只依赖实素数。原来可能消失的边界在所求方向上可丢弃。除以 $V_o(z_j)$ 后取标签期望，得到两个结论。□

**引理 4.6（壳的微格上界）。** 将每一构造盒与间距 $\Delta/G_b$ 的盒内网格相交，混合册取 $G_b=6$，纯筛册取 $G_b=3$。下列有限状态和与阶乘尾之和给出上引理中的 $\eta$，同时适用于所有 $L\ge L_0$。

**证明。** 以 $\Delta$ 为指数单位，记
$$
 y_0=\zeta/\Delta,\qquad e_0=a/\Delta,\qquad d_0=\sigma/\Delta,\qquad
 J=\lceil e_0-y_0\rceil,\quad w_*=e_0-y_0-(J-1).
$$
第 $b$ 个构造盒的宽度 $w_b=\min(1,e_0-y_0-b)$，$0\le b<J$。对 $0\le j<\lceil G_b w_b\rceil$，子格为
$$
 [l,v),\qquad l=y_0+b+j/G_b,\quad u=y_0+b+w_b,\quad
 v=\min(u,l+1/G_b).
$$
其中 $u$ 始终是构造盒的圆整值。由半开区间素数倒数和估计，子格实素数的总质量至多
$$
 W(l,v)=\log(v/l)+E_M(l\Delta L_0),\qquad
 E_M(t)=\begin{cases}
 .42/t^3,&t\ge23,\\ 2/t^3,&11\le t<23,\\5/t^3,&\log 1000<t<11 .
 \end{cases}
$$
这三个系数来自在素数倒数累计和两个端点分别取左极限。最末档只需左端大于 $1000$，中档用 $e^{11}>24284$，首档用 $e^{23}>e^{22}>2\cdot10^6$ 越过较精确不等式的排除区间。本次计算实际只需前两档。固定 $k$ 个前驱的构造盒号、子格号各自之和为 $S,H$。真坐标和至少为 $k y_0+S+H/G_b$。圆整坐标和不超过 $k y_0+S+k$。凡可能达到新增壳的前缀，其真坐标和小于 $d_0$；至多 $\min(k,\lfloor d_0/(y_0+J-1)\rfloor)$ 个前驱落在截短顶盒，故圆整坐标和至少为
$$
 k y_0+S+k-c_k,\qquad c_k=(1-w_*)\min(k,\lfloor d_0/(y_0+J-1)\rfloor).
$$

从较大子格向较小子格推进。在进入当前子格前，状态 $T_{k,S,H}$ 上估所有从严格较高子格取来的、可能继续的前缀质量。初始唯一非零的状态为 $T_{0,0,0}=1$。若从当前子格一次添入 $m\ge1$ 枚不同素数，则对每个旧前缀，新增降序段的质量至多为 $W(l,v)^m/m!$。这是把 $m$ 次幂展开，对每组互异素数计入其 $m!$ 个全排列所得。位置 $k+i$ 的末位测试在这一段内读取此前 $i-1$ 个因子和当前因子的三倍。

令 $r=k+m$。若 $r$ 受约束，作为新增失效的必要条件为
$$
 k y_0+S+H/G_b+(m+2)l<d_0,\qquad
 k y_0+S+k+(m+2)u\ge d_0.                                      \tag{壳}
$$
第一式由末位真值通过，第二式由末位圆整失败。在段内每一个在前的受约束位置 $k+i$（$1\le i<m$），必须有
$$
 k y_0+S+k-c_k+(i+2)u<d_0.                                    \tag{存}
$$
每个在前的段内前缀还须有 $k y_0+S+i l<d_0$。因此先按这些在前条件筛去不可能的状态，再按（壳）把 $T_{k,S,H}W^m/m!$ 计入末位收费，并乘上 $K e_0/l$。后因子来自 $V_o(p_r)/V_o(z_j)=W_{\rm pot}(\log p_r)/W_{\rm pot}(\log z_j)\le K\log z_j/\log p_r$，这里 $W_{\rm pot}$ 是标签的混合势，两个端点都在其高段，$K=1.00027$。如以该段作为以后层的前缀，在当前位置也施加相应的（存）及普通前缀条件，再将同一质量上界加到 $T_{k+m,S+mb,H+mj}$。不添本格的旧状态继续保留。在一格内按 $k$ 递减更新，故不会把刚更新的同一子格再当成严格较高子格。上述各条件均是必要条件，容许保留实际不可能的状态；每条真实链按各格连续段的唯一分割均被覆盖。这就归纳证明了有限层上界。

计算至 $r=14$。对更深的一层固定实际前 $r-1$ 枚素数，记其真实指数和为 $s'$，末素数的真实指数为 $t$。圆整可能把前驱和增加至多 $(r-1)\Delta$，把末项的三倍增加至多 $3\Delta$。故 $s'+3t<\sigma\le s'+3t+(r+2)\Delta$。末因子限于一个宽至多 $(r+2)\Delta/3$ 的区间，与 $[\zeta,a)$ 相交后其倒数质量由 $\log(1+t')\le t'$ 控制。全区间倒数质量置 $M_1=\log(a/\zeta)+E_M(\zeta L_0)$，降序前驱的质量至多 $M_1^{r-1}/(r-1)!$。于是本层至多
$$
 K\frac a\zeta\,\frac{M_1^{\,r-1}}{(r-1)!}
 \left(\frac{(r+2)\Delta}{3\zeta}+E_M(\zeta L_0)\right).
$$
若 $(r+2)\zeta\ge\sigma$，末位已不可能真值通过。故只对 $r>14$、$(r+2)\zeta<\sigma$ 且奇偶正确的层逐层加上述界，余尾有限。

实现把状态量存为 $2^{-45}$ 的整数倍，把每段权 $W^m/m!$ 的 Arb 上端向上舍至 $2^{-30}$。乘积、累加均向不利方向取界；非负 64 位整数数组的加法和求和先检查范围。所有支撑判定采用有理端点，左严右非严的（壳）在等号处无歧义。$L$ 增大时指数网格固定，素数倒数和误差不增，势比界不变，故同一上界覆盖整条半直线。□

R3 的粗格版本只存 $k,S$。末素数所在盒为 $b$ 时，其真下端及圆整上端给必要条件 $k y_0+S+3(y_0+b)<d_0\le k y_0+S+k+3u$；若当前位受约束，保留前缀以继续延长的必要条件采用 $k y_0+S+k\min_b w_b+3u<d_0$。同盒连续出现 $m$ 次有 $1/m!\le2^{1-m}$。若只有末盒的一部分能真值通过，可以另以无末次排序折扣的截短区间质量乘整个前缀质量，两种上界可取较小者。微格增加 $H$，在同一子格直接使用阶乘。两种计算均保持原筛权的构造盒及其圆整端点。历史 M1 另在 $L_*=1230,1540$ 分别计算两册的部分费用，当时保持指数宽并检查 $\zeta L_*\ge\log B$；本稿证书在所报 $L_0$ 直接计算上述微格和。

## 5　奇数支撑、逐块盒型与双线性分离

以下固定整个外素数块共用的一组小素数标签。直接行取 $\mu=0$，分盒行置 $M=x^\mu,\ N=x^{\sigma-\mu}$，$MN=D$。为区别平方窗口端点 $n$，把拆出的右变量记作 $\ell$。$P^+,P^-$ 只在非空素因子集合上分别表示最大、最小素因子。

对下筛约定 $q=1,c_1=1$。记 $\lambda_j(d)=\mu(d)\mathbf1_{d\in\mathcal D_j}$，并令 $\psi_{1/2}(u)=\psi(u+1/2)$。本节要控制的带符号块余项是
$$
 \mathcal R_j=\sum_q c_q\sum_d\lambda_j(d)
 \left[\psi_{1/2}\!\left(\frac{x}{2qd}\right)-
       \psi_{1/2}\!\left(\frac{x+h}{2qd}\right)\right].
$$
精确计数见引理 6.1。目标是对每组标签给出同一个 $|\mathcal R_j|$ 上界。下筛在归一化时另乘 $\Lambda$；直接上块的系数 $\lambda_j(d)$ 已经只依赖一轴。下文的分离用于 $\mu>0$ 的行。

**引理 5.1（奇数支撑）。** 设 $D>10^5$，下筛 $z_j^2\le D$。两种奇数 Rosser 树的每个支撑模数都满足
$$
 d<(3/25)D,\qquad d<A D,\qquad A=10331/100000 .
$$
第一界只用标签支配真对数，第二界还用标签的确定下端。奇支撑的基数至多 $0.05166D$。

**证明。** 写 $d=p_1\cdots p_k$，奇素数互异且降序。最后一位受约束时，其余因子的标签至少是真对数，故 $d/D<p_k e^{-3t_{p_k}}\le1/p_k^2\le1/9$。末位不受约束且 $k\ge2$ 时，前一位受约束，
$$
 d/D<p_{k-1}p_k e^{-3t_{p_{k-1}}}\le p_k/p_{k-1}^2 .
$$
对 $p_{k-1}=5,7,\ge11$，末式分别至多 $3/25,5/49,1/11$。一个无约束素数只可能在下筛，$d<z_j\le\sqrt D$。空积为 1。各情形均给第一界；圆整检验只会增强所用的严格不等式。

再记 $c=V_o(B)\log B$。当末位受约束且为 $3$，首标签下端为 $c$，给 $3e^{-3c}$；其余受约束末位给 $1/25$。末位自由时，若前一位为 $5,7$，标签下端分别是 $3c/2,15c/8$，给 $15e^{-9c/2},35e^{-45c/8}$。其余有前驱的给 $1/11$。单素数下筛及空积给 $1/\sqrt{10^5}$。标签纪录证书逐一核实这六个上界小于 $A$；其中第一项小于 $0.103308427$。最后，$d<AD$ 的正奇数至多 $(AD+1)/2\le (A/2+1/(2\cdot10^5))D=0.05166D$。若只用 $3/25$，同一计数给 $((3/25)D+1)/2<0.06001D$。□

**引理 5.2（两箱与表示数）。** 每个分盒支撑模数 $d$ 有分解 $d=m\ell$，$m\le M,\ \ell\le ANZ$，其中需 $AZ\ge1$。记每盒的大素因子总数为 $k_b$，以下规则决定一个仅依赖此盒型的表示数。直接块可取 $m=1,\ \ell=d<AD$。

**证明。** 将大素因子的乘法盒上端由大到小输入两箱，同盒的上端相同。每步首选容量 $M$ 的箱，放不下则放容量 $N$ 的箱。若当前上端 $w$ 两箱都放不下，设此前两箱的圆整积为 $u,v$，则 $uvw^2>MN=D$。若当前位置受约束则已有 $uvw^3<D$。若当前不受约束且有前驱，前一个上端 $w'\ge w$ 受约束，故 $uvw^2\le(uv/w')(w')^3<D$。无约束首位只可能在下筛，此时 $w^2\le z_j^2\le D$。三种情形均矛盾。第一箱在各盒的占位数 $i_b$ 因而只由 $(k_b)_b$ 决定。

每盒的 $k_b$ 枚真实素数任选 $i_b$ 枚给第一箱，左右大部记作 $m_B,\ell_B$。每一选择都重新按真实乘积求使 $m_Bm_S\le M$ 的最长递减小素数前缀，余下小后缀记作 $\ell_S$。于是 $m=m_Bm_S,\ \ell=\ell_B\ell_S$。若小后缀非空，$p=P^+(\ell_S)<Z$，且 $mp>M$，遂有 $\ell=d/m<ADp/M<ANZ$。若小后缀为空，$\ell=\ell_B\le N\le ANZ$。每种大部选择唯一确定一个这样的分解，而从两因子可读回各盒所选的素数。因此总共有 $\prod_b\binom{k_b}{i_b}$ 个分解。每个分解取其倒数作为权重，正好恢复该 $d$ 的原系数。□

**引理 5.3（逐块单侧盒型计数）。** 设 $\xi=\min(\zeta,\Delta)$，预算 $h=\lfloor\min(\mu,\sigma-\mu)/\xi\rfloor$。以 $v_b$ 表示构造盒右端的指数，$w_b=\lfloor v_b/\xi\rfloor\ge1$。在上筛删去 $3v_b\ge\sigma$ 的盒。定义
$$
 F(T)=\prod_b(1-T^{w_b})^{-1}=\sum_{j\ge0}f_jT^j,\qquad
 P=\sum_{j=0}^{h}f_j .
$$
固定大部总个数的奇偶后，兼容盒型和对称化权可精确分离成两侧模至多 $1$ 的函数，其外系数的总绝对值至多 $\min(P,\sqrt{3P})$。此数与 $L$ 无关。

**证明。** 对两侧盒型向量 $\mathbf i,\mathbf j$ 作矩阵。将 $\mathbf i+\mathbf j$ 按盒上端降序输入上述贪心，检查大部的全部受约束位置、目标奇偶和分配数恰为 $\mathbf i,\mathbf j$。通过时置 $B_{\mathbf i\mathbf j}=\prod_b\binom{i_b+j_b}{i_b}^{-1}$，否则置零。两箱各自的圆整积不超各自容量。以上筛首位为例，有 $3v_{b_{\max}}<\sigma$，故所有后续上端也通过这个单盒限制。取较小容量侧为行，把费用向下取整并把预算向下取整，包含了全部可行类型（含空型）。因此行数至多 $P$。其计算只须乘截断几何级数；本证书等价地对 $F'/F$ 比较系数，用 $f_0=1$ 和
$$
 j f_j=\sum_{k=1}^j f_{j-k}\sum_{b:w_b\mid k}w_b .
$$
同一费用的不同盒在内和各计一次。各指数固定，$P$ 不随 $L$ 变化。

不足 $P$ 行时补零。逐行展开先给质量界 $P$。再固定一列，用 $\varepsilon_i$ 表示独立均匀符号，另取相互独立、均值为该列 $B_{ij}$ 的符号 $s_i$，独立于 $\varepsilon$。令 $S=\sum_i\varepsilon_i,\ c_P=\mathbb E|S|/P$，取 $\operatorname{sgn}(0)=0$。固定 $s_i$ 后，$\varepsilon_i s_i$ 仍是均匀独立符号。由坐标可交换，$\mathbb E_\varepsilon[\varepsilon_i s_i\,\operatorname{sgn}(\sum_k\varepsilon_k s_k)]=c_P$，因为将左边对 $i$ 求和得到 $\mathbb E|S|$。再乘 $s_i$ 并取期望即有
$$
 B_{ij}=c_P^{-1}\mathbb E_\varepsilon
 \left[\varepsilon_i\,\mathbb E_s\operatorname{sgn}(\textstyle\sum_k\varepsilon_k s_k)\right].
$$
内期望只读列，模至多 $1$。直接展开有 $\mathbb ES^2=P,\ \mathbb ES^4=3P^2-2P$，Hölder 给 $\mathbb ES^2\le(\mathbb E|S|)^{2/3}(\mathbb ES^4)^{1/3}$。所以 $1/c_P\le\sqrt{3P}$。这是有限恒等式，任一标签样本均可使用。□

**引理 5.4（三个跨侧比较与秩界）。** 在原始奇变量 $m\le M,\ell\le ANZ$ 的直积上，除上一引理的矩阵以及大部互素条件外，其余条件有带权分离，其总绝对质量至多
$$
 2+4V_r+2v_r V_r+8v_r V_r^2 .
$$
令 $\nu_*=\sigma-\mu+\zeta$，
$$
 b(h,L)=\min\left\{\tfrac32+\tfrac12(\log2+hL),\
                       2.2+(\log2+hL)/\pi\right\},\quad
 v_r=b(\min(\zeta,\mu,\nu_*),L),\quad V_r=b(\min(\mu,\nu_*),L).
$$

**证明。** 在两侧各自限制平方自由与素数范围。按大部总数的奇偶（由盒型矩阵筛去另一类）、小前缀长度的奇偶和两侧小部的空性分开。设 $\widetilde b=\exp\sum_{p\mid b} t_p$，$b_{>p}=\prod_{r\mid b,\ r>p}r$，积取素因子。前段只对大部总数加本段序号属于约束奇偶的位置取最大值；后段再加前段长度。设
$$
 F_m=m_B\max_{p\mid m_S\ {\rm 受约束}}
             \widetilde{(m_S)_{>p}}e^{3t_p},\qquad
 F_\ell=\ell_B\max_{p\mid\ell_S\ {\rm 受约束}}
             \widetilde{(\ell_S)_{>p}}e^{3t_p}.
$$
空最大值为零。剩余的全部 Rosser 比较等价于 $F_m\ell_B<D,\ \widetilde m F_\ell<D$，各由一侧函数与另一侧门槛决定。这用到了小末位检验中的大前驱读真实值，因而 $m_B,\ell_B$ 均为原整数的大部。

若后缀非空，令 $p=P^+(\ell_S)$。两小部皆非空时，最长前缀及严格排序合写为
$$
 \lfloor M/m\rfloor<p\le P^-(m_S)-1 .
$$
先由 $m$ 单侧删去上端不大于下端的行，余下指示恰等于两个单门槛指示之差。排序同时去除了共享小素数。仅后部非空时只需其左端门槛，仅前部非空或二者皆空时两项均免。

对一般门槛，给一侧 $H$ 个不同实值升序编号 $1,\ldots,H$，以另一侧的插入位置 $r\in\{0,\ldots,H\}$ 处理严格、非严格及相等。交换两侧、必要时改符号，可以列较少的不同值。令 $Q=H+1$，在 $\mathbb Z/(2Q)$ 上取 $[0,Q-1]$ 的指示，则 $i\le r$ 恰为此半区间指示在 $r-i$ 的值。有限 Fourier 反演给分侧模一的字符。零频系数为 $1/2$，非零偶频为零，奇频为模 $1/(2Q|\sin(\pi j/(2Q))|)$。配对后总质量至多
$$
 \tfrac12+Q^{-1}\sum_{\substack{j\le Q\\j\ {\rm 奇}}}
 \csc(\pi j/(2Q)).
$$
由 $\sin t\ge2t/\pi$ 和 $\sum_{j\le Q,\ j\ {\rm 奇}}j^{-1}\le1+\tfrac12\log Q$ 得第一界 $3/2+\tfrac12\log Q$。另由 $\sin t\ge t-t^3/6\ge t/(1+t)$（$0<t\le\pi/2,\ t(1+t)<6$），得 $\csc t\le1+1/t$，给第二界 $3/2+2/\pi+\log Q/\pi<2.2+\log Q/\pi$。Rosser 比较两侧最多有 $\min(M,NZ)$ 个不同输入可供压秩；排序及最长前缀的比较还可用 $p<Z$ 的不同取值作秩。$Q=H+1\le2H$ 即给 $V_r,v_r$。

按两小部「皆空、仅前、仅后、皆有」的顺序，依次付 $2,\ 4V_r,\ 2v_rV_r,\ 8v_rV_r^2$。其中总大部奇偶给 2，前部非空时其长度奇偶另给 2，两部皆有时的两个门槛之差再给 2。剩下至多两个 Rosser 比较分别付 $V_r$。分侧字符连乘后仍为模一，各分类和原有 Möbius 符号只需读本侧。由定义 $b(h,L)/L$ 非增，总质量随 $L$ 至多按 $(L/L_0)^3$ 扩大。□

**引理 5.5（共享素数的代价）。** 在分离前，先剔除与原支撑无交的整个二进盒。对保留的盒，先前的两种分离及大部互素条件，可用上述盒型与秩质量乘 $1+3Z^{-1/2}$ 计入引理 B 的界。该结论逐标签样本一致。

**证明。** 对称化的分侧权上再乘
$$
 {\bf1}_{(m_B,\ell_B)=1}=\sum_{e\mid(m_B,\ell_B)}\mu(e).
$$
固定 $e$，以 $m=em',\ell=e\ell'$ 代入所有分侧函数。每一侧用原变量识别标签、平方自由性、该侧的盒型以及 $e$ 整除其大部。交叉约束均已展开，故 $m',\ell'$ 可独立求和。若把上块的 $q$ 并入任一侧，因该侧其余素因子全小于 $z_j\le z\le q$，乘积唯一确定 $q$ 及该侧原输入。于是引理 B 各片仍满足单侧系数模至多 1 的条件（块内 $c_q$ 振幅另计）。在原二进盒有项时，其任一轴原上端至少为 $e$，两轴同除 $e$ 后下端至少为 $1/2$。相位端点同除 $e^2$，而 Fourier 截断 $K$ 与对数上界 $L$ 保留。由引理 B 的各项齐次幂，常数、对角、Poisson 误差、零频一阶、零频二阶和正频驻相六项分别获得 $e^{-2},e^{-3/2},e^{-3/2},e^{-2},e^{-2},e^{-3/2}$。平凡计数的节省为 $e^{-2}$。所有 $e>1$ 的素因子均 $\ge Z$，置 $N_0=\lceil Z\rceil$，这些项的总乘数至多
$$
 1+\sum_{e\ge N_0}e^{-3/2}
 \le1+N_0^{-3/2}+2N_0^{-1/2}\le1+3Z^{-1/2}.
$$
原支撑的乘积限制至此只用于筛去整盒。三角不等式展开后的独立矩形仍保留所有整数点。各界对固定样本一致，故 $\lvert\mathbb E R\rvert\le\mathbb E|R|$ 让上下筛分别按原预算入账。直接块的模数 $d$ 只在单侧出现，其原权模不超过 1，所列部分分离乘子可全部取 1。□

## 6　一个锯齿双线性和的显式界

本节记 $e(t)=\exp(2\pi it)$，$\psi(t)=\{t\}-1/2$，包括 $\psi(j)=-1/2$（$j\in\mathbb Z$）。给定矩形上的两个复系数列，均允许补零。对单个端点写

$$
 {\cal B}(X)=\sum_{U<u\le r_uU}\sum_{V<v\le r_vV}a_u b_v\,\psi(X/(uv)).
$$

于是 $E(uv)$ 的双线性和为 ${\cal B}(x)-{\cal B}(x+h)$。以下的 $n_u,n_v$ 是两个完整半开区间中正整数的个数，空矩形的和取零。

**引理 V（有限 Vaaler 逼近）。** 对任意整数 $K\ge1$，令 $J=K+1$。存在次数至多 $K$ 的实三角多项式 $P(t)=\sum_{0<|k|<J}a_k^*e(kt)$，使得对所有实 $t$

$$
 |a_k^*|\le\frac1{2\pi|k|},\qquad
 |\psi(t)-P(t)|\le\frac{1}{2J}\sum_{|k|<J}(1-|k|/J)e(kt).
 \tag{V}
$$

*证明。* 在 $j/J,\ 0\le j<J$ 规定函数值 $v_0=0,\ v_j=j/J-1/2\ (j>0)$，导数值 $d_0=1-J,\ d_j=1\ (j>0)$。两组数据均值均为零。对 $1\le k<J$，令 $q=e(-k/J)$。由 $\sum_{0\le j<J}q^j=0,\ \sum_{0\le j<J}jq^j=-J/(1-q)$，函数值和导数值在剩余类 $k$ 上的离散 Fourier 系数分别为 $A_k=i\cot(\pi k/J)/(2J)$ 和 $-1$。故两个待定系数由

$$
 a_k^*+a_{k-J}^*=A_k,\qquad 2\pi i(ka_k^*+(k-J)a_{k-J}^*)=-1
$$

唯一决定。各剩余类解得

$$
 a_k^*=-\frac{\Phi(|k|/J)}{2\pi i k},\qquad
 \Phi(s)=\pi s(1-s)\cot(\pi s)+s .
$$

零频取零。离散 Fourier 反演给出全部插值和导数条件。$P$ 实且奇。对 $0<s\le1/2$，$0\le\pi s\cot(\pi s)\le1$，从而 $0\le\Phi(s)\le1$。恒等式 $\Phi(s)+\Phi(1-s)=1$ 将此界推广到 $0<s<1$。

设 $D_J(t)=J^{-2}|\sum_{0\le i<J}e(it)|^2$，它就是 (V) 右边的两倍，在内节点 $j/J$ 有二重零点。先在 $[0,1]$ 用仿射函数 $f(t)=t-1/2$。设 $Q_\pm=P\pm D_J/2-f$。各 $Q_\pm$ 在 $J-1$ 个内节点均至少二重为零，且

$$
 Q_+(0)=1,\quad Q_+(1)=0,\qquad Q_-(0)=0,\quad Q_-(1)=-1 .
$$

导数 $Q_\pm'$ 的常数项为 $-1$，乘上 $e((J-1)t)$ 后为 $e(t)$ 的非零多项式，次数至多 $2J-2$。各内节点是导数的零点，各节点与其零端点依次排列时，Rolle 定理又在相邻点之间给出共 $J-1$ 个导数零点。按重数计，已用尽全部 $2J-2$ 个。更高阶的内节点或任何额外的内零点均会增加此计数。所以各内零点恰为二重，且其间无新零点。由非零端点上的符号知 $Q_+\ge0,\ Q_-\le0$。整数处 $P=0,\ D_J=1$，误差为 $1/2$。由周期性得 (V)。$\square$

**引理 B。** 设 $L=\log x\ge L_*\ge 2,\ h=2\sqrt x$，$0<X\le x+h$，$r_u,r_v\in\{2,4\}$，$U,V\ge1/2$，$|a_u|,|b_v|\le1$。若矩形非空，要求 $1+\log n_v\le L$。对 $\kappa\ge0$ 取 $K=\lceil x^\kappa\rceil,\ J=K+1$，置

$$
 W_\theta=\sum_{k=1}^K\left(\frac1{\pi k}+\frac1J\right)k^\theta,\qquad
 g_1=\frac3\pi(1+\kappa)+\frac{(3/\pi)4.2+4}{L_*},\qquad C=1.344.
$$

则 $|{\cal B}(X)|\le B_0+B_1+B_2+\min(B_{3a},B_{3b})+B_4$，各项如下。最后两列用于缩放，$d$ 表示同时以 $U/s,V/s,X/s^2$ 代入后所得乘子为 $s^{-d}$，$\theta_c$ 表示另以 $X/c$ 代入的乘子为 $c^{\theta_c}$。$K,L$ 均按原 $x$ 固定。

| 项 | 单个端点的上界 | $d$ | $\theta_c$ |
|---|---|---:|---:|
| $B_0$ | $(r_ur_v/2)UVx^{-\kappa}$ | $2$ | $0$ |
| $B_1$ | $r_u\sqrt{r_v}\,UV^{1/2}W_0$ | $3/2$ | $0$ |
| $B_2$ | $r_v\sqrt{r_u g_1}\,U^{1/2}VL^{1/2}W_0$ | $3/2$ | $0$ |
| $B_{3a}$ | $\sqrt{2/\pi}\,(r_ur_vUV)^{3/2}X^{-1/2} L^{1/2}W_{-1/2}$ | $2$ | $1/2$ |
| $B_{3b}$ | $\sqrt{2\sqrt2 C}\,(r_ur_vUV)^{5/4}X^{-1/4}W_{-1/4}$ | $2$ | $1/4$ |
| $B_4$ | $\sqrt{8\sqrt2 C/15}\,r_u^{5/4}r_v^{7/4}U^{1/4}V^{3/4}X^{1/4}W_{1/4}$ | $3/2$ | $-1/4$ |

*证明。* 先固定 $k\ge1$，以 $S_k=\sum_{u,v}a_u b_v e(kX/(uv))$ 记指数和。对 $u$ 用 Cauchy–Schwarz，再展开 $v_1,v_2$ 得

$$
 |S_k|^2\le n_u\left[n_un_v+
 \sum_{v_1\ne v_2}\left|\sum_{U<u\le U_1}e(-G/u)\right|\right],
 \quad U_1=r_uU,\quad V_1=r_vV,\quad
 G=\frac{kX|v_1-v_2|}{v_1v_2}.
$$

内和按需取共轭即可统一符号，所有 $u$ 遍历完整区间。令 $f(t)=-G/t$，其导数连续严格递减，最小值为 $a=G/U_1^2$，最大值为 $b=G/U^2$。Patel–Yang, *An explicit sub-Weyl bound for $\zeta(1/2+it)$*，v1 Lemma 2.1，表明若 $f'$ 在 $(A,B)$ 连续单调递减且端值为 $f'(B)=a,\ f'(A)=b$，则

$$
 \left|\sum_{A<j\le B}e(f(j))-
 \sum_{\substack{\ell\in\mathbb Z\\a-1/2<\ell<b+1/2}}
     \int_A^B e(f(t)-\ell t)\,dt\right|
 \le \frac3\pi\log(b-a+2)+4.
 \tag{P}
$$

取 $A=U,B=U_1$。因 $v_1,v_2$ 为正整数，$|1/v_1-1/v_2|<1$。又 $U\ge1/2,\ k\le K\le2x^\kappa,\ X\le2x$，故 $b-a+2\le18x^{1+\kappa}$。由 $\log18<4.2$，每一对的 (P) 误差不超过 $g_1 L$。[Patel–Yang，Lemma 2.1，p. 6](https://arxiv.org/pdf/2302.13444v1#page=6)

若实相位 $g$ 的导数单调且 $|g'|\ge d_1>0$，分部积分给 $|\int e(g)|\le1/(\pi d_1)$，因为端点绝对值与 $1/g'$ 的总变差之和至多 $2/d_1$，再除以 $2\pi$。本节相位均光滑。若 $|g''|\ge\lambda>0$，则 $|g'|<d_1$ 的区间长度至多 $2d_1/\lambda$，两侧分别用一阶界。取 $d_1=\sqrt{\lambda/\pi}$ 得 $4/\sqrt{\pi\lambda}$。若 $g'>0$ 恒成立，则中央一段长度至多 $d_1/\lambda$，外侧至多一段，得到 $2/\sqrt{\pi\lambda}$。此处 $|(f-\ell t)''|\ge\lambda=2G/U_1^3$。在 $\ell=0$ 时可取 $C/\sqrt\lambda$，因 $2/\sqrt\pi<C$。在 $\ell>0$ 时可取 $Cr_v/\sqrt\lambda$，因 $4/\sqrt\pi<2C\le r_v C$。这证明表内常数只需初等积分界。

在 (P) 的频段中无负整数，正整数的个数至多 $2b$，因为 $b\le1/2$ 时为空，$b>1/2$ 时 $\ell<b+1/2\le2b$。记 $\Delta=|v_1-v_2|$。完整 $v$ 区间中差为 $\Delta$ 的有序点对共有 $2(n_v-\Delta)$ 个。每一对的零频积分可用 $1/(\pi a)$，也可用 $C/\sqrt\lambda$。对所有点对求和，两种上界和正频上界分别为

$$
 T_{a,k}=\frac{2 n_v U_1^2V_1^2 L}{\pi kX},\quad
 T_{b,k}=\frac{2\sqrt2\,C U_1^{3/2}V_1 n_v^{3/2}}{\sqrt{kX}},\quad
 T_{+,k}=\frac{8\sqrt2\,Cr_v}{15}
          \frac{U_1^{3/2}\sqrt{kX}\,n_v^{5/2}}{U^2 V}.
$$

第一式用了 $\sum_{\Delta<n_v}1/\Delta\le1+\log n_v\le L$，第二式用了 $\sum_{\Delta<n_v}\Delta^{-1/2}\le2\sqrt{n_v}$。对第三式，每对付 $2bCr_v/\sqrt\lambda=\sqrt2\,Cr_v U_1^{3/2}\sqrt G/U^2$，且 $\sqrt G\le\sqrt{kX\Delta}/V$。函数 $(n_v-t)\sqrt t$ 在 $[0,n_v]$ 凹，两端为零，其梯形和至多相应积分 $4n_v^{5/2}/15$。从而

$$
 |S_k|^2\le n_u\{n_un_v+n_v^2g_1L+\min(T_{a,k},T_{b,k})+T_{+,k}\}.
$$

相同的界适用于负频及任意模至多一的复系数。

应用 (V) 时先用 $|a_u||b_v|$ 乘非负误差核，再展开该核。两侧仍为分离的系数。零频贡献至多 $n_un_v/(2J)$，每对相反非零频的总权至多 $1/(\pi k)+(1-k/J)/J$。对上一式逐项开方，再对 $k$ 求和，最后用 $n_u\le r_uU,\ n_v\le r_vV$ 即得表。特别地，$T_{b,k}$ 含 $k^{-1/2}$，开方后产生 $W_{-1/4}$。用递减函数的积分比较及 $K\le2x^\kappa$，可取

$$
 \begin{split}
 W_0&\le 1+(1+\log2+\kappa L)/\pi,&
 W_{-1/2}&\le1+3/\pi,\\
 W_{-1/4}&\le4/3+5/\pi,&
 W_{1/4}&\le2^{1/4}(1+4/\pi)x^{\kappa/4}.
 \end{split}
$$

具体地，$\sum_{k\le K}k^{-1-a}\le1+1/a\ (a>0)$，$J^{-1}\sum k^{-a}\le1$，$\sum_{k\le K} k^{-3/4}\le4K^{1/4}$，且 $J^{-1}\sum k^{1/4}\le K^{1/4}$。表中最后两列直接把原变量代换后合并幂次可得。$\square$

### 6.1　奇倍数、两端点与外素数稀疏度

**引理 6.1。** 对奇数 $q d$，计至实数 $T\ge0$ 的正奇倍数为 $\lfloor T/(2qd)+1/2\rfloor$。窗口计数等于 $h/(2qd)$ 加两个平移 $1/2$ 的锯齿之差。若上块的外素数轴支撑比例上界为 $\delta=\min(1,1.26/(t_0L_0))$，在引理 B 的各单项中，可进一步使用下表的乘子。

| 单项 | $q$ 并在外轴 $u$ | $q$ 并在内轴 $v$ |
|---|---:|---:|
| Fejér 常数项或平凡计数 | $\delta$ | $\delta$ |
| 对角 $B_1$ | $\sqrt\delta$ | $\sqrt\delta$ |
| Poisson 对数 $B_2$ | $\sqrt\delta$ | $\delta$ |
| 零频积分 $B_{3a}$ 或 $B_{3b}$ | $\sqrt\delta$ | $\sqrt\delta$ |
| 正频积分 $B_4$ | $\sqrt\delta$ | $\min(1,\sqrt{15/8}\,\delta)$ |

**证明。** 奇倍数依次是 $qd,3qd,\ldots$，所给 floor 在整除端点仍计入该数。写 $\lfloor t\rfloor=t-\psi(t)-1/2$ 得所述差；平移仅在非零第 $k$ 频乘 $(-1)^k$，误差核仍非负。故 Rosser 的相位 $X$ 是 $x/2,(x+h)/2$，取相位幂 $c$ 时多一个 $2^{-c}$。第 7 节平方权直接在全素数上筛，使用 $x,x+h$。两类均对两个端点取三角不等式，负相位幂用左端，$(1+2e^{-L/2})^{1/4}<1.000001$ 给正相位幂的右端放大量。对下筛 $q=1$，稀疏系数取 1。

以 $2Q_0$ 为外素数原二进盒的上端，非空时 $2Q_0\ge x^{t_0}$。其中素数个数至多 $1.26(2Q_0)/\log(2Q_0)$；另一个整数轴即使提出公因子，个数仍至多其新盒上端。两数相乘得到的值数至多合并轴上端的 $\delta$ 倍；每个乘积含唯一素因子 $q\ge z$，所以轴的分侧系数仍至多为 1。平凡及常数项直接按支撑计数。

若 $q$ 在外轴，先对其真实支撑用 Schwarz，再把内和平方的非负项对外轴补成完整连续区间，可省下前因子的 $\delta$，开方得 $\sqrt\delta$。若 $q$ 在内轴，记实际支撑有 $b\le\delta V_1$ 项（$V_1=r_vV$）。对角按 $b$、Poisson 对数按 $b^2$ 计，给表中乘子。对实际支撑升序编号，相距 $j$ 个位置的两个值之差至少 $j$，故两种零频估计中的倒距离和分别至多原先用 $bL,b^{3/2}$ 得到的上界；开方可共同省 $\sqrt\delta$。正频项涉及距离正平方根，全部无序对另有上界 $\binom b2\sqrt{V_1}\le \delta^2 V_1^{5/2}/2$。将此与原先 $4V_1^{5/2}/15$ 取小，开方得到最后一行。证毕。

对每个上块先提出 $\overline c=1-t_0/\beta+2e^{-L_0/2}/L_0$，再将 $c_q/\overline c$ 并入合并轴；下筛总费用另乘 $\Lambda$。对于见证中选定的三个方向，$\mathtt{v=n}$ 表示 $(u,v)=(qm,\ell)$，$\mathtt{v=m}$ 表示 $(q\ell,m)$，$\mathtt{v=qm}$ 表示 $(\ell,qm)$；下筛去掉 $q$。含 $q$ 的轴二进倍率 4，另一轴倍率 2；下筛两轴倍率都是 2。截于外素数块端点用系数置零，仍对完整半开矩形使用 Poisson。$m,\ell$ 的所有非空原盒在缩放后下端至少 $1/2$，与 $q$ 相乘后这一界继续成立。第 8 节给出内轴长条件在两个新基点的最小值。


## 7　显式 Selberg 平方权

固定一个外素数块 $x^{t_0}\le q<x^{t_1}$，$\alpha\le t_0<t_1\le\beta$。本节用全体素数的乘积 $P(z)=\prod_{p<z}p$，其中 $z=x^\alpha$。因 $q\ge z$，对 $a=qb$，$(a,P(z))=1$ 等价于 $(b,P(z))=1$。平方权直接作用于 $x/q<b\le(x+h)/q$。取有理指数 $r>0$，置 $R=x^r$。混合筛的 250 个外素数块中，第 59 至 156 块使用以下构造，共 98 块。纯 Rosser 证明全程使用前述带标签的 Rosser 权。

### 7.1　平方型及其精确主项

**引理 S1（有限平方权）。** 设 $\mathcal D=\{d<R:d\mid P(z)\}$，含 $1$，约定 $d\notin\mathcal D$ 时 $\lambda_d=0$。在 $\mathcal D$ 上定义

$$
G=\sum_{k\in\mathcal D}\frac1{\varphi(k)},\qquad
y_k=\frac{\mu(k)}{G\varphi(k)},\qquad
\lambda_d=d\sum_{\substack{k\in\mathcal D\\d\mid k}}\mu(k/d)y_k .
$$

这些实数满足 $\lambda_1=1$、$|\lambda_d|\le1$，且

$$
\mathbf1_{(b,P(z))=1}\le\left(\sum_{d\mid b}\lambda_d\right)^2,
\qquad
\sum_{d_1,d_2\in\mathcal D}\frac{\lambda_{d_1}\lambda_{d_2}}{[d_1,d_2]}
=\frac1G .
$$

**证明。** $\mathcal D$ 对取因子封闭。交换有限和，$\sum_{k\mid d}\lambda_d/d=\sum_{k\mid m}y_m\sum_{k\mid d\mid m}\mu(m/d)=y_k$，此处 $m,d$ 均在 $\mathcal D$。直接取 $d=1$ 得 $\lambda_1=G^{-1}\sum_k\mu(k)^2/\varphi(k)=1$。若 $b$ 存留，非零的可用因子只有 $1$；其余整数处平方非负。由 $[d_1,d_2]^{-1}=(d_1d_2)^{-1}\sum_{k\mid(d_1,d_2)}\varphi(k)$，二次型等于 $\sum_k\varphi(k)y_k^2=1/G$。再把 $k$ 写作 $du$，平方自由性给

$$
|\lambda_d|=\frac{d}{G\varphi(d)}
\sum_{\substack{u<R/d,\,u\mid P(z)\\(u,d)=1}}\frac1{\varphi(u)} .
$$

对这里的每个 $u$，所有 $ju$（$j\mid d$）都在 $\mathcal D$；由 $(u,d)=1$ 可从 $ju$ 唯一恢复 $j=(ju,d)$。它们对 $G$ 的贡献为 $\varphi(u)^{-1}\prod_{p\mid d}(1+1/(p-1))=(d/\varphi(d))/\varphi(u)$。合计不超过 $G$，证得模界。将点态平方对 $b$ 求和并以整除计数公式展开，得到

$$
S_q(z)\le \frac{h}{qG}+
 \sum_{d_1,d_2\in\mathcal D}\lambda_{d_1}\lambda_{d_2}\,
 E\big(q[d_1,d_2]\big).
\tag{S1}
$$

严格截点 $d<R$、$p<z$ 兼容实数端点和素数端点。$\square$

**引理 S2（可用于整个半直线的分母下界）。** 若 $r\le\alpha$，取 $D_0=r$。若 $r>\alpha$，令 $E_0=C/(\alpha L_0)^3$，对 $z\le v$ 有 $\sum_{z\le p<v}p^{-1}\le\log(\log v/\log z)+C/(\alpha L)^3$，其中 $C$ 取在 $L_0$ 已适用的常数。置

$$
D_0=\max\left\{\alpha,\ 2r-\alpha-(r+1/L_0)\log(r/\alpha)
                         -E_0(r-\alpha+1/L_0)\right\}.
$$

则所有 $L\ge L_0$ 均有 $G/L\ge D_0$。若 $0<n_c\sqrt{x}/L\le hV(z)$、$W\ge\sum_{q\,{\rm in\ block}}c_q/q$，本块在 Richert 不等式中需要支出的归一化上主项至多 $2W/(n_cD_0)$。

**证明。** 对任一平方自由的 $k$，具有根基 $k$ 的全部正整数的倒数和为 $\prod_{p\mid k}\sum_{j\ge1}p^{-j}=1/\varphi(k)$，也包含 $k=1$ 的空积。因此 $G$ 至少为 $b<R$ 且所有素因子 $<z$ 的正整数 $b$ 的倒数和。对实数 $T>1$，$H_{\lceil T\rceil-1}\ge\int_1^{\lceil T\rceil}dt/t\ge\log T$。取 $T=\min(R,z)$ 已给 $G/L\ge\min(r,\alpha)$。当 $R>z$，从 $H_{\lceil R\rceil-1}$ 扣除每个 $z\le p<R$ 的全部倍数，损失至多

$$
\sum_{z\le p<R}\frac{1+\log(R/p)}p .
$$

写 $v=\log p/L$，权 $1+(r-v)L$ 是右端值 $1$ 加 $\int_v^r L\,dw$。交换非负求和、积分，对每个累积区间应用引理的素数倒数和界（孤立积分端点不影响积分）。主积分为 $\int_\alpha^r(1+(r-v)L)\,dv/v=(1+rL)\log(r/\alpha)-(r-\alpha)L$，累计误差至多 $[1+(r-\alpha)L]\,C/(\alpha L)^3$。除以 $L$，右侧下界随 $L$ 不减，故可固定于 $L_0$。最后在 (S1) 的 $h/(qG)$ 乘 $c_q$ 求和并用 $h=2\sqrt{x}$ 即得。混合证书在 98 个半径中有 73 个满足 $r>\alpha$；$\alpha L_0=152.865>23$，故它们全可取 $C=0.42$（Vanlalngaia 推论 20 的两个累积误差各至多 $0.210/\log^3 z$）。$\square$

### 7.2　合并系数的反例与互素条件的分离

**引理 S3（最小公倍数与单位模分离）。** 记 $H_m=\sum_{[d_1,d_2]=m}\lambda_{d_1}\lambda_{d_2}$。一般有 $|H_m|\le3^{\omega(m)}$，并存在 $H_m>1$。式 (S1) 的余项仍是下式有限和

$$
\sum_{g,e\ge1}\mu(e)\sum_{a,b\ge1}\lambda_{gea}\lambda_{geb}
                          E(qge^2ab).
\tag{S2}
$$

每个固定 $(g,e)$ 只有 $g,e$ 互素且平方自由时才可能有贡献，两内系数各自满足引理 B 的单位模条件。

**证明。** 若 $m$ 非平方自由，$H_m=0$。否则每个 $p\mid m$ 有仅在左边、仅在右边、同时在两边三种状态，引理 S1 给粗界。具体取 $R=61,z=13$。有限和给 $G=137/30$。按 $d=1,2,3,5,6,10,11,15,22,30,33,55$ 排列（$330$ 的所有可用因子），$548\lambda_d$ 分别为

$$
548,-534,-528,-490,510,450,-363,450,264,-450,198,165 .
$$

例如每项可按 $548\lambda_d=120\mu(d)d\sum_{d\mid k\in\mathcal D}1/\varphi(k)$ 复算。将这些整数记作 $v_d$，其余 $330$ 的因子取 $v_d=0$。有限反演给 $548^2 H_{330}=\sum_{s\mid330}\mu(330/s)(\sum_{d\mid s}v_d)^2=346500$，即 $H_{330}=86625/75076>1$。

对原来的一对 $d_1,d_2$，先令 $g=(d_1,d_2)$、$d_1=gu,d_2=gv$。在 $(u,v)=1$ 的和中 $[d_1,d_2]=guv$。此时用 $\sum_{e\mid(u,v)}\mu(e)$ 展开互素指示，再令 $u=ea,v=eb$，便得 (S2)。$a,b$ 可各自独立遍历；$gea\in\mathcal D$、$geb\in\mathcal D$ 已由零延拓编码。展开后保留的相位分母源于原来的 $guv$，即使 $(a,b)>1$ 仍取 $ge^2ab$。$\lambda_{gea},\lambda_{geb}$ 各只读一轴。由于 $q\ge z$ 而 $a,b$ 的素因子均 $<z$，将外素数 $q$ 与某一轴相乘后，从乘积中取唯一的 $\ge z$ 素因子就恢复 $q$ 以及该轴变量。空块贡献为零；在非空块将 $c_q/c_*$ 纳入同一轴，其中 $c_*>0$ 是本块 Richert 系数的共同上界，仍保持模至多 $1$。$\square$

### 7.3　双线性余项与原始二进盒的权幅

**引理 S4（伸缩与求和）。** 对引理 B 的某一单项，记 $p_m,p_n$ 为原来两模数轴的次数（外素数的幂次另算），$c$ 为连续相位尺度 $X$ 的次数。以 $R$ 为最大上端给两个原模数划二进盒，先固定盒，再固定 $(g,e)$。对所有 $(g,e)$ 的和可用与 $L$ 无关的乘子

$$
C_{A,D}=\zeta(A)\zeta(D)
\prod_{p\le97}(1+p^{-A}+p^{-D})(1-p^{-A})(1-p^{-D}),\qquad
A=p_m+p_n+c,\quad D=p_m+p_n+2c .
$$

各单项所需次数如下。

| 引理 B 的项 | $\{p_m,p_n\}$ | $c$ | $A$ | $D$ |
|---|---|---:|---:|---:|
| 平凡计数、Fejér 常数 | $1,1$ | $0$ | $2$ | $2$ |
| 对角、截断 Poisson 对数 | $1,1/2$ | $0$ | $3/2$ | $3/2$ |
| 零频一阶积分 | $3/2,3/2$ | $-1/2$ | $5/2$ | $2$ |
| 零频二阶积分 | $5/4,5/4$ | $-1/4$ | $9/4$ | $2$ |
| 正频积分 | $1/4,3/4$ | $1/4$ | $5/4$ | $3/2$ |

**证明。** 从 $gea,geb$ 到 $a,b$ 各使盒下端除以 $ge$；两相位 $X=x,x+h$ 分别除以 $ge^2$，截断次数 $K=\lceil x^\kappa\rceil$ 仍据原尺度选择。单项于是乘 $g^{-A}e^{-D}$。在每个非空盒，上端至少是 $ge$ 的一倍，缩放后二进下端至少为 $1/2$。合并外素数使相应的盒倍率至多为 $4$。最大内轴整数个数不超过 $8x^{t_1+2r}$，证书逐行验 $(1-t_1-2r)L_0\ge1+\log8$，故调和和仍以 $L$ 控制。缩放后 $0<X\le x+h$，满足 Poisson 的对数界；在本构造中 $2\mid P(z)$，原相位就是 $x,x+h$。引理 S3 的互素平方自由条件给出伸缩因子和至多 $\prod_p(1+p^{-A}+p^{-D})$。表中 $A,D>1$；在 $p>97$ 以 $(1-p^{-A})^{-1}(1-p^{-D})^{-1}$ 放大局部因子，得到上式。求和过程中已保留负相位幂带来的反向伸缩。$\square$

**引理 S5（按盒控制权的幅度）。** 令 $Y_0=\max(300,rL_0)$、$Y=Y_0L/L_0$，并置

$$
K_\varphi(L)=\frac{e^\gamma\log Y}{1-1/(2\log^2 Y)}
\exp\!\left(\frac{rL}{(Y-1)\log Y}\right),\qquad
G_*(T)=\sum_{k<T}\frac{\mu^2(k)}{\varphi(k)} .
$$

对 $R2^{-j-1}<d\le R2^{-j}$ 的可用 $d$ 有

$$
 |\lambda_d|\le w_j=\min\!\left(1,\frac{K_\varphi(L_0)G_*(2^{j+1})}{L_0D_0}\right).
$$

对单轴的任意 $p>0$ 次幂，以原盒上端为坐标时，含权的二进和至多 $R^p S_p$，其中

$$
 S_p=\sum_{j=0}^{11}w_j2^{-pj}+\frac{2^{-12p}}{1-2^{-p}}.
\tag{S3}
$$

**证明。** 在 $d/\varphi(d)=\prod_{p\mid d}(1-1/p)^{-1}$ 中，对 $p\le Y$ 用 Euler 乘积下界的倒数。$Y\ge300>285$，从右取极限可包括 $p=Y$。大素因子个数至多 $rL/\log Y$，每项的对数 $-\log(1-1/p)\le1/(p-1)\le1/(Y-1)$。这给出 $d/\varphi(d)\le K_\varphi(L)$。$\log Y/L$、$(1-1/(2\log^2Y))^{-1}$、$L/((Y-1)\log Y)$ 均随 $L$ 递减，故 $K_\varphi(L)/L$ 可在 $L_0$ 冻结。由引理 S1 中 $|\lambda_d|$ 的精确式、$R/d<2^{j+1}$ 与引理 S2 的 $G\ge LD_0$ 即得逐盒结论。用每边 $w_j$ 除去该边权的幅度，余系数模至多 $1$。伸缩前的盒号决定 $w_j$。前 12 盒逐一计，后续盒取模界 $1$ 并求无穷等比和，得 (S3)。$G_*(2^{j+1})$ 只须对 $k<4096$ 逐整数分解，平方自由时以 $1/\prod_{p\mid k}(p-1)$ 累加，全部可用有理或外向球算术完成。$\square$

**接入账本。** 对引理 B 的每个正单项，两轴的几何因子为 $2^{-p_m-p_n}R^{p_m+p_n}S_{p_m}S_{p_n}$，其中 $2^{-p_m-p_n}$ 把原上端换回引理 B 的下端。再乘引理 S4 的 $C_{A,D}$ 与本块外素数的二进和、稀疏系数、$c_*$ 及两端点的费用，除以 $n_c\sqrt{x}/L$。外轴支撑至多为对应盒上端乘 $\delta=\min(1,1.26/(t_0L_0))$，因为外素数盒中至多有 $1.26(2Q_0)/\log(2Q_0)$ 个素数，且 $2Q_0\ge x^{t_0}$。外素数并入 Schwarz 外轴时各振荡项乘 $\sqrt\delta$，Fejér 常数项乘 $\delta$；这涵盖了全部 98 个选中块，每块的见证都选一阶零频界。冻结 $S_p,C_{A,D},\delta$ 后每个归一化项可由端点值乘 $(L/L_0)^k\exp[(\rho-1/2)(L-L_0)]$ 上盖。程序从引理 B 的各显式幂次、几何计数和 $L$ 归一化取得 $k$，逐项验 $\rho<1/2$ 且 $(1/2-\rho)L_0\ge k$。取对数求导即知一致上界在 $L_0$ 达到。这里未加 Rosser 的小素数比较、盒型乘子或壳层费用。

在 $L_0=1290$，采用的半径指数介于 $59/625$ 与 $1699/10000$，各块的 $Y_0$ 均为 $300$。其中 $(1-t_1-2r)L_0$ 的最小值为 $70626339/125000$（第 96 块）。R3 另列有对 $(\sum_d|\lambda_d|)^2$ 作直接估计的选项，它在两套最终见证中均未被使用。[R3 的平方权推导](../R3_lower_n0/selberg_bilinear.md) · [V3 的合并系数与分离核对](../V3_review_lowest/R3_AUDIT.md)

## 8　参数、适用域与定理的证明

### 8.1　两套参数

以下有限小数均为精确有理数。每册只计一次下筛，编号 0。若有 $J$ 个上块，令 $t_i=\alpha+i(\beta-\alpha)/J$，第 $i$ 块为 $x^{t_{i-1}}\le q<x^{t_i}$。本节公式中的 $t_0,t_1$ 在逐行计算时指当前块的左右指数。$\Delta$ 始终是**指数**宽，实际对数宽为 $\Delta L$。把 M1 见证移到新基点时保持 $\Delta$ 不变。

| 参数 | 混合筛 | 纯 Rosser 筛 |
|---|---:|---:|
| $L_0$，$(\alpha,\beta)$ | $1290,\ (237/2000,2409/5000)$ | $1619,\ (23/200,121/250)$ |
| $J$，外块宽 | $250,\ 3633/2500000$ | $240,\ 123/80000$ |
| 下筛 $\sigma$ | $105423595047/200000000000$ | $53497114563/100000000000$ |
| 下筛 $\mu$ | $314206526584335469211/776514110100000000000$ | $6533725107697290877103/16154134368900000000000$ |
| 下筛 $(\zeta,\Delta,\kappa)$ | $(19/1000,1/2800,73/1200)$ | $(13/1000,1/3700,389/6000)$ |
| 直接 Rosser 上块 | 1–51，163–250 | 1–48，166–240 |
| 分盒 Rosser 上块 | 52–58，157–162 | 49–165 |
| Selberg 上块 | 59–156 | 无 |
| 实选分盒指数 $\zeta$ | $.013,\ .019$ | $.009,\ .013$ |
| 实选指数宽 $\Delta$ | $1/4000,\ 1/2800,\ 1/2000$ | $7/37000,\ 1/3700,\ 7/18500,\ 1/1850$ |
| 每构造盒的微格数，显算深度 | $6,\ 14$ | $3,\ 14$ |
| 单侧盒型数上界的逐行最大值 | $931387$ | $303612121$ |

两册的 251 行和 241 行精确参数表均在附录 B 源码的表内。各行依次给出块号、Rosser 候选的 $\sigma,\mu,a_j,\zeta,\Delta$、Selberg 半径指数（空位表示选取 Rosser）、引理 B 方向及 $\kappa$。直接行的 $\zeta,\Delta$ 不参与分盒。权类、截断和下述抽取次数共同构成见证。这样给出每个上块的完整参数，无须由显示的十进近似反推。两类证明各自对所有外块连续覆盖到 $\beta$。

**低尺度核对。** 证书以有理数逐行验证 $0<a_j\le\alpha$、$0\le\mu\le\sigma$、上筛 $\sigma\ge a_j$、下筛 $\sigma\ge2\alpha$、$D>10^5$。有分盒才要求 $\zeta<a_j,\ x^\zeta>B,\ Ax^\zeta>1$。单盒内轴长度可放宽至 $8x^b$，其中 $b=t_1+\sigma+\zeta$（分盒），$b=t_1+\sigma$（直接），$b=t_1+2r$（平方权），下筛取 $t_1=0$。由 $(1-b)L_0>1+\log8$ 即得引理 B 的 $1+\log n_v\le L$。下表前四行是新基点的精确有理值，第五行为严格上界。

| 量 | 混合 $1290$ | 纯筛 $1619$ |
|---|---:|---:|
| 全部 Rosser 候选最小 $a_jL_0$ | $24.25894042575$ | $28.350349517094$ |
| 全部分盒候选最小 $\zeta L_0$ | $16.77$ | $14.571$ |
| 最小外素数左端指数乘 $L_0$ | $152.865$ | $186.185$ |
| 各使用域最小 $(1-b)L_0$ | $562.53245715219$ | $700.711477330161$ |
| 分盒的 $3/\sqrt Z$ | $<0.000684798$ | $<0.002056217$ |
| 实选 $\kappa$ 最小值 | $17/3000$ | $2/375$ |

两册的全部筛顶均在 $4\cdot10^9$ 以上，因而超过 $B=463181$ 和 $10^5$；大盒起点也超过 $B$（$\log B<13.046$）。若套用保守版本的 $.008$，基点的对数起点将分别只有 $10.32,12.952$，都会落入随机标签段。壳层比值可用引理 4.2 的 $K=1.00027$，全部微格的倒数和至少进入第 2 节的 $\log a\ge11$ 档，外素数及平方权需要的长段进入 $\log a\ge23$ 档。历史额外壳表曾分别在 $1230,1540$ 的参照尺度计算，其用到的最小 $\zeta L_*$ 为 $15.99,13.86$。本证书直接从新基点计算。Euler 积归一化用 $x^\alpha>285$，平方权幅用 $Y\ge300$。这些下限随 $L$ 增大一直满足。

### 8.2　主项与移动端点

记
$$
 n_c=\frac{2e^{-\gamma}}{\alpha}\left(1-\frac1{2(\alpha L_0)^2}\right)>0,\qquad
 hV(z)\ge n_c e^{L/2}/L .
$$
对上块 $(a,b)=(t_{i-1},t_i)$，令
$$
 P_i=\log(b/a)-(b-a)/\beta+
       (1-a/\beta)E_M(aL_0)+2e^{-L_0/2}(1+\beta L_0)/L_0,
 \qquad D_i^V=\frac{\alpha}{a_i}
 \frac{1+1/(2a_i^2 L_0^2)}{1-1/(2\alpha^2 L_0^2)} .
$$

**引理 8.1。** 上块有 $\sum_q c_q/q\le P_i$。用第 4 节和壳引理的 $C_\pm,\eta$，归一化下主项至少
$A_-=\Lambda(C_-(s_0)-\eta_0)$。归一化上主项合计至多
$$
 A_+=\sum_{i\ {\rm Rosser}}P_iD_i^V(C_+(s_i)+\eta_i)
       +\sum_{i\ {\rm Selberg}}\frac{2P_i}{n_cD_{0,i}},
 \qquad s_i=\sigma_i/a_i ,
$$
其中 $D_{0,i}$ 是引理 S2 的 $G/L$ 下界。两式都适用于 $L\ge L_0$。

**证明。** 以 $t=\log q/L$ 计，$w(t)=1-t/\beta$ 非负，且 $0\le c_q-w(t)\le 2e^{-L/2}/L$，因为 $\log(x+h)-L=\log(1+2e^{-L/2})\le2e^{-L/2}$ 且 $t\le\beta$。对差值用 $\sum_{q<x^\beta}q^{-1}\le1+\beta L$，该误差随 $L$ 不增。对 $w(t)=w(b)+\int_t^b du/\beta$ 交换非负求积、求和。第 2 节的半开段倒数和上界给主积分 $\int_a^b w(t)\,dt/t$ 与误差 $[w(b)+(b-a)/\beta]E_M(aL_0)=w(a)E_M(aL_0)$，得到 $P_i$。直接用 Euler 积双界得 $V(z_i)/V(z)\le D_i^V$。上筛放低筛顶至 $z_i$ 使 $S_q(z)\le S_q(z_i)$，权 $c_q\ge0$。在奇数 Rosser 树中 $q$ 与 $2d$ 互素，故单模数主项为 $h/(2qd)$，固定标签求和再平均；$(h/2q)V_o(z_i)=hV(z_i)/q$。下筛类似，取 $q=1$。平方权以 $h/(qG)$ 为主项，直接用引理 S2。于是各项按同一 $hV(z)$ 归一化。□

### 8.3　整盒支撑、几何级数与半直线

**引理 8.2（整盒求和）。** 原二进系统用上端坐标，每轴从最大上端开始逐次减半。各盒取 $(T/2,T]$，交外素数范围时再按块端点置零。两非空轴的乘积因而严格大于两下端的积，且至多为两上端的积。正整数两轴保留至刚覆盖 $1$ 的最后一盒；外素数轴从 $x^{t_1}$ 起并与 $[x^{t_0},x^{t_1})$ 相交。若格内单轴上端 $T$ 的指数范围为 $[a,b]$，对任何 $p\ge0$ 有
$$
 \sum_T T^p\le x^{bp} H(p;a,b;L),\qquad
 H=\begin{cases}
 \min\{1/(1-2^{-p}),\,1+(b-a)L/\log2\},&p>0,\\
 1+(b-a)L/\log2,&p=0 .
 \end{cases}
$$
对 Rosser 行设 $\nu=\sigma-\mu+\zeta\mathbf1_{\mu>0}$，原两轴上端为 $U_m,U_n$，记 $W=U_n/A$。对二进盒下端幂 $M_0^{p_m}N_0^{p_n}Q_0^{p_q}$，消去支撑后的输入项允许任取 $0\le k\le\min(p_m,p_n)$，用下式上估其全盒和
$$
 A^{p_n}2^{\,2k-p_m-p_n-p_q}
 x^{\sigma k+(p_m-k)\mu+(p_n-k)\nu+p_q t_1}
 H(p_m-k;\lambda,\mu;L)H(p_n-k;\lambda,\nu;L)H(p_q;t_0,t_1;L),
 \quad\lambda=-3/2000 . \tag{8.1}
$$
下筛省略 $q$ 因子并令 $p_q=0$。

**证明。** 上端成公比 $1/2$ 的序列，格内个数不超过 $1+(b-a)L/\log2$；另将最大项后的几何级数延至无穷得到第一式。Rosser 的 $m,\ell$ 最大上端是 $x^\mu,Ax^\nu$，正整数非空盒原下端至少为 $1/2$。所以 $U_m,W$ 的指数分别在 $[\lambda,\mu],[\lambda,\nu]$ 内，证书另验 $-\lambda L_0>\log2$。先在分离前排除与支撑无交的整个盒；凡留下的盒至少有一对 $m,\ell$ 满足 $m\ell<AD$，故 $U_m W<4D$。在此盒的常数上提出 $(U_m W)^k$，其余以独立轴求和。将三轴上端换回下端产生 $2^{-p_m-p_n-p_q}A^{p_n}$，并入 $(4D)^k$ 即 (8.1)。分离后各项在完整矩形应用引理 B；无须令该矩形的任意一对都满足双曲线限制。固定 $e$ 的缩放和碰撞费已在第 5 节计入。平方权的 $g,e$ 伸缩与衰减改用引理 S4–S5，外素数几何和相同。□

**引理 8.3（连续范围的余项）。** 每个实际候选见证固定引理 B 的方向、$\kappa$ 与零频选择。依次取 $B_0,B_1,B_2,B_{3a},B_4$ 五项。分盒 Rosser 行的抽取幂 $k$ 依次取 $49/50,12/25,12/25,37/25,23/100$，其他行全取零。在 $L_0$ 计算出的归一化余项和对所有 $L\ge L_0$ 都是上界。

**证明。** 先在 (8.1) 以 $p_m,p_n,p_q$ 记实际轴的次数，它们由引理 B 的 $(u,v)$ 幂和 $q$ 所并入的一侧直接给出。若抽取后剩余指数和再加引理 B 自带的 $x$ 幂为 $\rho$，令 $g=1/2-\rho$。平方权在此式取 $\sigma=2r,\mu=\nu=r,k=0$，令 (8.1) 的 $A=1$、去掉 Rosser 半平移，两个 $H$ 改用 (S3)，并计入 (S2) 的伸缩乘子。五项自带幂依次为 $-\kappa,0,0,-1/2,1/4+\kappa/4$。在系数中乘入双端点、外素数稀疏度及权振幅，Rosser 加入 $2^{-c}$、盒型/秩/碰撞费（直接行三种分离费均为 1），Selberg 加入 $C_{A,D}$。下筛已用 $\Lambda$ 为块权。除以 $n_c e^{L/2}/L$。

设某项在 $L_0$ 的上界为 $T_0$。归一化中的 $L$ 计一次，分盒秩质量另计三次，碰撞费不增。$W_0$ 若 $\kappa>0$ 至多按 $L/L_0$ 增大；$B_2,B_{3a}$ 各有 $L^{1/2}$，且 $g_1$ 冻结在 $L_*=L_0$。每轴 $H$ 在 $L_0$ 若使用个数界，至多按 $L/L_0$ 增长；若使用几何和界则常数可固定。界不易严格比较时计一次幂亦安全。平方权盒幅之和已在 $L_0$ 固定。以上所计次数之和为 $m$，故全域表达式至多
$$
 T_0(L/L_0)^m e^{-g(L-L_0)}. \tag{8.2}
$$
程序在五项上逐行核对 $k$ 的范围、$g>0,\ gL_0-m\ge0$，末一量的最小值分别为 $22116238297/4000000000$ 和 $7782475724359/1500000000000$。由对数导数 $m/L-g\le0$ 得结论。这里用 $W_0$ 的仿射上界整体计幂，故程序每行五项，与旧记录将常数和 $\kappa L$ 分开计数的行数不同。□

### 8.4　装配与两个阈值

令 $R$ 为下筛及全体上块的归一化余项上界之和。由引理 3.2，另需扣
$$
 R_{\rm sm}=\frac{L_0}{n_c}
 \left(4\Lambda e^{-\alpha L_0}+3\Lambda e^{-L_0/6}
            +2e^{-\beta L_0}+e^{-L_0/2}\right).
$$
对各个指数 $u=\alpha,1/6,\beta,1/2$，证书检验 $uL_0\ge1$，故 $Le^{-uL}$ 在右半直线上递减。(R) 的归一化右端至少为 $A_- - A_+ -R-R_{\rm sm}$。壳已含在 $A_-,A_+$；下筛余项已含在 $R$。下面的主项、费用均朝保守方向截取，最后一行直接从未作显示舍入的球计算。

| $hV(z)$ 单位下的量 | 混合 $L\ge1290$ | 纯 Rosser $L\ge1619$ |
|---|---:|---:|
| 下主项 $A_-$ | $>0.9173324911806433$ | $>0.9295255114577377$ |
| 上主项 $A_+$ | $<0.9131543111016460$ | $<0.9253655555705283$ |
| 已计入主项的两侧壳费合计 | $<0.000630487152$ | $<0.003098039689$ |
| 余项 $R$ | $<0.0041213003140577$ | $<0.0041389107898588$ |
| 坏平方及末端 $R_{\rm sm}$ | $<2.05820\cdot10^{-64}$ | $<8.56718\cdot10^{-79}$ |
| 全域余量 $A_- - A_+ -R-R_{\rm sm}$ | **$>5.68797\cdot10^{-5}$** | **$>2.10450\cdot10^{-5}$** |

分别采用两列参数，得 $2N_2/(hV(z))>0$。因 $N_2$ 是整数，至少有一个见证。$\mathcal A$ 的最大整数是 $n^2+2n=(n+1)^2-1$，且 $L=2\log n$，所以两列的条件分别等价于整数 $n\ge\lceil e^{645}\rceil,\ n\ge\lceil e^{809.5}\rceil$。第二列所有上、下块只使用 Rosser 权，删去第 7 节与平方权分支即可得到全部所需不等式。两条定理得证。□

## 9　证据状态

| 证据等级 | 范围与限制 |
|---|---|
| 严格（书面证明与严格数值证书） | 在第 2 节列出的无条件文献定理之上，本文证明点态筛与标签期望的方向、真实支撑、拆分及单盒估计。附录 B 以整数、有理数和外向 Arb 球完成有限不等式；从有限计算到全部 $L$ 的量词由壳层引理、引理 S2、S5 和 (8.2) 保证。 |
| 严格（项目内有限计算） | 枚举全部小素数纪录、正包络的逐层定点上和、壳的微格状态、逐块盒型和所有导数比较。引理 S3 的有理反例可直接复算。G1 和 X2 的外部间隔输入等级另见引言。 |
| 浮点 | 历史优化器提出参数时采用的浮点评分与排序。V3 在 $1289,1618$ 对指定账本另有严格负球，只说明该账本在该点未给出正余量。正式见证由附录的有理表指定，最后比较取整个球。 |
| 书面证明未复核（外部输入） | 项目核过所引素数积、素数倒数和、截断 Poisson 定理的原文和适用域。Dudek–Johnston 在 $4\cdot10^9$ 以下的 Euler 积、Vanlalngaia 的底层有限计算及 JSTW 的有限枚举均未独立重建。前人关于平方或立方窗口的重型计算也未在本稿重做。 |
| 未核实 | 全框架最小阈值、端到端形式化。Chen 原刊的精确定理号和计数细节、Vaaler 和 Graham–Kolesnik 所述原定理页的直接核对仍缺；引理 V 及引理 B 所需积分常数已在本文自证。 |

**审阅轮次。** 两个新阈值（包括混合主定理）仅经过一轮独立 AI 对抗式审阅，即 V3；本次单文件整合和重跑沿用其独立算法。附录 A 的保守版本所属证明链经过三轮项目内 AI 审阅，是本项目中经过审阅轮次最多的版本。各轮覆盖不同环节，最后的 V2 同时审查标签和确定性两条修补路线。所有版本均未经过人工同行评审。[V3 对新阈值的审阅](../V3_review_lowest/REPORT.md) · [第一版证据记录](../P1_manuscript/REPORT.md) · [V2 对保守版本的审阅](../V2_review_hybrid/REPORT.md)

**关于 BJS。** 按本项目对 BJS v6 原文的理解，若按字面只对给定外端 $z$ 量化左端，则 Lemma 11 和 Proposition 13 两个辅助命题不成立。V1 的七素数反例分别击中第三层和普通 Rosser 上权；$[3,5)$ 的实际奇素数例子说明仅核大筛顶不能保证递推中的小上端。该反例没有推翻 Theorem 6 对筛和 $S$ 的结论。V1 给出在实际使用的共同密度 $g$ 下保留原常数与除数范围的补证，BJS 的显式 Chen 主结论及 JSTW、Dudek–Johnston、Campbell 的相关下游应用均未受这两处问题影响。任意随序列指标而变的 $g_n$ 的一般情形仍在 V1 的裁决范围之外。这个解释未经原作者确认。新阈值的 Rosser 部分从标签化边界的递推直接估计，Selberg 主项由引理 S1 的有限反演给出。[BJS 原文](https://arxiv.org/pdf/2207.09452v6) · [V1 的反例、共同密度补证及适用范围](../V1_bjs_gap_check/REPORT.md)

## 附录 A　经过三轮审阅的保守版本

**保守定理。** 原标签筛在 $n\ge\lceil e^{10000}\rceil$ 时给出 (R) 的归一化右端 $>0.00694094$；原确定性预筛在 $n\ge\lceil e^{30000}\rceil$ 时给出 $>0.00694406$。本附录记录各自的筛权及数值依据。附录中的确定性账本由第一版程序验证，本次重跑的输出也附在运行日志末尾。保守版本共用 $\alpha=3/25,\ \beta=12/25,\ \Lambda=11/12,\ Z=x^{1/125}$，其归一化为 $hV(x^{3/25})$。

### A.1　标签筛的保守账本

取 $L_b=20000$，下筛 $\sigma=111/200,\mu=333/2000$。上筛 80 块的端点从 $\alpha$ 到 $\beta$，按 $\alpha 4^{j/80}$ 取最近的 $10^{-14}$ 倍数，$j=0,\ldots,80$。46 个直接上块，34 个分盒上块，另有一个分盒下筛。分盒在对数轴上采用 $L/10000$ 的宽度，奇数计数由 $|\mathcal A_{qd}|-|\mathcal A_{2qd}|$ 作精确展开。左右共享因子 $e$ 的两个轴同除 $e$、相位同除 $e^2$；将 $1,2$ 两个奇偶模数与右侧奇部合并仍可唯一恢复。四个比较分别精确作有限 Fourier 反演，所以分离费用的 $L$ 次数至多 4。采用第一版的 17 个上筛比较目标与 1 个下筛比较目标，首个新增失败的十个壳用正整数上和控制。原 80 行参数表、目标的显式表达式和确定性有限算法见第一版。[第一版 §4–8](../P1_manuscript/MANUSCRIPT.md) · [保守版单文件证书](../P1_manuscript/certificate.py)

第一版证书给出以下一致界。两项主项可冻结在 $L_b$，含下筛块权的余项由 40,631 个格元的 216,455 个正单项 $A_i$ 在 $L_b$ 求和得到。每项在 $L$ 处可乘 $(L/L_b)^{m_i}e^{-g_i(L-L_b)}$，其中 $m_i/g_i<861,\ m_i\ge1$。这直接来自二进几何级数、最多四个秩乘子以及引理 B 的指数，与 (8.2) 同一求导论证。

| 保守标签筛的归一化量 | 一致界 |
|---|---:|
| 下主项，已含壳 | $>0.9108682202681082$ |
| 上主项，已含壳 | $<0.9039241508023624$ |
| 双线性余项 | $<0.000003120856354$ |
| 坏平方及最后一个素数 | $<7.505\cdot10^{-171}$ |

相减得 $>0.00694094$，由 (R) 得第一条保守阈值。本次亦以原单文件程序重跑了这套账本。[本次运行日志](certificate_v2.log) · [第一版运行记录](../P1_manuscript/certificate.log)

### A.2　确定性预筛

以下保留原证明中使余项仍可分离的两种处理，因为简单地预筛全部小素数会改变每个模数的费用。

**保留素数的维数界。** 仍单独筛去 $2$。令 $B=350000,\ K_D=1.00027$。从小到大枚举 $p<B$ 的奇素数，初始化 $H=0,\ S=\varnothing$。算 $H'=\max(H,\log p)\,p/(p-1)$。若 $H'<K_D\log p$，则保留 $p$ 并令 $H=H'$。否则把 $p$ 加入 $S$，沿用原 $H$。所有 $p\ge B$ 均保留。对升序保留序列 $r_1,\ldots,r_j<B$，归纳得到第 $j$ 次更新后的

$$
 H_j=\max_{1\le i\le j}\left[(\log r_i)\prod_{\ell=i}^j(1-1/r_\ell)^{-1}\right].
$$

在 $1<u<v\le B$ 上，若 $[u,v)$ 中的保留素数正好为 $r_i,\ldots,r_j$，则 $\log u\le\log r_i,\ \log r_j<\log v$。所以其逆 Euler 积乘 $\log u/\log v$ 至多 $H_j/\log r_j<K_D$。空乘积也满足该界。令 $r_1,\ldots,r_j$ 的累积逆积为 $P_j,\ P_0=1$。另以 $H_j=P_j\max_{i\le j}(\log r_i/P_{i-1})$ 逐素数复算，严格比较均已由区间算术判定。有限段内最大的 $H_j/\log r_j<1.000269841840$，并得 $|S|=808,\ \max S=96017$。

$B\le v<4\cdot10^9$ 和 $v\ge4\cdot10^9$ 两段分别用 §2 的素数积输入，逆积乘 $\log u/\log v$ 对 $3\le u<v$ 分别至多 $1+2/(\sqrt v\log v)$ 和 $1.00016$，均小于 $K_D$。对 $1<u<3$ 可把乘积的起点移到 $3$，而 $\log u$ 更小。剔除 $S$ 中素数只减小逆积。故保留素数集合 ${\cal P}_R=\{p>2:p\text{ 为素数且 }p\notin S\}$ 在所有子上端满足第 4 节的维数条件。

写 $V_S=\prod_{p\in S}(1-1/p)$。在 $L\ge60000$ 上，有 $\log Z\ge480$ 及 $\min_j\log z_j\ge2028$，故所有 $S$ 中素数均小于 $Z$ 及各筛限，且与 $q\ge z$ 互素。以保留素数的原始对数作第 4 节的确定性 Rosser 树。引理 4.3 的正边界递推在这组原子上适用，归一化 Euler 积为 $V_R(z_j)=V_o(z_j)/V_S$，其中 $V_o$ 只含奇素数。对新增首失败前缀，$p_r\ge Z$ 及所有前驱均在 $S$ 之外，且 $V_R(p_r)/V_R(z_j)=V_o(p_r)/V_o(z_j)$。因此两种方向仍用附录 A.1 原账本的下、上因子减、加各自壳界。分盒、秩和四个分离比较也适用于保留素数，把“不含 $S$ 中素因子”的条件分别记入两侧系数即可。

**有限段 $L_1\le L\le L_2$。** 取 $L_1=60000,\ L_2=3000000$，记 $P_S=\prod_{p\in S}p,\ I_S(a)={\bf1}_{(a,P_S)=1}$。设 $I_R$ 为通过保留素数筛的指示，$L_R\le I_R\le U_R$ 为相应的点态上下权。令

$$
 H_j^S(a)=\sum_{\substack{c\mid(a,P_S)\\\omega(c)=j}}1,\qquad
 U_S(a)=\sum_{j=0}^{20}(-1)^j H_j^S(a).
$$

若 $a$ 被 $t\ge1$ 个 $S$ 中素数整除，交错二项式求和给出 $U_S-I_S=\binom{t-1}{20}$（由 Pascal 恒等式逐项相消，超出范围取零）。$t=0$ 时差为零。故 $0\le U_S-I_S\le H_{20}^S$。逐点有

$$
 U_SL_R-H_{20}^S\le I_SI_R\le U_SU_R .
 \tag{A.1}
$$

左式两侧之差为 $U_S(I_R-L_R)+H_{20}^S-(U_S-I_S)I_R\ge0$。右式用到 $U_S\ge I_S\ge0,\ U_R\ge I_R\ge0$。乘以奇数指示仍然成立。

在各素数以概率 $1/p$ 独立整除的主项模型中，$\mathbb E I_S=V_S,\ \mathbb E H_{20}^S=\delta$，其中

$$
  \delta=\sum_{\substack{c\mid P_S\\\omega(c)=20}}1/c,\qquad N_{20}=\binom{808}{20}.
$$

故 $V_S\le\mathbb E U_S\le V_S+\delta$，与保留部分及 $2$ 的主项相乘。下筛的归一化旧主项下界 $>0.9108$，乘 $\mathbb E U_S/V_S\ge1$ 保持该下界。旧上筛主项上界 $<1$，相应新增费用至多 $\delta/V_S$。(A.1) 下筛还要扣 $\Lambda\sum_{a\in\mathcal A}H_{20}^S(a)\le\Lambda(h\delta+N_{20})$，此处已放宽到包含偶数。沿用 $N_c=2e^{-\gamma}(1-1/(2(\alpha L_b)^2))/\alpha$。由 $hV(z)\ge N_c e^{L/2}/L$ 得两项新增的归一化费用分别至多

$$
 \frac{\delta}{V_S},\qquad
 \frac{\Lambda}{N_c}\big(2L_2\delta+N_{20}L_1 e^{-L_1/2}\big).
 \tag{A.2}
$$

对展开 $U_S$ 所得每个固定 $c$，余项是 $E(cqtd)$，下筛取 $q=1$，奇偶因子 $t=1,2$。这是因为 $c$ 与 $qtd$ 互素，联合整除条件恰为 $cqtd\mid a$。第 6 节引理 B 保留原 $L,K$，两端仅在相位里同除以 $c$，与公共因子 $s$ 的缩放可以同时实施。取三角不等式后，表中每个单项按原 $\theta_c$ 乘以

$$
  B_{\theta_c}=\sum_{\substack{c\mid P_S\\\omega(c)\le20}}c^{\theta_c},
  \qquad \theta_c=0,\ 1/4,\ 1/2,\ -1/4 .
 \tag{A.3}
$$

平凡计数取 $\theta_c=0$。合并 $q$ 后 $M_0,N_0$ 的幂次之和仍等于第 6 节表中 $U,V$ 的幂次之和，故一阶零频、二阶零频、正频分别以 $3,5/2,1$ 识别，其他项以 $2$ 或 $3/2$ 识别。该分类在对二进盒作几何求和之前进行。

各 $B_\theta,\delta$ 可用同一有限递推计算。初始化 $b_0=1,\ b_1=\cdots=b_{20}=0$，依次对 $p\in S$，按 $j=20,19,\ldots,1$ 更新 $b_j\leftarrow b_j+p^\theta b_{j-1}$。最后 $B_\theta=\sum_{j=0}^{20}b_j$，取 $\theta=-1$ 时 $\delta=b_{20}$。这由多项式 $\prod_{p\in S}(1+p^\theta T)$ 的系数比较即得。附录 A.1 的单项在 $L_0=L_b=20000$ 处的归一化上界设为 $A_i$，其 $g_i=1/2-\rho_i>0,\ m_i=k_i+1+4{\bf1}_{\rm boxed}$ 满足 $m_i/g_i<861$。在 $L\ge L_1$ 的上界是

$$
 A_i(L/L_0)^{m_i}\exp[-g_i(L-L_0)] ,
$$

它单调递减，故将 (A.3) 的系数乘在 $L_1$ 处即可。证书给出下列向外舍入结果。

| 量 | 已认证的界 |
|---|---:|
| $\delta,\ V_S$ | $\delta<1.678444\cdot10^{-16},\ V_S>0.13146648$ |
| (A.2) 上筛、下筛费用 | $<1.277\cdot10^{-15},\ <9.866\cdot10^{-11}$ |
| $\log B_0,\ \log B_{1/4},\ \log B_{1/2},\ \log B_{-1/4}$ | 分别 $<91.34421,\ 131.78836,\ 174.53981,\ 53.76071$ |
| 全部归一化双线性余项，已乘 (A.3) | $<2.056\cdot10^{-12}$ |
| (R) 归一化右端的下界，含坏平方及末端费用 | $>0.00694406936503$ |

**无穷尾 $L\ge L_2$。** 把确定的非负 $I_S$ 乘入点态筛不等式，然后精确展开 $I_S(a)=\sum_{c\mid(a,P_S)}\mu(c)$。主项恰乘 $V_S$ 并与 $V_R(z_j)$ 配合还原为 $V_o(z_j)$，这里没有 (A.2) 的两项损失。每个单项的全部模数费用至多 $F_S=\prod_{p\in S}(1+\sqrt p)$，因各 $\theta_c\le1/2$。与 $L_0$ 处相比单项的对数下降量至少为

$$
 g_i(L-L_0)-m_i\log(L/L_0)
 \ \ge\ m_i\{(L-L_0)/861-\log(L/L_0)\}.
$$

花括号自 $L_2$ 起递增且其左端值 $>3456.081$，而 $\log F_S<3189.803$。由 $m_i\ge1$，统一乘回费用后，附录 A.1 双线性余项的原上界 $0.000003120856354$ 乘 $\exp(\log F_S-[(L_2-L_0)/861-\log(L_2/L_0)])$ 小于 $7.092\cdot10^{-122}$（证书使用未舍入的球）。平方和最后素数的费用仍按 (R) 在原序列直接估计。于是此段的归一化下界也大于 $0.00694406$。两段在 $L=L_2$ 相接，由 $L=2\log n$ 得定理。 $\square$


## 附录 B　可执行的参数表与验证器

两张逐行有理表和计算程序合为一个文件。依赖 Python、NumPy、python-flint。默认同时验两册；命令行选择单册也会从头核实 $B$ 以前的全部标签纪录。程序在读入每个显式方向、截断指数时检验 $\kappa\ge0$，在使用处再检一次。禁止用优化开关跳过断言。其输出的最后两个十进下界取自 Arb 下端的向下舍入，并与整个球作严格比较。[独立单文件](certificate_v2.py) · [本机运行日志](certificate_v2.log)

~~~powershell
$py = 'D:\UGit\AI4S\.venv\Scripts\python.exe'
& $py -B -X utf8 .\certificate_v2.py
~~~

若只有本稿，可将下面唯一的 Python 代码块保存为所示文件运行。也可在稿件目录中用以下命令直接执行附录，均不需要 R3、M1 或 V3 的数据文件。

~~~powershell
@'
from pathlib import Path
text = Path("MANUSCRIPT_v2.md").read_text(encoding="utf-8")
fence = chr(96)*3
program = text.split(fence+"python\n", 1)[1].split("\n"+fence, 1)[0]
exec(compile(program, "certificate_v2.py", "exec"))
'@ | & $py -B -X utf8 -
~~~

```python
"""Certificate for an integer of Omega <= 2 between consecutive squares.

Run: python -B -X utf8 certificate_v2.py [hybrid|pure]
Requires Python 3.10+, numpy and python-flint. No other input files.
The two tables give exact rational parameters and witness choices. The signed
main terms, shell costs and remainders are recomputed. All assertions matter.
"""
import math
import sys
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as F
from functools import cache

import numpy as np
import flint
from flint import arb, ctx, fmpq, fmpz

if not __debug__:
    raise RuntimeError("certificate requires checks enabled: omit -O and -OO")

ctx.prec = 240
CUTOFF = 463181
PI = arb.pi()
LOG2 = arb(2).log()
HALF = F(1, 2)
LOW = F(-3, 2000)
TAG = F(10331, 100000)
MEASURE = 6144
COUNT = 4096
SCALE = 1 << 240
KNUM = 100027
KDEN = 100000
DEPTH = 72
STATE = 1 << 45
UNIT = 1 << 30
LIMIT = (1 << 63) - 1

# Powers extracted from the two axes, in the order of the five Lemma B terms.
BOXED_POWERS = tuple(map(F, ["49/50", "12/25", "12/25", "37/25", "23/100"]))
ZERO_POWERS = (F(0),) * 5

# Family: L0, alpha, beta, number of upper blocks, subcells per box.
FAMILIES = {"hybrid": (1290, F("0.1185"), F("0.4818"), 250, 6),
            "pure": (1619, F("0.115"), F("0.484"), 240, 3)}

# i sigma mu cap zeta Delta radius-or-dash direction kappa
# All columns until radius describe the Rosser candidate; a radius selects
# the Selberg construction in that block. Delta stays fixed as L increases.
# Row 0 is the lower sieve. Upper row i has endpoints
# alpha + (i-1)*(beta-alpha)/J and alpha + i*(beta-alpha)/J.
TABLE = {
    "hybrid": """\
0 105423595047/200000000000 314206526584335469211/776514110100000000000 0.1185 19/1000 1/2800 - v=n 73/1200
1 42620082877/100000000000 0 237/2000 2/125 3/5600 - v=qm 29/500
2 53183860841/125000000000 0 237/2000 2/125 3/5600 - v=qm 117/2000
3 106184954123/250000000000 0 237/2000 2/125 3/5600 - v=qm 59/1000
4 424009874451/1000000000000 0 237/2000 2/125 3/5600 - v=qm 3/50
5 423279932409/1000000000000 0 237/2000 2/125 3/5600 - v=qm 121/2000
6 13189062199/31250000000 0 3125807741163/26409374398000 2/125 3/5600 - v=qm 367/6000
7 105329730033/250000000000 0 24963146017821/210909460066000 2/125 3/5600 - v=qm 37/600
8 42058897809/100000000000 0 9967958780733/84217795618000 2/125 3/5600 - v=qm 47/750
9 419859036049/1000000000000 0 33168863847871/280239357366000 2/125 3/5600 - v=qm 379/6000
10 419127965813/1000000000000 0 99333327897681/839255931626000 2/125 3/5600 - v=qm 77/1200
11 418398023771/1000000000000 0 99160331633727/837796047542000 2/125 3/5600 - v=qm 97/1500
12 41766808173/100000000000 0 9898733537001/83633616346000 2/125 3/5600 - v=qm 391/6000
13 52117267461/125000000000 0 12351792388257/104359534922000 2/125 3/5600 - v=qm 397/6000
14 416208197647/1000000000000 0 32880447614113/277805465098000 2/125 3/5600 - v=qm 1/15
15 207739127803/500000000000 0 49234173289311/415978255606000 2/125 3/5600 - v=qm 203/3000
16 414747185369/1000000000000 0 98295082932453/830494370738000 2/125 3/5600 - v=qm 409/6000
17 6469019427/15625000000 0 1533157604199/12953663854000 2/125 3/5600 - v=qm 83/1200
18 206644214741/500000000000 0 16324892964539/137929476494000 2/125 3/5600 - v=qm 209/3000
19 82511471849/200000000000 0 6518406276071/55074314566000 2/125 3/5600 - v=qm 53/750
20 102956854301/250000000000 0 24400774469337/206163708602000 2/125 3/5600 - v=qm 427/6000
21 411095218773/1000000000000 0 97429566849201/823190437546000 2/125 3/5600 - v=qm 43/600
22 205177561489/500000000000 0 48627082072893/410855122978000 2/125 3/5600 - v=qm 109/1500
23 409586822313/1000000000000 0 97072076888181/820173644626000 2/125 3/5600 - v=qm 109/1500
24 408707958557/1000000000000 0 96863786178009/818415917114000 2/125 3/5600 - v=qm 109/1500
25 5094984167/12500000000 0 1207511247579/10214968334000 13/1000 1/2800 - v=qm 217/3000
26 10161283981/25000000000 0 2408224303497/20372567962000 2/125 3/5600 - v=qm 431/6000
27 50478679313/125000000000 0 11963446997181/101207358626000 2/125 3/5600 - v=qm 211/3000
28 20050673013/50000000000 0 4752009504081/40201346026000 2/125 3/5600 - v=qm 26/375
29 398133178913/1000000000000 0 31452521134127/266088785942000 2/125 3/5600 - v=qm 407/6000
30 395248384787/1000000000000 0 31224622398173/264165589858000 2/125 3/5600 - v=qm 199/3000
31 98090051519/250000000000 0 7749114070001/65560034346000 2/125 3/5600 - v=qm 389/6000
32 15578790839/40000000000 0 1230724476281/10412527226000 2/125 3/5600 - v=qm 19/300
33 38657595129/100000000000 0 9161850045573/77515190258000 2/125 3/5600 - v=qm 371/6000
34 383678747021/1000000000000 0 30310621014659/256452498014000 2/125 3/5600 - v=qm 181/3000
35 76059157977/200000000000 0 18026020440549/153118315954000 13/1000 1/2800 - v=qm 353/6000
36 94353313037/250000000000 0 7453911729923/63318875358000 13/1000 1/2800 - v=qm 43/750
37 187263664913/500000000000 0 44381488584381/377027329826000 13/1000 1/2800 - v=qm 67/1200
38 371638022921/1000000000000 0 29359403810759/249425348614000 13/1000 1/2800 - v=qm 163/3000
39 2949971677/8000000000 0 233047762483/1979981118000 13/1000 1/2800 - v=qm 317/6000
40 73170302349/200000000000 0 17341361656713/147340604698000 13/1000 1/2800 - v=qm 77/1500
41 90738576869/250000000000 0 7168347572651/60909051246000 13/1000 1/2800 - v=qm 299/6000
42 360054846817/1000000000000 0 85332998695629/725109693634000 13/1000 1/2800 - v=qm 29/600
43 178576000787/500000000000 0 42322512186519/359652001574000 13/1000 1/2800 - v=qm 281/6000
44 354272848421/1000000000000 0 1674105076148400076411/14270913936840000000000 13/1000 1/2800 - v=qm 11/240
45 70277610859/200000000000 0 686269507929563290549/5898134238250000000000 13/1000 1/2800 - v=qm 133/3000
46 174250501889/500000000000 0 1012617567417196780433/8775025094450000000000 13/1000 1/2800 - v=qm 257/6000
47 345611696873/1000000000000 0 39838236509142392630527/348111696873000000000000 13/1000 1/2800 - v=qm 31/750
48 342719005383/1000000000000 0 1119329367685999870203/9863400153800000000000 13/1000 1/2800 - v=qm 239/6000
49 84955732327/250000000000 0 9629899056847647018469/85580732327000000000000 13/1000 1/2800 - v=qm 23/600
50 84231149211/250000000000 0 9466928431375246917921/84856149211000000000000 13/1000 1/2800 - v=qm 221/6000
51 33402400799/100000000000 0 148883573421869631571/1346096031960000000000 13/1000 1/2800 - v=qm 53/1500
52 166474209469/500000000000 53159848684921964027473/252336314203500000000000 9273176253298840881311/84112104734500000000000 19/1000 1/2800 - v=n 7/120
53 331499816803/1000000000000 70088846734284683478097/334999816803000000000000 12257436854261696570857/111666605601000000000000 19/1000 1/2800 - v=n 7/120
54 82762803667/250000000000 625200852763/3000000000000 2285234577200567388173/20846950916750000000000 19/1000 1/2000 - v=n 7/120
55 164801306267/500000000000 620845850629/3000000000000 3624565851684429677233/33210261253400000000000 19/1000 1/2000 - v=n 7/120
56 327154010399/1000000000000 40644736116131812699901/198392406239400000000000 17909732708106665111343/165327005199500000000000 19/1000 1/2800 - v=n 7/120
57 326704280069/1000000000000 306067359083/1500000000000 17806696575435159491651/164602140034500000000000 19/1000 1/2000 - v=n 7/120
58 64651135587/200000000000 201259905343/1000000000000 2338827458449784729633/21850378529000000000000 19/1000 1/2800 - v=n 57/1000
59 324235789827/1000000000000 593353427923/3000000000000 35079283734833038583241/326735789827000000000000 13/1000 1/2800 1699/10000 v=m 269/5000
60 162143029749/500000000000 295998648797/1500000000000 1091532848141763205767/10165189359312500000000 13/1000 1/2800 849/5000 v=m 543/10000
61 322837457363/1000000000000 587642295457/3000000000000 34618166004726261630361/323837457363000000000000 13/1000 1/2800 847/5000 v=m 137/2500
62 79972213807/250000000000 580287293323/3000000000000 388051632441197306671/3663509718500000000000 13/1000 1/2800 337/2000 v=m 553/10000
63 319939124899/1000000000000 289465581497/1500000000000 3400032541913277167559/32093912489900000000000 13/1000 1/2800 421/2500 v=m 279/5000
64 79622630691/250000000000 28728808043/150000000000 1203343230997117267977/11410375813000000000000 13/1000 1/2800 21/125 v=m 563/10000
65 31704192063/100000000000 285110579363/1500000000000 417353565219617119203/3975524007875000000000 13/1000 1/2800 837/5000 v=m 71/1250
66 3155921903/10000000000 282932514197/1500000000000 330841134996433189979/3165921903000000000000 13/1000 1/2800 167/1000 v=m 573/10000
67 62828717633/200000000000 28075501313/150000000000 819539218325626375137/7878589704125000000000 13/1000 1/2800 104/625 v=m 289/5000
68 78173464459/250000000000 557153895931/3000000000000 2030011229013274172351/19605866114750000000000 13/1000 1/2800 83/500 v=n 583/10000
69 309745255701/1000000000000 549798893797/3000000000000 1281013067130801329451/12489810228040000000000 13/1000 1/2800 1651/10000 v=m 583/10000
70 77448881343/250000000000 137110690867/750000000000 398522612028184660383/3884944067150000000000 13/1000 1/2800 33/200 v=m 593/10000
71 308346923237/1000000000000 544087761331/3000000000000 10528275054437293726081/103115641079000000000000 13/1000 1/2800 823/5000 v=m 299/5000
72 306897192907/1000000000000 269865815501/1500000000000 31289001393046035120881/307897192907000000000000 13/1000 1/2800 41/250 v=m 603/10000
73 152723731289/500000000000 535375500673/3000000000000 484290148272391147481/4788241602781250000000 13/1000 1/2800 409/2500 v=m 38/625
74 302498860443/1000000000000 528020498539/3000000000000 30550267457187231485121/304998860443000000000000 13/1000 1/2800 1627/10000 v=m 38/625
75 151274565057/500000000000 52666436821/300000000000 15205053851406472463487/151774565057000000000000 13/1000 1/2800 813/5000 v=m 309/5000
76 37449924973/125000000000 259654118939/1500000000000 104061808833021489623/1048956249250000000000 13/1000 1/2800 1617/10000 v=m 309/5000
77 299650797649/1000000000000 16186038617/93750000000 5966241809911295351299/60130159529800000000000 13/1000 1/2800 101/625 v=m 157/2500
78 7455026683/25000000000 102719421083/600000000000 738593357763269924617/7480026683000000000000 13/1000 1/2800 403/2500 v=m 633/10000
79 29525133699/100000000000 253120487543/1500000000000 363872021262902994357/3721891712375000000000 13/1000 1/2800 1603/10000 v=m 633/10000
80 295301606661/1000000000000 504884844757/3000000000000 7243240107852879600717/74075401665250000000000 13/1000 1/2800 801/5000 v=m 643/10000
81 146176502263/500000000000 24876492131/150000000000 14271715524245522003441/147426502263000000000000 13/1000 1/2800 1593/10000 v=m 643/10000
82 292403274197/1000000000000 496173712291/3000000000000 7101993214845584613061/73350818549250000000000 13/1000 1/2800 199/1250 v=m 653/10000
83 289453543867/1000000000000 244408790981/1500000000000 1748902895623348168177/18247096491687500000000 13/1000 1/2800 1583/10000 v=m 653/10000
84 144001906769/500000000000 484461451633/3000000000000 13852020885136462150829/145251906769000000000000 13/1000 1/2800 1579/10000 v=m 329/5000
85 36006760401/125000000000 60388165163/375000000000 689264974632739381317/7226352080200000000000 13/1000 1/2800 789/5000 v=n 167/2500
86 285104352879/1000000000000 19029967639/120000000000 2715140824921748802897/28760435287900000000000 13/1000 1/2800 1569/10000 v=m 167/2500
87 35644468843/125000000000 237197094419/1500000000000 3377440311801016284707/35769468843000000000000 13/1000 1/2800 98/625 v=m 339/5000
88 141103010207/500000000000 467038058509/3000000000000 13302276988182163885451/142353010207000000000000 13/1000 1/2800 1559/10000 v=m 339/5000
89 56151258017/200000000000 23134096409/150000000000 2633310766471449927073/28325629008500000000000 13/1000 1/2800 311/2000 v=m 683/10000
90 55861311951/200000000000 458325797851/3000000000000 5212610643842684407233/56361311951000000000000 13/1000 1/2800 1549/10000 v=m 43/625
91 138928414713/500000000000 226984833761/1500000000000 12897195319885173070851/140178414713000000000000 13/1000 1/2800 309/2000 v=m 693/10000
92 34738387387/125000000000 452613537193/3000000000000 133675260119084834161/1452641141125000000000 13/1000 1/2800 193/1250 v=m 349/5000
93 276457368767/1000000000000 448257406861/3000000000000 6349762757794042722643/69364342191750000000000 13/1000 1/2800 769/5000 v=m 703/10000
94 275007638437/1000000000000 110975319133/750000000000 25133843985916632159557/276007638437000000000000 13/1000 1/2800 767/5000 v=m 177/2500
95 68389477027/250000000000 439545146203/3000000000000 1243501440335873675867/13727895405400000000000 13/1000 1/2800 763/5000 v=n 713/10000
96 136054088889/500000000000 217594507937/1500000000000 246076054939449540381/2731081777780000000000 13/1000 1/2800 19/125 v=m 359/5000
97 269158447449/1000000000000 85566577109/600000000000 12105822177396877011003/135829223724500000000000 13/1000 1/2800 1509/10000 v=m 717/10000
98 67301897231/250000000000 426475627021/3000000000000 167268978851645368869/1876441589750000000000 13/1000 1/2800 751/5000 v=m 359/5000
99 53551571719/200000000000 422119496689/3000000000000 1588565754923249708357/17917190573000000000000 13/1000 1/2800 373/2500 v=m 359/5000
100 132407448717/500000000000 41477013553/300000000000 132407448717/1510000000000 13/1000 1/2800 1481/10000 v=m 717/10000
101 33112517643/125000000000 12960982631/93750000000 11388430146516843681/129834053292968750000 13/1000 1/2800 737/5000 v=m 713/10000
102 131772589589/500000000000 414947920261/3000000000000 230859624660283675281/2645451791780000000000 13/1000 1/2800 183/1250 v=m 177/2500
103 52441428027/200000000000 207589121087/1500000000000 1142628997979866652607/13160357006750000000000 13/1000 1/2800 727/5000 v=m 703/10000
104 260867972897/1000000000000 415406307697/3000000000000 104723091820837417193/1212351726375000000000 13/1000 1/2800 361/2500 v=m 349/5000
105 258029933853/1000000000000 41263662961/300000000000 11129887681981287439677/130264966926500000000000 13/1000 1/2800 1433/10000 v=n 173/2500
106 25819189481/100000000000 415866951523/3000000000000 553983828150276057523/6479797370250000000000 13/1000 1/2800 713/5000 v=m 43/625
107 256852727571/1000000000000 416095017049/3000000000000 21930521982809393701341/257852727571000000000000 13/1000 1/2800 177/1250 v=m 683/10000
108 15969668033/62500000000 208162669481/1500000000000 271288372275482970661/3206433606600000000000 13/1000 1/2800 703/5000 v=m 339/5000
109 50835329897/200000000000 3332445287/24000000000 42953606485536243321/510353298970000000000 13/1000 1/2800 349/2500 v=m 673/10000
110 251338610441/1000000000000 103446495697/750000000000 10562821792191550933087/126919305220500000000000 13/1000 1/2800 277/2000 v=m 667/10000
111 125750285699/500000000000 417016304701/3000000000000 1314239196710665066109/15781285712375000000000 13/1000 1/2800 69/500 v=m 667/10000
112 125081266177/500000000000 208623313307/1500000000000 1733759799291673104539/20930211029500000000000 13/1000 1/2800 171/1250 v=m 329/5000
113 62205841279/250000000000 417474692137/3000000000000 5145851853677389855099/62455841279000000000000 13/1000 1/2800 679/5000 v=m 653/10000
114 247468403151/1000000000000 208835584103/1500000000000 20360291046739380794529/248468403151000000000000 13/1000 1/2800 337/2500 v=m 81/1250
115 61159283319/250000000000 51864378557/375000000000 31280484173678133381/386151770743750000000 13/1000 1/2800 1337/10000 v=m 321/5000
116 244805863401/1000000000000 418158888709/3000000000000 1992540285386267067/24580586340100000000 13/1000 1/2800 333/2500 v=m 321/5000
117 121737860861/500000000000 418405005349/3000000000000 1231868849129678914837/15279732607625000000000 13/1000 1/2800 33/250 v=m 633/10000
118 121072790021/500000000000 418651121989/3000000000000 9747786012255021500891/121572790021000000000000 13/1000 1/2800 131/1000 v=m 157/2500
119 240814310167/1000000000000 418894982239/3000000000000 1205139616965439052909/15113394385437500000000 13/1000 1/2800 13/100 v=m 623/10000
120 29748021061/125000000000 416141098879/3000000000000 2368850367227884388387/30060521061000000000000 13/1000 1/2800 1289/10000 v=m 617/10000
121 29769253351/125000000000 419387215519/3000000000000 1178714704298077583401/14947126675500000000000 13/1000 1/2800 321/2500 v=m 617/10000
122 29602985641/125000000000 209816666081/1500000000000 2331224190901761811517/29727985641000000000000 13/1000 1/2800 159/1250 v=m 38/625
123 29436717931/125000000000 209939724401/1500000000000 576291359131504205633/7390429482750000000000 13/1000 1/2800 631/5000 v=m 603/10000
124 234164729963/1000000000000 52515977729/375000000000 9117100246483042286183/117582364981500000000000 13/1000 1/2800 313/2500 v=n 299/5000
125 57833647071/250000000000 52171742309/375000000000 407089315224902989437/5314422461000000000000 13/1000 1/2800 1241/10000 v=m 37/625
126 57876111651/250000000000 52577506889/375000000000 556972405254615509769/7265763956375000000000 13/1000 1/2800 309/2500 v=m 37/625
127 14386387643/62500000000 420881966479/3000000000000 1101283701422048167087/14448887643000000000000 13/1000 1/2800 153/1250 v=m 147/2500
128 114430543083/500000000000 421146134239/3000000000000 8709645338939888599437/114930543083000000000000 13/1000 1/2800 607/5000 v=m 583/10000
129 4550776837/20000000000 210704022803/1500000000000 6261464586639255713/83105033400000000000 13/1000 1/2800 301/2500 v=m 289/5000
130 226717725729/1000000000000 422672213363/3000000000000 8528855301736050343227/113608862864500000000000 13/1000 1/2800 2393/20000 v=m 1151/20000
131 28112076201/125000000000 1318551191/9375000000 2102788974454165705257/28237076201000000000000 13/1000 1/2800 297/2500 v=m 143/2500
132 111787746743/500000000000 422200548877/3000000000000 2078210959494533166421/28071936685750000000000 13/1000 1/2800 147/1250 v=m 563/10000
133 5556387639/25000000000 13202092907/93750000000 410759646171211346427/5581387639000000000000 13/1000 1/2800 583/5000 v=m 279/5000
134 55233315311/250000000000 422728884391/3000000000000 4058976753737511073039/55483315311000000000000 13/1000 1/2800 289/2500 v=m 553/10000
135 219590709421/1000000000000 422950180747/3000000000000 3207925190283797659513/44118141884200000000000 13/1000 1/2800 573/5000 v=m 137/2500
136 43354144299/200000000000 210108302447/1500000000000 314777963581811403183/4385414429900000000000 13/1000 1/2800 227/2000 v=m 271/5000
137 847463803/3906250000 423483029041/3000000000000 15290178604094800007/212842513250000000000 13/1000 1/2800 113/1000 v=m 271/5000
138 215631873837/1000000000000 211875854789/1500000000000 3093558734311179895107/43326374767400000000000 13/1000 1/2800 559/5000 v=m 533/10000
139 214320911469/1000000000000 212018092421/1500000000000 955044991812865361079/13457556966812500000000 13/1000 1/2800 277/2500 v=m 33/625
140 2130099491/10000000000 212160330053/1500000000000 37736960566636706999/535024872750000000000 13/1000 1/2800 549/5000 v=m 523/10000
141 53049746683/250000000000 42560513537/300000000000 3736300452275100984931/53174746683000000000000 13/1000 1/2800 2181/20000 v=n 1041/20000
142 52597006091/250000000000 212444805317/1500000000000 1840790927996486246389/26423503045500000000000 13/1000 1/2800 541/5000 v=n 517/10000
143 104539659193/500000000000 212589299339/1500000000000 7272059717708700236951/105039659193000000000000 13/1000 1/2800 67/625 v=m 32/625
144 207769484213/1000000000000 106366332583/750000000000 7181445042063988366033/104384742106500000000000 13/1000 1/2800 53/500 v=m 503/10000
145 206461906429/1000000000000 425756574763/3000000000000 7091553098103388254037/103730953214500000000000 13/1000 1/2800 21/200 v=m 249/5000
146 102577164323/500000000000 426047819197/3000000000000 100031818567998486597/1472530918900000000000 13/1000 1/2800 13/125 v=m 493/10000
147 202347879057/1000000000000 211670660009/1500000000000 13725342336631179132153/204847879057000000000000 13/1000 1/2800 1029/10000 v=m 487/10000
148 50635357367/250000000000 213317410421/1500000000000 3412712920555931267009/50885357367000000000000 13/1000 1/2800 64/625 v=m 487/10000
149 12577397779/62500000000 426935090833/3000000000000 842262369548958469371/12639897779000000000000 13/1000 1/2800 507/5000 v=m 241/5000
150 199935299459/1000000000000 53404420103/375000000000 13302668632285733052289/200935299459000000000000 13/1000 1/2800 501/5000 v=m 473/10000
151 198613055143/1000000000000 427497272191/3000000000000 13127734678306824437161/199613055143000000000000 13/1000 1/2800 62/625 v=m 117/2500
152 197813374723/1000000000000 53600538919/375000000000 3247436912810476259239/49578343680750000000000 13/1000 1/2800 1969/20000 v=m 931/20000
153 97257411249/500000000000 4251136069/30000000000 6344752189974158852559/98507411249000000000000 13/1000 1/2800 971/10000 v=m 457/10000
154 48679349617/250000000000 428425158841/3000000000000 630953355370211194189/9785869923400000000000 13/1000 1/2800 483/5000 v=n 457/10000
155 193421102633/1000000000000 428738967169/3000000000000 6226017226227482321341/97210551316500000000000 13/1000 1/2800 477/5000 v=m 453/10000
156 192130447771/1000000000000 429064057447/3000000000000 6143417120569664365387/96565223885500000000000 13/1000 1/2800 59/625 v=m 28/625
157 189342049299/1000000000000 213196830251/1500000000000 1503467167057996646727/23980256162375000000000 13/1000 1/2800 - v=m 371/6000
158 47014258853/250000000000 426730032727/3000000000000 2966522446743128776741/47639258853000000000000 13/1000 1/2000 - v=m 371/6000
159 185778790693/1000000000000 6653104906681148115113/47319697673250000000000 60644289526078395549/985827034859375000000 13/1000 1/4000 - v=m 187/3000
160 46375700591/250000000000 213717183317/1500000000000 240583931365022640527/3916725049250000000000 13/1000 1/2000 - v=m 187/3000
161 184723429451/1000000000000 40002157124961177578753/280085144176500000000000 11421255710878197438199/186723429451000000000000 13/1000 1/2800 - v=m 19/300
162 45734603891/250000000000 428118393031/3000000000000 1404131205622422361021/23179801945500000000000 13/1000 1/2800 - v=m 187/3000
163 181578441723/1000000000000 0 10977585741881757163011/182578441723000000000000 13/1000 23/28000 - v=n 269/6000
164 180845115097/1000000000000 0 10889338003245356749287/181845115097000000000000 13/1000 23/28000 - v=n 11/240
165 180130967783/1000000000000 0 180130967783/3020000000000 13/1000 1/2800 - v=n 139/3000
166 89696564189/500000000000 0 2678914539528278276787/45098282094500000000000 13/1000 1/2800 - v=n 281/6000
167 178681237453/1000000000000 0 2126203036789924786647/35936247490600000000000 13/1000 1/2800 - v=n 287/6000
168 88974519511/500000000000 0 1757384631787677984671/29824839837000000000000 13/1000 1/2800 - v=n 29/600
169 44307876781/250000000000 0 237720037812533653069/4050716071000000000000 13/1000 1/2800 - v=n 37/750
170 5515744421/31250000000 0 12967757787915313053/221879776840000000000 13/1000 1/2800 - v=n 299/6000
171 878903243/5000000000 0 51448041507769108987/883903243000000000000 13/1000 1/2800 - v=n 61/1200
172 175057475727/1000000000000 0 1457908102346815805673/25151067961000000000000 13/1000 1/2800 - v=n 77/1500
173 87163766843/500000000000 0 506033386332539837739/8766376684300000000000 13/1000 1/2800 - v=n 157/3000
174 173610001787/1000000000000 0 5018881245372007018391/87305000893500000000000 13/1000 1/2800 - v=n 317/6000
175 172875546967/1000000000000 0 4976627530798583217971/86937773483500000000000 13/1000 1/2800 - v=n 323/6000
176 43040349913/250000000000 0 493571339894581464593/8658069982600000000000 13/1000 1/2800 - v=n 163/3000
177 171425816637/1000000000000 0 9787495505477738625627/172425816637000000000000 13/1000 1/2800 - v=n 329/6000
178 170711669323/1000000000000 0 170711669323/3020000000000 13/1000 1/2800 - v=n 67/1200
179 84990863641/500000000000 0 534653593392936830963/9498984849000000000000 13/1000 1/2800 - v=n 169/3000
180 169260810799/1000000000000 0 119281800012550987301/2128260134987500000000 13/1000 1/2800 - v=n 43/750
181 5266730673/31250000000 0 59132264509598392503/1059596134600000000000 13/1000 1/2800 - v=n 347/6000
182 83904976137/500000000000 0 469006457523884036103/8440497613700000000000 13/1000 1/2800 - v=n 353/6000
183 167089035791/1000000000000 0 9299945336898655613293/168089035791000000000000 13/1000 1/2800 - v=n 89/1500
184 2079460467/12500000000 0 115235737473724062237/2091960467000000000000 13/1000 1/2800 - v=n 181/3000
185 165640433657/1000000000000 0 4569932731077734424547/83320216828500000000000 13/1000 1/2800 - v=n 73/1200
186 164901466057/1000000000000 0 2264685014397107295047/41475366514250000000000 13/1000 1/2800 - v=n 23/375
187 82095915761/500000000000 0 4490587644057442887321/82595915761000000000000 13/1000 1/2800 - v=n 187/3000
188 163457376701/1000000000000 0 1780249759901335117/32891475340200000000 13/1000 1/2800 - v=n 377/6000
189 81370486499/500000000000 0 4411815441270186016269/81870486499000000000000 13/1000 1/2800 - v=n 383/6000
190 162012159151/1000000000000 0 8745017176178570694593/163012159151000000000000 13/1000 1/2800 - v=n 193/3000
191 161290114473/1000000000000 0 8667480510327705254973/162290114473000000000000 13/1000 1/2800 - v=n 49/750
192 80282906703/500000000000 0 4295024213300049604833/80782906703000000000000 13/1000 1/2800 - v=n 79/1200
193 79919063877/500000000000 0 4256302187385475649769/80419063877000000000000 13/1000 1/2800 - v=n 401/6000
194 79559169733/500000000000 0 527271612042548481629/10007396216625000000000 13/1000 1/2800 - v=n 101/1500
195 3959625321/25000000000 0 104487571627582713039/1992312660500000000000 13/1000 1/2800 - v=n 41/600
196 157668609137/1000000000000 0 8283794343207812954213/158668609137000000000000 13/1000 1/2800 - v=n 413/6000
197 19678282119/125000000000 0 1029045509372791939473/19740782119000000000000 13/1000 1/2800 - v=n 209/3000
198 78096465163/500000000000 0 4064970929510849351503/78596465163000000000000 13/1000 1/2800 - v=n 211/3000
199 38963617971/250000000000 0 2023714476665681243379/39213617971000000000000 2/125 3/5600 - v=n 107/1500
200 154788327789/1000000000000 0 7984839320368608254367/155788327789000000000000 2/125 3/5600 - v=n 431/6000
201 153022702913/1000000000000 0 1951073701123549486663/38505675728250000000000 2/125 3/5600 - v=n 217/3000
202 75182902069/500000000000 0 1884125898857563186331/37841451034500000000000 2/125 3/5600 - v=n 431/6000
203 147504702103/1000000000000 0 3626679113328372452527/74252351051500000000000 2/125 3/5600 - v=n 211/3000
204 28925786707/200000000000 0 139484485753477094719/2912578670700000000000 2/125 3/5600 - v=n 26/375
205 141754293161/1000000000000 0 2233557828115587871339/47584764387000000000000 2/125 3/5600 - v=n 407/6000
206 138878524593/1000000000000 0 6432491098536374079657/139878524593000000000000 2/125 3/5600 - v=n 199/3000
207 33962225533/250000000000 0 193777131775876008307/4307778191625000000000 13/1000 1/2800 - v=n 49/750
208 66487694977/500000000000 0 2971590250543237167141/67487694977000000000000 13/1000 1/2800 - v=n 383/6000
209 5204075111/40000000000 0 113819220901254346687/2642037555500000000000 13/1000 1/2800 - v=n 187/3000
210 127228365597/1000000000000 0 30153122646489/258456731194000 13/1000 1/2800 - v=n 73/1200
211 124355981613/1000000000000 0 29472367642281/252711963226000 13/1000 1/2800 - v=n 89/1500
212 12098359763/100000000000 0 955770421277/8232239842000 13/1000 1/2800 - v=n 341/6000
213 119612341841/1000000000000 0 9449375005439/80408227894000 13/1000 1/2800 - v=n 341/6000
214 58371671221/500000000000 0 58371671221/500000000000 13/1000 1/2800 - v=n 83/1500
215 56937171521/500000000000 0 56937171521/500000000000 13/1000 1/2800 - v=n 323/6000
216 111005343643/1000000000000 0 111005343643/1000000000000 13/1000 1/2800 - v=n 157/3000
217 108137472439/1000000000000 0 108137472439/1000000000000 13/1000 1/2800 - v=n 61/1200
218 105270729429/1000000000000 0 105270729429/1000000000000 13/1000 1/2800 - v=n 37/750
219 51202557307/500000000000 0 51202557307/500000000000 13/1000 1/2800 - v=n 287/6000
220 49643746479/500000000000 0 49643746479/500000000000 2/125 3/5600 - v=n 281/6000
221 48211503169/500000000000 0 48211503169/500000000000 2/125 3/5600 - v=n 17/375
222 23515194027/250000000000 0 23515194027/250000000000 2/125 3/5600 - v=n 67/1500
223 11462459259/125000000000 0 11462459259/125000000000 2/125 3/5600 - v=n 257/6000
224 11104962529/125000000000 0 11104962529/125000000000 2/125 3/5600 - v=n 31/750
225 42990427293/500000000000 0 42990427293/500000000000 2/125 3/5600 - v=n 239/6000
226 83336365953/1000000000000 0 83336365953/1000000000000 2/125 3/5600 - v=n 23/600
227 80479776697/1000000000000 0 80479776697/1000000000000 2/125 3/5600 - v=n 221/6000
228 7762544383/100000000000 0 7762544383/100000000000 2/125 3/5600 - v=n 43/1200
229 74773367353/1000000000000 0 74773367353/1000000000000 2/125 3/5600 - v=n 103/3000
230 71922419071/1000000000000 0 71922419071/1000000000000 2/125 3/5600 - v=n 197/6000
231 69073727179/1000000000000 0 69073727179/1000000000000 2/125 3/5600 - v=n 47/1500
232 1032256441/15625000000 0 1032256441/15625000000 13/1000 1/2800 - v=n 91/3000
233 15929776229/250000000000 0 15929776229/250000000000 13/1000 1/2800 - v=n 7/240
234 61376053997/1000000000000 0 61376053997/1000000000000 13/1000 1/2800 - v=n 41/1500
235 14633814867/250000000000 0 14633814867/250000000000 13/1000 1/2800 - v=n 31/1200
236 27849488859/500000000000 0 27849488859/500000000000 13/1000 1/2800 - v=n 149/6000
237 52866080553/1000000000000 0 52866080553/1000000000000 13/1000 1/2800 - v=n 7/300
238 50035439777/1000000000000 0 50035439777/1000000000000 13/1000 1/2800 - v=n 131/6000
239 23723575593/500000000000 0 23723575593/500000000000 2/125 3/5600 - v=n 127/6000
240 22562203887/500000000000 0 22562203887/500000000000 2/125 3/5600 - v=n 29/1500
241 21152524473/500000000000 0 21152524473/500000000000 2/125 3/5600 - v=n 107/6000
242 39491331093/1000000000000 0 39491331093/1000000000000 2/125 3/5600 - v=n 49/3000
243 36683254213/1000000000000 0 36683254213/1000000000000 2/125 3/5600 - v=n 23/1500
244 34385331087/1000000000000 0 34385331087/1000000000000 2/125 3/5600 - v=n 17/1200
245 6318609787/200000000000 0 6318609787/200000000000 2/125 3/5600 - v=n 19/1500
246 14654332073/500000000000 0 14654332073/500000000000 2/125 3/5600 - v=n 13/1200
247 6633326229/250000000000 0 6633326229/250000000000 2/125 3/5600 - v=n 7/750
248 189647411/7812500000 0 189647411/7812500000 2/125 3/5600 - v=n 13/1500
249 5383056757/250000000000 0 5383056757/250000000000 2/125 3/5600 - v=n 43/6000
250 752215207/40000000000 0 752215207/40000000000 2/125 3/5600 - v=n 17/3000
""",
    "pure": """\
0 53497114563/100000000000 6533725107697290877103/16154134368900000000000 0.115 13/1000 1/3700 - v=n 389/6000
1 430471650383/1000000000000 0 23/200 9/1000 1/3700 - v=qm 113/2000
2 21484935507/50000000000 0 23/200 9/1000 1/3700 - v=qm 23/400
3 214463432357/500000000000 0 23/200 9/1000 1/3700 - v=qm 29/500
4 428155019287/1000000000000 0 23/200 9/1000 1/3700 - v=qm 59/1000
5 427383173861/1000000000000 0 23/200 9/1000 1/3700 - v=qm 119/2000
6 213305664217/500000000000 0 23/200 9/1000 1/3700 - v=qm 121/2000
7 425839483007/1000000000000 0 23/200 9/1000 1/3700 - v=qm 61/1000
8 425067637581/1000000000000 0 23/200 9/1000 1/3700 - v=qm 31/500
9 212147896077/500000000000 0 23/200 9/1000 1/3700 - v=qm 1/16
10 52940493341/125000000000 0 23/200 9/1000 1/3700 - v=qm 127/2000
11 422752101301/1000000000000 0 23/200 9/1000 1/3700 - v=qm 8/125
12 421981350691/1000000000000 0 23/200 9/1000 1/3700 - v=qm 13/200
13 26325525653/62500000000 0 23/200 9/1000 1/3700 - v=qm 131/2000
14 210218829919/500000000000 0 23/200 9/1000 1/3700 - v=qm 133/2000
15 419665814411/1000000000000 0 23/200 9/1000 1/3700 - v=qm 27/400
16 83778793797/200000000000 0 23/200 9/1000 1/3700 - v=qm 17/250
17 209061061779/500000000000 0 23/200 9/1000 1/3700 - v=qm 69/1000
18 104212843237/250000000000 0 2396895394451/20867568647400 9/1000 1/3700 - v=qm 83/1200
19 416079527521/1000000000000 0 9569829132983/83315905504200 9/1000 1/3700 - v=qm 421/6000
20 415308776911/1000000000000 0 9552101868953/83161755382200 9/1000 1/3700 - v=qm 53/750
21 103634232871/250000000000 0 2383587356033/20751846574200 9/1000 1/3700 - v=qm 43/600
22 206882543029/500000000000 0 4758298489667/41426508605800 9/1000 1/3700 - v=qm 433/6000
23 412994335447/1000000000000 0 9498869715281/82698867089400 9/1000 1/3700 - v=qm 439/6000
24 412222490021/1000000000000 0 9481117270483/82544498004200 9/1000 1/3700 - v=qm 221/3000
25 205723680073/500000000000 0 4731644641679/41194736014600 9/1000 1/3700 - v=qm 28/375
26 205324072157/500000000000 0 4722453659611/41114814431400 9/1000 1/3700 - v=qm 451/6000
27 409972973721/1000000000000 0 23/200 9/1000 1/3700 - v=qm 151/2000
28 408251158833/1000000000000 0 9389776653159/81750231766600 9/1000 1/3700 - v=qm 28/375
29 405765926041/1000000000000 0 9332616298943/81253185208200 9/1000 1/3700 - v=qm 221/3000
30 403222336983/1000000000000 0 9274113750609/80844467396600 9/1000 1/3700 - v=qm 431/6000
31 25009734799/62500000000 0 575223900377/5014446959800 9/1000 1/3700 - v=qm 211/3000
32 39708808177/100000000000 0 913302588071/7961761635400 9/1000 1/3700 - v=qm 413/6000
33 394019311939/1000000000000 0 394019311939/3434950538600 9/1000 1/3700 - v=qm 101/1500
34 97737361823/250000000000 0 2247959321929/19597472364600 9/1000 1/3700 - v=qm 79/1200
35 387886151543/1000000000000 0 8921381485489/77777230308600 9/1000 1/3700 - v=qm 383/6000
36 4797921277/12500000000 0 110352189371/965834255400 9/1000 1/3700 - v=qm 187/3000
37 380773690859/1000000000000 0 8757794889757/76654738171800 9/1000 1/3700 - v=qm 73/1200
38 188856292371/500000000000 0 4343694724533/38021258474200 9/1000 1/3700 - v=qm 89/1500
39 11707858707/31250000000 0 269280750261/2357196741400 9/1000 1/3700 - v=qm 347/6000
40 2972705463/8000000000 0 68372225649/598541092600 9/1000 1/3700 - v=qm 169/3000
41 368523792309/1000000000000 0 8476047223107/74204758461800 9/1000 1/3700 - v=qm 329/6000
42 365458306927/1000000000000 0 8405541059321/73591661385400 9/1000 1/3700 - v=qm 4/75
43 45298965841/125000000000 0 1041876214343/9122293168200 9/1000 1/3700 - v=qm 311/6000
44 179661478449/500000000000 0 4132214004327/36182295689800 9/1000 1/3700 - v=qm 151/3000
45 356254187067/1000000000000 0 8193846302541/71750837413400 9/1000 1/3700 - v=qm 293/6000
46 88295806901/250000000000 0 2030803558723/17784161380200 9/1000 1/3700 - v=qm 71/1500
47 350104604427/1000000000000 0 8052405901821/70520920885400 9/1000 1/3700 - v=qm 17/375
48 347048972391/1000000000000 0 7982126364993/69909794478200 9/1000 1/3700 - v=qm 263/6000
49 172789100711/500000000000 37451417056050820539911/174539100711000000000000 3974149316353/34907820142200 13/1000 1/3700 - v=n 19/300
50 172522181957/500000000000 20030454503/93750000000 172522181957/1511062451800 13/1000 7/18500 - v=n 19/300
51 342510526407/1000000000000 109773933708299183408251/519015789610500000000000 5606066581927596594789/49430075201000000000000 13/1000 1/3700 - v=n 19/300
52 3409766889/10000000000 2169887575810857125231/10334300667000000000000 15557419971460645239/137790675560000000000 13/1000 1/3700 - v=n 19/300
53 339442851393/1000000000000 53610946540309217044949/257207138544750000000000 38546191835132417986473/342942851393000000000000 13/1000 1/3700 - v=n 19/300
54 337907919069/1000000000000 13244493681636392110007/64013984825437500000000 341072727903582195213/3048284991687500000000 13/1000 1/3700 - v=n 19/300
55 168187040781/500000000000 104697605521383040059721/509811122343000000000000 1892795232321412304241/16993704078100000000000 13/1000 1/3700 - v=n 19/300
56 66968048811/200000000000 20689266159501369642887/101502073216500000000000 1875661090948882713039/16917012202750000000000 13/1000 1/3700 - v=n 19/300
57 83576601637/250000000000 608711586727/3000000000000 9320905585674280996297/84201601637000000000000 13/1000 7/18500 - v=n 19/300
58 4147157113/12500000000 126206236216185160093/628636066950000000000 460406628970009806271/4190907113000000000000 13/1000 1/3700 - v=n 19/300
59 330237636717/1000000000000 48698443145212951067/244436745642333984375 36494280938126991348627/333737636717000000000000 13/1000 1/3700 - v=n 19/300
60 32970379921/100000000000 594883979389/3000000000000 113336977142983334273/1038136872531250000000 13/1000 7/18500 - v=n 19/300
61 163584980851/500000000000 48647745854470389050791/248002471276500000000000 8955734992223363703251/82667490425500000000000 13/1000 1/3700 - v=n 19/300
62 65327224839/200000000000 937066087/4800000000 93680505350180557557/866147695250000000000 13/1000 7/18500 - v=n 19/300
63 5079706123/15625000000 581056372051/3000000000000 137758094392349265449/1279692155750000000000 13/1000 7/18500 - v=n 19/300
64 80641838591/250000000000 2927801171622946549219/15284407235812500000000 8706844688872556484467/81516838591000000000000 13/1000 1/3700 - v=n 19/300
65 321033516857/1000000000000 185003984727305155452709/973600550571000000000000 34498720614145986283511/324533516857000000000000 13/1000 1/3700 - v=n 19/300
66 160249292267/500000000000 567228764713/3000000000000 17139170389051276978429/161499292267000000000000 13/1000 7/18500 - v=n 19/300
67 158982373513/500000000000 45073713160964331247339/241098560269500000000000 2115365417336943617267/20091546689125000000000 13/1000 1/3700 - v=n 19/300
68 317429814703/1000000000000 279004997441/1500000000000 1050861566629237734169/9997806709468750000000 13/1000 7/18500 - v=n 19/300
69 78723994299/250000000000 351284602252871014441/1910375863176000000000 377263743131202236049/3618136104500000000000 13/1000 1/3700 - v=n 19/300
70 39170130609/125000000000 21667096220149220186059/118822891827000000000000 2054882204074142766837/19803815304500000000000 13/1000 1/3700 - v=n 19/300
71 62365441473/200000000000 4276158254348092026539/23649540552375000000000 6511761753553069567083/63065441473000000000000 13/1000 1/3700 - v=n 19/300
72 155646137521/500000000000 539572455223/3000000000000 1078157960136156605069/10459742501400000000000 13/1000 7/18500 - v=n 19/300
73 154879218767/500000000000 133740904429/750000000000 16014020814201959765307/156129218767000000000000 13/1000 7/18500 - v=n 19/300
74 307223505211/1000000000000 1140680572508209490123/6473406358562500000000 376307018377350635161/3699089347750000000000 13/1000 1/3700 - v=n 19/300
75 38336208463/125000000000 105148969577/600000000000 130829575669792945407/1288290282100000000000 13/1000 7/18500 - v=n 19/300
76 15257736769/50000000000 521134915561/3000000000000 777171352346815637123/7691368384500000000000 13/1000 7/18500 - v=n 19/300
77 302619803057/1000000000000 157597001159293666355509/918359409171000000000000 15337403065107198933143/153059901528500000000000 13/1000 1/3700 - v=n 19/300
78 302085965549/1000000000000 51191614573/300000000000 30467266720344836305667/304585965549000000000000 13/1000 7/18500 - v=n 19/300
79 150275516613/500000000000 253653106703/1500000000000 15079851184811775315411/151525516613000000000000 13/1000 7/18500 - v=n 19/300
80 299017195719/1000000000000 502697375899/3000000000000 29853916001705166647727/301517195719000000000000 13/1000 7/18500 - v=n 19/300
81 59496452679/200000000000 19923497743/120000000000 184684194314524784937/1874889146218750000000 13/1000 7/18500 - v=n 19/300
82 288034503/976562500 573353783850245319887/3497429661000000000000 711615303615641967/7286311793750000000 13/1000 1/3700 - v=n 19/300
83 73353099687/250000000000 3616424448782588079491/22268429906100000000000 64390506101299513599/662750890062500000000 13/1000 1/3700 - v=n 19/300
84 292878561241/1000000000000 24212937071/150000000000 2864571127087819262701/29537856124100000000000 13/1000 1/1850 - v=n 19/300
85 145671814459/500000000000 479648809099/3000000000000 2024821882283718464101/20988830637000000000000 13/1000 7/18500 - v=n 19/300
86 144904348297/500000000000 19001555071/120000000000 14025430854788542539689/146154348297000000000000 13/1000 7/18500 - v=n 19/300
87 287273764271/1000000000000 136312966055599427510221/872321292813000000000000 27659494640193483985671/290773764271000000000000 13/1000 1/3700 - v=n 19/300
88 71684981691/250000000000 7278439171/46875000000 6865615514714095286217/72309981691000000000000 13/1000 7/18500 - v=n 19/300
89 7105124861/25000000000 165282825687623161391/1078893729150000000000 13537615288890103629/143852497220000000000 13/1000 1/3700 - v=n 19/300
90 282670062117/1000000000000 16275464932273446337579/107313773293875000000000 13392667091793810608769/143085031058500000000000 13/1000 1/3700 - v=n 19/300
91 282135129793/1000000000000 112997577493/750000000000 1899374864899561303111/20331080699500000000000 13/1000 7/18500 - v=n 19/300
92 139799551327/500000000000 31550073558365366510359/212324326990500000000000 163812613957621832543/1769369391587500000000 13/1000 1/3700 - v=n 377/6000
93 27806417033/100000000000 1242202154733911123683/8446925109900000000000 2592480378049458487439/28156417033000000000000 13/1000 1/3700 - v=n 377/6000
94 277530332823/1000000000000 438160513003/3000000000000 25734076645275027265887/280030332823000000000000 13/1000 7/18500 - v=n 377/6000
95 274995400499/1000000000000 120303292022093116358821/835486201497000000000000 25359256356799141196467/278495400499000000000000 13/1000 1/3700 - v=n 377/6000
96 274496597111/1000000000000 428013014041/3000000000000 52452140809969271239/577076243981250000000 13/1000 7/18500 - v=m 19/300
97 136531193939/500000000000 428219595577/3000000000000 12457901265498153142139/137781193939000000000000 13/1000 7/18500 - v=m 19/300
98 67903760213/250000000000 428399901523/3000000000000 3081695696138997525617/34264380106500000000000 13/1000 7/18500 - v=m 19/300
99 54036385287/200000000000 42860867269/300000000000 4879054846909187299227/54536385287000000000000 13/1000 7/18500 - v=m 19/300
100 268747717203/1000000000000 214407627113/1500000000000 12069073641574612544553/135623858601500000000000 13/1000 7/18500 - v=m 19/300
101 1044142071/3906250000 107998890043/750000000000 93281429560095333249/1053907696000000000000 13/1000 7/18500 - v=m 19/300
102 3323340697/12500000000 429204331339/3000000000000 147661560068026148117/1677295348500000000000 13/1000 7/18500 - v=m 19/300
103 264419908733/1000000000000 53673079661/375000000000 129836162447896441319/1482888381850000000000 13/1000 7/18500 - v=m 19/300
104 262986794317/1000000000000 86518681691/600000000000 11559523339550080398907/132743397158500000000000 13/1000 7/18500 - v=m 19/300
105 26153944729/100000000000 429773714401/3000000000000 28583084067590039603/330049309112500000000 13/1000 7/18500 - v=m 19/300
106 130052619029/500000000000 429980295937/3000000000000 282719362417391247209/3282565475725000000000 13/1000 7/18500 - v=m 19/300
107 128836061821/500000000000 1760917492608508169887/12242443295718750000000 11141850287233288285903/130586061821000000000000 13/1000 1/3700 - v=m 19/300
108 51444955323/200000000000 8607387461/60000000000 4424347526257481131503/51944955323000000000000 13/1000 7/18500 - v=m 19/300
109 254791662199/1000000000000 37183680472916556451061/258291662199000000000000 21791576802528900558137/258291662199000000000000 13/1000 1/3700 - v=m 19/300
110 63586078793/250000000000 433758450163/3000000000000 5407855252351106197433/64211078793000000000000 13/1000 7/18500 - v=m 19/300
111 63227800189/250000000000 430967221333/3000000000000 5347380254088810758487/63852800189000000000000 13/1000 7/18500 - v=m 19/300
112 125234116497/500000000000 54911374232170383891073/380952349491000000000000 1504516900539523070619/18140588071000000000000 13/1000 1/3700 - v=m 383/6000
113 9961667499/40000000000 4370368964601662447729/30305002497000000000000 119003610230222575311/1443095357000000000000 13/1000 1/3700 - v=m 383/6000
114 248616236773/1000000000000 107900573341/750000000000 20672706549336582329167/251116236773000000000000 13/1000 7/18500 - v=m 383/6000
115 247176553459/1000000000000 434797926739/3000000000000 247176553459/3020000000000 13/1000 7/18500 - v=m 383/6000
116 244751102757/1000000000000 26888668871730147260081/186188327067750000000000 1437079734158034343203/17732221625500000000000 13/1000 1/3700 - v=m 383/6000
117 243311419443/1000000000000 106976470453426798040201/740434258329000000000000 19884780397121210323611/246811419443000000000000 13/1000 1/3700 - v=m 383/6000
118 241887063557/1000000000000 53205933767435196642119/368080595335500000000000 3930858029037083386427/49077412711400000000000 13/1000 1/3700 - v=m 383/6000
119 240447380243/1000000000000 52916247382751358147179/365921070364500000000000 1387334638042973320637/17424812874500000000000 13/1000 1/3700 - v=m 383/6000
120 239023024357/1000000000000 35088880927360239619427/242523024357000000000000 4798724069354024344457/60630756089250000000000 13/1000 1/3700 - v=m 383/6000
121 237583341043/1000000000000 8723841856525096600837/60270835260750000000000 151728173866718295781/1928666728344000000000 13/1000 1/3700 - v=m 383/6000
122 237158985157/1000000000000 86657558027/600000000000 18820291954757522141921/239658985157000000000000 13/1000 7/18500 - v=m 383/6000
123 234734629271/1000000000000 51775627775890656467051/357351943906500000000000 18517191185800786822201/238234629271000000000000 13/1000 1/3700 - v=m 383/6000
124 234296040773/1000000000000 54588987671/375000000000 574093282530152571361/7399876274156250000000 13/1000 7/18500 - v=m 383/6000
125 231871684887/1000000000000 20480187937371120430153/141223010932200000000000 9035766415433464798887/117685842443500000000000 13/1000 1/3700 - v=m 383/6000
126 115216000787/500000000000 16969576056566313558343/116966000787000000000000 8924738303734118078651/116966000787000000000000 13/1000 1/3700 - v=m 383/6000
127 229016404217/1000000000000 50278773282837411973559/348774606325500000000000 17632473779923014649459/232516404217000000000000 13/1000 7/37000 - v=m 193/3000
128 227585479433/1000000000000 50339142054714053882519/346628219149500000000000 17414470075046711868409/231085479433000000000000 13/1000 1/3700 - v=m 193/3000
129 56542744223/250000000000 6257222671204257472423/43063308167250000000000 614296466507230564261/8202534889000000000000 13/1000 1/3700 - v=m 193/3000
130 224740052109/1000000000000 24713191851989282897981/171180039081750000000000 3396998755252653069051/45648010421800000000000 13/1000 7/37000 - v=m 193/3000
131 6978957637/31250000000 767921181008828846639/5316249477750000000000 65522083696096164213/886041579625000000000 13/1000 7/37000 - v=m 193/3000
132 55478035461/250000000000 12216673141913286213133/84529553191500000000000 4140868476314337877887/56353035461000000000000 13/1000 7/37000 - v=m 193/3000
133 55120577969/250000000000 6114412192819495466317/41996683476750000000000 1022022722307749956621/13998894492250000000000 13/1000 1/3700 - v=m 193/3000
134 27383613019/125000000000 3018679136417106736589/20865834764250000000000 288303724756478709861/3974444717000000000000 13/1000 7/37000 - v=m 193/3000
135 27204884273/125000000000 133363500493254280843/921412809100000000000 284581973575563913039/3948912039000000000000 13/1000 7/37000 - v=m 193/3000
136 54056142911/250000000000 5966155436981133681847/41198357183250000000000 3932934717177322030747/54931142911000000000000 13/1000 7/37000 - v=m 193/3000
137 214795836493/1000000000000 2108492371983486687397/14553055766200000000000 739341482218721622311/10395039833000000000000 13/1000 7/37000 - v=m 193/3000
138 6668200899/31250000000 2947453730024737968943/20332727697000000000000 119719834973781453459/1694393974750000000000 13/1000 7/37000 - v=m 193/3000
139 211953693617/1000000000000 46870452737776931087159/323180540425500000000000 3024252063959056662627/43090738723400000000000 13/1000 7/37000 - v=m 193/3000
140 105274522211/500000000000 15530577908953637604631/107024522211000000000000 7461559894436668336697/107024522211000000000000 13/1000 7/37000 - v=m 389/6000
141 209131257433/1000000000000 6174264804277458330907/42526251486600000000000 2103493010249667685903/30375893919000000000000 13/1000 7/37000 - v=m 389/6000
142 207730987503/1000000000000 92058833685441397046981/633692962509000000000000 14529543584509794144291/211230987503000000000000 13/1000 7/37000 - v=m 389/6000
143 20631429533/100000000000 114361089927155046323/786803607487500000000 358341792142983172381/5245357383250000000000 13/1000 7/37000 - v=m 389/6000
144 1024570127/5000000000 151553729621908632871/1042070127000000000000 3366994394094266643/49622387000000000000 13/1000 7/37000 - v=m 389/6000
145 101756330327/500000000000 5020772419781757784281/34502110109000000000000 6975115456732705941029/103506330327000000000000 13/1000 7/37000 - v=m 389/6000
146 789424547/3906250000 21923588881581642253/150580579125000000000 53741692536143920071/803096422000000000000 13/1000 7/37000 - v=m 389/6000
147 201166469521/1000000000000 1466868639208571295101/10233323476050000000000 6816561440869342492033/102333234760500000000000 9/1000 7/37000 - v=m 199/3000
148 199789190731/1000000000000 9720190125572357323097/67763063577000000000000 13448669834693415175477/203289190731000000000000 9/1000 7/37000 - v=m 199/3000
149 98933894143/500000000000 5506237935449444641507/37756460303625000000000 942388810311278023359/14383413449000000000000 13/1000 7/37000 - v=m 389/6000
150 98226642873/500000000000 4376337435089617063363/29992992861900000000000 6503556288175053128091/99976642873000000000000 13/1000 7/37000 - v=m 389/6000
151 195620130611/1000000000000 21463577215324025059471/149340097958250000000000 12897982105078373638713/199120130611000000000000 9/1000 7/37000 - v=m 199/3000
152 194246136271/1000000000000 711026486882009149913/4943653406775000000000 1271901421630400670197/19774613627100000000000 9/1000 7/37000 - v=m 199/3000
153 96426217619/500000000000 4709716466225374971427/32725405873000000000000 3134689180529728570889/49088108809500000000000 9/1000 7/37000 - v=m 199/3000
154 191480630529/1000000000000 42121908463528267462231/292470945793500000000000 3090646860496336966017/48745157632250000000000 9/1000 7/37000 - v=m 199/3000
155 190089119129/1000000000000 83695671908201638654933/580767357387000000000000 108796077130106411851/1728474277937500000000 9/1000 7/37000 - v=m 199/3000
156 188719504053/1000000000000 41582305679741943292039/288329256079500000000000 6005888985826498627653/96109752026500000000000 9/1000 7/37000 - v=m 401/6000
157 37467788163/200000000000 330494834435806858727/2290067289780000000000 2367653313824644983891/38167788163000000000000 9/1000 7/37000 - v=m 401/6000
158 185982463533/1000000000000 41050755146824090154119/284223695299500000000000 530409623183817570891/8612839251500000000000 9/1000 7/37000 - v=m 401/6000
159 186102995111/1000000000000 20672080062741255423721/141077246333250000000000 11591566483367932501781/188102995111000000000000 9/1000 1/3700 - v=m 407/6000
160 18474651783/100000000000 205390181742135083021/1400598883725000000000 285602391440397908541/4668662945750000000000 9/1000 1/3700 - v=m 407/6000
161 5683379507/31250000000 279489122020916496487/1930918169000000000000 116282286108143605983/1930918169000000000000 9/1000 7/37000 - v=m 401/6000
162 45374084879/250000000000 8799249977/60000000000 2764458783646519376323/45999084879000000000000 9/1000 1/3700 - v=m 401/6000
163 180144241499/1000000000000 437333302819/3000000000000 1815800681514391191223/30440706916500000000000 9/1000 7/37000 - v=m 401/6000
164 22347375711/125000000000 87535566239/600000000000 167678396052854668233/2832484463875000000000 9/1000 7/37000 - v=m 401/6000
165 88721117549/500000000000 13689977813/93750000000 1321579154988312846561/22492779387250000000000 9/1000 7/37000 - v=m 101/1500
166 177127462627/1000000000000 0 58651477691/1000000000000 9/1000 3/4625 - v=n 323/6000
167 88181093049/500000000000 0 58398074867/1000000000000 9/1000 1/3700 - v=n 163/3000
168 175595814753/1000000000000 0 58144309521/1000000000000 9/1000 1/3700 - v=n 83/1500
169 87412532071/500000000000 0 57889094087/1000000000000 9/1000 1/3700 - v=n 67/1200
170 87032083439/500000000000 0 1152742827/20000000000 9/1000 1/3700 - v=n 341/6000
171 17328684737/100000000000 0 11475950157/200000000000 9/1000 1/3700 - v=n 43/750
172 172531424187/1000000000000 0 28564805329/500000000000 9/1000 1/3700 - v=n 7/120
173 85874315299/500000000000 0 56870407483/1000000000000 9/1000 1/3700 - v=n 353/6000
174 170997586679/1000000000000 0 14155429361/250000000000 9/1000 1/3700 - v=n 359/6000
175 170215887907/1000000000000 0 5636287679/100000000000 9/1000 1/3700 - v=n 73/1200
176 42365663589/250000000000 0 56113461707/1000000000000 9/1000 1/3700 - v=n 23/375
177 2635708357/15625000000 0 27928035571/500000000000 9/1000 1/3700 - v=n 187/3000
178 167927722033/1000000000000 0 55605205971/1000000000000 9/1000 1/3700 - v=n 377/6000
179 16715478179/100000000000 0 55349265493/1000000000000 9/1000 1/3700 - v=n 383/6000
180 166390600077/1000000000000 0 55096225191/1000000000000 9/1000 1/3700 - v=n 193/3000
181 33124626783/200000000000 0 54842097323/1000000000000 9/1000 1/3700 - v=n 49/750
182 164853478121/1000000000000 0 54587244411/1000000000000 9/1000 1/3700 - v=n 79/1200
183 20511298903/125000000000 0 5433456663/100000000000 9/1000 1/3700 - v=n 401/6000
184 32663271233/200000000000 0 54078263631/1000000000000 9/1000 1/3700 - v=n 101/1500
185 162557648533/1000000000000 0 26913517969/500000000000 9/1000 1/3700 - v=n 41/600
186 161777044577/1000000000000 0 53568557807/1000000000000 9/1000 1/3700 - v=n 413/6000
187 80511905513/500000000000 0 13329785681/250000000000 9/1000 1/3700 - v=n 419/6000
188 40059433247/250000000000 0 53058851983/1000000000000 9/1000 1/3700 - v=n 211/3000
189 79744439351/500000000000 0 52810886987/1000000000000 9/1000 1/3700 - v=n 107/1500
190 79354137373/500000000000 0 6569051107/125000000000 9/1000 1/3700 - v=n 217/3000
191 31586410011/200000000000 0 52295380813/1000000000000 9/1000 1/3700 - v=n 437/6000
192 156994887381/1000000000000 0 51985062047/1000000000000 9/1000 1/3700 - v=n 443/6000
193 155260698507/1000000000000 0 1285270683/25000000000 9/1000 1/3700 - v=n 223/3000
194 596426789/3906250000 0 30351657263678175397/600333039000000000000 9/1000 1/3700 - v=n 223/3000
195 1197159627/8000000000 0 14929309287289626321/301289906750000000000 9/1000 1/3700 - v=n 437/6000
196 146593700603/1000000000000 0 2388113328626674044893/49197900201000000000000 9/1000 1/3700 - v=n 107/1500
197 17942942831/125000000000 0 171757385585867561733/3613588566200000000000 9/1000 1/3700 - v=n 419/6000
198 140493384693/1000000000000 0 6582412095129884704941/141493384693000000000000 9/1000 1/3700 - v=n 41/600
199 68721613369/500000000000 0 1050115000160928140257/23073871123000000000000 9/1000 1/3700 - v=n 401/6000
200 134393068783/1000000000000 0 6025129140941754879123/135393068783000000000000 9/1000 1/3700 - v=n 49/750
201 6567255023/50000000000 0 287796035021516746781/6617255023000000000000 9/1000 1/3700 - v=n 383/6000
202 128296037321/1000000000000 0 610307918674368343279/14366226369000000000000 9/1000 1/3700 - v=n 187/3000
203 62624034499/500000000000 0 1440352793477/12624806899800 9/1000 1/3700 - v=n 73/1200
204 30550298873/250000000000 0 702656874079/6160059774600 9/1000 1/3700 - v=n 89/1500
205 23830864397/200000000000 0 548109881131/4806172879400 9/1000 1/3700 - v=n 347/6000
206 23221708659/200000000000 0 534099299157/4684341731800 9/1000 1/3700 - v=n 169/3000
207 22612552921/200000000000 0 22612552921/200000000000 9/1000 1/3700 - v=n 163/3000
208 11001808073/100000000000 0 11001808073/100000000000 9/1000 1/3700 - v=n 317/6000
209 107474491673/1000000000000 0 107474491673/1000000000000 9/1000 1/3700 - v=n 31/600
210 104431997431/1000000000000 0 104431997431/1000000000000 9/1000 1/3700 - v=n 301/6000
211 101389503189/1000000000000 0 101389503189/1000000000000 9/1000 1/3700 - v=n 73/1500
212 4942459929/50000000000 0 4942459929/50000000000 9/1000 1/3700 - v=n 281/6000
213 9580889397/100000000000 0 9580889397/100000000000 9/1000 1/3700 - v=n 17/375
214 92769684177/1000000000000 0 92769684177/1000000000000 9/1000 1/3700 - v=n 263/6000
215 89731569201/1000000000000 0 89731569201/1000000000000 9/1000 1/3700 - v=n 127/3000
216 1083681863/12500000000 0 1083681863/12500000000 9/1000 1/3700 - v=n 49/1200
217 16731724739/200000000000 0 16731724739/200000000000 9/1000 1/3700 - v=n 59/1500
218 80624887983/1000000000000 0 80624887983/1000000000000 9/1000 1/3700 - v=n 227/6000
219 77957482899/1000000000000 0 77957482899/1000000000000 9/1000 1/3700 - v=n 221/6000
220 74924842003/1000000000000 0 74924842003/1000000000000 9/1000 1/3700 - v=n 53/1500
221 71894390739/1000000000000 0 71894390739/1000000000000 9/1000 1/3700 - v=n 203/6000
222 17216532277/250000000000 0 17216532277/250000000000 9/1000 1/3700 - v=n 97/3000
223 32919481147/500000000000 0 32919481147/500000000000 9/1000 1/3700 - v=n 37/1200
224 62813985111/1000000000000 0 62813985111/1000000000000 9/1000 1/3700 - v=n 11/375
225 60291197561/1000000000000 0 60291197561/1000000000000 9/1000 1/3700 - v=n 169/6000
226 14317649911/250000000000 0 14317649911/250000000000 9/1000 1/3700 - v=n 2/75
227 54252191359/1000000000000 0 54252191359/1000000000000 9/1000 1/3700 - v=n 151/6000
228 25869081169/500000000000 0 25869081169/500000000000 9/1000 1/3700 - v=n 7/300
229 974526459/20000000000 0 974526459/20000000000 9/1000 1/3700 - v=n 131/6000
230 45717768011/1000000000000 0 45717768011/1000000000000 9/1000 1/3700 - v=n 61/3000
231 42714687153/1000000000000 0 42714687153/1000000000000 9/1000 1/3700 - v=n 113/6000
232 40214890743/1000000000000 0 40214890743/1000000000000 9/1000 1/3700 - v=n 53/3000
233 7444113683/200000000000 0 7444113683/200000000000 9/1000 1/3700 - v=n 97/6000
234 34232814983/1000000000000 0 34232814983/1000000000000 9/1000 1/3700 - v=n 11/750
235 31751630449/1000000000000 0 31751630449/1000000000000 9/1000 1/3700 - v=n 27/2000
236 5755840889/200000000000 0 5755840889/200000000000 9/1000 1/3700 - v=n 3/250
237 13158315893/500000000000 0 13158315893/500000000000 9/1000 1/3700 - v=n 59/6000
238 2336500729/100000000000 0 2336500729/100000000000 9/1000 1/3700 - v=n 1/120
239 1021435511/50000000000 0 1021435511/50000000000 9/1000 1/3700 - v=n 41/6000
240 8755512513/500000000000 0 8755512513/500000000000 9/1000 1/3700 - v=n 2/375
""",
}


def validate_choice(direction, kappa, upper):
    # Every explicit witness, including each Selberg choice, takes this path.
    # Lower boxes have no external prime q. All chosen zero modes are form a.
    allowed = ("v=qm", "v=m", "v=n") if upper else ("v=m", "v=n")
    if direction not in allowed or kappa < 0:
        raise ValueError(f"invalid cutoff or orientation: {direction}, {kappa}")


def read_parameters(family):
    length, alpha, beta, count, parts = FAMILIES[family]
    rows = []
    for i, line in enumerate(TABLE[family].splitlines()):
        index, sig, mu, cap, zeta, step, radius, direction, kap = line.split()
        assert int(index) == i
        kappa = F(kap)
        validate_choice(direction, kappa, bool(i))
        row = dict(sigma=F(sig), mu=F(mu), cap=F(cap), zeta=F(zeta),
                   step=F(step), radius=None if radius == "-" else F(radius),
                   direction=direction, kappa=kappa)
        if row["radius"] is not None:
            assert family == "hybrid" and i > 0 and row["radius"] > 0
        if i:
            row["t0"] = alpha + (beta-alpha)*(i-1)/count
            row["t1"] = alpha + (beta-alpha)*i/count
        rows.append(row)
    assert len(rows) == count+1
    return dict(L0=length, alpha=alpha, beta=beta, parts=parts,
                lower=rows[0], blocks=rows[1:])


def ball(x):
    f = F(x)
    return arb(fmpq(f.numerator, f.denominator))


def up(a, b):
    return -((-a) // b)


def tags():
    # Trial division by the already-known primes <=sqrt(CUTOFF).
    dimension = ball(F(KNUM,KDEN))
    assert 350000 <= CUTOFF < 4*10**9
    assert 1 + 2/(arb(CUTOFF).sqrt()*arb(CUTOFF).log()) < dimension
    assert ball("1.00016") < dimension
    small = []
    primes = []
    for p in range(2, CUTOFF + 1):
        is_prime = True
        for l in small:
            if l * l > p:
                break
            if p % l == 0:
                is_prime = False
                break
        if not is_prime:
            continue
        primes.append(p)
        if p <= math.isqrt(CUTOFF):
            small.append(p)
    assert primes[0:4] == [2, 3, 5, 7] and primes[-1] == CUTOFF
    product = arb(1)
    previous = arb(0)
    old_prime = None
    for p in primes[1:-1]:
        value = arb(p).log()*product
        if value > previous:
            previous = value
            old_prime = p
        else:
            assert value < previous
        product *= arb(p-1)/p
    c = arb(CUTOFF).log()*product
    assert c > previous and old_prime == 302831 and len(primes)-2 == 38683
    possibilities = [3*(-3*c).exp(), ball(F(1,25)), 15*(-9*c/2).exp(),
                     35*(-45*c/8).exp(), ball(F(1,11)), 1/arb(100000).sqrt()]
    assert all(v < ball(F(10331,100000)) for v in possibilities)
    print('CUTOFF, log(CUTOFF), c, number of lower odd primes, preceding record prime, record gap',
          CUTOFF,arb(CUTOFF).log().str(18),c.str(18),len(primes)-2,old_prime,(c-previous).str(18))
    print('six support bounds',*[v.str(16) for v in possibilities])


def norm_weight(s):
    s = ball(s)
    if s <= 2:
        return arb(-2).exp()
    if s <= 3:
        return (-s).exp()
    return 3*(-s).exp()/s


def majorants(cases):
    # Store coordinates in integer 1/6144 units. Shifting by one unit in s
    # means shifting COUNT array entries, including across mesh-width changes.
    grid = [3*(j//2) + (j%2) for j in range((DEPTH+2)*COUNT+1)]
    positions = {key:bisect_right(grid,key[1]*MEASURE)-1 for key in cases}
    totals = dict.fromkeys(cases,0)
    prev = [0]*(3*COUNT+1)
    for j in range(COUNT, 3*COUNT):
        prev[j] = up(SCALE*(3*KNUM*MEASURE-KDEN*grid[j]),KDEN*grid[j])
    for n in range(1,DEPTH+1):
        odd = n%2==1
        if n>1:
            start=(3 if odd else 2)*COUNT
            end=(n+2)*COUNT
            row=[0]*(end+1)
            integral=0
            for j in range(end-1,start-1,-1):
                t=grid[j]
                sampled=prev[j-COUNT]
                integral+=sampled*(grid[j+1]-t)
                # Independently round the singular mass and the weighted integral.
                row[j]=up((KNUM-KDEN)*sampled,KDEN) + up(KNUM*integral,KDEN*t)
            if odd:
                at_three=row[3*COUNT]
                for j in range(COUNT,3*COUNT):
                    row[j]=up(3*MEASURE*KNUM*at_three,KDEN*grid[j])
            prev=row
        assert all(prev[j]>=prev[j+1] for j in range((1 if odd else 2)*COUNT,len(prev)-1))
        for key,j in positions.items():
            if odd==key[0] and j<len(prev):
                totals[key]+=prev[j]
    k=arb(KNUM)/KDEN
    e=arb(1).exp()
    assert e/3 < 1-1/(18*e)
    q=((k-1)*4*e/3 + k*(1-1/(18*e))).max(3*k*(k-1) + k*k*(1-1/(9*e)))
    assert q<1
    norm=arb(0)
    for i in range(2,DEPTH+2):
        norm=norm.max(arb(prev[i*COUNT])/(SCALE*norm_weight(i+1)))
    # Both parities are covered by a single geometric tail beyond layer 72.
    tail=norm*q/(1-q)
    print('independent q, final norm, all-parity tail/h',q.str(14),norm.str(14),tail.str(14))
    result={}
    for (upper,s),value in totals.items():
        b=arb(value)/SCALE + tail*norm_weight(s)
        result[(upper,s)] = (1+b if upper else 1-b)
    return result


def domains(data):
    length = data["L0"]
    tops, splits, signed = [], [], set()
    inner_slack = []
    for i, row in enumerate([data["lower"], *data["blocks"]]):
        cap, zeta = row["cap"], row["zeta"]
        sigma, mu, step = row["sigma"], row["mu"], row["step"]
        s = sigma/cap
        assert 0 < cap <= data["alpha"] and 0 <= mu <= sigma
        assert (1 if i else 2) <= s <= 6 and step > 0
        assert ball(cap*length) > arb(CUTOFF).log() > arb(100000).log()
        assert ball(sigma*length) > arb(100000).log()
        tops.append(cap*length)
        signed.add((bool(i), s))
        t1 = row["t1"] if i else F(0)
        inner_slack.append((1-t1-sigma-(zeta if mu else 0))*length)
        if mu:
            assert 0 < zeta < cap and ball(zeta*length) > arb(CUTOFF).log()
            assert ball(TAG)*ball(zeta*length).exp() > 1
            splits.append(zeta*length)
        if row["radius"] is not None:
            inner_slack.append((1-t1-2*row["radius"])*length)
    assert ball(min(inner_slack)) > 1+arb(8).log()
    print("L0, rows, boxed Rosser candidates, least log top, least log box,"
          " least inner-axis slack", length, len(tops), len(splits),
          min(tops), min(splits), min(inner_slack), flush=True)
    return signed


def err(t):
    assert t >= 11
    return (F(42, 100) if t >= 23 else F(2)) / t**3


def times_upper(x, w):
    assert 0 <= w <= UNIT and int(x.min(initial=0)) >= 0
    # Both nonnegative limbs fit int64 and the final result is <= x.
    return (x >> 30)*w + (((x & (UNIT-1))*w + UNIT-1) >> 30)


def box_shell(data, parts, depth=14, row_index=0):
    row = data["blocks"][row_index-1] if row_index else data["lower"]
    parity = int(row_index>0)
    L = data["L0"]
    step = row["step"]
    y, a, d = [row[key]/step for key in ("zeta", "cap", "sigma")]
    if a<=y:
        return arb(0), [], arb(0)
    boxes = math.ceil(a-y)
    top_width = a-y-(boxes-1)
    columns = math.ceil(d)+1
    state = [np.zeros((1+k*(parts-1), columns),dtype=np.int64) for k in range(depth+1)]
    state[0][0,0] = STATE
    receipts = [arb(0) for _ in range(depth+1)]
    # Before each subcell, old states have factors in strictly higher subcells.
    # Descending k lets us multiply by the entire exponential series in place.
    for b in reversed(range(boxes)):
        width = min(F(1), a-y-b)
        rounded = y+b+width
        for j in reversed(range(math.ceil(parts*width))):
            left = y+b+F(j,parts)
            right = min(rounded, left+F(1,parts))
            mass = ball(right/left).log()+ball(err(left*step*L))
            run_upper = [UNIT]
            m = arb(1)
            for count in range(1,depth+1):
                m *= mass/count
                run_upper.append(int((UNIT*m).upper().ceil().fmpz()))
            charge = [0]*(depth+1)
            for k in reversed(range(depth)):
                first = k*b
                # Source S is the sum of the k earlier construction-box indices.
                stop = min(columns, k*(boxes-1)+1, math.ceil(d-k*y))
                if first >= stop:
                    continue
                src = state[k]
                hlen = src.shape[0]
                # For a prefix which reaches a terminal test, the sum of its
                # true coordinates is <d. This bounds the number of top boxes.
                clip_loss = min(k,math.floor(d/(y+boxes-1)))*(1-top_width)
                for count in range(1,depth-k+1):
                    r = k+count
                    prior = k*y+(count-1)*rounded
                    if r%2==parity:
                        # Rounding fails at r, true coordinates still pass.
                        f = max(first,math.ceil(d-prior-k-3*rounded))
                        boundary = parts*(d-k*y-(count+2)*left)
                        u = min(stop,math.ceil(boundary/parts))
                        if f<u:
                            addresses = parts*np.arange(f,u)[None,:]+np.arange(hlen)[:,None]
                            valid = addresses < math.ceil(boundary)
                            entries = times_upper(src[:,f:u],run_upper[count])[valid]
                            if entries.size:
                                assert entries.size*int(entries.max())<=LIMIT
                                charge[r] += int(entries.sum())
                        # Prefix passes at r if there will be another prime.
                        stop = min(stop,math.ceil(d-prior-k+clip_loss-3*rounded))
                    stop = min(stop, columns-count*b,math.ceil(d-k*y-count*left))
                    if first>=stop:
                        break
                    if r<depth:
                        add = times_upper(src[:,first:stop],run_upper[count])
                        target = state[r][count*j:count*j+hlen,first+count*b:stop+count*b]
                        assert int(target.max(initial=0))+int(add.max(initial=0))<=LIMIT
                        target += add
            ratio = ball(F(100027,100000)*a/left)
            for r in range(2-parity,depth+1,2):
                receipts[r] += charge[r]*ratio/STATE
    # For fixed r-1 primes, the last fresh failure lies in a strip of width
    # (r+2)/3 construction boxes. Bound each feasible tail depth separately.
    total_mass = ball(a/y).log()+ball(err(y*step*L))
    tail = arb(0)
    first_tail = depth+1+((parity-depth-1)%2)
    for r in range(first_tail, math.ceil(d/y)-2, 2):
        strip = ball(F(r+2,3)/y)+ball(err(y*step*L))
        tail += ball(F(100027,100000)*a/y)*total_mass**(r-1)*strip/math.factorial(r-1)
    return sum(receipts,arb(0))+tail, receipts[2-parity::2], tail


def power(base, exponent):
    return base ** ball(exponent)


def boxed_patterns(sigma, mu, cap, zeta, delta, upper):
    """Coefficients of the logarithmic derivative of the partition series."""
    unit = min(zeta, delta)
    budget = int(min(mu, sigma-mu)/unit)
    logarithmic = [0] * (budget+1)
    for j in range(1, math.ceil((cap-zeta)/delta)+1):
        end = min(cap, zeta+j*delta)
        if upper and 3*end >= sigma:
            continue
        weight = int(end/unit)
        for k in range(weight, budget+1, weight):
            logarithmic[k] += weight
    nonzero = [i for i, v in enumerate(logarithmic) if v]
    coeff = [1] + [0]*budget
    for j in range(1, budget+1):
        s = sum(logarithmic[i]*coeff[j-i] for i in nonzero if i <= j)
        coeff[j], rest = divmod(s, j)
        assert rest == 0
    return sum(coeff)


def rank_bound(h, length):
    log_q = LOG2+ball(h*length)
    return min(ball('1.5')+log_q/2, ball('2.2')+log_q/PI)


def separated(sigma, mu, z, cap, step, upper, length):
    if not mu:
        return arb(1), 1
    count = boxed_patterns(sigma, mu, cap, z, step, upper)
    axis = min(mu, sigma-mu+z)
    v, V = rank_bound(min(z,axis),length), rank_bound(axis,length)
    rank = 2+4*V+2*v*V+8*v*V**2
    collision = 1+3*ball(-z*length/2).exp()
    return min(arb(count),arb(3*count).sqrt())*rank*collision, count


@cache
def inverse_phi_partial(j):
    """Use factorization per integer instead of a totient and squarefree sieve."""
    acc = arb(0)
    for n in range(1, 2**(j+1)):
        factors = fmpz(n).factor()
        if all(exponent == 1 for _, exponent in factors):
            phi = math.prod(int(prime)-1 for prime, _ in factors)
            acc += arb(1)/phi
    return acc


@cache
def ge_factor(A, D):
    result = ball(A).zeta()*ball(D).zeta()
    for p in range(2,98):
        if not fmpz(p).is_prime():
            continue
        u,v = power(arb(p), -A), power(arb(p), -D)
        result *= (1+u+v)*(1-u)*(1-v)
    return result


def main_denominator(r, alpha, length):
    if r <= alpha:
        return ball(r)
    # All selected radii use alpha*length > 23 (Corollary 20).
    assert alpha*length > 23
    error = F(42,100)/(alpha*length)**3
    missing = ((ball(r)+arb(1)/length)*ball(r/alpha).log()
               - ball(r-alpha) + ball(error*(r-alpha+F(1,length))))
    return max(ball(alpha),ball(r)-missing)


def selberg_size(r, alpha, length):
    den = main_denominator(r,alpha,length)
    Y = max(F(300),r*length)
    log_y = ball(Y).log()
    large = (ball(r*length/(Y-1))/log_y).exp()
    small = arb.const_euler().exp()*log_y/(1-1/(2*log_y**2))
    ratio = large*small/(length*den)
    return [min(arb(1),ratio*inverse_phi_partial(j)) for j in range(12)]


def geom(h, lo, hi, length):
    # Geometric sum divided by its largest endpoint power.
    by_count = 1+ball((hi-lo)*length)/LOG2
    if not h:
        return by_count
    return min(by_count,1/(1-power(arb(2),-h)))


def weighted_geom(h, weights):
    ratio = power(arb(2), -h)
    total = 1/(1-ratio)
    for w in reversed(weights):
        total = w+ratio*total
    return total


def cost(params, idx, row):
    length = params['L0']
    alpha,beta = map(F,(params['alpha'],params['beta']))
    small_x = 2*ball(-F(length,2)).exp()/length
    nc = 2/(arb.const_euler().exp()*ball(alpha))*(1-ball(1/(2*(alpha*length)**2)))
    r = row['radius']
    sel = r is not None
    t0,t1 = (row['t0'],row['t1']) if idx else (F(0),F(0))
    kap = row['kappa']
    direction = row['direction']
    validate_choice(direction, kap, bool(idx))
    sigma = 2*r if sel else row['sigma']
    mu = r if sel else row['mu']
    z = row['zeta'] if mu and not sel else F(0)
    nu = sigma-mu+z
    weights = selberg_size(r,alpha,length) if sel else None
    if sel:
        multiplier, count = arb(1), 1
    else:
        cap = row['cap']
        step = row['step']
        multiplier,count = separated(sigma,mu,z,cap,step,bool(idx),length)
    cmax = ball(1-t0/beta)+small_x if idx else ball(3-1/beta)
    delta = min(arb(1),ball(F(63,50)/(t0*length))) if idx else arb(1)
    normal = multiplier*cmax*length/nc
    W0 = 1+(1+LOG2+ball(kap*length))/PI
    Wminus = 1+3/PI
    Wplus = (1+4/PI)*power(arb(2),F(1,4))
    poisson = ball(F(3)*(1+kap))/PI + (3*ball('4.2')/PI+4)/length
    ru = 2 if not idx or direction == 'v=qm' else 4
    rv = 4 if direction == 'v=qm' else 2
    U,V = arb(ru),arb(rv)
    # Coefficients at one endpoint. The last column is the phase power.
    # The dyadic variables are evaluated at the original LOWER endpoints.
    entries = [
        (1,1,U*V/2, -kap, F(0)),
        (1,HALF,W0*U*V.sqrt(), F(0), F(0)),
        (HALF,1,W0*V*(U*poisson*length).sqrt(), F(0), F(0)),
        (F(3,2),F(3,2),Wminus*(2*length/PI).sqrt()*power(U*V,F(3,2)), -HALF, -HALF),
        (F(1,4),F(3,4),Wplus*(8*arb(2).sqrt()*ball('1.344')/15).sqrt()*
         power(U,F(5,4))*power(V,F(7,4))*ball('1.000001'), F(1,4)+kap/4, F(1,4)),
    ]
    answer = arb(0)
    min_slack = None
    powers = BOXED_POWERS if mu and not sel else ZERO_POWERS
    for (pu,pv,coeff,xpow,phase), k in zip(entries, powers, strict=True):
        pq = (pv if direction=='v=qm' else pu) if idx else F(0)
        pm,pn = (pu,pv) if direction=='v=n' else (pv,pu)
        assert 0<=k<=min(pm,pn)
        if idx:
            if pu==pv==1 or (direction=='v=qm' and (pu,pv)==(HALF,1)):
                sparse=delta
            elif direction=='v=qm' and phase>0:
                sparse=min(arb(1),(ball(F(15,8))).sqrt()*delta)
            else:
                sparse=delta.sqrt()
        else:
            sparse=arb(1)
        # The original right axis has maximum TAG*x^nu in odd Rosser rows.
        const = 2*coeff*sparse*power(arb(2),2*k-pm-pn-pq)
        if sel:
            assert k==0
            const *= weighted_geom(pm,weights)*weighted_geom(pn,weights)
            const *= ge_factor(pm+pn+phase, pm+pn+2*phase)
        else:
            const *= power(ball(TAG),pn)*power(arb(2),-phase)
            const *= geom(pm-k,LOW,mu,length)*geom(pn-k,LOW,nu,length)
        const *= geom(pq,t0,t1,length) if idx else 1
        exponent = xpow+sigma*k+(pm-k)*mu+(pn-k)*nu+pq*t1-HALF
        # Freeze which geometric upper envelope is used at the left endpoint.
        # Its continuation costs at most one L power for a count-times-max.
        degree = 1+3*int(bool(mu and not sel))
        if (pu,pv) in ((1,HALF),(HALF,1)) and kap:
            degree += 1   # W_0
        if (pu,pv) in ((HALF,1),(F(3,2),F(3,2))):
            degree += HALF  # Poisson log or zero-frequency harmonic log
        axes = [] if sel else [(pm-k,LOW,mu),(pn-k,LOW,nu)]
        if idx:
            axes.append((pq,t0,t1))
        for h,lo,hi in axes:
            if not h or not (1+ball((hi-lo)*length)/LOG2 > 1/(1-power(arb(2),-h))):
                degree += 1
        slack = -length*exponent-degree
        assert exponent<0 and slack>=0, (idx,slack)
        min_slack = slack if min_slack is None else min(min_slack,slack)
        answer += const*ball(exponent*length).exp()
    return normal*answer,count,min_slack


def audit(family, data, envelope):
    length = data["L0"]
    alpha, beta = data["alpha"], data["beta"]
    assert F(1,3) < beta <= HALF and 0 < alpha < beta
    assert ball(-LOW*length) > LOG2
    assert (1+2*ball(-F(length,2)).exp()).root(4) < ball("1.000001")
    assert 2*ball(beta)*ball((beta-HALF)*length).exp() < 1
    assert min(alpha,F(1,6),beta,HALF)*length >= 1
    lam = ball(3-1/beta)
    dx = 2*ball(-F(length,2)).exp()/length
    nc = 2*(1-ball(1/(2*(alpha*length)**2)))/(ball(alpha)*arb.const_euler().exp())
    assert nc > 0 and lam > 0

    previous = alpha
    lower = upper = remainder = shell_cost = arb(0)
    methods = Counter()
    max_patterns = 0
    min_slack = None
    for i, row in enumerate([data["lower"], *data["blocks"]]):
        cap, sigma, mu = row["cap"], row["sigma"], row["mu"]
        s = sigma/cap
        rad = row["radius"]
        method = "Selberg" if rad is not None else "boxed" if mu else "direct"
        methods[method] += 1
        shell = arb(0)
        if method == "boxed":
            shell, _, _ = box_shell(data, data["parts"], row_index=i)
        if i:
            left, right = row["t0"], row["t1"]
            assert previous == left < right <= beta
            previous = right
            weight = (ball(right/left).log() - ball((right-left)/beta)
                      + ball(err(left*length)*(1-left/beta)) + dx*(1+ball(beta*length)))
            assert weight > 0
            if method == "Selberg":
                den = main_denominator(rad,alpha,length)
                assert den > 0
                upper += 2*weight/(nc*den)
            else:
                ratio = ball((alpha/cap)*(1+1/(2*(cap*length)**2))
                             /(1-1/(2*(alpha*length)**2)))
                upper += weight*ratio*(envelope[True,s]+shell)
                shell_cost += weight*ratio*shell
        else:
            assert rad is None and cap == alpha and sigma >= 2*alpha
            lower = lam*(envelope[False,s]-shell)
            shell_cost += lam*shell
        rem, count, slack = cost(data,i,row)
        remainder += rem
        max_patterns = max(max_patterns,count)
        min_slack = slack if min_slack is None else min(min_slack,slack)
    assert previous == beta
    small = sum(c*ball(-t*length).exp() for c,t in
                [(4*lam,alpha),(3*lam,F(1,6)),(2,beta),(1,HALF)])*length/nc
    result = lower-upper-remainder-small
    assert result > 0
    print(f"{family} L0={length} (lower row included): {dict(methods)}")
    print("max pattern bound", max_patterns, "min derivative slack", min_slack)
    print("weighted lower", lower.str(22), "weighted upper", upper.str(22))
    print("shell included in main terms", shell_cost.str(20))
    print("total remainder", remainder.str(22), "squares & endpoint", small.str(15))
    print("margin enclosure", result.str(24))
    # Take the floor at 10^(-10) of a directed lower endpoint. Recheck strictness.
    units = int((result*10**10).lower().floor().fmpz())
    assert result > ball(F(units,10**10)) > 0
    assert units >= {"hybrid": 568797, "pure": 210450}[family]
    print(f"{family}: margin > {units//10**10}.{units%10**10:010d}",
          f"for L >= {length}; n0 = ceil(exp({F(length,2)}))", flush=True)


def main(families):
    # Every CLI route recomputes all earlier odd-prime tag records before use.
    print("python", sys.version.split()[0], "python-flint", flint.__version__,
          "numpy", np.__version__, "Arb bits", ctx.prec, flush=True)
    tags()
    data = {name: read_parameters(name) for name in families}
    keys = set().union(*(domains(p) for p in data.values()))
    envelope = majorants(keys)
    for name, params in data.items():
        audit(name, params, envelope)


if __name__ == "__main__":
    if len(sys.argv) > 2 or (len(sys.argv) == 2 and sys.argv[1] not in FAMILIES):
        raise SystemExit("usage: certificate_v2.py [hybrid|pure]")
    main(sys.argv[1:] or FAMILIES)

```

