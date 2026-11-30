# 相邻平方数之间二殆素数的一个显式充分阈值

**作者**　　

**单位**　　

**摘要**　设 $\Omega(a)$ 按重数计数素因子。对每个整数 $n\ge\lceil\exp(10000)\rceil$，我们证明开区间 $(n^2,(n+1)^2)$ 内存在 $\Omega(a)\le2$ 的整数。证明给出 Richert 加权和相对于 $2n\prod_{p<(n^2)^{3/25}}(1-1/p)$ 的正下界。在普通 Rosser 树中随机化小奇素数的对数标签，使首个失败前缀的平均质量受一个满足全部子端点维数条件的测度控制。在需要双线性抵消的块上，按大素数分盒，将四个剩余比较精确地分离，再估计窗口的两个锯齿端点。一个确定性预筛在 $n\ge\lceil\exp(30000)\rceil$ 给出第二个证明。两个充分阈值均无条件。

**Abstract.** For every integer $n\ge\lceil\exp(10000)\rceil$, the open interval $(n^2,(n+1)^2)$ contains an integer with at most two prime factors, counted with multiplicity. We give an explicit lower bound for a Richert-weighted sifted sum. Random logarithmic labels on small odd primes provide a dimension bound at every endpoint of the Rosser recursion. Grouping large primes into intervals permits a bilinear estimate for the signed remainders specific to the square window. Four comparisons between the two factors are separated exactly by finite Fourier inversion on ranks. An integer and interval-arithmetic certificate gives a normalized margin exceeding $0.00694094$ throughout the stated range. A deterministic preliminary sieve gives a margin exceeding $0.00694406$ for $n\ge\lceil\exp(30000)\rceil$. Neither proof uses a Riemann hypothesis.

## 1　平方窗口与本文的定理

称 $\Omega(a)\le r$ 的正整数为 $P_r$，其中 $\Omega(\prod p^{v_p})=\sum_p v_p$。Chen 于 1975 年得到充分大参数的 $P_2$ 短区间结论。按 Iwaniec–Laborde 1981 年第 37 页式 (1)–(2) 的转述，充分大 $X$ 的 $(X-\sqrt X,X]$ 含 $P_2$。取 $X=n^2+2n$，因 $\sqrt X<2n$，该区间包含于所需开窗口。所核转述给出的是存在一个阈值。Chen 原刊正文未取得，原定理号、原文端点及计数常数待核。[Chen，Sci. Sinica 18 (1975), 611–627](https://doi.org/10.1360/ya1975-18-5-611) · [Iwaniec–Laborde，Ann. Inst. Fourier 31 (1981), p. 37](https://aif.centre-mersenne.org/item/10.5802/aif.848.pdf)

对每个 $n\ge1$，Dudek–Johnston 的 Theorem 1.2 给出平方窗口中的 $P_4$，Campbell 的 Theorem 1.1 给出 $P_3$。此外 Campbell 的 Lemma 2.1 在 $n^2\le10^{31}$ 的有限范围已给出 $P_2$。相邻立方数的窗口较长，Johnston–Sorenson–Thomas–Webster（下称 JSTW）的 Theorem 1.4 给出每个 $n\ge1$ 的 $(n^3,(n+1)^3)$ 中有 $P_2$。这些定理的量词和重数约定已核作者原稿。[Dudek–Johnston，Theorem 1.2](https://arxiv.org/pdf/2501.18048v3#page=2) · [Campbell，Theorem 1.1 及 Lemma 2.1](https://arxiv.org/pdf/2603.10356v2#page=2) · [Campbell 刊本](https://doi.org/10.1016/j.jnt.2026.07.014) · [JSTW，Theorem 1.4](https://arxiv.org/pdf/2601.15564v2#page=2)

**定理 1（平方窗口）。** 对所有整数 $n\ge\lceil e^{10000}\rceil$，存在整数 $n^2<a<(n+1)^2$ 满足 $\Omega(a)\le2$。更具体地，第 3 节 (R) 右边除以 $hV(z)$ 严格大于 $0.00694094$。采用确定性预筛时，对所有 $n\ge\lceil e^{30000}\rceil$，相应下界严格大于 $0.00694406$。

这是在本文核对到的文献中，Chen 的充分大平方窗口结论的首个给出具体起点的版本。Campbell 在引言中指出，进一步减少素因子数需要更精细地处理筛余项，并讨论了具有良分解余项的线性筛。Iwaniec 的经典表述可见其 1980 年 Theorem 1。这里从第一个被删的素数前缀直接控制筛主项，再为特定余项 $E(d)$ 构造可估计的双线性和。分盒的代价是主项上的一层显式质量，分离与公因子展开的代价是每个双线性**上界**的乘子。公共因子从两个变量中各提出一次时，相位端点同时除以其平方，这一性质决定了方法的适用对象。[Campbell v2，§1](https://arxiv.org/pdf/2603.10356v2#page=2) · [Iwaniec，*A new form of the error term in the linear sieve*, Theorem 1](https://matwbn.icm.edu.pl/ksiazki/aa/aa37/aa37127.pdf)

## 2　记号与外部输入

以下 $\log$ 为自然对数，$\gamma$ 是 Euler 常数，$p,q$ 总表示素数（下筛的哑指标 $q=1$ 除外）。置

$$
x=n^2,\quad L=\log x,\quad h=2\sqrt{x},\quad
\mathcal A=\mathbb Z\cap(x,x+h],\qquad N_2=\#\{a\in\mathcal A:\Omega(a)\le2\}.
$$

记 $\omega(d)$ 为不同素因子的个数，$(a,b)$ 为最大公因数。设 $\mathcal A_d=\{a\in\mathcal A:d\mid a\}$，$P(w)=\prod_{p<w}p$，$V(w)=\prod_{p<w}(1-1/p)$。下标 $o$ 限于奇素数，因而 $V_o(w)=2V(w)$ 对 $w>2$ 成立。$S_q(w)=\#\{a\in\mathcal A_q:(a,P(w))=1\}$，$S(w)=S_1(w)$。定义 $z=x^\alpha$、$z_0=x^\zeta$、$y=(x+h)^\beta$、$\Lambda=3-1/\beta$。参数取值及每块的筛限 $z_j$、水平 $D_j$、容量指数统一见第 7.1 节。用 $\mu(d)$ 表示 Möbius 函数，用不带自变量的 $\mu$ 表示容量指数。$e(t)=\exp(2\pi it)$，$\psi(t)=t-\lfloor t\rfloor-1/2$。包括取整端点在内，恒有

$$
|\mathcal A_d|=\lfloor(x+h)/d\rfloor-\lfloor x/d\rfloor=h/d+E(d),\qquad
E(d)=\psi(x/d)-\psi((x+h)/d),\qquad |E(d)|<1. \tag{2.1}
$$

本证明在初等容斥、分部求和、有限 Fourier 反演及通常实分析之外，调用以下带常数的外部估计。定理号据注明的版本。

1. **Euler 乘积。** 对 $w>1$ 有 $V(w)\le e^{-\gamma}(1+1/(2\log^2 w))/\log w$；对 $w\ge285$ 有 $V(w)\ge e^{-\gamma}(1-1/(2\log^2 w))/\log w$。JSTW v2 Lemma 3.3 已用严格上端 $p<w$ 陈述。源于 Rosser–Schoenfeld (1962), Theorem 7, (3.25)–(3.26)，原刊用 $p\le w$，取左极限即得本文所用大端点的版本。两处原文均已核。[JSTW，Lemma 3.3](https://arxiv.org/pdf/2601.15564v2#page=7) · [Rosser–Schoenfeld，p. 70](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf)
2. **各上端的局部乘积。** 对 $3\le u\le v,\ v\ge10^5$，记 $D(u,v)=\prod_{u\le p<v}(1-1/p)^{-1}\log u/\log v$。则 $D(u,v)<1.00028$。在 $350000\le v<4\cdot10^9$ 有 $D(u,v)\le1+2/(\sqrt v\log v)<1.00027$。在 $v\ge4\cdot10^9$，若 $u\le4\cdot10^9$ 可取 $D(u,v)<1.0001$，若 $u>4\cdot10^9$ 可取 $D(u,v)<1.00016$。第一项见 JSTW v2 Lemma 3.4，第二项取其证明 Case 2，后两项取 Dudek–Johnston v3 Proposition A.2 证明 Case 3。半开端点及 $u\le v$ 已对作者原文核查。第 4、8 节会另补小上端。[JSTW，Lemma 3.4 及其证明](https://arxiv.org/pdf/2601.15564v2#page=7) · [Dudek–Johnston，Appendix A](https://arxiv.org/pdf/2501.18048v3#page=14)
3. **半开区间素数倒数和。** 对 $b>a>1000$，有 $\sum_{a\le p<b}1/p<\log\log b-\log\log a+5/(\log a)^3$。见 JSTW v2 Lemma 3.8；Vanlalngaia (2017), Corollary 1 给出 $\sum_{p\le t}1/p=\log\log t+B_1+O^*(2.3/\log^3t)$（$t\ge1000$，$O^*(A)$ 表示绝对值至多 $A$）。两端取左极限后相减，$2(2.3)<5$。两篇原文均已核。[JSTW，Lemma 3.8](https://arxiv.org/pdf/2601.15564v2#page=11) · [Vanlalngaia，*Explicit Mertens sums*, Corollary 1](https://math.colgate.edu/~integers/r11/r11.pdf)
4. **截断 Poisson 求和。** 对实函数 $f$，若 $f'$ 连续单调递减，区间端点导数为 $f'(A)=b,\ f'(B)=a$，则 $\sum_{A<j\le B}e(f(j))$ 与 $\sum_{a-1/2<k<b+1/2}\int_A^B e(f(t)-kt)\,dt$ 之差的绝对值至多 $3\log(b-a+2)/\pi+4$。这是 Patel–Yang v1 Lemma 2.1，两个求和均在整数上。原文已核。第 6 节检验导数及端点条件，其中的一、二阶积分估计均给出手证。[Patel–Yang，Lemma 2.1](https://arxiv.org/pdf/2302.13444v1#page=6)

Richert 权参照 JSTW Lemmas 3.5–3.6，第 3 节从逐点权给出所需形式。立方端点检验与 Nathanson, *Additive Number Theory: The Classical Bases*, Theorem 9.3（$\beta_{\rm sieve}=2$，pp. 238–239）及 Bordignon–Johnston–Starichkova（BJS）v6 式 (28) 相应；项目已读这两处原文，本文给带标签的树另作证明。Vaaler 原论文 Theorems 6、18 和 Graham–Kolesnik Theorem A.6 的定理页仍属转引；Spiegelhofer, Lemma 12, (45) 的原刊已核。第 6 节对所有截断次数以及整数跳点自证所需公式。BJS Table 1 印出的数仅用于选择第 4.4 节的比较目标。[Nathanson，第 9 章](https://link.springer.com/chapter/10.1007/978-1-4757-3845-2_9) · [BJS v6](https://arxiv.org/pdf/2207.09452v6) · [Spiegelhofer，Lemma 12](https://www.impan.pl/shop/en/publication/transaction/download/product/81902) · [Vaaler，原刊书目信息](https://doi.org/10.1090/S0273-0979-1985-15349-2)

## 3　Richert 权和基本不等式

**引理 3.1。** 对第 7.1 节参数，令 $c_q=1-\log q/\log y$。有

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

故好集上 $w(a)\le3-\Omega(a)$，且所有筛后整数均有 $w(a)\le\Lambda=11/12<2$。好集中 $\Omega(a)\ge3$ 的项非正，其余项总和至多 $2N_2$。在整个坏集上先用 $w(a)\le\Lambda$，再对坏集的基数用并集界，得其总权至多 $\Lambda\sum_q|\mathcal A_{q^2}|$。这也处理一个整数含多个坏平方且带负权的情形。移项得 (R)。$\square$

## 4　筛权及主项

### 4.1　对每组标签成立的点态不等式

统一用 $Z$ 表示本次筛的上端，$D=x^\sigma,\ s=\log D/\log Z$。下筛取 $Z=z$，上筛取 $Z=z_j=x^{\min(\alpha,\sigma_j)}$。上筛要求 $s\ge1$，下筛要求 $s\ge2$。记 $P_o(v)=\prod_{3\le p<v}p,\ V_o(v)=\prod_{3\le p<v}(1-1/p)$，所有以 $p,q$ 为指标的素数乘积、求和均只取所指的素数。稍后在整数序列上另乘奇数指示。每一奇素数有实标签 $t_p$，满足 $p\mapsto t_p$ 严格递增，且 $t_p\ge\log p$。令 $\Delta=L/10000,\ z_0=x^{1/125}$，对 $p\ge z_0$ 置 $t_p=\log p,\ t_p^+=(\lfloor \log p/\Delta\rfloor+1)\Delta$。

对 $d\mid P_o(Z)$ 写 $d=p_1\cdots p_r,\ p_1>\cdots>p_r$。上筛检查奇数位，下筛检查偶数位，奇偶总从 $p_1$ 起数。普通支撑 $\mathcal D^\pm$ 要求每一受约束位 $i$ 的前缀满足

$$
 \sum_{\ell<i}t_{p_\ell}+3t_{p_i}<\log D. \tag{4.1}
$$

分盒支撑 $\mathcal D_*^\pm$ 在 $p_i\ge z_0$ 时将本式中**每个**标签换为上端 $t^+$。在 $p_i<z_0$ 时用 (4.1) 原式，包括所有较大前驱在内。两支撑都含空链。对所选树 $\mathcal D$，设 $\lambda(d)=\mu(d)\mathbf1_{d\in\mathcal D}$，$W_{\mathcal D}(a)=\sum_{d\mid a}\lambda(d)$。普通树用于直接块，分盒树用于其余块。

**引理 4.1（首个失败前缀）。** 对任何标签样本、每个 $a\ge1$，相应树满足 $W^-(a)\le\mathbf1_{(a,P_o(Z))=1}\le W^+(a)$。设 $\partial\mathcal D$ 由末位首次失败的前缀组成，记 $r(b)=\omega(b)$、$p_b=P^-(b)$。若 $G_{\mathcal D}=\sum_d\lambda(d)/d$，则

$$
 G_{\mathcal D}
 =V_o(Z)-\sum_{b\in\partial\mathcal D}(-1)^{r(b)}\,V_o(p_b)/b. \tag{4.2}
$$

**证明。** 完整容斥中每个未通过的约数都有唯一首失前缀 $b$。固定 $b\mid a$，尾链可取 $(a/b,P_o(p_b))$ 的任一约数，故完整容斥等于

$$
 W_{\mathcal D}(a)+\sum_{\substack{b\in\partial\mathcal D\\ b\mid a}}
 (-1)^{r(b)}\mathbf1_{(a/b,P_o(p_b))=1}.
$$

上树边界项非正，下树边界项非负。再独立地以概率 $1/p$ 选择每个 $p\mid P_o(Z)$，取 $a$ 为被选素数之积。期望 $\mathbb P(d\mid a)=1/d$。$b\mid a$ 与小于 $p_b$ 的素数全部未选是独立事件，故前式给出 (4.2)。这里的期望始终固定标签。对支撑内非空链，末位受约束时由 (4.1) 及 $t_p\ge\log p$ 得 $d<D$；无约束且有前驱时用前一受约束位及 $p_r<p_{r-1}$ 得同结论。下筛单点用 $p_1<Z\le\sqrt D$。分盒检验更强，结论同样成立。□

### 4.2　小素数的连续标签

在本文对 BJS 的理解中，其 Lemma 11 的剥层步骤以 $p<Z$ 作新上端，Proposition 13 再累加各层。此外，Theorem 6 的余项已对各模数逐个取绝对值，而 §5 需要保留具体筛权的符号以取得抵消。因此沿用该证明需在每个子上端验证维数估计。只在最终 $Z$ 应用一个显式素数积界，不能逐步支持这项归纳。具体地，子上端取素数 $5$，左端取 $3$，半开区间 $[3,5)$ 恰含一枚奇素数 $3$，故 $\prod_{3\le p<5}(1-1/p)^{-1}=3/2>1.00028\log5/\log3$。这一步检验的是本题真实素数模型在子端点的假设；普通奇素数树在实际 18 个参数处的主项大小是另一个问题。本文在高段引用已知素数积估计，在低段构造下面的混合测度，然后直接估计边界。[^bjs-scope] [BJS v6，式 (28)、Lemma 11 与 Proposition 13](https://arxiv.org/pdf/2207.09452v6#page=10)

[^bjs-scope]: 此处描述本文复用递推所需要的量词。关于 BJS 原文各处假设的解释，另项核查后补入。下述证明独立给出实际使用的 18 项主项界。

取素数 $B=463181$，$c=(\log B)V_o(B)$。按升序对 $3\le p<B$ 更新乘积 $v\leftarrow v(p-1)/p$，初值 $v=1$，每次**更新前**比较 $v\log p$。枚举 38683 个奇素数，最大值取于 $p=302831$，与 $c$ 之差满足

$$
 c-\max_{3\le p<B}(\log p)V_o(p)>9.89544\,10^{-7}. \tag{4.3}
$$

这是筛至 $B$ 的埃氏筛和 200 比特球比较，二者的球心分别为 $1.12288287526428491$、$1.12288188571958495$，显示值舍入到末位。独立抽取 $p<B$ 的标签，令

$$
 a_p=c/V_o(p),\quad b_p=a_p/(1-1/p),\qquad
 d\mathbb P_p(t)=p\,a_p\,\mathbf1_{[a_p,b_p)}(t)\,dt/t^2 .
$$

积分为 1，由 (4.3) 有 $a_p\ge\log p$。相邻区间首尾相接，全部覆盖 $[c,\log B)$。在 $p\ge B$ 固定 $t_p=\log p$。右开端点保证整个样本空间上标签严格保序。因为 $B<z_0$，全部大盒标签等于真对数。一个上筛块内所有 $q$ 共用同一组标签。对每组固定样本应用引理 4.1 并估计其余项后，可对独立标签取期望。

**引理 4.2（混合测度的维数与边界）。** 在对数坐标上定义左连续函数

$$
 W(t)=\begin{cases}1&0<t\le c,\\ c/t&c<t<\log B,\\
 V_o(e^t)&t\ge\log B,\end{cases}
 \qquad \nu([u,v))=W(u)-W(v),\qquad d\vartheta=d\nu/W .
$$

任意 $0<u<v$ 有 $W(u)/W(v)\le K v/u,\ K=1.00027$。对 $d_*=\log D,\ v=\log Z$，设 $U_r(d_*,v)$ 为域 $v>t_1>\cdots>t_r>0$ 上的正积分，奇偶条件取与 $r$ 同奇偶的位，先前各受约束位通过 (4.1)，末位取反向非严格不等式。前 $r-1$ 因子用 $d\vartheta$，末因子用 $d\nu$。普通树的主项满足

$$
 \mathbb E G^+\le V_o(Z)+\sum_{r\ {\rm 奇}}U_r(d_*,v),
 \qquad
 \mathbb E G^-\ge V_o(Z)-\sum_{r\ {\rm 偶}}U_r(d_*,v). \tag{4.4}
$$

**证明。** 在 $0<u<v\le\log B$ 分两段直接得 $W(u)/W(v)\le v/u$。若 $\log B\le u<v$ 且 $e^v<4\cdot10^9$，JSTW Lemma 3.4 证明 Case 2 对外端 $\ge350000$ 给出相对因子 $1+2/(e^{v/2}v)<K$；若 $e^v\ge4\cdot10^9$，Dudek–Johnston Proposition A.2 证明 Case 3 给出至多 $1.00016<K$。跨接点时将两个界相乘，低段因子为 1，且 $W(\log B)=V_o(B)$。[JSTW v2，Lemma 3.4](https://arxiv.org/pdf/2601.15564v2#page=7) [Dudek–Johnston v3，Appendix A](https://arxiv.org/pdf/2501.18048v3#page=14)

低连续区间上 $d\nu=c\,dt/t^2,\ d\vartheta=dt/t$。一条固定素数链中，非末位低素数给

$$
 p^{-1}d\mathbb P_p(t)=(a_p/t)d\vartheta(t)\le d\vartheta(t),
 \qquad p^{-1}V_o(p)d\mathbb P_p(t)=d\nu(t)
$$

（后一式用于低素数末位）。高素数的相应原子质量恰为 $1/p,\ V_o(p)/p$。每条不同实素数的降链对应一块互不相交的乘积区域，独立标签给乘积测度。移去“每个低素数区间至多出现一次”的限制，仍保持严格降序与首失条件，就得到 $U_r$ 的域。增加的质量非负，故每层真实边界质量的标签期望至多为 $U_r$。初始 $Z$ 满足 $\log Z\ge676>\log B$，用 (4.2) 及两种符号即得 (4.4)。□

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

### 4.4　普通主项的 18 项证书

总账采用以下给定数值目标。写 $\epsilon=0.00028,\ J(u)=\int_2^{u-1}\log(v-1)\,dv/v\ (u\ge3)$，$\gamma$ 为 Euler 常数。

$$
 \begin{split}
 C_+(s)&=\frac{2e^\gamma}{s}\{1+J(\max(3,s))\}
                 +109\epsilon e^2h_0(s),\\
 C_-(s)&=\frac{2e^\gamma}{s}
 \left\{\log(s-1)+\sum_{i=0}^{255}J(u_i)\log(u_{i+1}/u_i)\right\}
                 -110\epsilon e^2h_0(s),\qquad u_i=3+(s-4)i/256 .
 \end{split}
$$

下目标仅在 $s=37/8$ 使用。$J(u)=\log(u-2)\log(u-1)+\operatorname{Li}_2(2-u)+\pi^2/12$，可由求导与 $J(3)=0$ 验算，取实支。上式直接定义供账本认证的数，所附证书证明它们分别压住引理 4.3 的正和。令 $g=2048,\ Q_1=2^{180}$，在格点 $j/g$ 以整数 $A_{r,j}/Q_1$ 上估 $B_r(j/g)$。取 $A_{1,j}=\lceil Q_1 B_1(j/g)\rceil$。对每个直接分支取

$$
 A_{r,j}=\left\lceil (K-1)A_{r-1,j-g}+\frac K j
                 \sum_{\ell\ge j-g}A_{r-1,\ell}\right\rceil .
$$

求和在上一支撑末端截止。由于真包络递减，每格的整数左端上界控制该整格；递推系数非负，再向上取整保留上一层的全部误差。这一归纳只用真包络单调。短分支另取 $\lceil3Kg A_{r,3g}/j\rceil$。以 $\lfloor gs\rfloor$ 列向上估任一实际 $s$，恰好落在 $s=3$ 时用直接分支。在第 64 层计算

$$
 N=\max_{2\le i\le65}\frac{A_{64,ig}}{Q_1 h_0(i+1)}<1.352\,10^{-8}.
$$

每个单位区间的分子以左端、分母以右端控制，支撑在 66 处终止，故 $N\ge\|B_{64}\|$。第 $64+j$ 个真包络的范数至多 $0.99^j N$，求和给所有后续适用层合计至多 $99N h_0(s)$。在 $1\le s<2$ 只取有定义的奇层，其范数界由前一偶层在自身定义域上的范数推出。记 $E_\pm(s)$ 为相应奇、偶的 $r\le64$ 各列之和除以 $Q_1$，再加此尾。依次用整数及球端点比较以下有限断言：

$$
 1-E_-(37/8)-C_-(37/8)>0.00138315,\qquad
 \min_{s\in\mathcal T}\{C_+(s)-1-E_+(s)\}>0.00138315 . \tag{4.5}
$$

这里 80 个上筛的 17 个不同参数为

$$
 \mathcal T=\{1,77/75,1073/900,611/450,457/300,76/45,1669/900,
 101/50,1967/900,529/225,151/60,1207/450,2563/900,226/75,
 2861/900,301/90,351/100\}.
$$

该整数递推与 (4.5) 给普通下筛 $\mathbb E G^-/V_o(Z)\ge C_-(s)$，上筛 $\mathbb E G^+/V_o(Z)\le C_+(s)$。格宽改用 $1/4096$、尺度 $2^{128}$ 的独立实现给最小差 $>0.00138990$。两次比较共用上述数值目标。

### 4.5　首个新增失败前缀的壳层

**引理 4.4。** 分盒下筛及上筛分别满足

$$
 \mathbb E G_*^-/V_o(Z)\ge C_-(s)-\eta^-_\sigma,\qquad
 \mathbb E G_*^+/V_o(Z)\le C_+(s)+\eta^+_\sigma . \tag{4.6}
$$

直接块取 $\eta=0$。对分盒块，$Z=z$，下表给分子 $2^{45}\eta$，包含所有深度。

| 筛 | $\sigma$ | $2^{45}\eta$ | 筛 | $\sigma$ | $2^{45}\eta$ |
|---|---:|---:|---|---:|---:|
| 下 | $111/200$ | 7287460481 | 上 | $529/1875$ | 308323379797 |
| 上 | $76/375$ | 485630790755 | 上 | $151/500$ | 279169954125 |
| 上 | $1669/7500$ | 429118072795 | 上 | $1207/3750$ | 253902413886 |
| 上 | $303/1250$ | 382368980048 | 上 | $2563/7500$ | 232934344331 |
| 上 | $1967/7500$ | 343070069321 | 上 | $226/625$ | 181514820975 |

**证明。** 固定标签，分盒树包含于普通树。若首个分盒失败的前缀 $b=p_1\cdots p_r$ 在普通树的末位也失败，则它已在普通边界内。其余情形下，普通树末位通过，而分盒末位失败，故 $p_r\ge z_0$，该**前缀**中所有素数都是大素数。较小的后代已由 (4.2) 的 $V_o(p_r)$ 精确求和。由全部边界项同号，给普通主项上界加、下界减这种新增边界的总质量即足够。所有涉及标签现在都是真对数，该费用对样本一致。

在 $\Delta$ 单位下，盒为 $[b,b+1),\ b=80,\ldots,1199$。令 $A_b$ 为盒内素数倒数之和。由 JSTW Lemma 3.8（两端均大于 1000）及 $\Delta\ge2$，

$$
 A_b\le\log(1+1/b)+5/(b\Delta)^3\le b^{-1}+5/(8b^3).
$$

Lemma 3.4 给 $V_o(p_r)/V_o(Z)\le(1+.00028)1200/b$。设 $C=10000\sigma,\ m_0=\lceil C\rceil$。若末素数所在盒下端为 $b$，$k$ 个前驱盒下端之和为 $S$，新增壳层必要条件为

$$
 S+3b<C\le S+k+3(b+1). \tag{4.7}
$$

为延伸至这种前缀，每一先前受约束位也必有 $S+3b<C$，无约束位必有 $S+b<C$。用 $q_0=2^{45},\ d_w=2^{20},\ w_b=\lceil d_w(b^{-1}+5/(8b^3))\rceil$。以下整数更新给表的有限深度部分。初始化 $T[0,0]=q_0$，其他为零。按盒 $b=1199,1198,\ldots,80$ 遍历，每盒置 $H_b=0$，依次取 $k=0,\ldots,17$。若 $k+1$ 受约束令 $\ell=3$，否则令 $\ell=1$。对 $kb\le S<m_0-\ell b$ 取

$$
 d_S=\lceil w_b T[k,S]/d_w\rceil,\qquad
 T[k+1,S+b]\mathrel{+}=d_S .
$$

若 $\ell=3$ 且 $S\ge m_0-k-3(b+1)$，再令 $H_b\mathrel{+}=d_S$。将 $\lceil (1+.00028)(1200/b)H_b\rceil$ 加入有限部分。盒按降序、$k$ 按升序，因此同盒可接任意多次。这是上界，因为同盒 $j$ 枚互异降序素数的质量至多为 $A_b^j/j!\le A_b^j$。整数阈值的选择在 $C$ 为整数时仍保留 (4.7) 左严右非严的端点。

由逐项整数求和有 $\sum_b w_b\le3d_w$。深度 $r\ge19$ 忽略全部门槛，真实不同素数的降链质量至多 $3^r/r!$，Euler 积比至多 $15(1+.00028)$。故共同尾项的单位数至多

$$
 \left\lceil q_0\,15(1+.00028)\frac{3^{19}}{19!}\frac{1}{1-3/20}\right\rceil
 =5934074 .
$$

有限部分加尾项即表中整数。对 $L\ge20000$ 只用 $\Delta\ge2$，盒号、水平 $C$ 和质量上界都相同，故 (4.6) 覆盖整个半直线。□

## 5　从筛权到双线性和

把算术余项记为 $E(k)=\psi(x/k)-\psi((x+h)/k)$，其中 $\psi(t)=\{t\}-1/2$。固定一个块，写 $D=x^\sigma,\ M=x^\mu,\ N=D/M$。本节 $m,\ell$ 均为求和指标。下筛令 $q=1,c_1=1$，上筛令 $q$ 取本块内的素数并带 Richert 系数 $0\le c_q\le1$。给整个块选同一个标签样本。设 $\mathcal D$ 为相应的奇数 Rosser 支撑。对奇数 $qd$，窗口中 $qd$ 的奇倍数个数等于 $h/(2qd)+E(qd)-E(2qd)$，故要估计的是

$$
 R=\sum_q c_q\sum_{d\in\mathcal D}\mu_{\rm M}(d)
              \sum_{t\mid 2}\mu_{\rm M}(t)E(qtd).                 \tag{5.1}
$$

本节以 $\mu_{\rm M}$ 表示 Möbius 函数，以免与容量指数 $\mu$ 混淆。下筛在总账中另乘 $\Lambda$。

**引理 5.1（两箱容量和表示数）。** 对分盒块，把每个 $p\in[z_0,z_j)$ 称作大素数，其余筛素数称作小素数。假定上筛 $D\ge z_j$，下筛 $D\ge z_j^2$，且 $M,N\ge1$。对每一支撑内的 $d$，可以把 $d=m\ell$ 拆成 $m\le M,\ \ell\le Nz_0$。给定盒型 $J=(k_b)_b$（各盒有 $k_b$ 个因子），下面的拆分恰给每个这样的 $d$ 同一个表示数 $C_J$。

*证明。* 先有 $d<D$：末项若受约束，立方检验及标签支配实际对数即给此式。若末项不受约束且至少有两项，用前一项的立方检验，再用末两素数严格递减。对下筛单素数用 $p<z_j\le\sqrt D$，对空链用 $D>1$。

在本节以 $b=\exp(t_p^+)$ 表示乘法端点。各分盒块（含下筛）的筛限均为 $Z=z=\exp(1200\Delta)$，本节的 $z_j$ 在下筛也取 $z$。按这些端点递减排列所有大因子。端点相同时，逐个输入同一数值。两箱初值均为 $1$，优先放第一箱，超过 $M$ 则放第二箱。设放入当前端点 $b$ 之前各箱端点积为 $u,v$。若两箱都放不下，则 $ub>M,\ vb>N$，从而 $uvb^2>D$。受约束位置有 $uvb^3<D$。对于不受约束的非首位，前一端点 $a\ge b$ 受约束，故 $uvb^2\le (uv/a)a^3<D$。未受约束的首位只发生在下筛，此时 $b^2\le z_j^2\le D$。所以两箱始终可装。贪心只读取盒端点，决定每盒分给第一箱的个数 $j_b$。重复同一盒的每个端点时采用同一优先规则，故 $j_b$ 仅依赖于 $J,M,N$。若有大素因子，最后一项入箱前 $uvb^2\le D$，入箱后所有大端点的乘积 $uvb<D$。

在盒 $b$ 内从 $k_b$ 个**实际**互异素数任选 $j_b$ 个给左侧，其余给右侧。记两侧大部为 $m_B,\ell_B$。各实际乘积受相应端点积控制。把所有小素因子按实际素数严格递减排列，给左侧取满足 $m_Bm_S\le M$ 的最长前缀 $m_S$，右侧取小尾 $\ell_S$。每次重新选大部都按该次的 $m_B$ 重算前缀。置 $m=m_Bm_S,\ \ell=\ell_B\ell_S$。若尾部非空，$p=P^+(\ell_S)<z_0$ 满足 $mp>M$，所以 $\ell=d/m<Dp/M<Nz_0$。若尾部为空，则 $\ell=\ell_B\le N$。每套大部选择得到唯一分解，反过来每个合法分解唯一说明各盒的选择。因此 $C_J=\prod_b\binom{k_b}{j_b}$。对称化时每项乘 $1/C_J$。证毕。

**引理 5.2（矩形上的四个比较）。** 固定通过大部 Rosser 检验的盒型 $J$。在独立的奇数范围 $m\le M,\ \ell\le Nz_0$ 上，各侧只取平方自由数，要求本侧每盒的大因子数分别为 $j_b,k_b-j_b$，其余素因子均为准用的小素数。在各侧取 $m_B,m_S,\ell_B,\ell_S$ 的分解。除 $(m_B,\ell_B)=1$ 外，只需至多四个两侧函数的严格比较就能恢复引理 5.1 的合法表示。

*证明。* 记 $k=\sum_b k_b$。分出两侧小部是否为空以及 $\omega(m_S)\bmod2$，共至多八类。写 $\widetilde u=\exp(\sum_{p\mid u}t_p)$，令 $u_{>p}=\prod_{\substack{r\mid u\\r>p}}r$（其中 $r$ 为素数）。分别按降序给两侧小部标号 $p_1,p_2,\ldots$。左侧只取 $k+i$ 受约束的指标 $i$，记此集为 $I_m$；右侧取 $k+\omega(m_S)+i$ 受约束的指标，记作 $I_\ell$。上筛受约束为奇位，下筛为偶位。这样 $I_\ell$ 只需读类别及右侧数据。记

$$
 F(m)=m_B\max_{i\in I_m}
       \left(\widetilde{(m_S)_{>p_i}}\,e^{3t_{p_i}}\right),\qquad
 G(\ell)=\ell_B\max_{i\in I_\ell}
       \left(\widetilde{(\ell_S)_{>p_i}}\,e^{3t_{p_i}}\right).
$$

两个空最大值均置零。四个比较为

|适用范围|比较|所检查的条件|
|---|---|---|
|$\ell_S\ne1$|$mP^+(\ell_S)>M$|最长前缀不能再延长一步|
|$m_S,\ell_S\ne1$|$P^-(m_S)>P^+(\ell_S)$|小素数严格排序|
|所有类别|$\widetilde m\,G(\ell)<D$|小尾部的全部 Rosser 检验|
|所有类别|$F(m)\ell_B<D$|小前缀的全部 Rosser 检验|

这里 $P^-,P^+$ 分别是最小、最大素因子。第二个条件自动排除两侧小素数重合。因大部 $t_p=\log p$，大前驱在小素数检验中贡献实际乘积 $m_B\ell_B$。后两式遂与整条链所有剩余受约束前缀逐项等价。前两式及 $m\le M$ 保证拼成的严格降链正好采用引理 5.1 的小前缀。反过来，任一合法分解满足这些条件。证毕。

**引理 5.3（精确秩分离）。** 在两个非空有限集合的直积上，一个严格实值比较 $f(m)<g(\ell)$ 的指示函数等于有限个分侧函数乘积的带权和，每侧函数模为 $1$，外系数的绝对值之和至多

$$
 \frac32+\frac12\log(H+1),\qquad
 H\le \min(\#\{m\},\#\{\ell\}).
$$

*证明。* 取输入数较少的一侧为左表，必要时用 $-g(\ell)<-f(m)$ 对换。把左侧不同实值由小到大编号 $1,\ldots,H$，记左秩为 $i$，右侧令 $r$ 等于严格小于该右值的左表不同值数。所求恰为 $i\le r$，包括并列、空阈区和满阈区。置 $Q=H+1$，在 $\mathbb Z/(2Q)$ 上令 $w=\mathbf1_{\{0,\ldots,Q-1\}}$。因 $-H\le r-i\le H-1$，所求为 $w(r-i)$。写 $e(t)=\exp(2\pi it)$，有限几何级数与字符正交给出

$$
 w(r-i)=\sum_{j=0}^{2Q-1}\widehat w(j)e(jr/(2Q))e(-ji/(2Q)),
 \quad\widehat w(j)=\frac1{2Q}\sum_{h=0}^{Q-1}e(-jh/(2Q)).
$$

零频系数为 $1/2$，其余偶频为零，奇频系数的模为 $1/(2Q|\sin(\pi j/(2Q))|)\le1/(2\min(j,2Q-j))$。配对求和并将 $1/(2k+1)$（$k\ge1$）与 $\int_{k-1}^k(2t+1)^{-1}\,dt$ 比较，即得所列界。

引理 5.2 的乘积型比较可除去一侧的正因子；空最大值给恒真条件，亦可分成一个无穷大门槛的秩 $r=H$。应用时在未除去公因子及未合并 $q$ 的原始矩形上制表。后一对比较所读的是实标签，这个秩约定能精确处理实值相等。四个有限和相乘，外系数总绝对值至多四个模和之积，每侧字符的乘积仍有模 $1$。证毕。

**引理 5.4（公因子、奇偶与外部素数）。** 对 (5.1) 的每一盒型，先按引理 5.2、5.3 分离。各项唯一剩下的跨侧约束可写为

$$
 {\bf1}_{(m_B,\ell_B)=1}=\sum_{e\mid(m_B,\ell_B)}\mu_{\rm M}(e).
$$

固定 $e$，令 $m=ea,\ \ell=eb$。此时每一项可交给模至多 $1$ 的两个单变量系数的双线性估计，并将两个相位端点 $X=x,x+h$ 换为 $X/e^2$。

*证明。* 前述 Möbius 恒等式由 $\prod_{p\mid(m_B,\ell_B)}(1-1)$ 展开。原支撑上 $\mu_{\rm M}(d)=\mu_{\rm M}(m)\mu_{\rm M}(\ell)$，把该分侧表达式与互素指示同乘即可放宽到独立矩形。固定 $e$ 时，分侧平方自由性、整除、素数范围、盒内数目等继续在原变量 $ea,eb$ 检查；各侧分别有 $(e,a)=1,(e,b)=1$。秩函数同样读取原变量。剩余的 $a,b$ 可独立求和。把 $t=1,2$ 吸入右变量，$tb$ 唯一给出奇部 $b$ 和 $t$，从而吸收 $\mu_{\rm M}(t)$ 后右系数仍有模至多 $1$。若上块再把 $q$ 吸入 $a$ 或 $tb$，积的唯一 $\ge z$ 的素因子就是 $q$，其余素因子均 $<z_j\le z$（含素数 $2$）。因而恢复 $q$ 也唯一，乘上 $c_q$ 保持此模界。证毕。

**二进盒与伸缩。** 在除 $e$ 之前对原变量 $m,\ w=t\ell$ 用左开右闭的二进盒 $(M_1,2M_1],(N_1,2N_1]$，对上块的 $q$ 自 $x^{t_j}$ 起用左闭右开的二进盒 $[Q_1,2Q_1)$ 并在块的右端截断。左侧可以从上端 $M$ 向下逐次减半；右侧从上端 $2Nz_0$ 向下减半，故最顶盒的下端恰为 $Nz_0$。遇下端首次小于 1 即停，该下端至少 $1/2$，从而指数至少 $-0.0015$（$L\ge20000$）。若 $e$ 有贡献，则 $e\le2M_1,2N_1$。除以 $e$ 后两个下端均至少 $1/2$。上块可取

$$
 (u,v)=(qtb,a),\ (qa,tb),\ (tb,qa),\ (a,qtb),
$$

其盒宽比分别为 $(4,2),(4,2),(2,4),(2,4)$，缺失整数的系数补零。下筛取 $(u,v)=(a,tb)$ 或相反，盒宽比为 $(2,2)$。$\mu=0$ 的直接上块固定 $m=1$，右变量为 $td\le2D$，仅使用原来的单侧筛权、奇偶合并与 $q$ 的唯一性，不产生盒型、秩或公因子费用。

保留原始 $L$ 及 $K=\lceil x^\kappa\rceil$ 作为锯齿近似参数。若 $U,V$ 为原双线性盒下端，除公因子后把 $U,V,X$ 分别换为 $U/e,V/e,X/e^2$。两端相位之比仍为 $(x+h)/x$。所有两侧正整数区间长度均可界以 $4x^{\max(.555,\max_j(t_{j+1}+\sigma_j))+\zeta}$，实用上块 $t_{j+1}+\sigma_j<.575$，故引理 B 中的调和和可继续用 $L$ 上界。在 Poisson 估计中，相位导数的最大值至多 $4K(x+h)/e^2$，同样可继续用原尺度的对数界。引理 B 中 Fejér 常数项、对角项、Poisson 误差项、零频一阶界、零频二阶界、正频积分项分别获得 $e^{-2},e^{-3/2},e^{-3/2},e^{-2},e^{-2},e^{-3/2}$；这里把两个备选的零频界分列。平凡格点计数界获得 $e^{-2}$。这些幂由各正项的 $U,V,X$ 次数直接相加得到，$K$ 不缩放。因 $e>1$ 时至少含一个 $\ge z_0$ 的素数，

$$
 \sum_{e\ge\lceil z_0\rceil}e^{-3/2}
 \le z_0^{-3/2}+\int_{z_0}^{\infty}t^{-3/2}dt
 \le3z_0^{-1/2}.
$$

这样对所有 $e$ 可沿用同一格的同一估计选项，再把该界乘 $1+3z_0^{-1/2}$。

**盒型总数和总乘子。** 本文分盒块的盒端点为 $\exp(w L/10000),\ 81\le w\le1200$。引理 5.1 证明了大端点全积 $<D$。因各实际分盒水平均 $\sigma\le.58$，盒型满足 $\sum w k_w\le5799$。松弛此预算内的所有多重集给出

$$
 T_{\rm pat}=\sum_{s=0}^{5799}[X^s]\prod_{w=81}^{1200}(1-X^w)^{-1}
 =108365640512016358802721413871210024344796827 .
$$

整数递推由数组 $A_0=1,A_s=0\ (1\le s\le5799)$ 开始，依次处理 $w=81,\ldots,1200$，按升序 $s=w,\ldots,5799$ 作 $A_s\gets A_s+A_{s-w}$，最后求和。每步是乘一个几何级数并截至 $5799$ 次，给出了该计数的证明。分盒频率的总额用同一个 $H\le\min(M,2Nz_0)$ 控制。记 $\nu_*=\sigma-\mu+\zeta$，则把分盒双线性界按原二进盒求和时，盒型、类别、四个比较与公因子的总乘子至多

$$
 {\cal T}(L)=8T_{\rm pat}(1+3e^{-\zeta L/2})
 \left[\frac32+\frac{\log2+\min(\mu L,\nu_*L+\log2)}2\right]^4 .       \tag{5.2}
$$

$1/C_J\le1$ 已用于此处。括号除以 $L$ 非增，故 ${\cal T}(L)\le{\cal T}(L_0)(L/L_0)^4$。直接块的对应乘子为 1。式 (5.2) 用于绝对值三角不等式，控制带权展开的费用；展开的频率个数另由各有限群阶决定。上述估计对任一标签样本都成立，因而对块余项有 $|\mathbb E R|\le\mathbb E|R|\le$ 同一上界。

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

**引理 B。** 设 $L=\log x\ge L_*\ge20000,\ h=2\sqrt x$，$0<X\le x+h$，$r_u,r_v\in\{2,4\}$，$U,V\ge1/2$，$|a_u|,|b_v|\le1$。若矩形非空，要求 $1+\log n_v\le L$。对 $\kappa\ge0$ 取 $K=\lceil x^\kappa\rceil,\ J=K+1$，置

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

**在证书中的使用。** 原端点 $X=x,x+h$ 相加，表中含负次幂的项用 $x$ 代入，正次幂项用 $(x+h)^{1/4}\le1.000001x^{1/4}$，再统一乘 $2$。平凡界由 $|E(d)|\le1$ 直接给出，在两变量二进盒为 $4M_0N_0$，三变量为 $8Q_0M_0N_0$，$M_0,N_0,Q_0$ 均为盒下端。上筛可任取 $(u,v)=(qn,m),(qm,n),(n,qm),(m,qn)$。前二者的 $(r_u,r_v)=(4,2)$，后二者为 $(2,4)$。下筛有两种次序，倍率均为 $2$。$q$ 盒可取左闭右开，$m,n$ 的盒均左开右闭，故与 $q$ 合并的乘积总严格大于两下端之积，零补后可在 (P) 所需的半开盒上求和。

对每个实际非空的 Möbius 项，提出公共因子 $s$ 的原始两盒上端均至少为 $s$，故其二进下端除以 $s$ 后均至少为 $1/2$。随后乘入 $q$ 盒下端只会使下端增大。每个实际块有 $t_{j+1}+\sigma_j<0.575$，下筛 $\sigma=0.555$。完整矩形的整数变量上端均至多 $8x^{0.575+\zeta}$，$\zeta=0.008$ 来自小尾容量，故 $1+\log n_v\le1+\log8+0.583L<L$。缩放或删去部分系数不破坏此条件。由表知每项至少省 $s^{-3/2}$，平凡计数省 $s^{-2}$。若 $s>1$，则 $s\ge z_0$，故全部此类乘子之和至多
$\sum_{s\ge\lceil z_0\rceil}s^{-3/2}\le z_0^{-3/2}+2z_0^{-1/2}\le3z_0^{-1/2}$。
确定性预筛的模数 $c$ 可以同时提出，两端为 $x/(cs^2),(x+h)/(cs^2)$，这正给出表中 $\theta_c$ 的费用。引理对任意 $X>0$ 的负次幂界保留 $X$，所以即使 $c$ 很大也适用。

## 7　参数、余项求和与定理的装配

### 7.1　参数表

下表中的小数都是精确有理数。单调性比较的共同基点为 $L_0$；第 8 节的 $L_1,L_2$ 仍使用在 $L_0$ 处建立的主项、壳层和余项单项式。

| 用途 | 本文固定的输入 |
|---|---|
| 窗口及权 | $L_0=20000$，$\alpha=3/25$，$\beta=12/25$，$\zeta=1/125$，$\Lambda=11/12$ |
| 下筛 | $D=x^{111/200}$，$M=x^{333/2000}$，$N=D/M$，$Z=z$，使用分盒权 |
| 上筛 | 80 块，$t_1=\alpha,\ t_{81}=\beta$，第 $j$ 块为 $x^{t_j}\le q<x^{t_{j+1}}$，$D_j=x^{\sigma_j}$，$M_j=x^{\mu_j}$，$N_j=D_j/M_j$，$z_j=x^{\alpha_j}$，$\alpha_j=\min(\alpha,\sigma_j)$ |
| 标签、维数及主项目标 | $B=463181$，$K_{\rm dim}=1.00027$；比较目标 $C_\pm$ 用 $\epsilon=.00028$、上 $109$ 下 $110$；$J$ 积分下目标用 256 等分 |
| 包络证书 | 格宽 $1/2048$，单位 $2^{-180}$，显式算至 64 层，后续每步范数 $<.99$ |
| 分盒与壳层 | 对数单位 $\Delta=L/10000$，下端号 $80,\ldots,1199$；盒型预算 $5799$；素数质量单位 $2^{-20}$，状态单位 $2^{-45}$，壳层的 10 个界见 §4.5，深度 19 起用不同素数尾界 |
| 双线性证书 | 二进盒，指数格宽至多 $1/200$，指数格共同下边界 $-3/2000$（$m,w$ 两维）；$\kappa=0,.008,\ldots,.120$；$g_1$ 取 $L_*=L_0$，$C=1.344$，正相位端点放宽因子 $1.000001$ |
| 确定性替代 | 扫奇素数至 $350000$ 以下，$K_{\rm dim}$ 同上，截阶 $20$，$L_1=60000$，$L_2=3000000$ |

块端点按最近的 $10^{-14}$ 倍数取整，

$$
t_j=10^{-14}\left\lfloor 10^{14}\alpha\,4^{(j-1)/80}+\tfrac12\right\rfloor
\quad(1\le j\le81).
$$

以下列出每段相同选择，块号从 1 起算。$\mu_j=0$ 使用普通标签权，其余使用分盒权。这张表与端点式确定全部上筛参数。

| 块号 | $\sigma_j$ | $\mu_j/\sigma_j$ | 块号 | $\sigma_j$ | $\mu_j/\sigma_j$ |
|---|---:|---:|---|---:|---:|
| 1–14 | 1053/2500 | 0 | 47–50 | 1967/7500 | 2/5 |
| 15–20 | 301/750 | 0 | 51–52 | 1967/7500 | 3/5 |
| 21–23 | 2861/7500 | 0 | 53–56 | 303/1250 | 2/5 |
| 24–27 | 226/625 | 0 | 57–58 | 1669/7500 | 2/5 |
| 28–29 | 226/625 | 3/5 | 59 | 76/375 | 0 |
| 30–32 | 2563/7500 | 2/5 | 60 | 76/375 | 1/5 |
| 33 | 2563/7500 | 3/5 | 61–62 | 76/375 | 4/5 |
| 34–36 | 1207/3750 | 2/5 | 63–66 | 457/2500 | 0 |
| 37 | 1207/3750 | 3/5 | 67–71 | 611/3750 | 0 |
| 38–40 | 151/500 | 2/5 | 72–73 | 1073/7500 | 0 |
| 41 | 151/500 | 3/5 | 74 | 77/625 | 0 |
| 42–43 | 529/1875 | 2/5 | 75 | 31/300 | 0 |
| 44–46 | 529/1875 | 3/5 | 76–77 | 313/3750 | 0 |
| | | | 78 | 159/2500 | 0 |
| | | | 79 | 82/1875 | 0 |
| | | | 80 | 169/5000 | 0 |

逐行可见 34 个分盒上块均有 $\alpha_j=\alpha$，另有 46 个直接块。上筛 $s_j=\sigma_j/\alpha_j$ 中有 6 个等于 1，另 18 个介于 1 和 2 之间，最大为 $351/100$；下筛 $s_-=37/8$。实际 $t_{j+1}+\sigma_j<.575$，$\min\alpha_j=169/5000$，故始终有 $\log z_j\ge676$，$\log z_0\ge160$。这些检查保证第 4 至 6 节各引理均在所声明的域内。

### 7.2　主项、余项及平方因子修正

对上块可用 $S_q(z)\le S_q(z_j)$，因 $z_j\le z$ 且 $c_q\ge0$。固定该块的一组标签，对 (2.1) 的奇数部分用第 4 节的点态权。给定 $q$ 的主项为 $hG/(2q)$，因为 $d$ 只含 $<z_j$ 的奇素数、$(q,2d)=1$，有

$$
|\mathcal A_{qd}|-|\mathcal A_{2qd}|=h/(2qd)+E(qd)-E(2qd).
$$

下筛同理取 $q=1$。对权的标签取期望；(4.4)–(4.6) 给平均主项，第 5 节对每个样本给余项的绝对上界。$G$ 的归一化因子是 $V_o(Z)$，故 $(h/2q)V_o(Z)=(h/q)V(Z)$。这解释为什么 (R) 的主项和余项均可统一用**全素数**的 $hV(z)$ 作单位。

令 $s_-,s_j$ 如上。下式分别给下筛主项的归一化下界与上筛主项的归一化上界，

$$
\begin{aligned}
A_-&=\Lambda\big(C_-(s_-)-\eta^-\big),\\
A_+(L)&=\sum_{j=1}^{80} P_j(L)\,D_j^{\,V}(L)
                \big(C_+(s_j)+\eta_j^+\big),\\
D_j^{\,V}(L)&=\frac{\alpha}{\alpha_j}
       \frac{1+1/(2\alpha_j^2 L^2)}{1-1/(2\alpha^2 L^2)},\\
P_j(L)&=\log(b/a)-(b-a)/\beta+
                   5(1-a/\beta)/(aL)^3+10^{-100},
\quad a=t_j,\ b=t_{j+1}.
\end{aligned} \tag{7.1}
$$

$D_j^{\,V}$ 上估 $V(z_j)/V(z)$，由第 2 节第一项。为证块的权和 $\sum c_q/q\le P_j(L)$，先用 $w(t)=1-t/\beta$，其中 $t=(\log q)/L$。任意累积段 $[a,v)$ 的素数倒数和至多 $\log(v/a)+5/(aL)^3$。用 $w(t)=w(b)+\int_t^b ds/\beta$ 换序；连续积分中的孤立端点无贡献。主积分为 $\int_a^b w(t)\,dt/t$，常数误差的系数为 $w(b)+(b-a)/\beta=w(a)$。最后，因 $\log(1+2e^{-L/2})\le2e^{-L/2}$ 及 $t\le\beta$，$c_q-w(t)\le 2e^{-L/2}/L$。以 $\sum_{q\le x^\beta}1/q\le 1+\beta L$ 计，此项每块小于 $10^{-100}$。$D_j^{\,V},P_j$ 均非负，且 $L\ge L_0$ 时各自至多为基点值。

设 $R_{\rm bil}(L)$ 为 (5.1) 的下筛绝对上界乘 $\Lambda$ 加所有上块绝对上界之和，已除以 $hV(z)$。两项小量直接用窗口计数。由凹性

$$
0<y-x^\beta\le2\beta x^{\beta-1/2}<1 .
$$

因此 $[x^\beta,y)$ 至多再添一个素数，其 $c_q S_q(z)\le h/x^\beta+1$。对坏平方用 $\sum_{m\ge\lceil z\rceil} m^{-2}\le1/(z-1)$ 及 $\pi(y)\le y\le2x^\beta$，从而 $\sum_q|\mathcal A_{q^2}|\le h/(z-1)+\pi(y)\le4x^{1/2-\alpha}+2x^\beta$。定义

$$
 N_c=\frac{2e^{-\gamma}}{\alpha}\left(1-\frac1{2(\alpha L_0)^2}\right),\qquad
 R_{\rm sm}(L)=
 \frac L{N_c e^{L/2}}
 \left(4\Lambda x^{1/2-\alpha}+2\Lambda x^\beta+2x^{1/2-\beta}+1\right).
$$

这里用到了 $hV(z)\ge N_c e^{L/2}/L$。结合以上，有

$$
 \frac{2N_2}{hV(z)}
 \ \ge\ \frac{\text{(R) 右端}}{hV(z)}
 \ \ge\ A_- - A_+(L)-R_{\rm bil}(L)-R_{\rm sm}(L).              \tag{7.2}
$$

### 7.3　二进盒的求和与整个半直线

**引理 7.1（格元求和）。** 用 $M_0,N_0$ 表示第 5 节的 $m,w$ 二进盒下端，上筛还用 $Q_0$ 表示 $q$ 盒下端。记 $\nu=\sigma-\mu+\zeta\mathbf1_{\mu>0}$。对 $\log M_0/L,\log N_0/L$ 的范围分别用 $[-.0015,\mu]$、$[-.0015,\nu]$，对 $\log Q_0/L$ 用 $[t_j,t_{j+1}]$。每维区间 $[a,b]$ 均分成 $\max(1,\lceil200(b-a)\rceil)$ 份，共享端点只归入一格，末格纳入右端。每格可以单独选择平凡界或引理 B 的一个方向、一种 $\kappa$ 和一种零频积分界。在每个推得的单项 $c Q_0^p M_0^{p'}N_0^{p''} L^k x^\rho$ 中，下端变量可独立求和（下筛删去 $Q_0$）。

**证明。** §5 的二进盒覆盖原变量范围，包括含整数 $1$ 的最底左盒（直接块为 $(1/2,1]$）及合并奇偶后的最高右盒。下端在每一维为公比 2 的几何列或其子集。若一维下端 $T$ 的指数处于 $[a,b]$，个数至多 $1+(b-a)L/\log2$。$p>0$ 时从最大一项向小端求和，$p<0$ 时从最小一项向大端求和。写 $\xi=\max(pa,pb)$，得到

$$
\sum_T T^p\le x^\xi
\begin{cases}
\min\{(1-2^{-|p|})^{-1},\ 1+(b-a)L/\log2\},&p\ne0,\\
1+(b-a)L/\log2,&p=0 .
\end{cases}                                                     \tag{7.3}
$$

两候选对所有 $L$ 成立，故可用它们在 $L_0$ 的大小选定一个并保持不变。将计数界展开为两项，各维相乘就得到 $CL^kx^\rho$ 的非负单项式和。盒上先用 §6 末段两个端点共同的最坏值及因子 2；平凡界直接用于 $E$。各格候选的方向均能从 $q$ 的唯一性合并为系数模至多一的两变量。$\square$

**引理 7.2（归一化后的一致上界）。** 设 $g=1/2-\rho$，$d=4\mathbf1_{\mu>0}$。对一个正单项 $CL^k x^\rho$，在 $L_0$ 计算其归一化上界

$$
 T_0=\lambda_{\rm blk}\,\mathcal T(L_0) C L_0^{k+1}e^{-g L_0}/N_c ,
 \qquad \lambda_{\rm blk}=\begin{cases}\Lambda&\text{下筛},\\1&\text{上筛}.\end{cases}
$$

直接块置 $\mathcal T=1$。若 $g>0,\ m=k+1+d\le gL_0$，则对所有 $L\ge L_0$ 该项在余项账中至多为 $T_0$。

**证明。** (5.2) 中的碰撞因子随 $L$ 增大而减小，每个秩模和的上界是常数项非负的两个仿射函数的较小者，故至多增大 $L/L_0$ 倍。用 (7.3) 的固定选择，归一化后该项在 $L$ 处至多为

$$
 T_0(L/L_0)^m\exp[-g(L-L_0)].                                    \tag{7.4}
$$

右侧的对数导数 $m/L-g\le0$。壳表、盒型和主项包络已对所有 $L\ge L_0$ 取统一值；实际素数及其秩可随 $L$ 改变。同理，$R_{\rm sm}$ 的四个单项有 $m=1$，各有 $(1/2-\rho)L_0\ge1$。$\square$

### 7.4　数值证书及正性

附录的验证器从 §7.1 的有理输入出发。它重新计算低素数纪录、正包络、10 项壳质量、盒型数和 §8 的例外集。浮点仅负责在每个格元建议一个合法估计；随后用球算术从格元端点重建该估计的每个正单项。它检验了 40,631 个格元的 216,455 个单项，逐一验证 $C>0,\ m\ge1,\ 861g>m$。由 (7.4) 可在同一遍求和中认证连续半直线。以 $hV(z)$ 为单位，有

| (7.2) 的量 | 对 $L\ge20000$ 一致有效的保守界 |
|---|---:|
| $A_-$，含 $\Lambda$ 和下筛壳损 | $>0.9108682202681082$ |
| $A_+(L)$，含 80 块的主项与上筛壳损 | $<0.9039241508023624$ |
| $R_{\rm bil}(L)$，含秩分离、公因子与两次取整 | $<0.000003120856354$ |
| $R_{\rm sm}(L)$，坏平方及最终素数端点 | $<7.505\cdot10^{-171}$ |

用未作显示舍入的球相减，(7.2) 的末端严格大于 $0.00694094860939248$。于是 $2N_2>0$。$x+h=(n+1)^2-1$ 恰是开区间的最后一个整数，且 $L=2\log n$，这就证明了定理 1 的主阈值。整个证明仅用第 2 节的无条件估计。第 8 节保持包络和余项估计，替换低素数的处理。

## 8　确定性预筛

**定理 2。** 每个整数 $n\ge\lceil e^{30000}\rceil$ 都满足定理 1 的结论。用下述确定性筛权，(R) 右端除以 $hV(z)$ 的下界大于 $0.00694406$。

**保留素数的维数界。** 仍单独筛去 $2$。令 $B=350000,\ K_D=1.00027$。从小到大枚举 $p<B$ 的奇素数，初始化 $H=0,\ S=\varnothing$。算 $H'=\max(H,\log p)\,p/(p-1)$。若 $H'<K_D\log p$，则保留 $p$ 并令 $H=H'$。否则把 $p$ 加入 $S$，沿用原 $H$。所有 $p\ge B$ 均保留。对升序保留序列 $r_1,\ldots,r_j<B$，归纳得到第 $j$ 次更新后的

$$
 H_j=\max_{1\le i\le j}\left[(\log r_i)\prod_{\ell=i}^j(1-1/r_\ell)^{-1}\right].
$$

在 $1<u<v\le B$ 上，若 $[u,v)$ 中的保留素数正好为 $r_i,\ldots,r_j$，则 $\log u\le\log r_i,\ \log r_j<\log v$。所以其逆 Euler 积乘 $\log u/\log v$ 至多 $H_j/\log r_j<K_D$。空乘积也满足该界。令 $r_1,\ldots,r_j$ 的累积逆积为 $P_j,\ P_0=1$。另以 $H_j=P_j\max_{i\le j}(\log r_i/P_{i-1})$ 逐素数复算，严格比较均已由区间算术判定。有限段内最大的 $H_j/\log r_j<1.000269841840$，并得 $|S|=808,\ \max S=96017$。

$B\le v<4\cdot10^9$ 和 $v\ge4\cdot10^9$ 两段分别用 §2 的素数积输入，逆积乘 $\log u/\log v$ 对 $3\le u<v$ 分别至多 $1+2/(\sqrt v\log v)$ 和 $1.00016$，均小于 $K_D$。对 $1<u<3$ 可把乘积的起点移到 $3$，而 $\log u$ 更小。剔除 $S$ 中素数只减小逆积。故保留集合 ${\cal P}_R=\{p>2:p\notin S\}$ 在所有子上端满足 §4 的维数条件。

写 $V_S=\prod_{p\in S}(1-1/p)$。在 $L\ge60000$ 上，有 $\log z_0\ge480$ 及 $\min_j\log z_j\ge2028$，故所有 $S$ 中素数均小于 $z_0$ 及各筛限，且与 $q\ge z$ 互素。以保留素数的原始对数作 §4 的确定性 Rosser 树。引理 4.3 的正边界递推在这组原子上适用，归一化 Euler 积为 $V_R(Z)=V_o(Z)/V_S$，其中 $V_o$ 只含奇素数。对新增首失败前缀，$p_r\ge z_0$ 及所有前驱均在 $S$ 之外，且 $V_R(p_r)/V_R(Z)=V_o(p_r)/V_o(Z)$。因此两种方向仍用原来的 $C_-(s)-\eta^-_\sigma,\ C_+(s)+\eta^+_\sigma$。分盒、秩和四个分离比较也适用于保留素数，把“不含 $S$ 中素因子”的条件分别记入两侧系数即可。

**有限段 $L_1\le L\le L_2$。** 取 $L_1=60000,\ L_2=3000000$，记 $P_S=\prod_{p\in S}p,\ I_S(a)={\bf1}_{(a,P_S)=1}$。设 $I_R$ 为通过保留素数筛的指示，$L_R\le I_R\le U_R$ 为相应的点态上下权。令

$$
 H_j^S(a)=\sum_{\substack{c\mid(a,P_S)\\\omega(c)=j}}1,\qquad
 U_S(a)=\sum_{j=0}^{20}(-1)^j H_j^S(a).
$$

若 $a$ 被 $t\ge1$ 个 $S$ 中素数整除，交错二项式求和给出 $U_S-I_S=\binom{t-1}{20}$（由 Pascal 恒等式逐项相消，超出范围取零）。$t=0$ 时差为零。故 $0\le U_S-I_S\le H_{20}^S$。逐点有

$$
 U_SL_R-H_{20}^S\le I_SI_R\le U_SU_R .
 \tag{8.1}
$$

左式两侧之差为 $U_S(I_R-L_R)+H_{20}^S-(U_S-I_S)I_R\ge0$。右式用到 $U_S\ge I_S\ge0,\ U_R\ge I_R\ge0$。乘以奇数指示仍然成立。

在各素数以概率 $1/p$ 独立整除的主项模型中，$\mathbb E I_S=V_S,\ \mathbb E H_{20}^S=\delta$，其中

$$
  \delta=\sum_{\substack{c\mid P_S\\\omega(c)=20}}1/c,\qquad N_{20}=\binom{808}{20}.
$$

故 $V_S\le\mathbb E U_S\le V_S+\delta$，与保留部分及 $2$ 的主项相乘。下筛的归一化旧主项下界 $>0.9108$，乘 $\mathbb E U_S/V_S\ge1$ 保持该下界。旧上筛主项上界 $<1$，相应新增费用至多 $\delta/V_S$。(8.1) 下筛还要扣 $\Lambda\sum_{a\in\mathcal A}H_{20}^S(a)\le\Lambda(h\delta+N_{20})$，此处已放宽到包含偶数。由 $hV(z)\ge N_c e^{L/2}/L$ 得两项新增的归一化费用分别至多

$$
 \frac{\delta}{V_S},\qquad
 \frac{\Lambda}{N_c}\big(2L_2\delta+N_{20}L_1 e^{-L_1/2}\big).
 \tag{8.2}
$$

对展开 $U_S$ 所得每个固定 $c$，余项是 $E(cqtd)$，下筛取 $q=1$，奇偶因子 $t=1,2$。这是因为 $c$ 与 $qtd$ 互素，联合整除条件恰为 $cqtd\mid a$。§6 引理 B 保留原 $L,K$，两端仅在相位里同除以 $c$，与公共因子 $s$ 的缩放可以同时实施。取三角不等式后，表中每个单项按原 $\theta_c$ 乘以

$$
  B_{\theta_c}=\sum_{\substack{c\mid P_S\\\omega(c)\le20}}c^{\theta_c},
  \qquad \theta_c=0,\ 1/4,\ 1/2,\ -1/4 .
 \tag{8.3}
$$

平凡计数取 $\theta_c=0$。合并 $q$ 后 $M_0,N_0$ 的幂次之和仍等于 §6 表中 $U,V$ 的幂次之和，故一阶零频、二阶零频、正频分别以 $3,5/2,1$ 识别，其他项以 $2$ 或 $3/2$ 识别。该分类在对二进盒作几何求和之前进行。

各 $B_\theta,\delta$ 可用同一有限递推计算。初始化 $b_0=1,\ b_1=\cdots=b_{20}=0$，依次对 $p\in S$，按 $j=20,19,\ldots,1$ 更新 $b_j\leftarrow b_j+p^\theta b_{j-1}$。最后 $B_\theta=\sum_{j=0}^{20}b_j$，取 $\theta=-1$ 时 $\delta=b_{20}$。这由多项式 $\prod_{p\in S}(1+p^\theta T)$ 的系数比较即得。§7 的单项在 $L_0=20000$ 处的归一化上界设为 $A_i$，其 $g_i=1/2-\rho_i>0,\ m_i=k_i+1+4{\bf1}_{\rm boxed}$ 满足 $m_i/g_i<861$。在 $L\ge L_1$ 的上界是

$$
 A_i(L/L_0)^{m_i}\exp[-g_i(L-L_0)] ,
$$

它单调递减，故将 (8.3) 的系数乘在 $L_1$ 处即可。证书给出下列向外舍入结果。

| 量 | 已认证的界 |
|---|---:|
| $\delta,\ V_S$ | $\delta<1.678444\cdot10^{-16},\ V_S>0.13146648$ |
| (8.2) 上筛、下筛费用 | $<1.277\cdot10^{-15},\ <9.866\cdot10^{-11}$ |
| $\log B_0,\ \log B_{1/4},\ \log B_{1/2},\ \log B_{-1/4}$ | 分别 $<91.34421,\ 131.78836,\ 174.53981,\ 53.76071$ |
| 全部归一化双线性余项，已乘 (8.3) | $<2.056\cdot10^{-12}$ |
| (R) 归一化右端的下界，含坏平方及末端费用 | $>0.00694406936503$ |

**无穷尾 $L\ge L_2$。** 把确定的非负 $I_S$ 乘入点态筛不等式，然后精确展开 $I_S(a)=\sum_{c\mid(a,P_S)}\mu(c)$。主项恰乘 $V_S$ 并与 $V_R(Z)$ 配合还原为 $V_o(Z)$，这里没有 (8.2) 的两项损失。每个单项的全部模数费用至多 $F_S=\prod_{p\in S}(1+\sqrt p)$，因各 $\theta_c\le1/2$。与 $L_0$ 处相比单项的对数下降量至少为

$$
 g_i(L-L_0)-m_i\log(L/L_0)
 \ \ge\ m_i\{(L-L_0)/861-\log(L/L_0)\}.
$$

花括号自 $L_2$ 起递增且其左端值 $>3456.081$，而 $\log F_S<3189.803$。由 $m_i\ge1$，统一乘回费用后，§7 双线性余项的原上界 $0.000003120856354$ 乘 $\exp(\log F_S-[(L_2-L_0)/861-\log(L_2/L_0)])$ 小于 $7.092\cdot10^{-122}$（证书使用未舍入的球）。平方和最后素数的费用仍按 (R) 在原序列直接估计。于是此段的归一化下界也大于 $0.00694406$。两段在 $L=L_2$ 相接，由 $L=2\log n$ 得定理。 $\square$

## 附录 A　复现与证据状态

### A.1　从稿件复算

附录 B 是完整的 Python 源码。随稿的 `certificate.py` 与该代码块内容相同，程序在内存中建立素数表、壳表、块端点和格元，不读取搜索日志或预先计算的 JSON。复算环境为 Python 3.13.17、python-flint 0.9.0、NumPy 2.5.5。使用启用断言的解释器，在稿件所在目录运行

~~~powershell
$py = 'D:\UGit\AI4S\.venv\Scripts\python.exe'
& $py -X utf8 -B .\certificate.py
~~~

如果只有本 Markdown 文件，以下命令直接从附录 B 读入并执行同一段程序。

~~~powershell
$py = 'D:\UGit\AI4S\.venv\Scripts\python.exe'
@'
from pathlib import Path
text = Path("MANUSCRIPT.md").read_text(encoding="utf-8")
fence = chr(96)*3
program = text.split(fence+"python"+chr(10), 1)[1].split(chr(10)+fence, 1)[0]
exec(compile(program, "manuscript-certificate", "exec"))
'@ | & $py -X utf8 -B -
~~~

判据是所有严格比较通过。三段输出 `hybrid` 、`finite deterministic` 和 `infinite deterministic` 是下界表达式的球包围。一次复算的球心分别约为 $0.006940948609392484,\ 0.006944069365037933,\ 0.006944069465745885$。第 8 节保守账本先向外取少量小数位，得到的最后几位因而稍有不同。程序复用原账本中已经审计的算式，单文件整合本身不算新增一轮独立审阅。

### A.2　既有证书的分工

下表列可用于交叉核对的项目脚本，目录名相对于本任务的上级目录。复查原记录时应把“验证数值输入”和“证明这些输入确实控制实际筛权”同时核对。

| 目录与程序 | 实际验证的断言 |
|---|---|
| `R1_review_repair/hybrid_tag_record.py` 和 `V2_review_hybrid/check_hybrid.py` | 所有低素数的纪录不等式 (4.3)。后者另检查有限模型中的边界和方向 |
| `R1_review_repair/lemma_rosser_envelope.py` 和 `V2_review_hybrid/check_envelope.py` | 两种格宽和定点精度下，64 层及总尾压住 §4.4 各目标 |
| `T1_review_stageD/check_shell_bound.py` 和 `R1_review_repair/shell_independent.py` | 大素数首个新增失败前缀的十个水平，含同盒和深尾。前一程序按设计写入其本目录的 JSON；本稿验证器直接在内存重建 |
| `T1_review_stageD/verify_support.py`、`verify_split.py`、`R1_review_repair/split_audit.py`、`V2_review_hybrid/check_tagged_split.py` | 有限范围上的容斥、表示数、并列秩、有限 Fourier 恒等式及固定标签样本。一般性结论见 §4–5 的证明 |
| `T1_review_stageD/certify_ledger.py`、`R1_review_repair/audit_blocks.py` | 以给定的包络目标和引理 B 正单项为输入，检查 81 组筛参数、格元求和及全区间导数。后者另计算各模数费用 |
| `R1_review_repair/presieve_repair.py`、`V2_review_hybrid/fallback_independent.py` | 确定性保留规则、例外集及截至 20 阶的对称多项式、无穷段下降量 |
| `R1_review_repair/lemma_vaaler_grid.py` | 若干 $K$ 的网格和跳点旁样例。全部实数及 $K$ 的结论来自 §6 的插值证明 |
| `R2_reconcile/reconcile_patterns.py`、`reconcile_shells.py` | 对齐不同项目的壳界、按块的盒型数和归一化。§7 使用所有相关块共用的盒型上界 |

例如，可从本任务目录用原程序交叉验证下列各部分（脚本只读输入，输出在控制台）。

~~~powershell
& $py -X utf8 -B ..\R1_review_repair\hybrid_tag_record.py
& $py -X utf8 -B ..\R1_review_repair\lemma_rosser_envelope.py
& $py -X utf8 -B ..\V2_review_hybrid\check_envelope.py
& $py -X utf8 -B ..\R1_review_repair\shell_independent.py
& $py -X utf8 -B ..\T1_review_stageD\certify_ledger.py
& $py -X utf8 -B ..\V2_review_hybrid\fallback_independent.py
& $py -X utf8 -B ..\R1_review_repair\audit_blocks.py
& $py -X utf8 -B ..\R1_review_repair\presieve_repair.py
~~~

### A.3　证据等级及外部计算

| 证据等级 | 对象及覆盖范围 |
|---|---|
| 严格（书面推导） | Richert 坏集并集估计，固定标签点态容斥、取期望的方向、全子端点正递推、壳层包含关系、分解及秩恒等式、Vaaler 夹逼、引理 B 与两条装配链。显式素数估计和截断 Poisson 公式依第 2 节所列无条件定理使用 |
| 严格（有界误差的计算） | 低素数纪录、有限预筛的每次取舍、上舍入的整数递推、壳表、盒型整数、18 项主项比较、全部归一化单项及两段预筛费用。球算术验证的是本文列出的有限不等式。全 $L$ 结论还依赖 (7.4) |
| 浮点 | 格元估计方向和截断指数的选择，以及历史参数搜索。选择一经给定，每项都重新按区间端点计价。有限样本或连续壳近似不足以代替首失配和离散壳证明 |
| 书面证明未复核（外部定理的内部计算） | 已核 Rosser–Schoenfeld、Vanlalngaia、JSTW、Dudek–Johnston 的所用原文和适用范围。未独立重建 Dudek–Johnston Lemma A.1 对 $4\cdot10^9$ 以下 Euler 积的逐段计算、Vanlalngaia 所用显式估计的底层数值资料、JSTW Lemma 3.4 证明 Case 1 的有限枚举。本文的实际大上端位于 Case 2 或 Case 3。Patel–Yang Lemma 2.1 按原文调用 |
| 书面证明未复核（历史比较） | Campbell、Dudek–Johnston 的有限平方窗口计算，JSTW 立方窗口计算，以及 BJS Table 1 的原始常数计算，未独立重建。这些数字不承担本文 §4.4 的包络认证 |
| 未核实 | Chen 1975 原文的定理号、原文计数细节。Vaaler 原文的目标定理页和 Graham–Kolesnik A.6 原页仅获转引。本文分别以可靠的历史转述和 §6 的自证处理 |

两条证明均无 RH 或 GRH 输入。各轮独立审阅为 AI 审阅，本文尚未经人工同行评审，亦无端到端的形式化证明。关于优先性的说明以第 1 节所核文献为限。

## 附录 B　可执行证书

程序中的 `RUNS` 逐段编码 §7.1 的参数表，`shell_units` 和 `next_boundary` 对应 §4 的两个整数递推，`box_terms` 对应引理 B 的单盒表，`geo` 和 `expanded` 完成 (7.3)。`choose_primes` 按 §8 的等价累积积规则生成例外集。`moments` 用 Newton 恒等式从幂和求初等对称函数，即 $j e_j=\sum_{k=1}^j(-1)^{k-1}e_{j-k}\sum_{p\in S}p^{k\theta}$，由 $\prod_{p\in S}(1+p^\theta T)$ 的对数导数比较系数可得。

<details>
<summary>展开完整 Python 源码</summary>

```python
"""P1 certificate. Run with Python, python-flint and numpy. No data files are read."""
from fractions import Fraction as F
from itertools import product
from functools import lru_cache
from math import isqrt, comb
import math
import numpy as np
from flint import arb, acb, ctx

ctx.prec = 200
if not __debug__:
    raise RuntimeError("Run the verifier with assertions enabled.")
BASE = 20000
START = 60000
END = 3000000
ALPHA, BETA, ZETA = F(3,25), F(12,25), F(1,125)
LOW = F(-3,2000)
L0 = arb(BASE)
HALF = arb(1)/2
# (last block, level sigma, integer 5*mu/sigma)
RUNS = [
    (14,'1053/2500',0),(20,'301/750',0),(23,'2861/7500',0),(27,'226/625',0),
    (29,'226/625',3),(32,'2563/7500',2),(33,'2563/7500',3),(36,'1207/3750',2),
    (37,'1207/3750',3),(40,'151/500',2),(41,'151/500',3),(43,'529/1875',2),
    (46,'529/1875',3),(50,'1967/7500',2),(52,'1967/7500',3),(56,'303/1250',2),
    (58,'1669/7500',2),(59,'76/375',0),(60,'76/375',1),(62,'76/375',4),
    (66,'457/2500',0),(71,'611/3750',0),(73,'1073/7500',0),(74,'77/625',0),
    (75,'31/300',0),(77,'313/3750',0),(78,'159/2500',0),(79,'82/1875',0),
    (80,'169/5000',0),
]

def ball(x):
    if isinstance(x, F):
        return arb(x.numerator)/x.denominator
    return arb(x)

def parameters():
    cuts = []
    for j in range(81):
        value = 12*10**12 * arb(4)**(arb(j)/80)
        nearest = (value+HALF).floor().unique_fmpz()
        assert nearest is not None
        cuts.append(F(int(nearest),10**14))
    assert cuts[0] == ALPHA and cuts[-1] == BETA and all(a<b for a,b in zip(cuts,cuts[1:]))
    yield None, F(111,200), F(333,2000)
    start = 0
    for end, level, fifths in RUNS:
        sigma = F(level)
        for j in range(start,end):
            yield (cuts[j],cuts[j+1]), sigma, sigma*fifths/5
        start = end
    assert start == 80

PI = arb.pi()
GAM = arb.const_euler()
EG = GAM.exp()
LOG2 = arb(2).log()
KER = arb("1.344")          # Section 6: 2/sqrt(pi) < C and 4/sqrt(pi) < r_v*C
EPS = arb("2.8e-4")
C1 = arb(109)
C2 = arb(110)

def I_(t):
    t = acb(t)
    return ((t - 2).log() * (t - 1).log() + (2 - t).polylog(2) + PI * PI / 12)


def F_up(s):
    s = arb(s)
    if s <= 3:
        return 2 * EG / s
    assert s <= 5
    return 2 * EG / s * (1 + I_(s).real)

def hB(s):
    s = arb(s)
    if s <= 2:
        return arb(-2).exp()
    if s <= 3:
        return (-s).exp()
    return 3 / s * (-s).exp()

def lower_sieve(s):
    # I(t)=int_2^{t-1} log(v-1)/v dv increases for t>=3.
    # Use simple left rectangle bounds wrt dt/t. No complex quadrature.
    assert 4 < s < 6
    nodes = [3+(s-4)*i/256 for i in range(257)]
    extra = sum(I_(t).real*(u/t).log() for t,u in zip(nodes,nodes[1:]))
    return 2*EG/s*((s-1).log()+extra)

def pattern_count():
    bounds = [1] + [0]*5799
    for w in range(81,1201):
        for j in range(w,5800):
            bounds[j] += bounds[j-w]
    return sum(bounds)

Q = 1 << 45
W_DEN = 1 << 20
LAST = 18
MAX_I64 = int(np.iinfo(np.int64).max)
V_FACTOR = F(25007, 25000)  # 1 + 0.00028


def weight_units(b):
    # JSTW Lemma 3.8, log(1+1/b) <= 1/b, log(box lower end) >= 2 b.
    return math.ceil(W_DEN * F(8 * b * b + 5, 8 * b**3))


def shell_units(sigma, upper):
    cut = math.ceil(10000 * sigma)
    states = np.zeros((LAST + 1, cut), dtype=np.int64)
    states[0, 0] = Q
    accumulated = 0
    for b in range(1199, 79, -1):
        wb = weight_units(b)
        at_box = 0
        for k in range(LAST):
            constrained = ((k + 1) % 2 == 1) == upper
            # S+3b < 10000 sigma at a constrained index.
            limit = cut - (3 if constrained else 1) * b
            first = k * b
            if limit <= first:
                continue
            # k ascending includes arbitrary multiplicity in the current bin.
            source = states[k, first:limit]
            largest = int(source.max())
            if largest == 0:
                continue
            assert largest * wb + W_DEN - 1 <= MAX_I64
            delta = (source * wb + (W_DEN - 1)) // W_DEN
            if constrained:
                start = max(0, cut - k - 3 * (b + 1) - first)
                shell_part = delta[start:]
                assert len(shell_part) * int(delta.max()) <= MAX_I64
                at_box += int(shell_part.sum())
            target = states[k + 1, first + b:limit + b]
            assert int(target.max()) + int(delta.max()) <= MAX_I64
            target += delta
        accumulated += math.ceil(at_box * V_FACTOR * 1200 / b)
    # Distinct primes in decreasing order provide 1/r! for the true tail.
    assert sum(weight_units(b) for b in range(80, 1200)) <= 3 * W_DEN
    tail = (15 * V_FACTOR * F(3**(LAST + 1), math.factorial(LAST + 1))
            / (1 - F(3, LAST + 2)))
    return accumulated, math.ceil(Q * tail)

GRID = 2048
SCALE = 2**180
NUM, DEN = 100027, 100000
DEPTH = 64


def ceiling(a, b):
    return (a+b-1)//b


def boundary_one():
    vals = [0]*(3*GRID+1)
    for j in range(GRID, 3*GRID):
        vals[j] = ceiling(SCALE*(3*NUM*GRID-DEN*j), DEN*j)
    return vals


def next_boundary(prev, n):
    # At j/GRID the integrand starts at (j-GRID)/GRID.
    # prev[-1]=0 permits including the support endpoint in the upper sum.
    assert prev[-1] == 0
    vals = [0]*((n+2)*GRID+1)
    running = 0
    first = (2 if n%2 == 0 else 3)*GRID
    for j in range(len(vals)-1, first-1, -1):
        now = prev[j-GRID]
        running += now
        vals[j] = ceiling((NUM-DEN)*now*j + NUM*running, DEN*j)
    if n%2:
        base = vals[3*GRID]
        for j in range(GRID, 3*GRID):
            vals[j] = ceiling(3*GRID*NUM*base, DEN*j)
    return vals

def check_envelope():
    positions = {(qr is None,sig/min(ALPHA,sig)) for qr,sig,_ in parameters()}
    e = arb(1).exp()
    K = arb(NUM)/DEN
    direct = (K-1)*4*e/3 + K*(1-1/(18*e))
    clipped = 3*K*(K-1) + K*K*(1-1/(9*e))
    assert e/3 < 1-1/(18*e) and direct < arb('.99') and clipped < arb('.99')
    sums = dict.fromkeys(positions,0)
    layer = boundary_one()
    for n in range(1,DEPTH+1):
        if n>1:
            layer = next_boundary(layer,n)
        for low,s in sums:
            j = math.floor(s*GRID)
            if low == (n%2==0) and j < len(layer):
                sums[low,s] += layer[j]
    norm = arb(0)
    for i in range(2,DEPTH+2):
        norm = norm.max(arb(layer[i*GRID])/(SCALE*hB(arb(i+1))))
    slack = arb(1)
    for (low,s),amount in sums.items():
        s = ball(s)
        bound = arb(amount)/SCALE + 99*norm*hB(s)
        penalty = EPS*(C2 if low else C1)*arb(2).exp()*hB(s)
        diff = 1-bound-lower_sieve(s)+penalty if low else F_up(s)+penalty-1-bound
        slack = slack.min(diff)
    assert len(positions)==18 and slack>arb('.00138315')
    print('envelope slack',slack)

def odd_primes(limit):
    composite = bytearray(limit)
    for prime in range(3, isqrt(limit - 1) + 1, 2):
        if not composite[prime]:
            for multiple in range(prime * prime, limit, 2 * prime):
                composite[multiple] = 1
    return [n for n in range(3, limit, 2) if not composite[n]]

def check_record():
    primes = odd_primes(463182)
    assert len(primes)==38684 and primes[-1]==463181
    running, peak = arb(1), arb(0)
    for p in primes[:-1]:
        value = running * arb(p).log()
        if value > peak:
            peak, maximizer = value, p
        else:
            assert value < peak
        running *= arb(p-1)/p
    gap = running*arb(primes[-1]).log()-peak
    assert maximizer==302831 and arb('9.89544699e-7')<gap<arb('9.89544701e-7')
    print('tag record gap',gap)

LIMIT, ORDER = 350000, 20
def choose_primes():
    # P_j = product_{k<=j} r_k/(r_k-1), M_j=max_{i<=j} log(r_i)/P_{i-1}.
    # An accepted candidate must satisfy P_j M_j / log(r_j) < K.
    product, max_start, worst = arb(1), arb(0), arb(0)
    bound = arb(100027) / 100000
    exceptions = []
    for p in odd_primes(LIMIT):
        lp = arb(p).log()
        candidate = product * p / (p - 1)
        new_max = max_start.max(lp / product)
        ratio = new_max * candidate / lp
        if ratio < bound:
            max_start, product = new_max, candidate
            worst = worst.max(ratio)
        else:
            assert ratio > bound
            exceptions.append(p)
    assert worst < bound
    print("maximum retained worst-case ratio:", worst.str(22))
    return exceptions


def moments(values):
    # Newton identities, independent of coefficient multiplication by reverse degree.
    powers = [arb(0) for _ in range(ORDER + 1)]
    for value in values:
        current = value
        for k in range(1, ORDER + 1):
            powers[k] += current
            current *= value
    symmetric = [arb(1)]
    for index in range(1, ORDER + 1):
        e = sum((-1)**(k-1) * symmetric[index-k] * powers[k]
                for k in range(1, index + 1)) / index
        assert e > 0
        symmetric.append(e)
    return symmetric

def W_terms(th, kap):
    kap = arb(kap)
    if th == 0:
        return [((1 + LOG2) / PI + 1, arb(0), 0), (kap / PI, arb(0), 1)]
    if th == 0.25:
        return [((4 / PI + 1) * arb(2) ** arb("0.25"), kap / 4, 0)]
    if th == -0.25:
        return [(5 / PI + arb(4) / 3, arb(0), 0)]
    if th == -0.5:
        return [(3 / PI + 1, arb(0), 0)]


def box_terms(ru, rv, kap, L0, form):
    ru, rv, kapa = arb(ru), arb(rv), arb(kap)
    out = [(ru * rv / 2, 1, 1, -kapa, 0)]
    for (c, e, k) in W_terms(0, kap):
        out.append((c * ru * rv.sqrt(), 1, arb("0.5"), e, k))
    g1 = 3 / PI * (1 + kapa) + (3 / PI * arb("4.2") + 4) / L0   # log(64 x^{1+kappa}+2) <= (1+kappa)L + 4.2 (U0,V0 >= 1/2)
    for (c, e, k) in W_terms(0, kap):
        out.append((c * (ru * g1).sqrt() * rv, arb("0.5"), 1, e, k + 0.5))
    if form == 'a':
        for (c, e, k) in W_terms(-0.5, kap):
            out.append((c * (2 / PI).sqrt() * (ru * rv) ** arb("1.5"), arb("1.5"), arb("1.5"), e - arb("0.5"), k + 0.5))
    else:
        for (c, e, k) in W_terms(-0.25, kap):
            out.append((c * (2 * KER * arb(2).sqrt()).sqrt() * (ru * rv) ** arb("1.25"),
                        arb("1.25"), arb("1.25"), e - arb("0.25"), k))
    for (c, e, k) in W_terms(0.25, kap):
        out.append((c * (2 * arb(2).sqrt() * KER * 4 / 15).sqrt() * ru ** arb("1.25") * rv ** arb("1.75")
                    * arb("1.000001"), arb("0.25"), arb("0.75"), e + arb("0.25"), k))
    # At kappa=0 one linear term is exactly zero; never drop an ambiguous ball.
    assert all(c == 0 or c > 0 for c, pu, pv, e, k in out)
    return [(2 * c, pu, pv, e, k) for (c, pu, pv, e, k) in out if c > 0]


OPT_TRI = {'v=m': ((1, 0, 1), (0, 1, 0), 4, 2), 'v=n': ((1, 1, 0), (0, 0, 1), 4, 2),
           'v=qm': ((0, 0, 1), (1, 1, 0), 2, 4), 'v=qn': ((0, 1, 0), (1, 0, 1), 2, 4)}
OPT_BI = {'v=m': ((0, 0, 1), (0, 1, 0), 2, 2), 'v=n': ((0, 1, 0), (0, 0, 1), 2, 2)}


def monos(tri, name, kap, form, L0):
    if name == 'triv':
        return [(arb(8), 1, 1, 1, arb(0), 0)] if tri else [(arb(4), 0, 1, 1, arb(0), 0)]
    (uq, um, un), (vq, vm, vn), ru, rv = (OPT_TRI if tri else OPT_BI)[name]
    return [(c, pu * uq + pv * vq, pu * um + pv * vm, pu * un + pv * vn, e, k)
            for (c, pu, pv, e, k) in box_terms(ru, rv, kap, L0, form)]


def geo(p, lo_, hi_, L0):
    """Bound for a ratio-2 progression, including a closed last cell; returns (C, e, k),
    choosing (at L0) the smaller of the geometric form and the count*max form."""
    p = arb(p)
    cnt = [((arb(hi_) - arb(lo_)) / LOG2, 1), (arb(1), 0)]
    if p > 0:
        e = p * arb(hi_)
        g = [(1 / (1 - arb(2) ** (-p)), e, 0)]
    elif p < 0:
        e = p * arb(lo_)
        g = [(1 / (1 - arb(2) ** p), e, 0)]
    else:
        return [(c, arb(0), k) for (c, k) in cnt]
    c_ = [(c, e, k) for (c, k) in cnt]
    val = lambda T: sum((C * arb(L0) ** k for (C, ee, k) in T), arb(0))
    return g if val(g).mid() < val(c_).mid() else c_      # both forms are valid upper bounds

def exact_grid(lo,hi):
    count = max(1,math.ceil(200*(hi-lo)))
    ends = [ball(lo+(hi-lo)*i/count) for i in range(count+1)]
    return list(zip(ends,ends[1:]))

@lru_cache(None)
def options(tri):
    names = OPT_TRI if tri else OPT_BI
    choices = [('triv',None,None)]
    for name in names:
        for i in range(16):
            for form in ('a','b'):
                choices.append((name,format(i*8,'03d'),form))
    result = []
    for name,digits,form in choices:
        kap = '0.'+digits if digits is not None else None
        terms = monos(tri,name,kap,form,L0)
        result.append((terms, [tuple(map(float,row)) for row in terms]))
    return result

def propose(cells,opts,tri):
    # Choose a legal witness. Floating values never enter the certificate.
    dims = [0,1,2] if tri else [1,2]
    ends = {i:np.array([[float(c[i][0]),float(c[i][1])] for c in cells]).T for i in dims}
    best = np.full(len(cells),np.inf)
    witness = np.zeros(len(cells),dtype=int)
    for index,(_,terms) in enumerate(opts):
        costs = []
        for c,pq,pm,pn,e,k in terms:
            v = math.log(c)+e*BASE+k*math.log(BASE)
            for i in dims:
                p = (pq,pm,pn)[i]
                a,b = ends[i]
                count = np.log1p((b-a)*BASE/math.log(2))
                if p:
                    factor = -math.log1p(-2**(-abs(p)))
                    v = v + p*(b if p>0 else a)*BASE+np.minimum(count,factor)
                else:
                    v = v+count
            costs.append(v)
        total = np.logaddexp.reduce(np.array(costs),axis=0)
        use = total<best
        witness[use] = index
        best = np.minimum(best,total)
    return witness

def local_costs():
    excluded = choose_primes()
    assert len(excluded)==808 and max(excluded)==96017
    delta = moments([1/arb(p) for p in excluded])[ORDER]
    density, full = arb(1), arb(0)
    for p in excluded:
        density *= arb(p-1)/p
        full += (1+arb(p).sqrt()).log()
    factors = {i:sum(moments([arb(p)**(arb(i)/4) for p in excluded]))
               for i in (0,1,2,-1)}
    return delta,density,full,factors

def expanded(terms,cell,tri):
    for coeff,pq,pm,pn,exponent,degree in terms:
        powers = pm+pn
        if powers == 3:
            category = 2
        elif powers == arb('2.5'):
            category = 1
        elif powers == 1:
            category = -1
        else:
            assert powers in (arb('1.5'),2)
            category = 0
        pieces = [(coeff,exponent,degree)]
        dims = zip((pq,pm,pn),cell) if tri else zip((pm,pn),cell[1:])
        for p,(a,b) in dims:
            factors = geo(p,a,b,L0)
            pieces = [(c*u,e+v,k+j) for c,e,k in pieces for u,v,j in factors]
        for c,e,k in pieces:
            yield c,e,k,category

def main():
    # The following identities bind the specialized shell and geometry budgets
    # to the parameter table. Changing a scale requires checking these inputs.
    assert BASE >= 20000 and BASE <= START <= END
    assert 10000*ALPHA == 1200 and 10000*ZETA == 80
    assert F(1,3) < BETA < F(1,2) and ALPHA < BETA
    assert (ball(ZETA)*L0).exp() > 463181
    assert (ball(LOW)*L0).exp() < HALF
    assert (1+2*(-L0/2).exp())**(arb(1)/4) < arb('1.000001')
    check_record()
    check_envelope()
    delta,density,full,factors = local_costs()
    pat = pattern_count()
    alpha,beta,zeta = map(ball,(ALPHA,BETA,ZETA))
    lam = 3-1/beta
    nc = 2/EG*(1-1/(2*(alpha*L0)**2))/alpha
    eFactor = 1+3*(-zeta*L0/2).exp()
    shell = {}
    lower,upper,rem,finite = [arb(0) for _ in range(4)]
    ncell = nterm = boxed = 0
    for qr,sig,mu in parameters():
        tri = qr is not None
        aj = min(ALPHA,sig)
        s = ball(sig/aj)
        assert aj*BASE >= 676 and sig < F(58,100)
        assert (not tri and sig>=2*ALPHA) or (tri and qr[1]+sig<F(575,1000))
        assert 0 <= mu <= sig and (not tri or qr[0]>=ALPHA)
        nu = sig-mu+(ZETA if mu else 0)
        cost,rank,eta = arb(1),0,arb(0)
        if mu:
            assert aj==ALPHA
            if (tri,sig) not in shell:
                shell[tri,sig] = sum(shell_units(sig,tri))
            eta = arb(shell[tri,sig])/Q
            rank = 4
            shortlog = (ball(mu)*L0).min(ball(nu)*L0+LOG2)
            cost = 8*pat*eFactor*(arb('1.5')+(LOG2+shortlog)/2)**4
            boxed += int(tri)
        if tri:
            a,b = map(ball,qr)
            weight = (b/a).log()-(b-a)/beta+5/(a*L0)**3*(1-a/beta)+arb('1e-100')
            rho = alpha/ball(aj)*(1+1/(2*(ball(aj)*L0)**2))/(1-1/(2*(alpha*L0)**2))
            upper += weight*rho*(F_up(s)+EPS*C1*arb(2).exp()*hB(s)+eta)
        else:
            lower = lam*(lower_sieve(s)-EPS*C2*arb(2).exp()*hB(s)-eta)
            cost *= lam
        cells = list(product(exact_grid(*qr) if tri else [(None,None)],
                             exact_grid(LOW,mu),exact_grid(LOW,nu)))
        opts = options(tri)
        choices = propose(cells,opts,tri)
        ncell += len(cells)
        for cell,index in zip(cells,choices):
            for c,e,k,i in expanded(opts[index][0],cell,tri):
                gap, power = HALF-e, k+1+rank
                assert c>0 and power>=1 and 861*gap>power
                value = c*cost*L0**(k+1)*(-gap*L0).exp()/nc
                rem += value
                finite += value*factors[i]*(arb(START)/L0)**power*(-gap*(START-L0)).exp()
                nterm += 1
    assert 2*(beta+1/L0)*(-L0/2).exp()<arb('1e-100')
    assert 2*beta*((beta-HALF)*L0).exp()<1
    small = arb(0)
    for c,e in [(4*lam,HALF-alpha),(2*lam,beta),(2,HALF-beta),(1,0)]:
        assert (HALF-e)*L0 >= 1
        small += c*L0*((e-HALF)*L0).exp()/nc
    margin = lower-upper-rem-small
    extra_up = delta/density
    extra_low = lam*(2*END*delta+comb(808,20)*START*(-arb(START)/2).exp())/nc
    extra = extra_up + extra_low
    drop = (END-L0)/861-(END/L0).log()
    tail = rem*(full-drop).exp()
    assert upper<1 and lower>0 and len(shell)==10 and boxed==34
    assert ncell==40631 and nterm==216455
    assert delta<arb('1.678444e-16') and density>arb('.13146648')
    assert extra_up<arb('1.277e-15') and extra_low<arb('9.866e-11')
    assert full<arb('3189.803') and drop>arb('3456.081')
    assert lower>arb('.9108682202681082') and upper<arb('.9039241508023624')
    assert rem<arb('.000003120856354') and small<arb('7.505e-171')
    assert margin>arb('.00694094') and finite<arb('2.056e-12') and tail<arb('7.092e-122')
    assert lower-upper-finite-extra-small>arb('.00694406')
    assert lower-upper-tail-small>arb('.00694406') and drop>full
    print('patterns, cells, terms',pat,ncell,nterm)
    print('shell units',sorted(shell.items()))
    print('lower, upper, remainder, squares/end',lower,upper,rem,small)
    print('hybrid',margin)
    print('deterministic extra upper/lower, finite/tail remainder',extra_up,extra_low,finite,tail)
    print('finite deterministic',lower-upper-finite-extra-small)
    print('infinite deterministic',lower-upper-tail-small)

if __name__ == '__main__':
    main()
```

</details>
