# R4 文献原文与 Vaaler 引理核对

## 1. 结论

- 取得 Nathanson 原书。Theorem 9.3 的 $\beta=2$ 权与 T4 按 BJS 重构的支撑一致，上界查奇位、下界查偶位，立方条件用严格小于。
- 取得 Graham–Kolesnik 附录首页的原书式 (A.1)，逐点误差核与交接一致。Vaaler 目标页和 A.6 原页仍缺，Spiegelhofer 的 Lemma 12 明引 A.6 并给出全部所需常数。
- [独立证明](VAALER_PROOF.md) 给出全部 $K\ge1$ 的显式系数、Beurling 构造和逐点误差。整数处按交接约定取 $-1/2$，误差恰为 $1/2$。引理 B 的 Vaaler 部分可直接使用交接常数。
- Chen 1975 正文仍未取得。Iwaniec–Laborde 的转述确认长度 $x^{1/2}$ 和充分大 $x$ 的 $P_2$ 存在结论，足以推出交接的平方窗口命题。原文的计数下界和阈值未核实。

## 2. 依据

### 2.1 Vaaler 1985

**取得情况。** AMS 的标准、无 `www` 及旧路径均返回 HTTP 403。Project Euclid 的全文页、PDF 和下载入口返回访问验证。Google Books 的原刊卷册定位到 p. 183，未显示 p. 210。ResearchGate 只有索取入口，SciSpace 提供了开头的 OCR 片段。目标页 Theorem 6（T4 定位 p. 192）、Theorem 18，尤其 (7.14)（T4 定位 p. 210），仍属转引定位。[AMS DOI](https://doi.org/10.1090/S0273-0979-1985-15349-2) · [Project Euclid 原刊](https://projecteuclid.org/journals/bulletin-of-the-american-mathematical-society-new-series/volume-12/issue-2/Some-extremal-functions-in-Fourier-analysis/bams/1183552525.full) · [Google Books 卷册](https://books.google.com/books?id=WQUrAQAAMAAJ) · [ResearchGate](https://www.researchgate.net/publication/38390586_Some_extremal_functions_in_Fourier_analysis) · [SciSpace](https://scispace.com/papers/some-extremal-functions-in-fourier-analysis-1fijhvmlkp)

**所需精确陈述。** 记 $N=K+1$，$e(t)=e^{2\pi it}$，$\mathcal F_K(t)=\sum_{|k|\le K}(1-|k|/N)e(kt)$。对所有整数 $K\ge1$ 与实数 $t$，取

$$
W(s)=\pi s(1-s)\cot(\pi s)+s,\qquad
a_k=-\frac{W(|k|/N)}{2\pi i k}\quad (1\le |k|\le K).
$$

则 $0\le W(s)\le1$（$0<s<1$），从而 $|a_k|\le1/(2\pi|k|)$，且

$$
\left|t-\lfloor t\rfloor-\frac12-\sum_{1\le|k|\le K}a_ke(kt)\right|
\le \frac{\mathcal F_K(t)}{2K+2}.
$$

Mousavi 的 Lemma 2.1 证明逐项定位了 Vaaler 的系数、核、$K\ge2$ 的应用和整数点转换。按其转述，Vaaler 原文的归一化锯齿在整数处取零。本任务选 (a)。[独立证明](VAALER_PROOF.md) 从有限三角插值求出 cot 系数，以零点计数证明整个周期上的上下夹逼，并证明该多项式等于 Beurling 修正项的周期化。整数处 $a_{-k}=-a_k$，多项式取零，$\mathcal F_K(t)=K+1$。因此交接取 $-1/2$ 时误差恰为右边的 $1/2$。[Mousavi，Lemma 2.1 证明](https://arxiv.org/html/2609.01847v1#S2.Thmlem1) · [本地作者稿](lit/Vaaler-arXiv-2609.01847v1.pdf#page=5)

**与交接 §3.4、§4 的常数比较。** 对单个锯齿和，设 $X=x$ 或 $x+h$，对同一盒内任意 $|a_u|,|b_v|\le1$ 定义 $B_k(X)$ 为引理 B 的指数和界，要求它可用于相位 $\pm kX/(uv)$ 及所有这些系数。负频可将系数共轭后取整体共轭，因而可用相同的 $B_k(X)$。

1. 核的常数项为 $1/(2K+2)$。乘以 $|a_u||b_v|$ 后贡献至多 $n_un_v/(2K+2)$，可放宽成方括号中的 $n_un_v/(2K)$。对 $E$ 的两项各用一次，得到括号外的 $2$。
2. $P$ 的两条频率 $\pm k$ 合计权至多 $1/(\pi k)$。误差核乘非负系数 $|a_u||b_v|$ 后，从两条频率再得 $(1-k/(K+1))/(K+1)\le1/(K+1)$。所以正频求和时总权至多 $1/(\pi k)+1/(K+1)$，乘在 $B_k(X)$ 上。
3. 对应 $B_k(X)$ 的 $k^0,k^{-1/2},k^{1/4}$ 项，前项权求和分别给出 $W_0,W_{-1/2},W_{1/4}$，与交接逐项一致。对交接的 $W_{-1/4}$ 也使用同一个权。记 $w(k)=1/(\pi k)+1/(K+1)$，由递减幂的积分比较，四个和满足

   $$
   \begin{aligned}
   \sum_{k\le K}w(k)&\le (1+\log K)/\pi+1,\\
   \sum_{k\le K}w(k)k^{-1/2}&\le 3/\pi+1,\\
   \sum_{k\le K}w(k)k^{1/4}&\le (4/\pi+1)K^{1/4},\\
   \sum_{k\le K}w(k)k^{-1/4}&\le 5/\pi+4/3.
   \end{aligned}
   $$

   最后一行的核项用 $\sum_{k\le K} k^{-1/4}\le (4/3)K^{3/4}$。对交接取值 $x^\kappa\ge1$，有 $K=\lceil x^\kappa\rceil\le2x^\kappa$，即得到交接的 $W_0,W_{1/4}$ 放宽式。

因此本节核对覆盖引理 B 中截断项、外侧因子和所有频率权。$L_g,2T_1,2T_2$ 的数值常数来自后续的指数和估计，本次结论仅涉及 Vaaler 输入。

### 2.2 Graham–Kolesnik，Theorem A.6

**取得情况。** Cambridge Core 的 Appendix 公开页列出 pp. 111–116，正文需访问权限。取得出版社的附录首页图像。该页底部 (A.1) 对每个正整数 $N$ 给出交接原样的 Fejér 误差界 $\mathcal F_N/(2N+2)$，并归于 Vaaler 的 Beurling 构造。书首样章的 §1.1 采用 $\psi(w)=w-\lfloor w\rfloor-1/2$。附录首页、PagePlace 样张和 Google Books 均未提供 A.6 定理页。已取得 Spiegelhofer 的开放原刊论文，其 §4.2 明引 Graham–Kolesnik [10, Theorem A.6]。[Cambridge Appendix](https://www.cambridge.org/core/books/abs/van-der-corputs-method-of-exponential-sums/appendix/22BA621A84A47F2A030EBF1A8424B5FF) · [本地附录 p. 111](lit/Graham-Kolesnik-appendix-first-page.jpg) · [本地 §1.1](lit/Graham-Kolesnik-sample.pdf) · [PagePlace 样张](https://api.pageplace.de/preview/DT0400.9780511892295_A23680355/preview-9780511892295_A23680355.pdf) · [Google Books](https://books.google.com/books?id=or38rcluSN4C) · [Spiegelhofer 原刊](https://www.impan.pl/shop/en/publication/transaction/download/product/81902) · [本地 PDF，印刷 p. 222](lit/Spiegelhofer-2014.pdf#page=22)

**精确转述。** Spiegelhofer Lemma 12、(45) 对任意正整数 $H$，取实数 $a_H(h)\in[0,1]$（$1\le|h|\le H$），用 $-a_H(h)/(2\pi i h)$ 作 $\psi_H$ 的 Fourier 系数。对所有实数 $t$，$\left|\{t\}-1/2-\psi_H(t)\right|\le\mathcal F_H(t)/(2(H+1))$。令 $H=K$ 即和交接 §3.4 完全一致，含整数点取值及 $K=1$。这是明确标引 A.6 的转述，A.6 的原文表述和具体页码仍未核实。

### 2.3 Chen Jingrun 1975

**取得情况。** SciEngine 期刊入口返回空应用壳，DOI 下载接口返回 JSON `No Fund Article`，浏览端无法读出正文，CDN 下载地址未取得文件。Internet Archive 的先前卷册标识返回 404，元数据接口返回空对象。中科院书目确认中文版本《中国科学》1976(1), 7–20。又定位到超星的《陈景润文集》目录和 KIT 的 1975 年合订本馆藏，均未取得论文页。SciSpace 有带 OCR 缺损的摘要。[SciEngine](https://www.sciengine.com/Math%20A0/doi/10.1360/ya1975-18-5-611) · [Internet Archive 卷册入口](https://archive.org/details/scientiasinica18peki) · [中科院书目](https://amss.cas.cn/ryszl/cjr/lwzz/) · [超星文集目录](https://club.chaoxing.com/ebook/list_1577_publishedDate_page_18.html?vip=false) · [KIT 馆藏](https://katalog.bibliothek.kit.edu/bib/105118) · [SciSpace 摘要](https://scispace.com/papers/on-the-distribution-of-almost-primes-in-an-interval-3cmpucc2wv)

**精确到转述的结论。** Iwaniec–Laborde（1981），p. 37 式 (1)–(2) 及引文 [2]，给出 $\exists x_0$ 使每个充分大的 $x$ 的 $(x-\sqrt x,x]$ 含一个 $P_2$。他们把 $P_r$ 定义为素因子个数至多 $r$ 的数，并在紧接着陈述同一 $P_2$ 问题时写成素数或两个素数的乘积，即按重数计的 $\Omega\le2$。Iwaniec 的 ICM 1978 报告 p. 361 Theorem 2 转述为充分大的 $x$ 的 $(x,x+\sqrt x)$ 含 $P_2$。潘承洞、王元（1996），p. 228 式 (6) 转述为对 $x>x_0$，$[x,x+\sqrt x]$ 含 $P_2$。它们共同支持 $1/2$ 指数及某个阈值之后的存在结论。原刊的端点、重数原话和 $x_0$ 的有效性待见正文。SciSpace 的 OCR 摘要另外写有至少两个整数，但区间公式残缺，暂无可靠原页佐证该计数下界。[Iwaniec–Laborde，pp. 37–38](https://aif.centre-mersenne.org/item/10.5802/aif.848.pdf) · [本地 PDF](lit/Chen-Iwaniec-Laborde-1981.pdf#page=2) · [Iwaniec，ICM 报告，p. 361](https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM1978.1/ICM1978.1.ocr.pdf#page=361) · [潘承洞、王元，p. 228](https://actamath.cjoe.ac.cn/Jwk_sxxb_en/EN/article/downloadArticleFile.do?attachType=PDF&id=5053)

**与交接一致。** 取 $x=n^2+2n$。因 $\sqrt{n^2+2n}<2n$（$n\ge1$），$(x-\sqrt x,x]\subset(n^2,n^2+2n]\subset(n^2,(n+1)^2)$。故 1981 年转述已经推出交接所说的充分大 $n$ 存在 $\Omega\le2$，甚至可用交接选定的短窗。转述所列 $x_0$ 没有给出数值，不能据此引用 Chen 的显式 $n_0$。

### 2.4 Nathanson，Theorem 9.3

**取得情况。** Springer 的全文接口指向订阅页面，公开预览为 pp. 231–232。Google Books 和 cjhb 索引未给出可核对的目标页，后者直接下载返回 404。karbust 镜像取得全书，已查看印刷 pp. 238–239（PDF 第 246–247 页）以及 Lemma 9.3 的 p. 242（PDF 第 250 页）。[Springer 章](https://link.springer.com/chapter/10.1007/978-1-4757-3845-2_9) · [镜像来源](https://ebooks.karbust.me/Mathematics/) · [本地原书，Theorem 9.3](lit/Nathanson-karbust.pdf#page=246) · [本地原书，Lemma 9.3](lit/Nathanson-karbust.pdf#page=250)

**原书定义与 T4 重构的比较。** 在本任务范围 $2\le z\le D$，书中以 $P(D)=\prod_{p\in\mathbb P,\ p<D}p$ 定义权。两符号的 $\lambda^\pm(1)=1$。对 $d=p_1\cdots p_r\mid P(D)$，按 $p_1>\cdots>p_r$ 排序。若每个相应奇偶位置 $1\le i\le r$ 满足

$$
p_i<\left(\frac{D}{p_1\cdots p_i}\right)^{1/\beta}
\quad\Longleftrightarrow\quad p_1\cdots p_{i-1}p_i^{1+\beta}<D,
$$

则取 $\lambda^\pm(d)=\mu(d)$，其余系数为零。上界 $+$ 查奇位，下界 $-$ 查偶位。其点态含义为
$\sum_{d\mid a}\lambda^-(d)\le 1_{(a,P(D))=1}\le\sum_{d\mid a}\lambda^+(d)$。
将筛素数限制到 $p<z$，即在 $d\mid P(z)$ 上用这两个权。取 $\beta=2$ 就是 T4 的立方支撑。严格不等号可用 $D=8,p_1=2$ 核对。该素数上界权为零，下界权为 $-1$。书上印成 $D>0$ 且声称所有支撑 $d<D$，但集合明含 $1$，故 $D=1,d=1$ 即为该字面范围的反例。BJS 的使用范围 $D\ge z\ge2$ 排除了这一端点。

**BJS 内部的确认。** BJS (28) 对 $T_i(D,z)$ 取 $y_i=(D/(p_1\cdots p_i))^{1/2}$。此前同奇偶位置均通过 $p_j<y_j$，第 $i$ 位以 $p_i\ge y_i$ 失败。Prop. 13 将奇、偶失败分别计成 $G^+=V+\sum_{i\ {\rm odd}}T_i$ 与 $G^-=V-\sum_{i\ {\rm even}}T_i$，和 Nathanson **Lemma** 9.3 的 (9.10)–(9.11) 一致。可直接用以下展开复核这一步。对每个 $d\mid P(z)$ 按素数递减编码，所有被去掉的 $d$ 各有唯一的首个失败前缀 $p_1\cdots p_i$。该前缀的所有后缀由 $P(p_i)$ 的因子跑遍。将完整容斥中这些系数相加，对每个前缀得到 $(-1)^i g(p_1\cdots p_i)V(p_i)$。把这种前缀及后缀从完整容斥删去，也就得到 Prop. 13 的两个带符号边界式。取 $g(p)=1_{p\mid a}$ 作同一有限展开，即得上述逐点夹逼在 $P(z)$ 上的版本。因此即使没有原书，也能用 BJS (28) 和这段有限展开核对支撑、逐点夹逼与主项身份。复核 BJS 全部常数是更大的任务。[BJS v6，(28) 与 Prop. 13](https://arxiv.org/pdf/2207.09452v6#page=10)

**例外素数。** BJS Theorem 6 的 $\mathbb Q$ 固定时，在 $\mathbb P\setminus\mathbb Q$ 使用上面的普通权。逐点乘 $1_{(a,Q_z)=1}$，其中 $Q_z=\prod_{p\in\mathbb Q,p<z}p$。将该指标按 Möbius 展开，所得权为 $\widetilde\lambda^\pm(cb)=\mu(c)\lambda^\pm_*(b)$，其中 $c\mid Q_z,\ b\mid P(z)/Q_z$。分解唯一、系数模至多 1，且 $cb<Q_zD\le QD$（$Q=\prod_{p\in\mathbb Q}p$）。这支持交接 §3.1 的余项 $R$，但若允许 $\mathbb Q$ 变化，有效权的依赖须补列 $\mathbb Q$。最小素数的例子是 $D=z=3,\mathbb P=\{2\}$。普通上界权在 $2$ 处为零，取 $\mathbb Q=\{2\}$ 后该系数为 $-1$。交接的应用固定 $\mathbb Q=\{2\}$，同块共用权的推理适用。普通权支撑与上述构造均未推出良分解前提 W。[BJS v6，Theorem 6](https://arxiv.org/pdf/2207.09452v6#page=4) · [Nathanson，Theorem 9.7 的例外素数处理](lit/Nathanson-karbust.pdf#page=266)

### 2.5 复查与本地材料

在本任务目录运行以下命令。抓取状态、文件类型和响应片段记录在 [lit/download.log](lit/download.log)。PDF 页码同时给出印刷页和文件页，便于在下载件内定位。

```powershell
& D:\UGit\AI4S\.venv\Scripts\python.exe -X utf8 fetch_sources.py
pdftotext -f 246 -l 247 -layout -enc UTF-8 lit\Nathanson-karbust.pdf -
pdftotext -f 22 -l 22 -layout -enc UTF-8 lit\Spiegelhofer-2014.pdf -
pdftotext -f 2 -l 3 -layout -enc UTF-8 lit\Chen-Iwaniec-Laborde-1981.pdf -
```

关键输出为 Nathanson PDF 16,005,687 字节，含 Theorem 9.3 定义页。Cambridge 附录首页图像 104,983 字节，含 (A.1)。Spiegelhofer PDF 399,394 字节，含 §4.2 的 (45)。Iwaniec–Laborde PDF 885,266 字节，含式 (1) 的 $1/2$ 指数。已查看 Cambridge 原页图像，并用本地 PDF 渲染复核其余三处公式。下载日志标出了证书校验失败后重试的公开下载件，相关陈述另与网页版本核对。原书、样章和辅助文献均在 `lit/` 内，仅供本地核对。

## 3. 证据等级

| 项目 | 证据等级 |
|---|---|
| Vaaler 目标页 | **未核实**。目标公式和端点按独立证明成立，证据为 **严格**。 |
| Graham–Kolesnik A.6 | 已核原书首页的误差式 (A.1) 及 Spiegelhofer 明引 A.6 的完整转述。A.6 具体措辞与页码 **未核实**。 |
| Chen 1975 | 原文的定理号、端点、重数原话、计数下界和阈值有效性 **未核实**。$1/2$ 指数及充分大 $x$ 的 $P_2$ 存在有学术转述。由 1981 年转述导出平方窗口为 **严格**。 |
| Nathanson Theorem 9.3 | 原书定义及 Lemma 9.3 主项身份已对照。立方支撑与 BJS (28) 一致、用首个失败前缀复核的身份及例外素数权构造均为 **严格**。 |

## 4. 未完成与风险

- Vaaler、Graham–Kolesnik 和 Chen 的目标原页仍缺。Vaaler 和 Graham–Kolesnik 在引理 B 中仅需的输入已有同常数的独立证明。若要核对 Chen 原文是否给出两个整数、定理原话或可计算阈值，可从 KIT 合订本的 pp. 611–627 查起。
- 本任务覆盖锯齿截断和筛权支撑。交接阈值仍取决于前提 W 及其余估计和认证。
