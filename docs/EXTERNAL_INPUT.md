# L0b｜平方窗二殆素数定理的最小外部输入

**建议只给主定理一个显式假设：Vanlalngaia，*Explicit Mertens Sums*，推论 20 的最后一式。** 这是 *Integers* **17** (2017), A11，第 15 页的一条双侧不等式。一个误差界同时给出筛积、局部维数、Abel 台阶误差、整段及半盒素数计数。该式排除一个闭区间，本任务以整数筛和球算术补齐。没有引入 JSTW、BJS 筛定理、他人的素数间隔表、RH 或 GRH 假设。[原刊第 15 页](https://math.colgate.edu/~integers/r11/r11.pdf#page=15) · [定量重算](check_inputs.py) · [输出](check_inputs.log)

这里的 **1** 是保持 S9→S8→S7→S5 冻结证书常数、将重型素数分布定理留在库外时，已展示可行的最小非空集合。没有证明“零条不可能”。若将最后这一条也内证，外部假设数就是零。项目的 Greaves 检出权、标签树、余项估计及正余量证书仍是证明主体，目前没有人工同行评审或端到端 Lean 证明；把它们写成额外假设会改变这个答案。

## 1　逐段追踪到可执行入口

记 \(x=n^2,\ L=\log x,\ h=2n,\ D=x^\tau,\ \ell=\log D\)。预筛端 \(z=D^a\)、Buchstab 端 \(Z=D^b\)、各内树水平 \(Y\)、平方半径 \(R\) 和平方筛端 \(C\) 可以不同。固定符号如下，分别保留论文和程序的端点。

\[
 H_+(t)=\sum_{p\le t}1/p,\quad H_-(t)=\sum_{p<t}1/p,\quad
 E_\pm(t)=H_\pm(t)-\log\log t-M,\quad V(t)=\prod_{p<t}(1-1/p).
\]
\[
 F(t)=e^\gamma V(t)\log t,\qquad
 D(u,v)=F(u)/F(v)=\frac{\log u}{\log v}\prod_{u\le p<v}(1-1/p)^{-1}.
\]

下表的 A–D 对应第 2 节的四个数值接口。S9 单文件内嵌上游模块。默认入口只重放 S9 和前缀，完整射线另用 `--full-ray`。分段余量取自原证书及 V5–V9 核查，本任务独立重算的是各外引数值接口和需要的整数前缀。[冻结包及源码映射](../V9_review_S9_second/certificate_archive.tsv) · [实际调用审计](../V9_review_S9_second/CERTIFICATE_AUDIT.md)

| 区段及证书范围 | 推理中实际使用的位置 |
|---|---|
| **S5**，9 段，端点 \(468,469,472,479,495,515,565,625,950,\infty\) | `certificate_s5.py` 的 `s5_tags` / `s5_envelope` 用 C；`_rosser` 用 B；`prime_integral`、`gram`、`singleton`、双素数补账用 A。`_j_original_dc` 对联合 Selberg 常频支撑取倒数和与 D 的较小值。`joint_lcm`、`direct_rosser_detail`、`positive_b_bound` 对合资格素数轴用 A 导出的半盒密度。正部另可作 Buchstab 根扣回。冻结最小余量 \(>0.00012243111404\)。[单文件](../S5_greaves_end_to_end/certificate_s5.py) · [总合成](../S5_greaves_end_to_end/ASSEMBLY.md) · [轴与常数](../V5_review_greaves/BILINEAR_AUDIT.md) |
| **S7**，17 个闭段 \([339,468]\) | `extension_certificate.py` 导入 S5，逐外格重算正部和整条路径，`finite_fourier.py` 用 A、D 定价素数格及短轴，另用有限轮与平方质量。正式 17 段仍用 \(B_0=463181,\ K=1.00027\) 及 B、C。302831 是 130 试验的新标签起点。首段余量 \(>0.0000600829829966\)。[入口](../S7_close_to_130/extension_certificate.py) · [17 段域核对](../V6_review_S7/REPORT.md) · [有限频率](../S7_close_to_130/FOURIER_PROOF.md) |
| **S8**，54 个闭段覆盖 \([130,339]\)，含重叠 | `smooth_positive.py` 和 `smooth_general.py` 用 A 估标记端点和平方分母；对数细桶中的 \(\sum(\log p)/p\) 小端枚举，长端以上端 \(\log p\) 乘 A 的区间和。标签顶用 B、C，并用 B 的指数型下界提高正部。短商用可验证轮和有限平方；高段 `cert_build_window.py`、`cert_build_fourier.py` 的振荡候选复用 S7 的素数支撑界。正式首段 \(z_-\simeq94.88,\ Z_-\simeq499918\)，标签起点仍是 463181。全段最小余量 \(>0.00120339317916\)。[平滑主项](../S8_close_seam/SMOOTH_PROOF.md) · [高段](../S8_close_seam/CERT_S8.md) · [V7 实际参数](../V7_review_S8/REPORT.md) |
| **S9**，38 个闭段 \([75/4,130]\) | `s9_replay.py` 的 16 个 `small` 和 15 个 `finite` 段到 105，正下筛枚举所有实际奇素数，终端 \(v_*=1.123/V_o(Z)\)，取 \(K=1,\ Y\ge100\)。正项按有符号端点求和。7 个 `S8` 段从 105 到 130，用原标签、\(Y>10^5\)、B、C；其中 \(Z\) 上盖 854097，C 也可单用有限计算。负项各段仍有 A，包括 \(t<e^7\) 的锚点和受限分母。默认 38 段只用轮／平方负项，没有 B/B+ 振荡费或该支路的 \(\pi\) 界。最紧 \([46,50]\) 余量 \(>0.007018303334\)。[实际分派](../S9_below_130/s9_replay.py) · [全标签正项](../S9_below_130/tag9.py) · [平方与端点](../S9_below_130/audit9.md) |
| **有限部分**，只须 \(1\le n\le11789\) | \(2\log11789<75/4<2\log11790\)。S9 的 `prefix9.py` 对 \(n<4096\) 找开窗素数，随后 20 个倍增块现场筛两张有限素数表到 \(2^{32}\)，以整数验首尾和相邻差，得到 \(0<pq-n^2\le2n\)。另有更小的 Lean 接口：V8 给每个 \(n\le11789\) 一个偏移，本次逐一验严格两端和所有可能素除子，11789 个见证均为素数。表仅提供候选，删行、换合数、偏移落端点都会被拒绝。[S9 前缀原理](../S9_below_130/PREFIX9_PROOF.md) · [V8 偏移](../V8_review_S9/prefix_prime_offsets.tsv.gz) · [本次重放](check_inputs.py) |

### (iii) 退出主链的外部计算

旧 C1-A 用 Sorenson–Webster（*Research in Number Theory* 11, art. 4，2025）至 \(n=70500000000000\)（从 2 起）的两个半窗素数，以及 Oliveira e Silva–Herzog–Pardi（*Math. Comp.* 83，2014）右端素数 \(\le4\cdot10^{18}\) 时相邻差 \(\le1476\)，再用项目素数链至 \(2^{72}\)。C1-B 扩到 \(3.2\cdot10^{24}\) 时另需 PGS 扫描完备性。**S9 之后三者所需条数为零**。同理，无须导入 JSTW 的立方间计算、Campbell 小范围 \(P_2\)、Chen 的不显式起点、Dudek–Johnston 的 \(P_4\) 主定理或 RH 例外数。文献定理内部用于证明显式常数的数值工作，由所选论文整条结论承载。[C1 原出处和端点](../C1_finite_replay/REPORT.md) · [S9 独立复核](../V9_review_S9_second/REPORT.md)

## 2　(i) 素数分布估计的来源、精度和方向

**A．单端倒数和。** 证书对 \(u=\log t\ge7,11,23\) 依次可用 \(|E_-(t)|\le c/u^3\)，其中 \(c=2.5,1,0.21\)，重叠处取最小适用值。Vanlalngaia 推论 1 的三档按 \(t\ge2,1000,24284\) 为 \(4,2.3,1\)。推论 20 最后一式的 \(0.210\) 从 \(2\cdot10^6\) 开始，但排除 \([10^8,e^{22}]\)。原刊使用 \(p\le t\)，在适用域内部取左极限。转换门槛本身若是素数须另验，本文直接核接点。JSTW v2 Lemma 3.8 的单侧区间界（\(b>a>1000\)，误差 \(+5/\log^3 a\)）由 \(2(2.3)<5\) 得出。只引用该单侧结论不足以支持证书减去的正项。[Vanlalngaia，推论 1、20](https://math.colgate.edu/~integers/r11/r11.pdf) · [JSTW，Lemma 3.8](https://arxiv.org/pdf/2601.15564v2#page=11)

- 半开格 \([a,b)\) 的倒数和是 \(H_-(b)-H_-(a)\)，主项 \(\log(\log b/\log a)\)，绝对误差至多 \(2c/\log^3 a\)。用于 Selberg \(G(R,C)\) 中的递减扣款、\(1+\lambda_p\) 的分子、联合轴支撑等，三档为 \(5,2,0.42\)。对 \(\log C<7\) 不许沿用三档扣款；S9 对 \(R=C\) 可用全 Gram 有限前缀，采用 \(R>C\) 的解析扣款先验 \(\log C\ge7\)。[S5 核](../S5_greaves_end_to_end/certificate_s5.py) · [S9 域](../S9_below_130/audit9.md)
- 对台阶高度 \(h_j\)、边界 \(t_j\)，Abel 误差上界为 \(|h_0|\delta_0+|h_{\rm last}|\delta_{\rm end}+\sum_{j>0}|h_j-h_{j-1}|\delta_j\)，\(\delta_j\) 是**单端**费用。允许任意符号，正部下取、负部上取。对较小标记端，S8/S9 从 **60001** 的 \(H_-\) 和 \(1/11^3\) 参考误差出发，在每个素数前后检查与参考误差之差；两跳间 \(E\) 递减，向后取最大并接解析尾。S9 附带的百万点独立端点审计与正式分派是两个入口。[Abel 实现](../S5_greaves_end_to_end/ASSEMBLY.md) · [锚点代码](../S8_close_seam/smooth_general.py)
- 对素数半盒 \([U/2,U)\)，若 \(\log(U/2)\ge b_0>23\)，计数 \(\le U(1/(2b_0)+0.42/b_0^3)\)。把 \(t\) 对 \(dH(t)\) 作分部求和，主积分 \(\int_{U/2}^U dt/\log t\le U/(2b_0)\)，两端和积分的余差系数绝对值之和为 \(U+U/2+U/2=2U\)。右闭版用 \(H_+\)。这是局部界。V5 指出旧 S5 第 751 行以“未证 \(\le23\)”代替正面证明 \(>23\) 的通用谓词问题；冻结九段的相关值 \(>24.34\)。Lean 中保留正面域证明。[S2 半盒公式](../S2_bilinear_upgrade/PRIME.md) · [V5 域审计](../V5_review_greaves/REPORT.md)

**B．素数积。** \(F(t)\le1+1/(2\log^2t)\) 对 \(t>1\)，\(F(t)\ge1-1/(2\log^2t)\) 对 \(t\ge285\)。来源为 Rosser–Schoenfeld（RS），*Illinois Journal of Mathematics* **6**(1), 64–94 (1962)，Thm 7 (3.25)–(3.26)，原式是 \(p\le t\) 的严格不等式，JSTW Lemma 3.3 改为 \(p<t\) 的弱式；285 为合数。奇数格付 \(1/2\)，\(V_o(t)=2V(t)\) 对 \(t>2\)。S5 `_rosser` 按上下树的方向取上下号。S8/S9 原标签正部实际还用 \(F(t)\ge\exp(-\delta(t))\)，与旧下界取大。此增强来自 A 与 \(M\) 的恒等式。[RS 原刊第 70 页](../T4_literature_check/lit/Rosser-Schoenfeld-1962.pdf#page=7) · [S8 实现中的 improvement](../S8_close_seam/smooth_positive.py)

**C．局部积／所有子端点。** JSTW v2 Lemma 3.4 的证明范围为 \(3\le u\le v,\ v\ge10^5\)，结论 \(D(u,v)<1.00028\)。字面遗漏 \(u\le v\)；当 \(u>v\) 时空积不能提供该界。正式旧标签树所需的是 \(B_0=463181,\ v\ge B_0\) 的 **\(1.00027\)**。原证明在 \(350000\le v<4\cdot10^9\) 用 \(1+2/(\sqrt v\log v)\)；在 \(v\ge4\cdot10^9\) 用 DJ Appendix A, Proposition A.2 证明 Case 3 的 \(1.0001\)（\(u\le4\cdot10^9\)）或 \(1.00016\)（\(u>4\cdot10^9\)）。DJ 命题标题的 \(v\ge3024,\ 1.00197\) 不够。其 Lemma A.1 用 \(2\le x\le4\cdot10^9\) 的直接乘积扫描以及 \(x\ge e^{22}\) 的 Vanlalngaia Thm 5（\(\varepsilon=-1,\ 0.841/\log^3 x\)）。这些是原有论证的中间界，树递推只消费常数 \(K\)。JSTW 是预印本；Dudek–Johnston 已正式发表，*Journal of Number Theory* **278**, 726–745 (2026)，下述替换连 DJ 的扫描也可省去。附录编号依作者 v3。[JSTW 源码](../T4_literature_check/lit/JSTW-v2__main.tex) · [DJ 附录原文](../T4_literature_check/lit/Dudek-Johnston__main.tex) · [DJ 刊本](https://doi.org/10.1016/j.jnt.2025.05.009)

原出处在此处算的对象也可逐式对照。令 \(I_+(x)=\prod_{p\le x}(1-1/p)^{-1}\)。DJ Lemma A.1 式 (A.1) 是 \(e^\gamma\log x<I_+(x)<e^\gamma(\log x+2/\sqrt x)\)，\(2\le x\le4\cdot10^9\)；式 (A.2) 是
\[
 \frac1{1+.841/\log^3x}\ \le\ \frac{I_+(x)}{e^\gamma\log x}\ \le\ \frac1{1-.841/\log^3x},\qquad x\ge e^{22}.
\]
前者来自 DJ 自己的有限表，后者是 Vanlalngaia Thm 5 的乘积估计取倒数。JSTW 在 \(10^5\le v<350000\) 的第一段另报直接扫描。第 3 节重新证明实际使用的维数比，因而这些中间包络和原扫描不需要进入 Lean 的假设列表。[DJ 附录两式](../T4_literature_check/lit/Dudek-Johnston__main.tex)

低端标签的作用必须保留。令 \(c=\log B_0\,V_o(B_0)\)，枚举 \(3\le p<B_0\) 的 38683 个奇素数，逐个核 \((\log p)V_o(p)\le c\)。低段对数坐标上的势 \(W(t)=\min(1,c/t)\)，高段 \(W(t)=V_o(e^t)\)，在 \(\log B_0\) 接合。低低区 \(tW(t)\) 非减，高高区用 C，跨接口可把分子上盖为 \(c\)。故混合势对所有 \(0<s<t\) 有 \(W(s)/W(t)\le Kt/s\)。直接在真素数上对所有小子端点宣称 \(K=1.00027\) 是错的，例如 \([3,5)\) 的比值为 \(1.5\log3/\log5>1.02\)。全标签行则在实际顶端 \(c/V_o(Z)\) 收束，全程可取 \(K=1\)。[S1 递推](../S1_greaves_explicit/KERNELS.md) · [S9 顶端](../S9_below_130/PROOF.md)

**D．全域 \(\pi\) 上界。** RS Corollary 1 (3.6)，\(x>1,\ \pi(x)<1.25506 x/\log x\)，证书取 \(1.26=63/50\)。外格 \(q<x^{t_1}\) 的计数上界为 \(x^{t_1}\min(\log(t_1/t_0)+E,1.26/(t_1L_*))\)，用于常频及有限 Fourier 收费。它与 A 导出的半盒界约束不同的集合。无素数等差数列分布、无零点表直接接口。[RS 原刊第 69 页](../T4_literature_check/lit/Rosser-Schoenfeld-1962.pdf#page=6) · [S5 计数位置](../S5_greaves_end_to_end/LEDGER_S5.md) · [S7 计数位置](../S7_close_to_130/finite_fourier.py)

## 3　一个已发表输入怎样生成 A–D

### 原文对照记录

| 字段 | 本任务的记录 |
|---|---|
| 版本、书目信息 | R. Vanlalngaia，*Explicit Mertens Sums*，*Integers* **17** (2017), Article A11。收稿 2015-06-29，接受 2017-03-19，发表 2017-04-24。[卷目录](https://math.colgate.edu/~integers/vol17.html) · [刊本](../T4_literature_check/lit/Vanlalngaia-2017.pdf) |
| 原文定位 | 印刷 p. 15，Corollary 20，第 4 行显示公式。PDF SHA-256 为 `822cbc5f6b4bdfcca89f5d977d98da9a060354ed0772845feb6d2dbc3a662c59`。p. 2 式 (2) 定义 \(\lambda\)，pp. 9–10 给常数 \(B\) 的级数，p. 2 定义 \(\mathcal O^*\)。 |
| 逐字引句与公式转录 | “We have the following bounds in the indicated intervals:”　\(\displaystyle\lambda(x)=\log\log x+B+\mathcal O^*\!\left(\frac{0.210}{\log^3x}\right)\qquad(x\ge2\times10^6,\ x\notin[10^8,\exp(22)]).\) [原页](https://math.colgate.edu/~integers/r11/r11.pdf#page=15) |
| 数学对象 | \(\lambda(x)=\sum_{p\le x}1/p\)，含 2，自变量实数。\(B=M=\gamma+\sum_p[\log(1-1/p)+1/p]\)。\(\mathcal O^*(g)\) 表示绝对值 \(\le g\)。系数是有理数 \(21/100\)，指数立方作用于 \(\log x\)。 |
| 形式接口 | `Van20`。前提的两个端点都排除，内部使用 `primesLE ⌊x⌋₊`。下游的 `Hleft` 对整数素数另取左极限。[可编译草案](Inputs.lean) |
| 防错回归 | 在 \(x=2000000\) 作原式的非空抽查，在 \(p=2000003\) 检查跳幅 \(1/p\)。\([10^8,e^{22}]\) 的两个端点均由有限桥覆盖；在 \(e^{23}\) 处才能无条件启用证书的最高档。重录论文时保留文件散列、页、式、每个关系符、常数定义、变量类型及测试日志，以逐字段比较。 |

### 有限桥与无穷尾

取 \(T=2278383\)，\(S=3600000000>e^{22}\)。推荐方案实际上**只需使用原式的 \(x>S\) 部分**；把原文完整例外写进 Lean，避免无意扩大定理。下列步骤不假设 RS、DJ 或 Vanlalngaia 的任何其他一式。

1. 至 \(T\) 建埃氏筛，逐跳更新 \(H_\pm,V\) 及 \(\pi\)，并检查非素数门槛；另扫描至 \(T+10000\) 作真实域抽查。带常数 \(c\) 的两条比较曲线 \(\log\log x+M\pm c/\log^3 x\) 在这里均递增，因为 \(\log^3 x>3c\)（从 1000 起）。因此只需检查两种单侧极限和区间端点，便覆盖**所有实数**。1000、24284、2000000、\(T\) 起测得的有限边界最大 \(\log^3 x\,|E_\pm(x)|\) 分别小于 2.246530、0.999441、0.208743、0.199917。前两项分别优于所需 2.5、1。
2. 在 \(T\le x\le S\) 用分段埃氏筛，累计 \(\sum\lfloor 2^{58}/p\rfloor\)。有 \(j\) 个素数时，真实和介于定点和及加 \(j\) 个最低位之间。对每个短段取左端和减右端 \(\log\log\)、右端和减左端 \(\log\log\)，再乘右端 \(\log^3\)。靠近 \(0.2\) 的短段退到单素数跳点及两边界检查。得到全桥统一系数 **小于 0.199926**，并得到 \(\pi(S)=171827136\)。该系数的最后几位是包络，不声称是真实最大值。计算 \(M\) 用绝对收敛式 \(M=\gamma+\sum_{k\ge2}\mu(k)\log\zeta(k)/k\)，来自 \(s>1\) 的 Euler 乘积及 \(\sum_{k\mid j}\mu(k)=0\)（\(j>1\)）。保留到 60，余项 \(\le3/(61\cdot2^{60})\)，因为 \(\log\zeta(k)\le2^{-k}+\int_2^\infty t^{-k}dt\le3\cdot2^{-k}\)。可用普通正项级数或第 6 节的有理替代作 Lean 证书。[分块与整数溢出断言](check_inputs.py)
3. 对 \(x>S\) 用所选输入；\(x=S\) 是合数并已覆盖。由连续因子和左极限得到严格截点同界。因此 A 的所有档、60001 锚点、双端差和半盒计数均成立。后两档的启用检查为 \(e^{11}>24284,\ e^{23}>S\)，第一档 \(e^7>1000\)。\(x<e^7\) 的局部端点沿用原有限程序。这里只要 \(\log x\ge23\) 才须 \(0.21\)，桥内取较松 \(0.25\) 已足够。
4. 从常数的级数定义**精确**得
   \[
    \log F(x)=-E_-(x)+Q(x),\qquad
    Q(x)=\sum_{p\ge x}\sum_{j=2}^{\infty}\frac1{jp^j},
    \quad 0\le Q(x)\le\frac1{2(\lceil x\rceil-1)}\le\frac1{2(x-1)}.
   \]
   尾界用 \(1/j\le1/2\)，再对所有整数求 \(1/(2n(n-1))\) 的望远镜和。这同时给出 S8 的加强下界。要还原 B，在 \(x\ge T\) 可统一用 \(|E|\le0.82/\log^3x\)；记 \(u=\log x,\ b=0.82/u^3+1/[2(x-1)]\)。\(e^b\le1+2b\)（此处 \(b<1/2\)），\(e^{-b}\ge1-b\)，而 \(2u^2b<1/2\) 只需在 \(T\) 验，因为 \(u^2/(x-1)\) 随 \(x\ge T\) 递减。小端上界看每次跳前的积，下界从 285 起看每次跳后的积，另外验 285 和 \(T\)。两个非归一化比较函数 \((1\pm1/(2u^2))/u\) 在各自所需范围递减（下界处 \(u^2>3/2\)），故这给 B 的全部实数范围。
5. **维数的两个端点须联动。** 对 \(3\le u\le v\le T\)，保持此前全部跳前 \(F(p)\) 的最大值，除以当前跳后 \(F(p^+)\)，把各外端门槛也插作检查点；无跳时比值至多 1 或在段左端已检查。门槛 \(10^5,350000,463181\) 三档的上界分别小于 **1.000275856、1.000182561、1.000113026**。有限段 \(\sup_{3\le u\le T}F(u)<0.999980155<1\)。令 \(a=.25/\log^3 T,\ q=1/[2(T-1)]\)。对 \(u\le T<v\) 有 \(F(u)/F(v)\le e^a<1.000080\)；对 \(T\le u\le v\) 有 \(F(u)/F(v)\le e^{2a+q}<1.000160\)。两者与有限段合并即同时满足 JSTW 的 1.00028 和冻结树的 1.00027。在 \(v\ge4\cdot10^9\) 代入 \(v\) 端的 \(0.21/\log^3(4\cdot10^9)\)，分别得到 \(<1.000099346\)（小 \(u\)）和 \(<1.000038862\)（两端俱大）。原文中间的 \(v^{-1/2}\) 形状只用于推出 \(K\)，该形状未被当作新的推论。
6. **由倒数和还原 \(\pi\)。** \(R(t)=H_+(t)-\log\log t-M\)。对 \(x\ge T\)，分部求和的准确式为
   \[
    \pi(x)=\pi(T)+\int_T^x\frac{dt}{\log t}
            +xR(x)-TR(T)-\int_T^x R(t)\,dt .
   \]
   置 \(P(x)=1.25x/\log x,\ \epsilon(x)=.82/\log^3x\)。\(\pi(T)=168064\)，现场验证 \(\pi(T)+T\epsilon(T)<P(T)\)。\(u=\log x\ge\log T\) 时 \(1.25(1-1/u)>1+.82/u^2\)，故 \(P'(x)>1/\log x+\epsilon(x)\)。剩余的 \(x\epsilon(x)<.00506x/\log x\)，结论甚至达到原 RS 的 1.25506。有限段在素数跳后检查，最大 \(\pi(x)\log x/x<1.255058713\)；\(1<x<2\) 为零，\([2,e]\) 上可能的内部峰值 \(1/e\) 也足够。由此 D 不占额外输入。[全部数值断言](check_inputs.py) · [重算日志](check_inputs.log)

### 候选输入的定量比较

| 候选 | 能否维持冻结的全部数值接口 |
|---|---|
| **Vanlalngaia Cor. 20 最后一式** | **能，只取一条公式。** 上述实数域桥含整个排除区间。\(x\ge T\) 的最松总比 \(<1.000160\)，最高档的双端误差 \(0.42/\log^3x\)。小端精度逐跳检验。 |
| **同一推论第 3 和第 4 式** | 如果按“一个定理号”计，可大幅缩短有限桥。第 3 式给 \(x\ge50000\) 时单端 \(0.820/\log^3x\)。对 \(x\ge T\)，令 \(a=\max(.210/\log^3 T,.820/\log^3 10^8)\)，即使在例外段也有效。\(e^{2a+q}<1.000262632<1.00027\)，有限桥只需至 \(T\)；在 \(e^{23}\) 后单用第 4 式。此处确实调用两个显示公式，作为节省 Lean 有限重放的备选。 |
| **Dusart Thm 5.6** | **数值上能**。*Ramanujan J.* **45**(1), 227–251 (2018)，在线 2016；p. 243 原式是 “We have for \(x\ge 2\,278\,383\),” \(\sum_{p\le x}1/p=\ln\ln x+M+\mathcal O^*(0.2/\ln^3x)\)。有限桥只需至 \(T\)，两大端点 \(<1.000127733\)。对其原证明的文献问题见下；选 \(\theta\) 路线还能从期刊结论重新证明这条式子。[刊本](https://doi.org/10.1007/s11139-016-9839-4) · [核过的 PDF 第 17 页](Dusart2018.pdf#page=17) |
| **一条 Chebyshev \(\theta\) 界** | **能**。Dusart 同篇 Thm 4.2，表的 \(k=3,\eta_k=.5,\ x_k=767135587\) 一列，\(\lvert\vartheta(x)-x\rvert<.5x/\log^3x\) 对 \(x\ge x_k\)。Broadbent–Kadiri–Lumley–Ng–Wilk（BKLNW），*Math. Comp.* **90**(331), 2281–2315 (2021)，给这行独立证明，作者稿 Cor. 11.2 (3.39)。取该已获修复的单列即可。分部求和得最高档 \(<.197217/\log^3 x\)；独立筛到 \(x_k\) 的桥 \(<.199926/\log^3 x\)（从 \(T\) 起）。因此甚至恢复 **Dusart 5.6 自身**，不必假设一篇预印本的修正。此方案的 Lean 假设最短。[BKLNW 期刊](https://doi.org/10.1090/mcom/3643) · [作者稿公式和证明](https://arxiv.org/pdf/2002.11068#page=16) |
| **RS 1962，Thm 5–7 直接合用** | **按原误差逐项代入不足**。原刊 p. 70：Thm 5 的倒数和双边误差 \(1/(2\log^2x)\)，下界 \(x>1\)，上界 \(x\ge286\)。Thm 6 给 \(\sum_{p\le x}\log p/p\) 围绕 \(\log x+E\) 的误差 \(1/(2\log x)\)，下界 \(x>1\)，上界 \(x\ge319\)。Thm 7 如 B。在 \(\log x=23\) 时 Thm 5 的单端预算是所需的 **54.76 倍以上**，比值 \(u/(2\cdot.21)\) 随 \(u\) 增长，无论有限桥延多远都不能直接变成最高档。Thm 6 用权 \(1/\log t\) 分部求和只给 \(O(1/\log^2x)\)；Thm 7 取对数及补 \(Q\) 仍是二次幂误差。以 Thm 7 两端在 \(B_0\) 的独立包络取比也约为 1.0059。这里排除的是这些包络的直接归约，没有证明换权重、重跑全账或重新证明更强的 PNT 不可能。[RS 原刊公式页](../T4_literature_check/lit/Rosser-Schoenfeld-1962.pdf#page=7) |

对 \(\theta\) 备选，令 \(\Delta(t)=\vartheta(t)-t\)。对权 \(1/(t\log t)\) 的 Abel 求和并取无穷尾，得到 Dusart p. 243 的恒等式
\[
 E_+(x)=\frac{\Delta(x)}{x\log x}
  -\int_x^\infty\frac{\Delta(t)(1+\log t)}{t^2\log^2t}\,dt .
\]
常数可不借另一个素数分布定理识别：上述收敛积分先给 \(H_+(x)=\log\log x+C+o(1)\)。对 \(s\downarrow0\)，\(s\int_1^\infty H_+(t)t^{-1-s}dt=\sum_p p^{-1-s}\)；以 \(v=s\log t\) 换元，\(\int_0^\infty e^{-v}\log v\,dv=-\gamma\)，得到 \(-\log s+C-\gamma+o(1)\)。另一方面展开 \(\log\zeta(1+s)\)，用 \(1/s\le\zeta(1+s)\le1+1/s\) 的积分比较及素数高次幂的绝对收敛，即得 \(C=M\)。插入 \(\lvert\Delta(t)\rvert\le\eta t/\log^k t\) 后有
\[
 |E_+(x)|\le\frac{\eta}{u^k}\left(\frac1k+\frac{1+1/(k+1)}u\right),\quad u=\log x.
\]
\(k=3,\eta=1/2\) 给系数 \(1/6+5/(8u)\)，在 \(x_k\) 为 \(0.197216803\) 以下，其后递减。此处的 \(\theta\) 是对**素数一次**取对数的 Chebyshev 函数，把它换成 \(\psi\) 会多计素数幂。

**出处风险如何处理。** 本项目对文献的理解未经原作者确认。BKLNW 明确指出 Dusart 2018 经 Ramaré 的一项零密度常数有误，并给出 \(\theta\) 表的有效替代证明。2026 年 *Bounds for Mertens sums* 作者也专门指出它对 Dusart 的 Mertens 证明链的影响。首选只引用 Vanlalngaia 的 2017 年期刊公式；其证明所列 Dusart [8] 为 *Math. Comp.* **85** (2016)，并非这篇 *Ramanujan J.* 论文。对 Dusart 方案，上述期刊 \(\theta\) 界和实际运行的有限桥足以绕开这个问题。未重认证 Vanlalngaia 或 BKLNW 内部的全部零点与数表。[BKLNW 指出的错误与修补](https://arxiv.org/pdf/2002.11068#page=16) · [2026 作者稿 §1 的说明，仅作审计线索](https://arxiv.org/html/2608.01498v1) · [Vanlalngaia 参考文献](../T4_literature_check/lit/Vanlalngaia-2017.pdf)

## 4　(ii) 需要内证的筛法、组合与分析引理

| 出现处 | 形式化时实际要证明的版本 |
|---|---|
| 全链的 Greaves 权和 Buchstab 展开 | 令 \(I(m,z)\) 表示没有小于 \(z\) 的素因子，\(D^g>m\)，\(g=2U+V,\ 2V+U=1,\ A=U-V\)，在标记区间取 \(0\le w(p)\le \log_Dp-V,\ C_p=A-w(p)\ge0\)。按最小素因子精确展开两次，对应 (2)–(4a)；乘积截止为严格 \(p^2q<D\)，按重数计 \(\Omega\)。若 \(B(m)\) 标记小素数平方，则 \(H(m)-A I(m,z)B(m)\le A{\bf1}_{\Omega(m)\le2}\)。细账按最小素因子收窄坏平方费用，仍须逐点证。冻结行的 \(g\) 裕量由各行独立核验。来源是 Greaves §2 (2.13)–(2.16)、Lemma 1 的思路，项目版本已有直接证明。[检出权与平方修正](../S1_greaves_explicit/WEIGHTS.md) · [S5 配对](../S5_greaves_end_to_end/PAIR_S5.md) |
| 标签 Rosser 上下筛 | Nathanson Thm 9.3 的 \(\beta=2\) 立方条件及第一次失败展开可作有限树归纳。取共同密度 \(1/p\)，仅对旧标签以上的真实积用 C，以下改用第 2 节所述势。递减包络 \(B\) 在整层上由 \((K-1)B(s-1)+(K/s)\int_s^\infty B(t-1)\,dt\) 控制，奇层低端另在 3 截断。上筛 \(s\ge1\)，下筛 \(s\ge2\)，表只查到 16；64 层、步长 \(1/2048\)，尾部收缩系数 \(0.99\)。需证正测度比较、舍入方向及真实除数支撑。BJS v6 Lemma 11 第三层和 Prop. 13 的普通 Rosser 上权，在只固定一个外端的读法下有七素数反例；项目未用这两条或原几何尾求和。没有导入一个无条件的 BJS Theorem 6。[显式递推](../S1_greaves_explicit/KERNELS.md) · [反例及其范围](../V1_bjs_gap_check/REPORT.md) |
| Selberg 平方、Gram 和 singleton | 对有穷平方自由支撑配方，正规化最优权给 \(\sum_{i,j}\lambda_i\lambda_j/[i,j]=1/G\)，限素数的 \(G\) 随支撑计算。全支撑 \(G(Y)=\sum_{d<Y}\mu^2(d)/\varphi(d)\) 的界为 \(\log Y\le G(Y)\le\log Y+1.48\)，且 \(\lvert G(Y)-\log Y-C_0\rvert\le12Y^{-1/3}\)（\(Y\ge1\)）。卷积、按整数控制的绝对收敛尾及小范围枚举足以验证常数。由全 Gram 扣去超端素数时才用到 A。联合平方用同一组权，按最小公倍数分组；平方坏项、奇偶计数、轮的剩余类、有限 Möbius 和都可在整数上验。[Gram 推导](../S1_greaves_explicit/SINGLETON.md) · [联合权](../S5_greaves_end_to_end/AUDIT_LCM_S5.md) |
| Vaaler 锯齿 | 对实 \(t\)、整数 \(K\ge1,\ N=K+1\)，存在无常项的 \(P_K=\sum_{1\le\lvert k\rvert\le K}a_ke(kt)\)，\(\lvert a_k\rvert\le1/(2\pi\lvert k\rvert)\)，且 \(\lvert\{t\}-1/2-P_K(t)\rvert\le\mathcal F_K(t)/(2N)\)，其中 \(\mathcal F_K=N^{-1}\lvert\sum_{j=0}^{N-1}e(jt)\rvert^2\)。整数处左端取 \(1/2\)，不可丢弃。S5/S7 振荡余项、S8 高段沿用旧界的分支会用它；S9 冻结行不用。R4 给出插值、零点计数及系数证明；原刊 Vaaler 目标页、Graham–Kolesnik A.6 原页未核实，Spiegelhofer Lemma 12 给出相应公式。[R4 原文核对](../R4_vaaler_sources/REPORT.md) · [可内证的逐点证明](../R4_vaaler_sources/VAALER_PROOF.md) |
| 截断 Poisson 与导数积分界 | \(e(t)=e^{2\pi it}\)，\(f'\) 连续严格递减，\(f'(a)=\beta,\ f'(b)=\alpha\)。\(\sum_{a<n\le b}e(f(n))\) 与 \(\sum_{\alpha-1/2<m<\beta+1/2}\int_a^b e(f(t)-mt)dt\) 的差绝对值至多 \(4+(3/\pi)\log(\beta-\alpha+2)\)。Patel–Yang 作者稿 Lemma 2.1；论文刊于 *J. Number Theory* **262** (2024), 301–334。一阶积分用单调 \(f'\) 且 \(\lvert f'\rvert\ge d>0\) 时的 \(1/(\pi d)\)；二阶 \(\lvert f''\rvert\ge\lambda>0\) 可用切出低导数区再分部积分所得 \(4/\sqrt{\pi\lambda}\)。冻结的 S2/S5 联合轴用相应间距界：在 \([U,R]\)、\(R/U\ge2,\ f=-G/t,\ G>0\)，记 \(\alpha=G/R^2,\ \beta=G/U^2,\ \lambda=2G/R^3\)，费用中有 \(5/2+\min(1/(\pi\alpha),2/\sqrt{\pi\lambda})+5\beta/\sqrt\lambda\)。S7 和 S8 的振荡候选继承原核。不能把旧 T4 的 Kershner 数值 1.343（上取 1.344）一并列为必需输入。[Patel–Yang 原式](../T4_literature_check/lit/Patel-Yang-v1.pdf#page=6) · [期刊](https://doi.org/10.1016/j.jnt.2024.03.011) · [项目实际估计](../S2_bilinear_upgrade/LEMMA_B_PLUS.md) |
| S7/S8 平滑、S9 小商和前缀 | 有限 Fourier 账按每个整数频率取界，平滑卷积的矩费用含 \(\min(1,\pi k l/m_-,m_+/(\pi k s))\)；平方与轮的格点误差用线性斜边的积分及精确周期，按步长 \(d\) 的边界费有 \(\min(1,d/(4\delta h))\)。这些是确定性不等式，素数支撑计数如需 A、D 已在第 1 节列明。S9 小端另用有符号有限和、最大最小值、整除、试除。最后的拼接只用闭段覆盖、各下界严格为正及整数开端点。[有限频率证明](../S7_close_to_130/FOURIER_PROOF.md) · [平滑的归一化](../S8_close_seam/SMOOTH_PROOF.md) · [S9 分支](../S9_below_130/audit9.md) |

## 5　若要求完全无输入，哪些工作还在

| 拟去掉的结论 | 从 Mathlib 起步的证明链及难点 |
|---|---|
| 有限素数表、窗口素数、有限端点 | 自然数整除和筛覆盖 → 素性及无遗漏 → 整数累加 → 有理区间。可完全内证。主要成本是对最多 36 亿的区间生成并重放紧凑分块证书；对窗口只需验证 11789 个正见证，省去素数表完备性。 |
| B、C、D 和 JSTW 区间倒数和 | 已给逐式归约。从 A 到 B 只需对数幂级数和望远镜尾，到 C 是最大前缀积和两个单端误差，到 D 是一次分部求和及导数比较。即使保留冻结常数，这些都可以从外部清单划掉。 |
| Greaves、Selberg、标签树 | 有限恒等式、素因子排序、正权、可和级数、定点舍入及递推。是项目证明里篇幅很大的部分；用于收缩和外端的数值前提已经隔离为 A–D。Vaaler、Poisson 和导数界另外需要三角插值、Fourier 求和及显式余项。均有独立的有限或分析证明目标。 |
| 最后一条 Van20 或修复后的 \(\theta\) 列 | Van20 的常数是**显式三次幂误差**。通常的初等 Mertens 渐近式或 RS 的二次幂包络不能按现证明的最高档直接代入。沿论文重建需显式的加权素数和或 \(\psi,\theta\) 误差，再作分部求和、确定常数、补齐有限段。沿 BKLNW 路线还涉及显式公式、零点信息及其数表、从 \(\psi\) 减去素数幂，最后才是一行可见的 \(\theta\) 界。缺口在带量化常数的无穷尾；复现有限段本身无法填补它。这里只比较两条现有路线，未建立初等方法不可能的下界。[Vanlalngaia 原证明](../T4_literature_check/lit/Vanlalngaia-2017.pdf) · [BKLNW 证明](https://arxiv.org/pdf/2002.11068) |

## 6　Lean 接口、抽查与复现

实际可编译文件 [Inputs.lean](Inputs.lean) 使用 Mathlib 的 `Nat.Prime`、有限和积、`Real.log`、`Real.eulerMascheroniConstant`、`Chebyshev.theta`、`Nat.primeCounting` 和按重数计的 `ArithmeticFunction.cardFactors`。已检查的核心声明如下；备选的两条接口彼此独立。

```lean
def Van20 : Prop :=
  ∀ x : ℝ, 2 * 10^6 ≤ x → x ∉ Set.Icc (10^8 : ℝ) (Real.exp 22) →
    reciprocalBound (210 / 1000) x

def Dusart56 : Prop :=
  ∀ x : ℝ, 2278383 ≤ x → reciprocalBound (1 / 5) x

def ThetaHalf : Prop :=
  ∀ x : ℝ, 767135587 ≤ x →
    |Chebyshev.theta x - x| < (1 / 2 : ℝ) * x / (Real.log x)^3

abbrev ConditionalTarget := Van20 → LegendreAlmostPrime
```

建议主文件最终导出签名 `theorem main (h : Van20) : LegendreAlmostPrime`。本次只声明目标类型。显式参数让每个调用者看见所需结论，今后可直接传入库内证明；一旦改走 \(\theta\) 路线，可以先证明产生下游接口的引理。全局 `axiom` 会把未经内核验证的事实带入导入它的所有模块。显式假设也有成本：只能取得条件定理，假设误译为假时蕴涵会空真；少写一个域条件还会把错误转移给未来试图证明该假设的人。最终构建应对主定理检查 `#print axioms`、排除 `sorryAx` 和对未经内核化计算的信任，同时保留定理类型和所引原页的对照记录。

**把“抽到真的点”和“内核已证明什么”分别记录。**

1. 对首选输入，\(x\le10^4\) 全在假设域之外。`Inputs.lean` 已由内核验证 \(x=2000000\) 不在排除段、\(\ H_+(7)-H_+(6)=1/7\)、在域内 \(H_+(2000003)-H_+(2000002)=1/2000003\)，以及 \(\Omega(4)=2,\Omega(8)=3\)。后两类测试能抓出严格截点、去重计数等误译。
2. 对 **原不等式本身**，[spot_rational.py](spot_rational.py) 在首个合法点 \(2000000\) 只用整数和有理数。取 \(N=2^{18},J=24\)，用 \(H_N^{\rm harm}-\log(N+1)\le\gamma\le H_N^{\rm harm}-\log N\)，对 \(p\le N,\ 2\le j\le J\) 加 \(1/(jp^j)\)，素数尾与幂次尾合计 \(\le1/(2N)+3/((J+1)2^J)\)。各累加项下取至 \(2^{-64}\)，上端用项数补回。算对数时用 \(1\le y\le2,\ t=(y-1)/(y+1)\) 的 atanh 正级数，24 项后尾 \(\le2t^{49}/(49(1-t^2))\)。最后得 \(2.9362924<H_+<2.9362926,\ .261492<M<.261501,\ 2.6747455<\log\log x<2.6747457\)，误差预算 \(>.0000687\)。两个方向都通过。[精确有理日志](spot_rational.log)
3. 将该点整体移入内核时，先以分块埃氏筛或最小因子证书证明每块覆盖，用 `decide`／`norm_num` 检整数除法、区间乘除与有理上取整，对上述三个解析尾各证一次，再把七个区间前提交给 `checkPoint`。该组合引理及最后两条十进有理比较已经在内核检查；七个前提目前由纯有理脚本给出，尚未生成对应的 Lean 证明项。大桥可复用同一核，但 \(M\) 需收紧到第 3 节的实际精度；可以用高精度的 Möbius–zeta 公式或收紧有理尾，不能将粗抽查区间直接用于全桥。
4. 两个备选也有非空域测试：`check_inputs.py` 从 \(2278383\) 起独立查到 \(3600000000\)，验证 Dusart 的 \(0.2\)；在 \(767135587\) 直接按素数累加 \(\log p\)，得到 \(\lvert\theta(x)-x\rvert\log^3x/x\in[0.4998748\pm0.000000072]\)，严格小于 \(0.5\)。分块中 \(\log p\) 取切线上界 \(\log a+(p-a)/a\)，再减 \(((b-a)/a)^2/2\) 作下界，可用相同有理对数核重放。若采用备选，应另以原页、关系符、起点、Mathlib 定义、内核日志组成同样的对照记录。

在本目录运行以下两条命令（均应以 `PASS` 结束）。主计算用 NumPy 作整数筛、python-flint 的 144 位 Arb 球作实数包含判断，先检定长数组不溢出；抽查用 Python 标准库的有理数。有限窗仅需上游 V8 偏移文件。Lean 文件可在含 Mathlib 的项目内用 `lake env lean <本目录>/Inputs.lean` 单独检查。实际检查环境为 Lean 4.35.0、Mathlib 提交 `56a005855ea17e0b0958f73ec801ae140b0a1679`，无 `axiom` 或 `sorry` 声明。[主检查输出](check_inputs.log) · [有理抽查输出](spot_rational.log)

```powershell
& 'D:\UGit\AI4S\.venv\Scripts\python.exe' -X utf8 -B check_inputs.py
& 'D:\UGit\AI4S\.venv\Scripts\python.exe' -X utf8 -B spot_rational.py
```

