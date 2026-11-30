# 剩余双素数块的直接平方上筛

本节的单位为 \(h/\ell\)，其中 \(\ell=\log D=\tau L\)。所有外格指数 \(t,t_1,u,v,r,c\) 以 \(D\) 为底，双素数总水平指数 \(H\) 以 \(x\) 为底。取
\(q\in[D^t,D^{t_1}),\ p\in[D^u,D^v)\)。下面允许对不同格选不同的 \(H\le 1/2\)。本节的平方权包含素数 2。

## 从点态项到整格

固定一个 \(q\) 格；在联合平方中冻结筛端 \(D^c\) 及半径 \(D^r\)，要求 \(c\le t,r\) 且 \(2c+t_1\le1\)。原式中这两个标记满足 \(p<q,\ p^2q<D\)。对每一项 \(p<D^c\)，按 \(D^u\le p<D^v\le D^c\) 分格。于是 \(p<D^c\le q\)，且 \(p^2q<D^{2c+t_1}\le D\)，整格合法。\(p\ge D^c\) 者的联合平方单素数值为 1，由 \(w(p)\le t_p-V<(1-t_q)/2-V=(U-t_q)/2\le C_q/2\) 已付清。这里最后一步只需 \(W(t_q)\le t_q-V\)。

商 \(a/q\) 通过原筛端时，联合平方取 1。若商恰有一个被点名的 \(p<q\) 且 \(a/(pq)\) 中所有素数不小于 \(q\)，联合平方取 \((1+\lambda_p)^2\)，而固定的 \(q\) 只可能有一个这样的 \(p\)。其余商上平方非负。设 \(A=U-V\)，\(\Lambda_*(u)\) 是 S1 单素数公式给出的 \(1+\lambda_p\) 的非负下界。用

\[
 b_{u,t}=\max\{0,W(v)-(A-W(t_1))\Lambda_*(u)^2\}
\]

即可在该格上盖余下每个素数对的振幅。因为 \(W\) 递增，联合平方前的实际系数至少 \(C_q\ge A-W(t_1)\)。当 \(b_{u,t}=0\) 时整格已付清，可以不设第二层内水平。此消去对该行的整个 \(L\) 区间成立，\(\Lambda_*\) 使用相同区间的下界。[S1 权的逐点等式](../S1_greaves_explicit/WEIGHTS.md) · [单点估计的分母和分子](../S1_greaves_explicit/MAIN_TERM.md)

## 对剩余格逐个 \((p,q)\) 计数

对 \(b_{u,t}>0\) 选 \(H>\tau(t_1+v)\)，定义

\[
 s=(H/\tau-t_1-v)/2,\qquad
 R_p=D^s,\quad Z_p=D^{\min(t,s)},\quad
 \mathcal K=\{k<R_p:k\mid P(Z_p)\},\qquad
 G=\sum_{k\in\mathcal K}1/\varphi(k).
\]

符号 \(R_p,Z_p\) 指第二层平方权，同一整格内固定。\(Z_p\le q\) 使 \(S(\mathcal A_{pq},q)\le S(\mathcal A_{pq},Z_p)\)。令 \(y_k=\mu(k)/(G\varphi(k))\)，\(\lambda_d=d\sum_{d\mid k\in\mathcal K}\mu(k/d)y_k\)。集合 \(\mathcal K\) 对取约数封闭，Möbius 反演得 \(\sum_{k\mid d}\lambda_d/d=y_k\)，特别有 \(\lambda_1=1\)。幸存商的因子和为 1，其平方在全部商上都是筛指示的上界。

把平方展开到商序列 \(a/(pq)\) 后，每个 \([d,e]\) 的倍数个数与 \(h/(pq[d,e])\) 的差绝对值小于等于 1。这一步是窗口端点两个实数取整产生的误差之差。即使 \(p\mid de\) 或 \(p\mid[d,e]\)，条件仍恰为 \(pq[d,e]\mid a\)。利用
\(1/[d,e]=\sum_{k\mid d,e}\varphi(k)/(de)\)，得到该 \((p,q)\) 的界

\[
 S(\mathcal A_{pq},q)
 \le \frac{h}{pq}\sum_k\varphi(k)y_k^2+
           \Big(\sum_d|\lambda_d|\Big)^2
 =\frac{h}{pqG}+\Big(\sum_d|\lambda_d|\Big)^2 .
\]

固定 \(d\) 时 \(\mu(k/d)\mu(k)=\mu(d)\)。调换有限求和有 \(G\sum_d|\lambda_d|=\sum_{k\in\mathcal K}\sigma_1(k)/\varphi(k)\)。各项为正，去掉 \(P(Z_p)\) 的限制后应用 R3 的整数周期估计，得到
\(G\sum|\lambda_d|\le K R_p\)，对所有 \(L\ge L_*\) 可用
\[
 K=\min\{3.335677,1.599904+38.15809\exp(-s\tau L_*/2)\}.
\]
这一推导也涵盖 \(R_p>Z_p\)。尽管同一原整数模数可能出现在不同标记对中，每个格分别保留 \((p,q)\) 的和，因此无需恢复标记。二进盒、秩分离和模数互素分解的乘数在本手法中均为 1。[R3 的绝对模和及两个常数的证明](../R3_lower_n0/selberg_proof.md)

## 归一化与半直线

记 \(\ell_*=\tau L_*\)。使用 S1 的受限分母估计 \(G\ge g\ell+d\)；代码核实 \(s\le2\min(t,s)\)、\(g>0,d\ge0\)。若该段右端为有限 \(L^*\)，令 \(B=1/(g+d/(\tau L^*))\)，末段取 \(B=1/g\)。由 \(pqR_p^2\le D^{t_1+v+2s}=x^H\)，每个素数对的两项在 \(h/\ell\) 单位下分别至多

\[
 \frac{b_{u,t}}{pq}B,
 \qquad \frac{b_{u,t}}{pq}\;
 \frac{K^2}{2\ell_*}\,
 \frac{\exp(-(1/2-H)L_*)}{(g+d'/\ell_*)^2},\qquad
 d'=\min(d,g\ell_*).
\]

主项由 \(\ell/G\le B\) 得到。余项用到 \(\ell/(g\ell+d')^2\) 的导数符号为 \(d'-g\ell\)，在整段非正；指数因子因 \(H\le1/2\) 非增。这给出了对整段不变的两个可加系数。先对内轴 \(1/p\) 再对外轴 \(1/q\) 做 S1 的 Abel 求和，主项和余项各付自身台阶端点的总变差。半开素数端点取前缀左极限。外格冻结不增加双线性锯齿估计次数；每格使用相同的 \(|E|\le1\)，已按实际素数的倒数和计费。

## 独立复算

`pair_s5.py` 的 `pair_cell` 返回待按外格 \(1/q\) 累加的两个 Arb 上界。表将 \(L_*=1000\) 作为独立检查点，外 \(q\) 网格 200，内 \(p\) 网格 120，联合平方取 S1 的 B 形水平。单位为 \(h/\ell\)。这是双素数族的合计费用。

| \(\tau\) | \(H\) | 主项成本至多 | 余项至多 | \(1/2-H\) |
|---:|---:|---:|---:|---:|
| .520 | .495 | .066171042 | .000003985 | .005 |
| .530 | .499 | .054884515 | .000178885 | .001 |
| .540 | .495 | .035094936 | .000002101 | .005 |
| .540 | .499 | .034671625 | .000111944 | .001 |

~~~powershell
& 'D:\UGit\AI4S\.venv\Scripts\python.exe' -B -X utf8 pair_s5.py --profile
& 'D:\UGit\AI4S\.venv\Scripts\python.exe' -B -X utf8 pair_s5.py
~~~

**证据等级**　以上格上的显式常数和半直线比较由有理数与 Arb 认证；新推导给出书面证明，尚未独立同行复核。外部显式素数界及 R3 周期估计沿用项目来源。两个命令的输出分别见 [B 形账本](pair_profile.log) 和 [统一联合水平账本](pair_uniform.log)。
