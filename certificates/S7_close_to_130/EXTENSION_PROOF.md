# S7 的小素数预筛与有限段余项

本文以 S5 的筛权存在性不等式为前提。取 $D=x^\tau$，$h=2\sqrt{x}$，$\ell=\log D$，$\ell_*=\tau L_*$，$\ell^*=\tau L^*$。一格内 $q\in[D^t,D^{t_1})$，$C_q=W-w(\log_D q)$，$W=U-V$。下文所有新上界均允许在不同 $q$ 格各自选择。技术证明和脚本均未使用 RH 或 GRH。

## 一、整项上盖与整周期的精确误差

S5《ASSEMBLY》第 1 节的逐点扣款在 $m=a'/q$ 上为 $C_q I(m,m(q))$ 加上至多一项 $w(p)I(m/p,q)$，其中 $z\le p<m(q)\le q$；两个事件互斥。在第二个事件中 $p^2q<D$，故 $w(p)\le\log_Dp-V<(U-\log_Dq)/2\le C_q/2$。两个事件均蕴含 $I(m,z)=1$。因此整个扣款不超过 $C_q I(m,z)$。若 $C_q=0$ 两项均为零。

令 $M$ 是一组严格小于 $z$ 的素数之积，$v=\varphi(M)/M$。对实数 $u\ge0$ 记
$$D_M(u)=\#\{1\le k\le u:(k,M)=1\}-vu.$$
它周期为 $M$。整数 $j$ 到 $j+1$ 的左端值为 $D_M(j)$，右极限为 $D_M(j)-v$；定义 $\Delta_M=\max_{0\le j<M}D_M(j)-\min_{0\le j<M}(D_M(j)-v)$。所以任何半开区间 $(u,u+d]$ 中的互素个数与 $vd$ 之差绝对值至多 $\Delta_M$。脚本用整数 $M D_M(j)$ 枚举全周期，再以有理数表示 $\Delta_M$。此式对 $M=1$ 也成立。

## 二、有限支撑上同时选择主项与误差

给定平方自由、与 $M$ 互素且对取约数封闭的有限集合 $\mathcal D$（含 1）；其所有素因子严格小于 $z$。取非负 $a_k$ 满足 $\sum_{k\in\mathcal D}a_k=1$。令 $y_k=\mu(k)a_k$，
$$\lambda_d=d\sum_{d\mid k}\mu(k/d)y_k.$$
则 $\sum_{k\mid d}\lambda_d/d=y_k$，$\lambda_1=1$。对粗糙数 $m$，$\sum_{d\mid m}\lambda_d=1$。把扣款换为 $C_q\mathbf1_{(m,M)=1}(\sum_{d\mid m}\lambda_d)^2$，得逐点上界。每个 $[d,e]$ 与 $M$ 互素，所以令 $m=[d,e]j$ 后仍只需数 $(j,M)=1$，其区间长度为 $h/(q[d,e])$。二部分别满足
$$\sum_{d,e}\frac{\lambda_d\lambda_e}{[d,e]}=\sum_k\varphi(k)a_k^2,\qquad
\sum_d|\lambda_d|=\sum_k\sigma_1(k)a_k.$$
第一式用 $(d,e)=\sum_{k\mid(d,e)}\varphi(k)$；第二式因为每个 $d$ 内部的 $\mu(k/d)\mu(k)$ 均等于 $\mu(d)$，调换有限和即得。每个 $q$ 的两笔总和因此至多
$$\frac{C_q h}{q}\left(v\sum_k\varphi(k)a_k^2
  +\frac{q}{h}\Delta_M\left(\sum_k\sigma_1(k)a_k\right)^2\right).\tag{1}$$

在整数 $B\ge2$ 下，取 $a_k=(B-\sigma_1(k))_+/(Z\varphi(k))$，其中 $Z$ 使总和为 1。这给出合法的一族权，无须假设它是所有权中最优。脚本另限 $k\le500000$ 及 $P^+(k)\le \lfloor e^{a_0\ell_*}\rfloor-1$；正系数的支撑仍对取因子封闭，因为平方自由 $d\mid k$ 时 $\sigma_1(d)\le\sigma_1(k)$。整数筛重建所有 $k$ 的 $\varphi(k),\sigma_1(k)$ 和最大素因子。令 $H_k=\lfloor 2^{54}/\varphi(k)\rfloor$。分母 $Z$ 以 $H_k/2^{54}$ 代替 $1/\varphi(k)$ 取下界；两个分子中的 $\sum_k(B-\sigma_1(k))^2/\varphi(k)$、$\sum_k\sigma_1(k)(B-\sigma_1(k))/\varphi(k)$ 用 $(H_k+1)/2^{54}$ 取上界。代码先按 $\sigma_1(k)<B$ 入桶，再用整数零至二阶矩相加，完全等于上述定点计算。

在子格 $q<D^b$ 的有限段统一代 $q/h\le\exp[-(1/2-\tau b)L_*]/2$ 并代 $\ell\le\ell^*$。不同子格可选择不同 $M,B$，因为 (1) 对每个 $q$ 都成立。精确有理直线的下包络与浮点检索只挑选候选，返回的两项由 Arb 重算。$C_q$ 用递减权的左端上界。高度按原 S5 的外素数台阶合并 Abel 费用。这个分支已一并支付单素数和双素数扣款，在它所用的行上不再另付双素数。

## 三、任意半径的预筛平方

这是补充的低 $L$ 试验分支 `--large`。令 $\mathcal D=\{k<R:\mu^2(k)=1,(k,M)=1,P^+(k)<C\}$，$G=\sum_{\mathcal D}1/\varphi(k)$，依旧取 $a_k=1/(G\varphi(k))$。这里 $R=e^\rho,C=e^c$ 在整个 $L$ 段中均为固定实数，$C\le\min(D^t,D^{(1-t_1)/2})$，故 $C\le m(q)$。这次允许 $C>z$。第一类事件的平方值仍为 1。第二类事件中 $p\ge C$ 时得到 1，$p<C$ 时得到 $(1+\lambda_p)^2$。轮模 $M$ 不影响这两个值，因为两个事件都要求 $(m,M)=1$。若 $u\le\log_D p<v'$，令 $s=\rho-u\ell_*$。当 $s\le0$ 时 $\lambda_p=0$。否则
$$|\lambda_p|=\frac{p}{(p-1)G}\sum_{k<R/p,\ (k,p)=1,\ kp\in\mathcal D}\frac{1}{\varphi(k)}
\le\frac{p}{p-1}\frac{s+B_M}{G/v}.$$
常数 $B_M$ 在下文给出。表示求和条件中的 $kp\in\mathcal D$ 已包含 $k$ 的平方自由及轮互素限制。由此得到非负付款下界 $[1-|\lambda_p|]_+^2$。所余 $[w(v')-(W-w(t_1))[1-|\lambda_p|]_+^2]_+$ 完全沿用 S5 的第二平方和有理 $p$ 网格。对所有可能 $p<C$ 用 $\log_Dp<c/\ell_*$；实 $L$ 增大时这一覆盖仍有效。各非零格检查第二平方正半径并沿用 S5 的 $s\le2c'$ 断言。

为求 $G$，记 $F_M(Y)=\sum_{k<Y,(k,M)=1}\mu^2(k)/\varphi(k)$。置
$f(k)=k\mu^2(k)\mathbf1_{(k,M)=1}/\varphi(k)$，$f=1*j$ 为 Dirichlet 卷积。对 $p\nmid M$，$j(p)=1/(p-1),\ j(p^2)=-p/(p-1)$。对 $p\mid M$，$j(p)=-1,j(p^2)=0$。更高幂均为零。令 $C_j=\prod_p(1+|j(p)|p^{-2/3}+|j(p^2)|p^{-4/3})$；它绝对收敛。对 $Y\ge1$，用 $H_{<y}=\sum_{m<y}1/m$ 和 $F_M(Y)=\sum_d j(d)H_{<Y/d}/d$。对 $y\ge1$ 有 $|H_{<y}-\log y-\gamma|\le1/y$。令 $N=\lceil y\rceil-1$，$H_N-\log(N+1)-\gamma\ge-1/(N+1)$ 由 $\log(N+1)+\gamma-H_N=\lim_{m\to\infty}[\sum_{j=N+1}^{m}1/j-\log(m/(N+1))]$ 的下降积分上界而得。$H_N-\log y-\gamma\ge-1/(N+1)\ge-1/y$。另一方面 $H_N-\log y-\gamma\le1/y$ 等价于 $\log y+1/y\ge H_N-\gamma$；左边对 $y\ge1$ 递增，在 $N\ge1$ 时由 $H_N-\log N-\gamma\le1/N$ 得出。$N=0$ 单独成立。当 $0<y<1$，$H_{<y}=0$，$|\log y+\gamma|\,y^{1/3}\le\max(\gamma,3/e)=3/e$。因此对所有 $Y\ge1$，
$$\left|F_M(Y)/v-\log Y-b_M\right|\le E_M Y^{-1/3},\quad
E_M=(3/e)C_j/v,\quad b_M=\gamma+\sum_p\frac{\log p}{p(p-1)}+\sum_{p\mid M}\frac{\log p}{p}.$$
常数式来自 $\sum j(d)/d=v$ 和逐 Euler 因子求导。代码筛到 $N=16384$，对 $p>N$ 用 $1/(p-1)\le(1+2/N)/p$、$\log(1+z)\le z$ 及 $\sum_{n>N} n^{-1-b}\le N^{-b}/b$。加权对数尾 $\sum_{p>N}\log p/(p(p-1))\le(\log N+1)/(N-1)$；取 $(1+1/(N-1))\int_N^\infty(\log t)/t^2\,dt$ 即得。基底截距严格在 $(1.332,1.334)$。对 $Y\le200000$ 在每个平方自由互素整数 $k$ 后用向上定点前缀减去 $\log k$ 取最大；对其后用 $1.334+\sum_{p\mid M}\log p/p+E_M(200000)^{-1/3}$。两者的最大值 $B_M$ 使 $F_M(Y)/v\le\log Y+B_M$ 对所有 $Y\ge1$ 成立。

当 $C<R\le C^2$ 时，扣除所有含 $p\ge C$ 的项至多为 $\sum_{C\le p<R} F_M(R/p)/(p-1)$。以 $1/(p-1)\le(1+1/(C-1))/p$ 及上段全域上界，S5 两端素数倒数误差 $E(c)$ 给出除以 $v$ 的损失上界
$$
(1+(C-1)^{-1})\left[\rho\log(\rho/c)-(\rho-c)+(\rho-c)E(c)+B_M(\log(\rho/c)+E(c))\right].
$$
其中加权项来自 $\log(R/p)=\int_{\log p}^{\rho} dt$，把内层素数倒数和上盖为 $\log(t/c)+E(c)$。$C=R$ 时无扣款。得到的 $G/v$ 下界仅在严格正时使用。

对绝对模和的分子采用同样卷积。写 $F(k)=\mu^2(k)\sigma_1(k)\mathbf1_{(k,M)=1}/\varphi(k)=(1*j_1)(k)$。若 $p\nmid M$，$j_1(p)=2/(p-1)$、$j_1(p^2)=-(p+1)/(p-1)$；若 $p\mid M$ 则为 $-1,0$。以 $\mathcal C=\sum |j_1(d)|/d^{2/3}$ 和 $m=\sum j_1(d)/d$ 记两常数。严格前缀的整数数目与 $y$ 之差对任何 $y>0$ 均至多 $y^{2/3}$（$y<1$ 用 $y\le y^{2/3}$，$y\ge1$ 用 $1$）。故 $\sum_{k<R}F(k)/R\le m+\mathcal C R^{-1/3}$。在无轮的常数上，将每个 $p\mid M$ 的均值乘以 $p(p-1)/(p^2+1)$，把绝对 Euler 因子换成 $1+p^{-2/3}$。代码由此算 $N_0\ge\sum_{k\in\mathcal D}\sigma_1(k)/(vR\varphi(k))$。给定 $G_0\le G/v$ 后，归一到 $h/(q\ell)$ 的平方主项为 $\ell^*/G_0$，绝对项至多
$$\ell^*\Delta_M (N_0/G_0)^2\exp(2\rho-(1/2-\tau b)L_*)/2.$$
轮、固定的 $\rho$ 候选和余项内水平的选择只影响数值强弱。代码先用浮点打分，再对选定候选求球上界。

## 四、有限段的覆盖与正项

可将任一 $q$ 格的旧 Rosser 行、直接平方行、有限 Fourier 行、第一或第三节的轮筛行相互比较，选定的一行在整格独立上盖原始非负扣款。对第二、三节轮筛使用 $q/h$ 的衰减方向要求 $\tau U<1/2$，这是有理数断言。不可逐素数分摊的振荡费用保留在整格。选择比较时局部先付两端 Abel 费，最终合成则按全部高度（多笔可相加）一次收取首尾和跳跃的 Abel 费。两个步骤分别是选择和认证。不同 $L$ 段使用不同参数时，逐段得到同一窗口结论。

允许把任一 Rosser 商序列的 S5 旧奇数格点费用换成 S7 有限 Fourier 的奇数格点费用。内水平、筛端和真实筛权仍满足同样的 S5 断言。正项依次在 $x^{1/2-g/L_*}$，$g=7,9,11$，选择直接计数根部水平，并在标记轴及根部第二分解使用有限奇数格点估计；程序逐候选重算绝对费用与上、下主项。负项也可重选真实总模数水平和任何同时满足 $1\le\sigma/c\le16$、$D^c>463181$ 的截点。当 Rosser 的未支付单素数区域 $u<\min(c,\sigma/3)$ 时，程序照 S5 的单素数商恒等式，用全振幅 $w(p)$ 支付剩余双素数。对直接行，检查 $\exp(\sigma\ell_*)>100000$，$c\le t$，$c\le m(q)$ 的指数界（按 S5，若 $a_0>\min(t,(1-t_1)/2)$ 则可取 $c\le a_0$）；采用附加自由水平行时，其构造已给 $c\le\min(\sigma,\max(a_0,\min(t,(1-t_1)/2)))$。S5 内筛所有实数支撑断言保持适用。

文件 `extension_plan.json` 只保存连续段与参数族。证书重算每个候选；浮点及球的中点挑出的合法候选都再以受控定点数或 Arb 完成不等式。最后和 S5 的原九段相接。


## 五、微观商区间中的轮模直径

对模数 $M\in\{510510,9699690\}$，写出从小到大排的既约剩余类 $r_i$，按 $r_{i+\varphi(M)}=r_i+M$ 延长。对 $1\le k\le601$，令 $d_k=\min_{1\le i\le\varphi(M)}(r_{i+k-1}-r_i)$。在任意长 $H$ 的左开右闭区间内，有 $k$ 个与 $M$ 互素的整数就必有 $H>d_k$。这由依序取其中最先的连续 $k$ 个轮模幸存值立即得出。程序以带周期回绕的一维整数数组逐项求最小，检查 $d_k$ 对 $k\ge1$ 严格递增，所有被减整数均小于 $2M<2^{31}$。

令 $H=h/q$，$h_0\le H$ 为整格内已向下定点舍入的正下界。如果幸存数为 $k\le600$，其密度至多 $k/\max(h_0,d_k)$。对 $k\ge601$，用 $H>d_{601}$ 以及第一节的周期界，密度至多 $\varphi(M)/M+\Delta_M/\max(h_0,d_{601})$。因此在 $1\le k\le600$ 与尾界所有候选中取**最大**，得到这个轮的一致上界。代码对不超过 $h_0$ 的直径用其最大 $k$，对其余直径取预计算的 $k/d_k$ 后缀最大。轮之间以及该上界和式 (1) 之间均可取小，因为每个轮上界都支付同一整个 $q$ 项。在 $M=9699690=19\cdot510510$，写互素指示为模 $510510$ 的互素指示减去其中的 19 倍数，得 $D_M(x)=D_{510510}(x)-D_{510510}(x/19)$，故可付 $\Delta_M\le2\Delta_{510510}$。对两个轮都要求其最大素因子 $19<z$；新段和 130 诊断在此条件内。短区间分支仅在 $H$ 的统一下界小于 $5000$ 时才尝试。没有对素数分布的随机性假设。

每段探索还可将原网格相邻 $1,2,4,8$ 格合成一格；所有筛端、半径、权幅和费用都按新格的两个端点**重新**计算，候选路径只在旧公共端点上拼接。选出的整条路径复付合并后的 Abel 跳跃。除此以外，直接绝对平方和剩余双素数费用可采用本目录 `joint_signed.py` 的带符号最小公倍数引理，由其独立证明给出数值上界。重放 S5 的旧 Rosser 盒时另检查 $t\tau L_*-\log2>23$ 的严格球比较。V5 的独立审阅已检出并加严过这个门槛。

### 复算入口

在本任务目录使用指定解释器，三个有限核验的入口如下。

~~~powershell
$py='D:\UGit\AI4S\.venv\Scripts\python.exe'
& $py -B -X utf8 extension_wheel.py
& $py -B -X utf8 extension_wheel_check.py
& $py -B -X utf8 extension_certificate.py --name profile130 --finite-b --tune --large --run 130 131
~~~

第一个计算每种轮的精确有理常数。第二个在 15 个有限实例上用有理数单独重建平方系数、检验 675 个实际半开区间的投影误差，并核两种轮的 601 点直径。第三个保留微观直径分支，给出低 $L$ 真实整账的一个负见证。完整正证书由 `certificate_s7.py` 重放，旧尾段在独立进程执行。低段的非等长网格由 S5 有理端点作仿射变换，精确保持 $b$、$U$ 两端。完整方案采用 17 个新增闭段覆盖 $[339,468]$。
