# V10　Lean 骨架对抗式审阅

## 1　结论

**67 条叶子中，60 条通过陈述审阅，7 条对全称结论仍无法判定。未找到能推翻冻结陈述的反例，也未发现可以用假前件、空表或自洽数字推出主定理的路径。** 下列发现按对现有派工的影响排序。

1. **G28，牵涉 G10–G20、G22、G26：U2t 承担了 80 行真正的负部筛法证明。** 在 [226,228]，原逐点候选的余量为 −0.0169124，冻结路线还用了 17 个整块 Fourier 平方。必须对每个实际外素数证明扣费，再对同一模型的有符号余项整块付一次。用总成本、逐格最小数或方法名字代替这些证明都会断链。
2. **G25，联动 G03、G16、G23、G24：L9 的见证须先于 n 选定。** V8 冻结外表只含前 31 行 27,189 格，后七行被导出脚本跳过。本次从原算法补取并读回 9,112 格，**38 行共 36,301 格的有理 Abel 预算全部通过**。两个完整窗口也通过逐素数对价。剩余责任是对每个合法 n 建立 `Knots`、对每个真实 q 建立 `singletonPaid`。
3. **G23、G24、G25、G27：L5/L6/L7、U1a/U1b/U1d 要求真实分栏。** G27 原先只有 S7/S8 总价，现已从逐行候选提取 71 组三栏统一有理见证。三个曲率 13/10 段都用对应的坏平方价。G23/G25 仍须把表价接到真实奇商窗，格点步长是 2pd；低段的两项偏移和网格仅作提示。[71 行三栏回执](middle_positive.tsv)
4. **G10/G11、G13–G15、G20、G26 → G23/G25/G27/G28：若按现签名交付，仍有原证书中的数值引理无人单列。** R4 不产生第 64 层范数数值，G5 不产生 210² 周期表，G4c 不含 S7 的精细矩，T2c 只给自然幂单项。无穷尾的零幂隙、逆对数和截距需另付。缺口的归属与可交付的陈述见 §2「整体缺口」。
5. **G01/G02/G03 及总装配：本地重编、逐声明追踪得到 63 个可达占位。** 另外四个是 N2、N3、N4、C3d。全部 36 条已写定理均可达，其中 14 条目前不含 `sorryAx`。`main` 的参数确为刊本 Dusart 5.6，结论确为冻结的开平方窗命题。若以准许的规则证完并正确接入全部叶子，**就得到诚实的条件定理 `Dusart56 → LegendreAlmostPrime`**。当前构建仍含 `sorryAx`。

## 2　依据

### 主干、依赖与原始输入

本次审阅的是 V10 自带的副本。与 F1 源码逐行比较，F1 的 `LegendreP2/Inputs.lean` 移到了本副本的 `Skeleton/Inputs.lean`，Core、SieveRosser 两处 import 相应改变，输入内容相同。本副本根目录的 `LegendreP2/Inputs.lean` 属于 F8，使用另一命名空间。派工依实际 `groups.tsv`，I1–I6 均属 G03。工程使用 Lean 4.35.0、Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`。[派工表](../groups.tsv) · [F1 索引](../F1_lean_design/SKELETON_INDEX.md)

独立执行 `lake build LegendreP2.Skeleton.Main` 成功。审阅脚本对照源码和索引核出 103 个具名 theorem、67 个直接占位，并遍历 Lean 已检查环境中项目声明**类型与证明体**所引用的常量，包含自动生成的辅助声明。依赖边界采用声明的来源模块。单独的 `#print axioms` 只能看见公共的 `sorryAx`，无法从这一名字数出叶子。当前的 63 个可达叶子中也包括整包构造 `RosserAPI`、`SelbergAPI`、`FourierAPI` 时填入的字段；这不是每个证书分支都需要 63 条的最小性断言。原始输出如下。[构建日志](build_review.log) · [声明闭包](kernel_closure.log) · [103 个公理清单](AXIOMS.txt) · [复查脚本](audit_kernel.py)

```lean
LegendreP2.Skeleton.main (h : LegendreInputs.Dusart56) : LegendreAlmostPrime
'LegendreP2.Skeleton.main' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

`LegendreAlmostPrime = (∀ n : ℕ, 1 ≤ n → Good n)` 的 `rfl` 检查通过。`Good n` 是存在自然数 a 满足 `n²<a ∧ a<(n+1)² ∧ ArithmeticFunction.cardFactors a≤2`，含重复素因子。A0 确认最后一个可取整数为 `n²+2n`。`L=log((n:ℝ)²)`，`D=exp(τL)`，单位为 `(1−δ)2n/(τL)`。低于 11790 走有限见证。Arb 给出 `logX 11789 < 18.74984435 < 18.75 < 18.75001398 < logX 11790`。实段依次闭覆盖 [75/4,130]、[130,339]、[339,468]、[468,∞)，等号都有人接。118 行参数和预算作了独立对照。[Statement](lean/LegendreP2/Statement.lean) · [Core](lean/LegendreP2/Skeleton/Core.lean) · [主入口](lean/LegendreP2/Skeleton/Main.lean) · [参数和前缀实测](primitives.log)

原刊 p.243 定义 `M=γ+Σₚ(log(1−1/p)+1/p)`，门槛为实数 `x≥2278383`，和取 `p≤x`，误差为 `O*(0.2/log³x)`；p.228 指定星号为绝对值 **≤**。两页均核读原版。骨架 Inputs:10–19 对 `⌊x⌋₊` 取 `Nat.primesLE`，用相同素数子类型级数及欧拉常数，且 `1/5=0.2`。在合法域内 `log x>0`。F8 的括号写成 `H−loglog x−M`，骨架写成 `H−(loglog x+M)`，两者相等。L0b 另讨论了原文证明链和替代输入；本定理只显式接收 Dusart 这一个命题。未调用 RH 或 GRH。[Dusart 刊本第 17 页](../L0b_minimal_inputs/Dusart2018.pdf#page=17) · [星号定义第 2 页](../L0b_minimal_inputs/Dusart2018.pdf#page=2) · [L0b 逐式对照](../L0b_minimal_inputs/INPUTS.md) · [骨架 Inputs](lean/LegendreP2/Skeleton/Inputs.lean)

### 67 条叶子的判定

每行的数字是 V10 副本中 theorem 的源码行号。**通过**指陈述和适用域有独立的数学依据或与已核定理的适配依据；有限实测只覆盖写明的范围。**无法判定**表示已核清数学对象和证据边界，尚未把整行所有窗口的原证书独立接到该陈述。未发现须给整条叶子判为「有错」「空真」或「过强以至不可证」的情形。局部恒真字段及不能逆用的接口，在表后给出具体实例和修正办法。

|编号|组|Lean 名和位置|判定|依据|
|---|---|---|---|---|
|A2|G03|`seam_bounds` Core:20|通过|对两个整数的 L 直接用 Arb 计算，两侧均严格跨过 75/4；右侧写 ≤ 足够。|
|N1|G01|`expLowerSum_sound` Numeric:26|通过|t≥0 时所有余项非负，range 取 j<terms；terms=0 给 0，t=0 的常数项正确。|
|N2|G01|`expBox_sound` Numeric:41|通过|检查器要求 k,m>0、u=abs(q)/k≤1；从第 m 项起后项比≤1/2，和正，负 q 用倒数并交换两端。520 个有理输入检过；当前未进主闭包。|
|N3|G01|`checkOp_sound` Numeric:72|通过|乘法取四角；如 [−4,−2] 倒数为 [−1/2,−1/4]，跨零拒绝。log 检验 exp(out.lo)≤a.lo≤x≤a.hi≤exp(out.hi)，已强制 x>0。反向盒无 Holds 见证，正常非空盒可用。|
|N4|G02|`primeBitOK_sound` Numeric:83|通过|真位直接验素性；假位验 n<2 或严格真因子，d=n 被排除。n,d≤200 的 80,802 组含两个布尔值全部通过。|
|I1|G03|`finitePrimeChecks` Inputs:61|通过|7 个字段均关于真素数和、积或 π。重跑有限桥至 T，在素数跳前跳后及门槛查验，π(T)=168064；归一化积前缀最大值 <0.999981，463181 档比值 <1.000114。无条件字段 recip 的 M 可用其定义级数定标。|
|I2|G03|`endpointTiers` Inputs:65|通过|Hleft 排除整素数；T=3·759461 无跳，更大 x 可由闭截点取左极限。7、11 档接有限桥，23 档以 0.21 盖 0.2。|
|I3|G03|`productCorrection` Inputs:70|通过|q 是 p≥x 的非负修正尾。每素数项 ≤1/(2p(p−1))；从 ceil x 起用所有整数望远镜，得 ≤1/(2(x−1))。对 1<x<2 也合法。|
|I4|G03|`productEstimates` Inputs:76|通过|log F=−E₋+q 给 exp(−abs E₋)≤F；上下界各自从 1<x、285≤x 开始。混合 u≤T<v 和双大端的比值上包分别 <1.000064、1.000128，均满足严格 1.00027。|
|I5|G03|`globalPrimeCount` Inputs:86|通过|π(⌊x⌋) 含 x 处跳跃。有限重放最大 π(x)log x/x<1.25506，2 到 e 另查内部峰值；F8 已有无条件 1.26 全域界。|
|I6|G03|`halfBoxEstimate` Inputs:90|通过|[U/2,U) 上对 t dH₋ 部分求和，单端 0.21 的三笔误差系数之和为 U+U/2+U/2，故付 0.42U/b³。b=23 合法。换右闭盒须过跳点，见后。|
|C3b|G02|`directPrefixData` Prefix:35|通过|重验 11,789 个偏移，逐一试除，均可取 q=1，含 n=1、11789。Fin 及数组可选索引在界内，默认值无法伪造通过。|
|C3d|G02|`primeBlock_sound` Prefix:71|通过|取 q≤n²/T<后继和 p>n²/q，得 0<pq−n²≤2kq≤2n。示例 lo=hi=4,k=2,span=4，粗链 [2,3]、细链 [7,11,13] 给 22。差前有严格升序。该备用入口当前未用。|
|W0|G06|`greaves_nonneg` SieveWeight:84|通过|D>1 且 p≥z≥D^V，三个候选均非负；曲率可为零。|
|W1|G06|`greaves_pointwise` SieveWeight:69|通过|有显式 m>0 和 m<D^g。严格 p²q<D 与按重数计数、最小素因子坏平方扣款相配；V7 的缩小窗口反例违反 hdeg。四种曲率逐点测试，浮点。|
|W2|G07|`buchstab_diagonal` SieveWeight:76|通过|两次分解 [z,Z) 后剩正的 p²∣m 对角，商为 m/p²，筛端为 p。测试含 11²、11³；每次取自然商都有整除。|
|P4a|G08|`hybrid_record` SieveRosser:54|通过|独立筛出 38,683 枚奇素数；c≈1.12288287526，超过先前纪录 >9.89544·10⁻⁷，亦超过 1.12288。|
|P4b|G08|`hybrid_ratio` SieveRosser:62|通过|低段 tW(t) 非减，高段用 I4 的两个可变端点；log B 处 c/log B=Vₒ(B)。跨接只付一次 K。|
|R1a|G09|`rosser_pointwise` SieveRosser:82|通过|删除首败前缀的符号由奇偶位置决定，适用于任意 t。20 棵有理小树检过，含 m=0 与非单调标签。|
|R1b|G09|`first_failure` SieveRosser:98|通过|首败项去掉最小素数后前缀通过，剩余更小素数容斥给严格 q<p 的 Euler 积。上树加、下树减。|
|R23|G10|`averaged_boundary` SieveRosser:107|通过|积分变量逐素数独立；连续区间非末位用 dt/t 上盖，末位用 c·dt/t²，混合区保留 log p 原子。全连续 B=z=4,c=2,K=1,Y=exp(15/2) 上树两端精确同为 2/15；B=3,z=4,Y=27 的等号失败原子质量 1/3。见下文。|
|R4|G11|`envelope_tail` SieveRosser:123|通过|偶域 s≥2、奇域 s≥1。奇短段有 3K/s，两个算子上包 <0.980806、<0.960453，均小于 0.99。已知第 64 层后，奇尾从 q、偶尾从 q² 起；h64 仍是前件。|
|R25|G11|`tag_support` SieveRosser:132|通过|下树单素数还有 z≤√Y，空积由 Y≥100 覆盖；其余按末位或前驱为 3、5、7、≥11 分案。支撑常数最紧上包 <0.103309318，严小于 0.10331。|
|F3|G11|`smooth_support_count` SieveRosser:147|通过|Ψ 包含 d=1、d≤⌊y⌋₊，素数严格 p<z。分拆 log d 加上 ∑log(y/d)=∫Ψ(t)dt/t；负 z 或 z≤3 仍可数 1。16 组精确积式核对。|
|G1|G12|`optimal_square` SieveSquare:31|通过|约数闭、平方自由、含 1 确保 Gram>0。反演给 λ₁=1、模≤1、值 1/G，f(1)=0 给正交。174 个闭支撑核对。|
|G2a|G13|`full_gram` SieveSquare:40|通过|R=1 时 d<R 给 G=0。S1 的 φ 前缀至 10⁶ 和 Euler 尾重跑，截距在 (1.3325323,1.3330776)，误差系数 <11.028，有限上超量 <1.470757。足以给实际三式。|
|G2b|G13|`restricted_gram` SieveSquare:49|通过|禁用 p 满足 C≤p<R，写 d=pm，以全部 m<R/p 扩大扣额；R>C² 时允许重复扣。C=R 时扣款为空。|
|G3|G12|`joint_singleton` SieveSquare:58|通过|首事件平方取 1，单标记事件取 (1+λp)²，未支撑 p 取 λp=0。K≥W−w(q)≥0，正部的剩余逐 p 明列。|
|G4a|G14|`lcm_group` SieveSquare:71|通过|给每对 (i,j) 按同一 lcm 分组；系数保留符号，空支撑也成立。|
|G4b|G14|`gcd_separate` SieveSquare:78|通过|莫比乌斯除数和逼出 g=gcd(i,j)，分离后模数 ge²ab。S⊆[1,M] 排除零；对非恒 F 的有理样例重排一致。|
|G4c|G14|`lcm_box_L2` SieveSquare:95|通过|X/2<m≤X 强制两原轴 >R/2^(j+1)。三种入侧方式给 w²3^ω 的系数界，平方后分别用八次调和前缀与 p≤97 的 Rankin 修正。深盒可空。|
|G5|G15|`signed_moments` SieveSquare:111|通过|固定 u,v 后单属素数局部式为 1−pX，共有素数为 1+p(p−2)X。乘 pʲ 得源码的折扣，p=2 也对。174 个约数闭支撑的 j=0,1 两矩均精确通过。右侧还不是可代账的数值。|
|F2a|G16|`residue_mass` SieveSquare:161|通过|硬窗右闭计地板差，两端同移 −r/d；梯形对同一短窗平均。1,980 个有理同余／窗例含 δ=0、1/2、右端整数。|
|F2b|G16|`lattice_smooth` SieveSquare:126|通过|锯齿原函数振幅 1/8，两端各付 d/(8δh)，另可用硬误差 ≤1；δ、h、d 均正。|
|F2c|G16|`phase_block` SieveSquare:147|通过|硬窗枚举每个整数结点左右值，原函数每格为二次式。Σa/d=0 时格上线性，Lean 的零除不会漏内极值。84 组有符号样例通过。|
|W3|G07|`bad_square_bound` SieveSquare:171|通过|小 p 的 h/p²+1、两种权上盖及大 p 固定商的唯一性均有对应收费。z−1≥e 确保积分的单调域；δ=0 可用硬窗。48 个窗浮点检验。|
|B1|G17|`vaalerBound` Oscillation:24|通过|F5 成对合并 ±k 得负正弦和，Fejér 核含常数 1。所有整点锯齿等于 −1/2，两侧误差恰为 1/2。|
|B2|G18|`oddPoisson_bound` Oscillation:40|通过|对 f(t)=−G/(2t+1)，两端导数为 α=2G/U²、β=8G/U²。时间整数盒左开右闭，频率两端都开，与 Patel–Yang 引理 2.1 对应。U=6,G=9 恰排除 k=0，余差约 0.548142<5.19631。|
|B3a|G18|`oddStationary_bound` Oscillation:50|通过|零频付 1/(π min f′)，任意整频的二阶导数绝对值 ≥8G/U³，分成低导数区与两端得 4/√(πλ)。含空时间整数盒的四个积分算例。|
|B3b|G19|`spacing_bound` Oscillation:62|通过|fullAxis 为 (U,R]。相邻相位增量 G/[j(j+1)] 的间距 ≥2G/R³，符合 S2 TYPE_II §1，末项单付。实测含 R=1/2 空盒。|
|B4a|G19|`weightedSingle_bound` Oscillation:79|通过|Cauchy 后先把非负二阶矩扩到整轴，再展开；对角付整轴长度，异点的正倒数差调用 B3b。保留权的模与移位配对，可有大于 1 的合并系数。|
|B4b|G18|`oddSingle_bound` Oscillation:95|通过|U,V 都是上端。P 中 12Y/(U²V) 盖过 6G/U²，奇数间距至少 2，零频付 1+log V。U=11,V=8,Y=103 时和模 <1.174、四项上盖 >39.83。|
|B5a|G20|`originalHard_bound` Oscillation:146|通过|两端常频在原支撑上付 Σabs(w)/(K+1)；主项用有符号变换差，Fejér 用绝对原权两端。小例 K=1,2,5 均通过。|
|B5b|G20|`hardFourier_bound` Oscillation:151|通过|单频上盖对全相位区间和所有受控分离权成立；低频差分乘 u₀/u、v₀/v 后仍在该类。Fejér 两端全付。|
|B6|G20|`smoothFourier_bound` Oscillation:166|通过|s>0、l≥0、盒上端≥正下端；低频差分、高频平移积分的因子均可分离，四个相位在 [X,X+l+s]。Summable 为显式付尾前件；有理原函数小例左边 9298/11025。|
|F1a|G24|`wheelMask_bound` Wheel:47|通过|取实际因子掩码，项的无重复素数乘积整除 m 当且仅当其支撑包含于掩码。空掩码、负权和 m=0 均兼容。|
|F1b|G24|`wheelLP_bound` Wheel:55|通过|d 倍数的商窗含 floor 或 ceil(width/d) 个连续整数；(d,W)=1，负系数用下价，正系数用上价，整数结论可安全下取整。21 个宽度乘 61 个起点精确通过。|
|T2a|G21|`band_geometry` Band:75|通过|τg=1+ε，log(1+2exp(−L/2))≤2exp(−L/2)<εL，故实际最后整数 <D^g；同一行给 Valid 与正单位。V7 的端点条件已落实。|
|T1a|G22|`combineOuter` BandsLedger:109|通过|D>1 保证切点保序，半开格恰分 primeBand，重复相同单位直接求和。空块列只在两端相等时过关。|
|T2b|G22|`freezeAbel` BandsLedger:119|通过|首尾付 abs(h首)、abs(h末)，相邻结点付 abs(h左−h右)；正指数与 D>1 给 loglog 差为 log(hi/lo)。含结点素数的有理检验通过。|
|L8|G22|`block_of_singletons` BandsLedger:148|通过|按 q∣m 的同一 markCharge 有限换序；格质量为严格素数前缀之差，非负单位允许加上非负整格费。|
|T1b|G22|`block_of_signed` BandsBranches:59|通过|逐素数留下的 remainderAt 和整块支付的是同一表达式；每块只收一次。三种有限和装配用 n=3 的结点示例核得 109/3。|
|U2k|G22|`highKnotSound` BandsTasks:67|通过|t=lo·τ·e≥7，当前 log cut≥t；单端预算取 5/2、1、21/100。对数反验要求严格 0<格左端<格右端；就算计划空，末端也检查。|
|L1|G23|`finiteTagDomain` Low:15|通过|枚举 3≤p≤65536，严格前乘积的唯一最大点 p=19373，值 <1.122741272<1.123。全连续 31 行的筛顶上包都在域内。|
|L2|G23|`continuousTagRatio` Low:20|通过|对 0<u≤v，tW(t)=min(t,c) 非减且 W(v)>0。top≤0 的特例无测试点，实际 top>0 有非平凡实例。|
|L3|G24|`wheelCap_sound` Low:30|通过|用 s mod M 的相位取 sup，M>0。实际轮 1、2、6、30 及零宽度均查过。|
|L4|G24|`squareSplit_sound` Low:48|通过|小平方商长度至多 (2n+p²−1)/p²，轮素数都 <z；大平方 p≥T+1，固定商 j≥2 后开平方根窗宽 <1。j=1 对应纯平方，原开窗内没有。测试含 T=0,1。|
|L5|G23|`allTagColumns` Low:67|无法判定|31 行的两笔对象是真实根和、真实标记和。第 1 行标记下界 0 可平凡给出；第 7 行要求 0.00513306>0，n=59875 实算 >0.03182667。标签期望、实际支撑和奇格余项对全部 n 的接合未独立完成。|
|L6|G24|`allTagBadCap` Low:80|无法判定|31 个 b 均向上包原坏价，目标为真实 badTotal。两个实窗均过。small 的轮／大平方拆分与 finite 的素数平方前缀须各自达到固定 b，换个仍能使总账为正的较松 b 不足以证原叶。|
|L7|G25|`hybridLowGrant` Low:90|无法判定|七行都要求真实净正和。首行左端 z≈110.45、Z≈482217.24，原标签门槛检查 Z；两个 some 0 偏移为总水平 1/2。已核七个球及适用域，仍缺全域正部到窗口的桥。|
|L9|G25|`lowOuterReceipts` Low:104|无法判定|每行 ∃收据 ∀n ∀实际 q。38 行 Abel 账全过、两实窗逐 q 过、[105,108] 另有独立账面再建。轮与平方方法标签可互换，真实 singletonPaid 与 Knots 不能省略。|
|T2c|G26|`tail_power` Bands:58|通过|L≥L₀>0 且 k≤dL₀，Lᵏexp(−dL) 非增；d=0 强制 k=0。原射线还需处理逆对数和 Gram 截距。|
|U1a|G27|`s5RootPrices` Bands:77|无法判定|九个固定根价均向下包 base−root_abs−root_extra；S5 根的 Buchstab 扣回有对应栏。所有窗口的根筛和、扣回和余项未独立重建。|
|U1b|G27|`s5MarkedPrices` Bands:82|无法判定|九个标记价均向下包 positive−positive_abs−positive_B。p∣d 时仍数 pd∣m；须对共同水平的标记轴给普遍下界，不能只从净总额扣出。|
|U1c|G27|`s5BadPrices` Bands:87|通过|九个硬窗行满足 W3 的 z 前件。用 log(z−1)≤aℓ，ℓ/(exp(aℓ)−1) 及尾项 ℓ(1+exp(−L/2))exp(−L/6) 在此域递减。九个左端的 Arb 上包均小于各自 bad。|
|U1d|G27|`middlePositiveTable` Bands:95|通过|按 S7/S8 的逐窗估计，三笔可同时对全行取有理界。逐行复跑 54 个 S8 平滑候选及 17 个 S7 的 g=11 候选，分母 10¹⁴ 向外取整后 71/71 仍达各自 grant。[226,228] 另有 V7 独立分项。判定依赖原书面分析，数值重放本身不证明 Sound。|
|U2t|G28|`registerOuterPlan` Bands:116|无法判定|80 行（含射线）的逐 q 高度和整块振荡均为真窗量。[339,340] 有两种 Rosser 各 14 块、三种 Fourier 共 84 块，另有 10 绝对块、53 轮块。[468,469] 的四类为 44/39/129/46；尾行为 43/14/57/4。未核成这 80 个 plan 的全称注册。|

### 整体缺口

**严格次数条件经过了真实调用链。** V7 在缩小高度 n=10⁶ 找到 m=1000000000009=29·66413·519217，使原冻结参数下修正权为正。识别反例所需的条件正是 m<D^g。骨架由 T2a 给 `n²+2n<D^g`，T1c 原样传给 A1b，A1b 在每个窗口成员上用 A0 得 `m≤n²+2n` 后调用 W1。V7 的这个例子不能满足正式行的次数测试。高段的 10⁻²⁴、低段各自的 ε 都进入同一 `r.kernel n`，没有在分栏时另取一套权。[V7 反例及严格区间](../V7_review_S8/window_notes.md) · [行几何](lean/LegendreP2/Skeleton/Band.lean) · [点态调用](lean/LegendreP2/Skeleton/SieveWeight.lean)

**收据哪里必须接触真整数。** `positiveTotal`、`negativeTotal`、`badTotal` 最终都是 `∑ m ∈ Finset.Ioo (n²) ((n+1)²), windowWeight … m * …`。`outerCharge r n q` 逐个检查 `q∣m` 后才取商。`stepCost` 是高度乘严格素数倒数和之差。高段 `price` 和 `osc` 同用一个 `remainderAt`，前者逐 q 留下有符号差，后者将该差在整个半开素数块上求和。低段 L9 直接要求每个真 q 的一侧上界。没有一项通过比较 grant 和 cost 就自动取得。空负计划需要 `blocksFit b [] U`，即 `b=U`，实表却有 `b<1/3<U`。所有低段已用 `n=⌈exp(lo/2)⌉` 验过非空；80 个高段各在首个单位 L 区间内就有整数 n。这里也没有利用 `OnRow` 的空域。[窗口定义](lean/LegendreP2/Skeleton/SieveWeight.lean) · [账本定义](lean/LegendreP2/Skeleton/BandsLedger.lean) · [有符号模型](lean/LegendreP2/Skeleton/BandsBranches.lean) · [注册字段](lean/LegendreP2/Skeleton/BandsTasks.lean)

**表格自洽和逐窗语义可以分开做反向测试。** 单独对一条 grant=1 的示意行取 root=1、marked=bad=0，`PositiveReceipt.check` 返回真，即使根部真实值为零、单位为一，该字段本身也不会报错；`RootJob` 会拒绝。再如两个窗口的归一化 (root,marked,bad) 分别为 (1,0,0)、(0,1,0)，逐窗净额都是 1，却无法由这两组值取一套 `root+marked−bad≥1` 的统一三栏。这是对错误推理的反例。实际 U1d 已找到了 71 组同窗、全行有效候选。低段混合分支 `LowRow.pricesFit` 直接返回 true；L11 在调用 L9 后把“wheel 或 phaseSquare”证明丢弃。将合格的 L9 收据全部重标为 wheel 不改变其数学效力。若还要验指定算法的出处，可令每个方法携带轮掩码或平方支撑及对应 `paysStep` 证明；若只要真窗界，保留 `singletonPaid` 即足够。`LowRow.rootOffset/markedOffset/outerGrid/fineGrid/levelStep` 存在于行值中，但两笔和、覆盖检查及格价检查都不读取它们。`smallWheel` 另参与 Taylor 项数选择。[Low 的检查与装配](lean/LegendreP2/Skeleton/Low.lean) · [低表](lean/LegendreP2/Skeleton/LowData.lean) · [高表](lean/LegendreP2/Skeleton/BandsData.lean)

**G28 的最高风险在负价模型。** [226,228] 原程序单用逐点候选余量为 −0.0169124086869，改选 92 个逐点块和 17 个 Fourier 平方块后为 +0.00120339317916；重跑得整块振荡总费 0.0101349243985372。其中 14 块的 `share=1`，另 3 块 `share=361/400=(1−1/20)²`。实际 Fourier 只接大空间的该份额，小空间平方、交叉项、漏付的单标记和双标记留在逐 q 一侧。原支撑的 Fejér 常频须在展开 Möbius 或合并 lcm 之前按绝对原权支付。V7 的另一条估计在此行给正部 >2.82298778754297、负部 <2.81730552638281，确实分别跨过骨架 2.82196162、2.82075824。对 [339,340]、[468,469]、[950,∞) 也核过方法分布及总账，未逐一重建这三行的 `NegativeRegistration`。**建议的交付单位**是固定 `p : OuterPlan` 的 `p.check r = true`、各 job 的 `PrimeHeightJob` 及同一 job 的 `OscillationJob`；混合平方显式记录 (r,c,share)。只记录费用而没有参数，下一组不能辨认应支付哪个实际余项。[实跑 17 块及份额](band_outer226.log) · [V7 独立账](../V7_review_S8/independent_join.log) · [S8 CERT_S8 §3](../S8_close_seam/CERT_S8.md) · [V6 实际格审计](../V6_review_S7/certificate_audit.md) · [S5 原支撑常频](../V5_review_greaves/BILINEAR_AUDIT.md)

**G25 的低段见证已经可以定位到实格。** 前 31 行把原始主价和误差两栏同向取整为一列，总变差只会减小。精确检查首结点、末结点、内部高度变化、面积和半开覆盖；最小剩余预算约 1.544846332·10⁻⁹，在第 6 行。后七行按原方法得到 6,687 个 phaseSquare 和 2,425 个 wheel；回读时逐行与原日志方法计数一致。[105,108] 的原选择给 2.338424421201925198… < 2.33896936；另取 V8 独立细格给 2.32717540981684 以下。这里严格确认了有理冻结和费用方向。原程序中使每一价格对任意实际 n、q 成立的数学比较，还须在 L9 中交付。建议冻结每行的表 p，单列 `∀ n, … → p.Knots …` 和 `∀ n … e q, … → singletonPaid …`。L7 的坏平方和正部也不能由这个负账反推。[逐格重建与读回](low_hybrid_ledger.py) · [七行重放](low_hybrid_replay.log) · [读回核对](low_hybrid_readback.log) · [原 V8 导出范围](../V8_review_S9/freeze_ledger.py) · [S9 逐点计价](../S9_below_130/audit9.md)

**G23/G24 正价与坏价。** 用整数分解、精确梯形权和 Arb 对两个完整平方窗直接计数，以单位质量归一后，n=11790 的 (根,标记,坏,外扣) 为 (1.425474382,0,0.004668252,0.552217551) 附近，n=59875 为 (1.621802685,0.031826675,0.004659548,0.745191014) 附近，界的正确方向均经球比较。一个量为零不使 L5 整条空真。L5/L7 显传 F2b 的抽象格点误差上界，却没显传将实际同余窗质量换为该误差的 **F2a**。L9 的 `wheel` 参数只是 L3 的全相位上界；采用有限 LP 的格还需 G24 的 F1b 和该轮的两个检查。G23/G25 单独开工时可显传这些精确前件，整合时以已证的 F2a/F1b 消去。纯数表不能代替同余恒等式。一个具体的预算误用是用 F1 的可选普通坏平方价替换 [32,35] 冻结价，余量变成 −0.08255；即使 [35,37] 换价后仍为正，也不能证明原 L6 较小的 badCap。[独立实窗](low_checks.log) · [S9 正栏及分支](../S9_below_130/PROOF.md) · [V8 实窗复审](../V8_review_S9/REPORT.md) · [V9 独立复审](../V9_review_S9_second/REPORT.md) · [F1 换价试验](../F1_lean_design/check_s9_standard_square.log)

**G27 的三栏见证。** S8 的 `smooth_positive.candidates` 在全行固定的候选中分别选根和标记，再扣同曲率的坏价。S7 的 `finite_positive` 用同一整行的标尺，固定选择 g=11 即可重取三栏。两者覆盖全部 71 行，按分母 10¹⁴ 向外整。[200,204] 的 (root,marked,bad) 分子为 (256957037101734,27765171241152,78390304103)；[226,228] 的分子为 (256984901881045,25240143333032,28882266904)。三条曲率 13/10 行的正价与坏价同时换权。U1d 的存在顺序在这批数据上可实现；按原文的全域筛界，上述数值可以承担相应 Job。U1a/b 的九个 S5 分栏则逐一核对了原日志的舍入，未另行独立重放全部根扣回和标记内层。[71 组三栏及选择](middle_positive.tsv) · [分栏复算脚本](inspect_band_prices.py) · [S8 正部源算法](../S8_close_seam/smooth_positive.py) · [S7 正部源算法](../S7_close_to_130/extension_certificate.py) · [S5 筛和定义](../S5_greaves_end_to_end/MAIN_S5.md)

**G10/G11 的 RosserAPI。** R23 量化所有内部端点，首败以严格保留条件的否定定义，等号会失败。全连续例的唯一 p=3 在 v≥3/5 时失败，积分给 (2/5)/3=2/15；混合例 B=3,z=4,c=log 3,K=3/2,Y=27 的原子恰在等号，右端约 0.59519 大于 1/3。即使传负 Y，Lean 的 log Y=log(abs Y)，保留检验和筛比都只用该对数，实际证书 Y 为正。R4 的 `∀u≥2, lossLayer K 64 u≤N·rosserH u` 是需要证明的前件。R4 允许放很大的 N，但下游有限预算会失败。**应另交两种 K 的层表正确性**，包括步长 1/2048、按层左矩形有向取整、s=3 的分支、查询外端与实际第 64 层范数。R6 只组装八个字段，未给这些数值承诺。[R1 混合测度 §2](../R1_review_repair/audit_hybrid.md) · [R1 递推与尾](../R1_review_repair/audit_rosser_envelope.md) · [筛核复核与精确算例](audit_sieve.md)

**G13–G15 的 SelbergAPI。** G2a 的精细下截距和粗上截距均有依据。小半径的 φ 前缀、受限支撑的正数值分母仍要给界；如用 `R≤C²` 的精确单禁素数扣回，必须在每格证明域条件，G2b 在任意半径只给并集扣款。G5 的有符号局部消去在 p=2 尤其要保留，结论止于双有限和。正式 S7/S8 计价还用 210² 周期前缀、16 类的最大均值、Euler 尾、前 48 盒的精细 L² 界及深盒界。建议分别输出可给定 (R,C,j) 的数值矩上包和表解释，供 G25/G28 复用。S7 的带轮双侧精细 Gram 截距属于 `--large` 试验；冻结 17 行没有启用它，无需据此扩大正式派工。[S1 Gram 基界](../S1_greaves_explicit/SINGLETON.md) · [S7 实际细矩](../S7_close_to_130/JOINT_PROOF.md) · [V6 选用的分支](../V6_review_S7/certificate_audit.md) · [S7 可选范围 §三](../S7_close_to_130/EXTENSION_PROOF.md)

**G03 的 PrimeEstimates 各字段有明确消费域。**

- `h7/h11/h23` 各为严格前缀 H₋ 的单端界，双端作差消去 M，粗、细三档的双端常数为 5、2、0.42。G22 的 `highEndpointCheck` 对同一结点收单端费。60001 可以用 h11 定标；小于 exp 7 的素数跳前／跳后后缀最大值没有直接字段，G23/G25 等要另验有限表。I1 的 `FinitePrimeChecks.recip` 无 Dusart 参数，而 F8 有的有限倒数桥在 T 用 Dusart 给 M 定标，不能逐字套用。定义级数的独立 M 包络已足以重放 I1。可交无条件 M 界，或给 I1 增加 h 并同步改 I2/I4/I5/I7 的调用。
- `upper/lower/expLower` 约束 `F=exp(γ)·log x·V(x)`，下界从 285 起，增强下界用实际端点误差。转换到奇素数积要求筛顶 >2，使 `Vₒ=2V`。`dim` 是对 **两个可变端点**的严格比值，阈值检查的是较大端 v≥463181。它够生成冻结 K=1.00027 的混合势；小筛顶的 K=1 用 L1/L2 的全连续构造。
- `count` 给 `π(⌊x⌋)` 的 63/50 全前缀界，`halfBox` 给严格前缀相减的 [U/2,U) 计数。B2/B4b 的轴却是 (U/2,U]。合法域内取 U=20000000089，试除确认为素数，U/2 非整数，后一集合比前者多 1。**这否定的是直接等同两个集合**。在 I6 固定原 b，取 U′ 从右趋于 U；临近时 [U′/2,U′) 的有限素数集恰为目标右闭盒，上界连续，无须另加 1。F8 已有从 Dusart 出发、b>23 的闭盒子集版；从骨架 I6 的 b≥23、只传 h23 的签名出发，还可按左连续 Abel 公式直接证。F8 的两个定义需用有限集外延和实数结合律接合。

九个字段足以提供所列通用素数估计。它们不包含小端有限误差表、局部轮证书、每格分母、每个频率的代价或某个真实整数窗的价格。[PrimeEstimates 全字段](lean/LegendreP2/Skeleton/Inputs.lean) · [F8 已证范围](../F8_prime_estimates/REPORT.md) · [F8 半盒的实际前件](lean/LegendreP2/Primes/HalfBox.lean) · [L0b 消费清单](../L0b_minimal_inputs/INPUTS.md)

**G18–G20、G26 的剩余工作。** B2 的右闭时间盒、开频带和常数来自 Patel–Yang 引理 2.1 的特例，B3a 另管积分。B5/B6 的结果只在传入全盒、全相位、允许重新加权的 `FrequencyMajorant` 时给价，B6 还要付无穷和的可和性与数值尾。正式分支要分别给 q×lcm、ge² 两种布局的系数和频率矩。T2c 控制 `CLᵏexp(−dL)`，正的半整数幂可先平方；d=0 时 k=0 的结论完全没有证明 1/L 的衰减。[950,∞) 有 4 个绝对块，原日志明确记最小 absolute 幂隙为 0。原账还压 `ℓ/(g₁ℓ+d′)²`、有限／无穷右端的受限 G 截距以及几何和的增长。建议 G26 对尾行实际选用的各非负费用交付 `∀ L≥950, feeᵢ(L)≤capᵢ`，连同零隙条件，供 U1/U2 注册时调用。一般 T2c 本身成立。[Patel–Yang 原文第 6 页](https://arxiv.org/pdf/2302.13444v1#page=6) · [S2 奇轴推导](../S2_bilinear_upgrade/PRIME.md) · [S7 频率矩](../S7_close_to_130/FOURIER_PROOF.md) · [S5 射线装配](../S5_greaves_end_to_end/ASSEMBLY.md) · [尾行实际日志](../S5_greaves_end_to_end/certificate_s5.log)

### 36 条已写定理的证明体

“净”表示对**这条带原有前件的声明**打印公理未见 `sorryAx`。“依叶”表示其当前传递闭包含占位，证明体本身已写。净的条件引理仍需调用者提供其中的数学前件。

|编号|已写定理|公理审计|实际完成的步骤与留给调用者的工作|
|---|---|---|---|
|A0|`window_end`|净|自然数恒等式和整数端点等价，无外部字段。|
|A3|`seam_lower`|依叶|用 A2 右半及 log 单调推到所有 n≥11790。|
|I7|`derive`|依叶|以 I1、I3、h 调 I2/I4/I5/I6，填齐九字段。唯一传入的项目外命题为 h。|
|C3a|`directCheck_sound`|净|解布尔检查，用素数 Ω=1 和乘法可加性给出实际整数见证。|
|C3c|`prefixWitness`|依叶|取 C3b 数组的 n−1 项，1≤n 排除截断歧义，用 C3a。|
|W2a|`lower_le_corrected`|依叶|W2 展开，用 W0 和指示非负舍去正对角。|
|A1a|`score_eq_sum`|净|同一窗、同一权的三笔有限和分配律。|
|A1b|`witness_of_score`|依叶|反设窗内无见证，A0 加 hend 给每个 m<D^g，W1/W2a 令每项非正，与真实窗分为正矛盾。|
|R6|`rosserAPI`|依叶|填入八条通用 Rosser 结论。归一化层表和 h64 具体数值尚由调用方给。|
|G6|`selbergAPI`|依叶|填十二条平方、格点、坏平方结论。没有自动定价 210² 的有限表。|
|B7|`fourierAPI`|依叶|用 B1–B6 组装通用不等式；各频率所需的具体价格、求和尾由注册者提供。|
|F1c|`wheelAPI`|依叶|将 F1a 传给 F1b；使用具体轮时仍要给 primalOK、boundsOK。|
|C4d|`degreeOK_of_test`|依叶|有理 Taylor 测试加 N1 得实数严格裕量。|
|T1c|`bandWitness`|依叶|T2a 提供正单位、窗末严格次数界；两侧真实 Bounds 乘 grant>cost 给 A1b。|
|C4|`chainCovers`|净|列表归纳处理闭区间、重叠、提前覆盖与无穷末行。|
|T1p|`PositiveReceipt.bound`|净|已知实窗三栏 Sound、非负单位和有理 check 后线性相加。Sound 仍需真实价格。|
|T1n|`NegativeReceipt.bound`|依叶|用 T1a 合并真实块、T2b 支付 Abel 跳差，再把 amount 接到行 cost；前件有 Knots 和所有 Block.Sound。|
|U1|`upperPositiveReceipts`|净|逐窗投影同一 PositiveRegistration 的三个 Job，无独立估价内容。|
|U2z|`pointwiseOsc`|净|pointwise 的余项按定义为零，非负预算可付；相应 price 必须独自覆盖全扣款。|
|U2|`upperNegativeReceipts`|依叶|解注册，U2k 给结点。逐 q 取 price，同一块取 osc 或 U2z，经 T1b/T1n 给真负和。|
|L0a|`positiveParts`|净|同一真实加权有限和在线性分配后分成根与标记。|
|L10a|`lowGeometryChecks`|净|内核验 38 行有理几何、严格 Taylor 测试与 pricesFit；混合行的最后一项恒真。|
|L10b|`lowTableChecks`|净|从上一项的 List.all 抽取成员；没有产生任何逐窗估计。|
|L11|`lowBounds`|依叶|正笔由 L5/L6 或 L7 支付；负笔取 L9 的同一收据和真实逐 q 界，再用 L8/T1n。|
|C4l|`lowChain`|净|有限判定核验 [75/4,130] 的行覆盖。|
|S9|`s9`|依叶|C4 选实际 L 所在行，取 L11 的真窗界和 T1c 的见证。|
|C4h|`upperCoverage`|净|按阶段执行覆盖布尔检查，固定 130、339、468 及射线。|
|C4r|`upperRowsChecked`|净|核验高段有理 Admissible、lo≥130 及 ε=10⁻²⁴。|
|C4s|`upperSlack`|依叶|把 130 处 48 项 Taylor 测试交给 C4d，得到实数严格不等式。|
|C4g|`upperGeometry`|依叶|以 ε 一致及左右两端的单调性给每个高段转移裕量。|
|U1.0|`s5PositiveChecks`|净|九个表项只验 grant≤root+marked−bad。真实界交给 U1a/b/c。|
|U1t|`upperPositiveTable`|依叶|S5 取固定表及三份真窗 Jobs；S7/S8 调 U1d。|
|U3|`upperBand`|依叶|取同一行的正负注册和几何；把实窗两侧交给 T1c。|
|U4|`stageWitness`|依叶|按闭覆盖选行并将同一整数 n 交 U3。|
|S875|`upperRay`|依叶|按 ≤339、≤468 分流，正好把两个等号分给 S8、S7。|
|Z|`main`|依叶|有限段取 C3c，其余由 A3 与 I7 后走 S9 或 S875。API 与收据都在内部构造。|

### 复现

以下是实际核验入口。在本任务根运行，Python 用公共约定的解释器；`audit_kernel.py` 通过标准输入运行审阅代码。审阅未改骨架或已有库。原项目中的取证脚本与原刊均只读。

```powershell
Push-Location lean
& "$env:USERPROFILE\.elan\bin\lake.exe" build LegendreP2.Skeleton.Main
Pop-Location
$reviewPython = 'D:\UGit\AI4S\.venv\Scripts\python.exe'
& $reviewPython -X utf8 -B audit_kernel.py
& $reviewPython -X utf8 -B audit_primitives.py
& $reviewPython -X utf8 -B ..\F8_prime_estimates\finite_replay.py
& $reviewPython -X utf8 -B audit_sieve.py
& $reviewPython -X utf8 -B low_checks.py
& $reviewPython -X utf8 -B low_hybrid_ledger.py --official
& $reviewPython -X utf8 -B low_hybrid_ledger.py --readback
& $reviewPython -X utf8 -B audit_bands.py
& $reviewPython -X utf8 -B inspect_band_prices.py --collect
```

按 F1 索引核比源码，另用 `#check` 和 `rfl` 检了主签名／Good 等价，抽查了 `tagDensity`、`classWeight`、`sharedDiscount`、`vaalerPoly`、`spacingPrice` 与显式实数强转定义相等。`selbergCoeff` 的 `j/d` 是在 `d∣j` 的筛选内作自然数除法；G4b 的 `ge²ab` 本就应是自然数。各小实验的详细参数和原始输出见相应底稿。[筛核脚本与日志](audit_sieve.log) · [低段审阅](audit_low.md) · [高段审阅](audit_bands.md) · [有限素数重放](finite_replay.log) · [高段与 Fourier 实例](audit_bands.log)

## 3　证据等级

|等级|覆盖范围|
|---|---|
|严格|本地 Lean 编译和声明／公理审计、主签名和 Good 的定义等价；原文与输入的逐字段比对。118 行有理几何／预算转录、素数表到 T、11,789 个前缀见证、φ 前缀与 Euler 尾、标签纪录、R23 两个端点例、小支撑矩、格点与轮的整数／有理实例、注明的 Arb/acb 包络。数值证书部分的严格性限于实际重放的不等式及其明示输入。|
|严格，限账本层|38 行 36,301 个低段 Abel 细格的有理装配；两个真实低窗的逐 q 检查；71 个中段三栏候选的有向取整；[226,228] 选中 17 块的份额与振荡上盖计算。这些层次之间的全称筛法桥接不能由样例外推。|
|浮点|4 个曲率、每个 32,767 个 m 的 Greaves 点态实测及 W3 的 48 窗样例是反例搜索。候选算法可用浮点选支，最终用于判正／判价的比较单独用有理数或球。|
|书面证明未复核|除文中给出的独立推导、重放范围外，S5/S7/S8/S9 的全程解析证明和 V5–V9 的完整底层计算未重新逐行复验。R23 的连续乘积测度、R4 的全层表及 Fourier 分析的逐步 Lean 实现尚未见无占位证明。|
|未核实|七条整体判为「无法判定」的全称命题：L5、L6、L7、L9、U1a、U1b、U2t。特别是 `∀n∀q` 的实际价格及整个无穷尾的注册。没有执行替换全部占位后的多内核验证。|

## 4　未完成与风险

目前没有要求因**已证伪的叶子**而停工的组。最可能耗费重复工作的地方是 G11 的真实尾范数、G14/G15 的可用于定价的矩、G26 的逐项射线上包，以及 G23/G25/G27/G28 的真实窗接口。按上面的具体字段交接，可以在各组整合前逐层查出缺了哪笔费用。高段三表仅算 grant−cost 的最小有理差分别为 60169/50000000、6007/100000000、6121/50000000，低段为 175457/25000000。尤其 [339,340] 的小正差不能吸收一笔未经估计的余项。[高段表对照](audit_bands.log) · [低段表对照](low_checks.log)

**最终判定：是。** 按当前陈述，以 Mathlib 与许可公理证完全部叶子，实际替换主干闭包中的占位，消去各组临时项目内前件，再对同一入口核查公理，所得就是**以 Dusart 2018 定理 5.6 为唯一外部输入**的主定理的诚实证明。定义、收据或已写装配没有另开一个只检查数字就能推出见证的入口。眼下可交付的是这项归约的审阅，以及上面标明范围的核验结果；全域筛法叶子和最终无占位的多内核验收仍待完成。
