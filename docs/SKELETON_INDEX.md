# 骨架引理与派工索引

这是早期的骨架任务索引；下文所称“主定理”和占位数指该历史骨架。两条公开定理及其实际依赖见[当前审计](lean-audit/README.md)。

主定理为 **LegendreP2.Skeleton.main**。逐文件对照共 103 条具名 theorem，其中 67 条保留占位，36 条已有证明体或可判定检查，按 29 组派工。Inputs 文件的共同前缀是 LegendreInputs，其余均为 LegendreP2.Skeleton。文件名链接到源码，数据文件不声明定理。编号用于跨组引用。

## 读取方法

每行给出直接调用或实现时所需的数学前件。带显式前件的引理可立即在冻结接口上开工，最终合入时须消去全部项目内前件。规模是预估手写 Lean 行数，排除见证字面量；“已写”指已有证明体或有限检查，依赖含占位时整个结论仍有条件。审阅某个任务时应同时核对该组的参数域、端点和符号。

## 并行任务

|任务|负责范围|交付及验收重点|
|---|---|---|
|01|区间数值（对接 F4）|实现正参数 Taylor 下界、缩域及有理盒算术的语义；验正/负倒数、跨零拒绝、以 exp 反验 log 两端。|
|02|自然数证书（对接 F2）|优先接 F2 的 small_range 或转出 DirectWitness。核表长和两端；双链是独立备选，可先测一个末块。|
|03|有限素表及接缝|分段到 T=2278383，定点和、M 的严格区间和每个素数的双侧跳点；两整数的 log 界单独交付。|
|04|倒数和与计数|接 Dusart56 和有限桥，实现三档、π 和半盒，给严格/含端点之间的转接。|
|05|筛积及维数|证明乘积对数的高次幂尾，覆盖小小、小大、大大三种端点；输出混合树用的封装。|
|06|Greaves 检出（对接 F3）|按重数验证无合格对/有合格对/坏平方三种情形；权公式含行自己的曲率。|
|07|Buchstab 与坏平方|给原权、降阶权和额外平方对角的等式；验证坏平方按最小因子扣费，再接存在性证明。|
|08|混合势|重放 B=463181 的奇素标签纪录并证明所有内部端点，不只证明固定筛顶的比值。|
|09|固定 Rosser 树（对接 F7）|逐点上下树及密度首败分解；以最小整数/首个失败子集检验奇偶方向。|
|10|连续标签比较|有限乘积积分、首败层与 R_K 正算子；K=1 及混合实例共用，保留奇层 s<3 分支。|
|11|Rosser 表与支撑|64层左矩形、范数尾、0.10331Y 支撑及平方自由光滑模数计数；用输入引用的同一筛端。|
|12|Selberg 最优平方（对接 F6）|约数闭集的反演、1/G、单点剩余；如用混合平方，另验证嵌套空间正交与交叉费用。|
|13|Gram 与前缀|完整 Gram 的显式截距和误差，受限 Gram 的全半径并集扣款，另做 r≤2c 的精确扣款实例。|
|14|两种双轴|同 lcm 聚合的 L² 界与互素 Möbius 分离分别实现。用 R=17,C=11 的合并权反例作回归。|
|15|带符号矩|零/一阶 lcm 绝对矩，210² 类和 Euler 尾。保留 q×lcm 与 ge 两种布局各自的幂次。|
|16|格点与相位|硬窗残差、同余类梯形平均、单模收费、周期相位极值；模 1 和整数跳点须通过。|
|17|Vaaler（对接 F5）|余弦 Fejér 核、正弦多项式、系数及所有实点的误差界，核对 ψ(整数)=−1/2。|
|18|奇格 Poisson|右闭奇半盒、开频带、两阶积分界与奇格四项单频式；用共同的 U,V 上端。|
|19|倒数相位与一般盒|离散间距、对非对角逐对计价、加权 Cauchy。允许内外换轴及大于 1 的 lcm 合并系数。|
|20|总 Fourier 费|原支撑常频、硬窗有限频的完整候选、梯形加权无穷和。提交三种频率矩的尾界。|
|21|行几何与闭段覆盖|验证有理参数、次数裕量和正单位，含重叠、严格窗端和无右端行。|
|22|外层格与 Abel|固定公共半开格，证明原负荷精确分割、局部余项相消，首尾和高度跳跃付费。|
|23|S9 全标签正栏|31 行重放根与标记；c=1.123，筛顶 c/Vₒ(Z)。应能独立选零树。|
|24|S9 小轮/坏平方|任意相位的轮容积、短商、大平方的唯一商；所有轮素数低于适用筛端。|
|25|S9 接合|七个混合正栏、38 行轮/平方负格、漏付二标记及 H₋ 低端表；先做 [46,50] 和 [105,108]。|
|26|S5 射线|证明逐项对所有 L≥950 单调或有统一上包，包括零幂隙/逆对数和受限 G 的截距。|
|27|S8/S7/S5 正栏|可按 23/31、17、9 行分片，复用混合标签，分别认证根、标记、曲率与坏平方。|
|28|S8/S7/S5 负栏|按逐点轮/平方、lcm Fourier、ge Fourier、奇 Rosser 分工，再按整格及跳点装配；首批选 [226,228]、[339,340]、[468,469]、尾行。|
|29|全称入口与终审|独立核对闭段并集、唯一外部命题与最终 axioms。冻结后用本文件对照替换全部叶子。|

## 全部引理

### [Core.lean](lean/LegendreP2/Skeleton/Core.lean)

|编号|Lean 名|前件|规模（行）|可否独立开工|任务|
|---|---|---|---:|---|---|
|A0|`window_end`|自然数环|已写|已有证明体|02|
|A2|`seam_bounds`|N2或F4.log|15–50|可，前件按左栏接口|03|
|A3|`seam_lower`|A2,log单调|已写|已有证明体|03|

### [Numeric.lean](lean/LegendreP2/Skeleton/Numeric.lean)

|编号|Lean 名|前件|规模（行）|可否独立开工|任务|
|---|---|---|---:|---|---|
|N1|`expLowerSum_sound`|Mathlib.exp级数|30–90|可独立|01|
|N2|`expBox_sound`|N1|100–250|可，前件按左栏接口|01|
|N3|`checkOp_sound`|N2,有序域|180–400|可，前件按左栏接口|01|
|N4|`primeBitOK_sound`|Nat.Prime|20–60|可独立|02|

### [Inputs.lean](lean/LegendreP2/Inputs.lean)

|编号|Lean 名|前件|规模（行）|可否独立开工|任务|
|---|---|---|---:|---|---|
|I1|`finitePrimeChecks`|N3,N4|1500–3500|可，前件按左栏接口|03|
|I2|`endpointTiers`|I1,Dusart56|120–320|可，前件按左栏接口|04|
|I3|`productCorrection`|Euler级数与望远镜尾|350–800|可，前件按左栏接口|05|
|I4|`productEstimates`|I1,I3,Dusart56|500–1400|可，前件按左栏接口|05|
|I5|`globalPrimeCount`|I1,Dusart56|350–750|可，前件按左栏接口|04|
|I6|`halfBoxEstimate`|I2(23档)|180–420|可，前件按左栏接口|04|
|I7|`derive`|I1–I6|已写|已有证明体|04|

### [Prefix.lean](lean/LegendreP2/Skeleton/Prefix.lean)

|编号|Lean 名|前件|规模（行）|可否独立开工|任务|
|---|---|---|---:|---|---|
|C3a|`directCheck_sound`|cardFactors_mul及素数取值|已写|已有证明体|02|
|C3b|`directPrefixData`|见证表,Nat.Prime|200–900|可独立|02|
|C3c|`prefixWitness`|C3a,C3b|已写|已有证明体|02|
|C3d|`primeBlock_sound`|C3a,双链检查器|180–400|可，前件按左栏接口|02|

### [SieveWeight.lean](lean/LegendreP2/Skeleton/SieveWeight.lean)

|编号|Lean 名|前件|规模（行）|可否独立开工|任务|
|---|---|---|---:|---|---|
|W1|`greaves_pointwise`|因子多重集,Valid|1300–3200|可，前件按左栏接口|06|
|W2|`buchstab_diagonal`|最小素因子两次分解|900–2200|可，前件按左栏接口|07|
|W0|`greaves_nonneg`|Valid,rpow/log|40–90|可，前件按左栏接口|06|
|W2a|`lower_le_corrected`|W2,W0|已写|已有证明体|07|
|A1a|`score_eq_sum`|加权有限和|已写|已有证明体|07|
|A1b|`witness_of_score`|W1,W2a,A1a|已写|已有证明体|07|

### [SieveRosser.lean](lean/LegendreP2/Skeleton/SieveRosser.lean)

|编号|Lean 名|前件|规模（行）|可否独立开工|任务|
|---|---|---|---:|---|---|
|P4a|`hybrid_record`|N3,N4,有限奇素表|200–600|可，前件按左栏接口|08|
|P4b|`hybrid_ratio`|I4,P4a|300–750|可，前件按左栏接口|08|
|R1a|`rosser_pointwise`|严格前缀树,有限容斥|1200–2600|可，前件按左栏接口|09|
|R1b|`first_failure`|R1a的首败分解|600–1400|可，前件按左栏接口|09|
|R23|`averaged_boundary`|R1b,标签积分,P4b或L2|3000–6500|可，前件按左栏接口|10|
|R4|`envelope_tail`|R23的递推,几何尾|900–2500|可，前件按左栏接口|11|
|R25|`tag_support`|六种末端,N3|400–1100|可，前件按左栏接口|11|
|F3|`smooth_support_count`|log乘积,平方自由计数,N4|600–1500|可，前件按左栏接口|11|
|R6|`rosserAPI`|R1a,R1b,R23,R4,R25,F3,P4a,P4b|已写|已有证明体|11|

### [SieveSquare.lean](lean/LegendreP2/Skeleton/SieveSquare.lean)

|编号|Lean 名|前件|规模（行）|可否独立开工|任务|
|---|---|---|---:|---|---|
|G1|`optimal_square`|有限反演,Selberg对角化|1000–2800|可，前件按左栏接口|12|
|G2a|`full_gram`|N3,N4,Euler尾,φ前缀|1400–3300|可，前件按左栏接口|13|
|G2b|`restricted_gram`|G2a的对象,坏素数并集|380–950|可，前件按左栏接口|13|
|G3|`joint_singleton`|G1,W1的标记,互斥|650–1500|可，前件按左栏接口|12|
|G4a|`lcm_group`|有限纤维分组|100–260|可，前件按左栏接口|14|
|G4b|`gcd_separate`|Möbius约数和|700–1800|可，前件按左栏接口|14|
|G4c|`lcm_box_L2`|G1,G4a,平方自由指派|800–2000|可，前件按左栏接口|14|
|G5|`signed_moments`|G1,G4a,素数局部因子|1200–3100|可，前件按左栏接口|15|
|F2b|`lattice_smooth`|锯齿周期原函数|350–1000|可，前件按左栏接口|16|
|F2c|`phase_block`|F2b,相位跳点,周期极值|650–1650|可，前件按左栏接口|16|
|F2a|`residue_mass`|A0,半开格点计数|240–650|可，前件按左栏接口|16|
|W3|`bad_square_bound`|W0,小平方/大商分解|800–1900|可，前件按左栏接口|07|
|G6|`selbergAPI`|G1–G5,F2a–c,W3|已写|已有证明体|15|

### [Oscillation.lean](lean/LegendreP2/Skeleton/Oscillation.lean)

|编号|Lean 名|前件|规模（行）|可否独立开工|任务|
|---|---|---|---:|---|---|
|B1|`vaalerBound`|三角插值,Fejér非负|1800–4200|可，前件按左栏接口|17|
|B2|`oddPoisson_bound`|奇轴有限Poisson|1800–4200|可，前件按左栏接口|18|
|B3a|`oddStationary_bound`|驻相/分部积分|600–1500|可，前件按左栏接口|18|
|B3b|`spacing_bound`|离散倒数相位间距|700–1700|可，前件按左栏接口|19|
|B4a|`weightedSingle_bound`|B3b,加权Schwarz|500–1200|可，前件按左栏接口|19|
|B4b|`oddSingle_bound`|B2,B3a,奇轴支撑计数|800–2000|可，前件按左栏接口|18|
|B5a|`originalHard_bound`|B1,原支撑有符号/绝对变换|130–350|可，前件按左栏接口|20|
|B5b|`hardFourier_bound`|B1,整盒单频majorant|700–1700|可，前件按左栏接口|20|
|B6|`smoothFourier_bound`|四端积分,整盒单频majorant|900–2300|可，前件按左栏接口|20|
|B7|`fourierAPI`|B4a,B4b,B5a,B5b,B6|已写|已有证明体|20|

### [Wheel.lean](lean/LegendreP2/Skeleton/Wheel.lean)

|编号|Lean 名|前件|规模（行）|可否独立开工|任务|
|---|---|---|---:|---|---|
|F1a|`wheelMask_bound`|有理掩码逐子集验收,Nat.Prime|180–420|可独立|24|
|F1b|`wheelLP_bound`|F1a,整周期上下计数|280–750|可，前件按左栏接口|24|
|F1c|`wheelAPI`|F1a,F1b|已写|已有证明体|24|

### [Band.lean](lean/LegendreP2/Skeleton/Band.lean)

|编号|Lean 名|前件|规模（行）|可否独立开工|任务|
|---|---|---|---:|---|---|
|C4d|`degreeOK_of_test`|N1,DegreeTest|已写|已有证明体|21|
|T2a|`band_geometry`|A0,次数裕量与有理几何|110–200|可，前件按左栏接口|21|
|T1c|`bandWitness`|T2a,A1b,有向上下预算|已写|已有证明体|21|
|C4|`chainCovers`|chainCheck,列表归纳|已写|已有证明体|21|

### [BandsLedger.lean](lean/LegendreP2/Skeleton/BandsLedger.lean)

|编号|Lean 名|前件|规模（行）|可否独立开工|任务|
|---|---|---|---:|---|---|
|T1p|`PositiveReceipt.bound`|三个同窗栏,有理检验|已写|已有证明体|22|
|T1a|`combineOuter`|半开素数分块与有限和重排|200–450|可，前件按左栏接口|22|
|T2b|`freezeAbel`|I2的H₋端点,有符号Abel,log幂|250–650|可，前件按左栏接口|22|
|T1n|`NegativeReceipt.bound`|T1a,T2b|已写|已有证明体|22|
|L8|`block_of_singletons`|半开格,逐q上界求和|110–260|可，前件按左栏接口|22|

### [BandsBranches.lean](lean/LegendreP2/Skeleton/BandsBranches.lean)

|编号|Lean 名|前件|规模（行）|可否独立开工|任务|
|---|---|---|---:|---|---|
|T1b|`block_of_signed`|L8的分割,逐q及整格同一余项|160–350|可，前件按左栏接口|22|

### [BandsTasks.lean](lean/LegendreP2/Skeleton/BandsTasks.lean)

|编号|Lean 名|前件|规模（行）|可否独立开工|任务|
|---|---|---|---:|---|---|
|U1|`upperPositiveReceipts`|同一回执的RootJob/MarkedJob/BadSquareJob|已写|已有证明体|27|
|U2k|`highKnotSound`|I2,N1,整格log及端点误差|180–430|可，前件按左栏接口|22|
|U2z|`pointwiseOsc`|逐点候选的零余项,非负预算|已写|已有证明体|28|
|U2|`upperNegativeReceipts`|U2k,U2z,T1b,T1n,同一计划的逐q/整格作业|已写|已有证明体|28|

### [Low.lean](lean/LegendreP2/Skeleton/Low.lean)

|编号|Lean 名|前件|规模（行）|可否独立开工|任务|
|---|---|---|---:|---|---|
|L1|`finiteTagDomain`|N3,N4,奇素积至65536|180–430|可，前件按左栏接口|23|
|L2|`continuousTagRatio`|初等势函数min|60–120|可，前件按左栏接口|23|
|L3|`wheelCap_sound`|整数模周期|90–250|可，前件按左栏接口|24|
|L4|`squareSplit_sound`|L3,大平方商唯一|400–900|可，前件按左栏接口|24|
|L0a|`positiveParts`|A1a的有限和分配|已写|已有证明体|23|
|L5|`allTagColumns`|I7,R6,L1,L2,F2b,根与标记表|1400–3500|可，前件按左栏接口|23|
|L6|`allTagBadCap`|L4,有限轮与平方尾表|400–1100|可，前件按左栏接口|24|
|L7|`hybridLowGrant`|I7,R6,F2b,S8正部算法|400–1100|可，前件按左栏接口|25|
|L9|`lowOuterReceipts`|I7,G6,L3,相位表与有限轮|2200–5500|可，前件按左栏接口|25|
|L10a|`lowGeometryChecks`|lowRows,有理数及Taylor|已写|已有证明体|21|
|L10b|`lowTableChecks`|L10a,列表成员|已写|已有证明体|21|
|L11|`lowBounds`|L0a,L1–L10b,T1n|已写|已有证明体|25|
|C4l|`lowChain`|lowRows,chainCheck|已写|已有证明体|21|
|S9|`s9`|L11,L10b,C4l,C4,T1c|已写|已有证明体|25|

### [Bands.lean](lean/LegendreP2/Skeleton/Bands.lean)

|编号|Lean 名|前件|规模（行）|可否独立开工|任务|
|---|---|---|---:|---|---|
|C4h|`upperCoverage`|三组外表,chainCheck|已写|已有证明体|21|
|C4r|`upperRowsChecked`|三组外表,有理几何|已写|已有证明体|21|
|C4s|`upperSlack`|N1,C4d|已写|已有证明体|21|
|C4g|`upperGeometry`|C4r,C4s|已写|已有证明体|21|
|T2c|`tail_power`|导数与整条射线|90–200|可，前件按左栏接口|26|
|U1.0|`s5PositiveChecks`|S5三栏有理表|已写|已有证明体|27|
|U1a|`s5RootPrices`|I7,R6,B7,T2c,根与扣回|900–1900|可，前件按左栏接口|27|
|U1b|`s5MarkedPrices`|I7,R6,B7,T2c,正标记轴|1000–2400|可，前件按左栏接口|27|
|U1c|`s5BadPrices`|G6,T2c,S5小素数/大平方界|300–750|可，前件按左栏接口|27|
|U1d|`middlePositiveTable`|I7,R6,G6,B7,S7/S8三栏表|1600–3700|可，前件按左栏接口|27|
|U1t|`upperPositiveTable`|U1.0,U1a–d|已写|已有证明体|27|
|U2t|`registerOuterPlan`|I7,R6,G6,B7,F1c,T2c,各整格外表|4500–11000|可，前件按左栏接口|28|
|U3|`upperBand`|C4g,U1t,U2t,U1,U2,T1p,T1c|已写|已有证明体|28|
|U4|`stageWitness`|C4,C4h,U3|已写|已有证明体|28|
|S875|`upperRay`|U4,130/339/468接缝|已写|已有证明体|28|

### [Main.lean](lean/LegendreP2/Skeleton/Main.lean)

|编号|Lean 名|前件|规模（行）|可否独立开工|任务|
|---|---|---|---:|---|---|
|Z|`main`|I7,C3c,A3,S9,S875|已写|已有证明体|29|

## 数据、接口风险与合并顺序

* **先冻结数学对象。** Good 必须与 Statement 的存在量词定义相同。Greaves.w、markCharge、badCost、squareWindow、windowWeight 确定各证书绑定的真实量。对接 F3 时核对严格式 p²q<D、坏平方和重数，F5 的复系数对频改写为本库的实正弦和。F6 核反演的约数闭域，F7 核奇偶层和首败前缀。

* **首先可以独立运行的数据线。** 02、03、08、11、13、15、21、23、24 可先造定点/有理数据。数值实现可复用 F4。每个文件保留一个小规模可重放样本，再拆开长表；现有叶子没有将相邻工作区作为 Lake 依赖。

* **需要先试做的接口。** 10、11 的标签测度归一、奇层短支和第 64 层范数尾，14–16 的受限 Gram、LCM 矩、210² 相位极值，18–20 的端点半权、奇格相位、有限截断常频与平移后的整格频率折扣。应先在一个足够紧的格上验证这些接口能传递全部常数。

* **数值回执。** [S9 数据](lean/LegendreP2/Skeleton/LowData.lean) 的 38 行含实际几何及各族选择；[S8/S7/S5 数据](lean/LegendreP2/Skeleton/BandsData.lean) 含 80 行。外层有理检查不证真实素数和的预算。逐格收据、端点、内层参数、固定点包络的证明与有向重放仍是 23–28 的工作。若为导出效率增加字段，应给旧字段投影并保持逐素数与整格量词。

* **合并。** 先接 02–07 的有限窗与检出式，再接 08–16、17–20 的两个解析库，各自验证 22 的逐格支付。集中重放 S9 [46,50]、S8 [226,228]、S7 [339,340]、S5 [468,469] 和无穷尾；最后用 29 检查完整覆盖、编译及 axioms。切换 L=32/35 或全连续标签时另走整编方案的重算步骤。
