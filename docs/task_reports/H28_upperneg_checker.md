# H28 高段负栏 U2t

## 1　结论

当前验收状态为部分证明。两条目标行为 S7-00 的 [339,340] 与 S5-00 的 [468,469]，整行的 `NegativeRegistration` 还在验证中。

最紧行 P-ABS 的 119/119 个原格已证完。`absolutePrices339 pe i lo hi s hs` 直接给出冻结计划第 43–52 块各格的 `PrimeHeightJob`，包括第 52 块的 27 格。两个数据分片和行级总根合计 105,876 字节，逐模块编译 212.094 秒。P-W 当前已付 212/286 格，其中长窗 211 格、短窗 1 格。[正式价格目录](wheel_paid.tsv)。P-ROS 已付 83 个零配对原格及其共同使用的 41,232 段前表。P-SQ 的 116 个原格均已支付 Gram 主价，其中第 16–23 和 40–42 块的剩余标记已通过 Lean，其他分片仍在编译。
 
28 个 F-ROS 原块及 84 个 F-SQ 常频原价均已由 Lean 证明。`tightTreeOsc_checked pe` 支付全部奇树振荡并已通过独立双内核重放。常频与 Rosser 前表的联合导出包含 56,151 个声明，con-ron 和 Lean 默认内核均已接受，分别耗时 3,393.512 秒和 3,012.780 秒。[重放记录](logs/numeric339-replay.json)。

第二行 [468,469] 的 44 个 F-ROS 整块已全部通过同一检查器。该行 46 个绝对平方块（212–257）已全部证到原始 `PrimeHeightJob`，覆盖 181/181 格。数据生成用时 0.138 秒；总根源码 27,757 字节、编译 43.980 秒。含总根与共用表的 16 个 H28 模块合计 290,672 字节，其中 15 个记录了编译时间，合计 615.496 秒。

该行另有 119 个全支撑傅里叶平方块，共 791 格。[证书数据](full_square468.tsv) 在每个半窗分别检验 Gram 下界，再检验原冻结高度和每个标记的二次式。Python 精确有理检查及源码生成用时 0.046 秒。119 个全支撑平方块的 791 个原格已全部逐块通过 Lean。另 49 个受限平方块的全部 391 个原始主价已编译；带符号的次平方收据在 96 个标记素数子区间上择定各自半径，全部 391 个剩余标记预算通过有理算术，生成 6 个数据分片用时 4.592 秒。

## 2　依据

最紧行的原目标为 `LegendreP2.Skeleton.NegativeRegistration LegendreP2.Proofs.G28.tightRow LegendreP2.Proofs.G28.tightPlan`。第二行用 `rowAt row468` 和 `plan468` 替换这两个参数。计划检查、跨整行的每素数价格、整块有符号和的上界是该结构的三个字段。

最紧行原有 2,007 格，其中 1,178 格已付。剩余范围按零基下标为 16–42 的 116 个平方格、43–52 的 119 个绝对格、0–15 和 110–121 的 308 个奇树格、122–162 的 286 个轮格。84 个平方振荡块各须支付常频和非零频，28 个奇树振荡块各须支付非零频。

生成和单线程编译使用项目虚拟环境。驱动以 `lake env lean -j1 -o` 逐模块编译，复用工作区的依赖；运行时间、退出码及相应源码字节数保存在 `logs/builds.jsonl`。

```powershell
$py = 'D:\UGit\AI4S\.venv\Scripts\python.exe'
& $py -X utf8 -B generate_rosser_front.py --emit
& $py -X utf8 -B plan_rows.py
```

## 3　证据等级

| 已验证部分 | 生成 | H28 源码闭包 | 单线程编译 | 独立内核重放 |
|---|---:|---:|---:|---|
| S7 全 28 笔原冻结 F-ROS | 行级数据与阶数用时见 [生成记录](frequency_generation.tsv) | 24 模块，388,093 字节 | 929.618 秒 | 57,579 个声明。导出 39.710 秒，con-ron 698.338 秒，leanchecker 566.570 秒。[两套内核原始结论](logs/odd339-replay.json) |
| S5 全 181 个绝对平方格 | 0.138 秒 | 16 模块，290,672 字节 | 15 个有计时模块共 615.496 秒 | 34,935 个声明。导出 27.818 秒，con-ron 35.517 秒，leanchecker 52.086 秒。[两套内核原始结论](logs/wheel468-replay.json) |

S7 长轮窗打包首片 `WheelLongPack00` 在 50.395 秒内核验 24 套权及 93 个原格，源码 389,344 字节。截至本次盘点，全部已编译长窗包覆盖 211 个不同原格，第 162 块第 3 格独立核了宽 284、294 的全周期短窗。全套 33 包的原格分配在 [wheel_long_batches.tsv](wheel_long_batches.tsv)。

- **严格，Lean。** `LegendreP2.Proofs.H28.tightTreeOsc_checked` 和 `tightOddAC_checked` 在 [FreqAll.lean](lean/LegendreP2/Proofs/H28/FreqAll.lean) 汇合 28 笔，编译 41.864 秒、源码 2,703 字节。两项均只依赖 propext、Classical.choice、Quot.sound。第二行的逐素数定理为 `LegendreP2.Proofs.H28.wheel468AbsolutePrices`，详见 [WheelAbsolute468.lean](lean/LegendreP2/Proofs/H28/WheelAbsolute468.lean)。

- **严格，整数程序。** 共用前表的格宽最细为 1/4096，共同分母为 10¹³。101 次迭代后更新值逐项相同。24 个查询均以有理数精确比较，最小正差约为 0.00001457。此处只对当前冻结的前表查询计数。
- **严格，Lean。** 模 210 和 30030 的完整周期检查通过。`wheelSquareBlock148` 已给出原第 148 块五个 `PrimeHeightJob` 的无附加假设证明，编译 27.254 秒，行数据源码 2,544 字节。
- **严格，Lean。** `PriceGram339.primary339`（名称空间 `LegendreP2.Proofs.H28`，定理名 `primary339`）已在全部 116 个 P-SQ 格和 119 个 P-ABS 格支付首平方 Gram 主价，真实收费与冻结高度之间保留逐格的有理余额。通用模块用时 41.774 秒，行数据模块用时 38.835 秒、10,653 字节。其中 119 个绝对格的后续标记与模矩现已由 `absolutePrices339` 一并支付。
- **严格，球算术。** `audit_frequency_caps.py` 在原 V6 空间估值公式上重算 28 个奇树块的非零频标量费用。采用与 Lean 一致的 y−7/10 和 69/100 后，28 笔都落在原 ac 预算内，最紧为第 110 块（费用/预算上界 0.985375）。单盒的全相位、可重新加权指数和已由 `oddBox_frequency_paid` 连接到实际有符号和。
- **严格，Lean。** 工作区 G12 的 `JointSingleton.lean` 仅含类型查询。H28 的 `singleton : type_of% LegendreP2.Skeleton.joint_singleton` 从 G12 的平方多项式和 Buchstab 恒等式证明了原陈述，编译 36.018 秒，3,783 字节。原骨架和 G12 均未改动。
- **严格，Lean。** `front_sound` 证明一次性的 Rosser 64 层比较，`RosserTable.check_sound` 把分段整数数据的局部检查提升为实数前表。41,232 段的生成与写盘共 3.197 秒。`early339` 把原 116 个平方格的责任缩成各格的精确剩余标记。`registerWithFees339` 已编译为真正的条件行定理，带 PrimeEstimates 和八项列明的待付前件，编译 26.651 秒。它还不能计作整行完成。
- **严格，球算术。** 在 `frequency_dc339.tsv` 中，若 Selberg 分子的无符号质量上界为 `1.57845027 R + 1341.190139 √R`，则按原块的 Gram、素数数目和频率阶数计算，可付 g-e 常频 50/50，lcm-out 常频 0/27，q-out 常频 0/7。后两组需要更紧的估计。这组较松的常数用于比较。下述带符号质量界已经支付 84 个原常频命题。
- **严格，条件标量预算。** `audit_class_mass.py` 另按十六个 gcd 类保留共同素因子的折扣，加入素数 11 时剔除 121 的倍数，主 Euler 积逐素数算到 1999。代入 `class_mass_dc339.tsv` 原预算后 g-e、lcm-out、q-out 分别为 50/50、27/27、7/7，费用/预算最大值分别小于 0.952817、0.982240、0.992279。每类素因子卷积、实际 Gram、素数计数及端点指数界均已纳入下述 `constant339`。
- **严格，双内核。** 首次联合导出 15 个定理的证明体，共 59,858 个声明、442,022,392 字节。导出 40.642 秒，con-ron 的 `--verified --jobs=1` 重放 995.866 秒，Lean 默认内核的 `leanchecker --from-export` 重放 649.037 秒。共同导出只引入 `propext`、`Classical.choice`、`Quot.sound`。定理清单、SHA-256、命令与两个内核的原始结论在 [重放记录](logs/primary339-replay.json)。这些时间只覆盖该批证明。
- **严格，Lean。** 第 121 块的 `pilotAC121` 和 `pilotOsc121` 在诊断模块通过，原始公理输出见 [编译记录](logs/FreqProbe.log)。此诊断模块还包含对第二行的独立草稿，归档时按各定理及其正式模块分别验收。射线四个绝对块已有 `rayBlockGram` 在全部 L≥950 上给出原支撑的 Gram 下界，独立编译 27.506 秒。
- **严格，条件标量预算。** [平方非零频的 84 笔重算](square_ac339.tsv) 保留 V6 的四个正空间费用项，直接在其上乘 H28 的频率上界。K≥256 的 51 笔可直接用压缩频率表。K≤128 的 33 笔中，用精确有理数计算 39 次复指数 Taylor 多项式，借助余项 `2·4^40/40!` 和 π 的上下界支付三角误差。生成 255 组逐频收据用时 0.217 秒。更新后三类空间模型通过 27/27、50/50、7/7，最薄的相对余额位于第 57 块，约为 1.67827×10⁻¹³。空间的均方刻度仍须在 Lean 内从实际 Selberg 权导出。
- **严格，条件标量预算。** [两行的奇树总价](frequency_odd_common.tsv) 以同一公式核对全部 28+44 块。整块素数上界取总数、倒数和、二进半盒和三者的最小值；每块再计短模数、常频及非零频。最大费用/原预算在两行分别为 0.985905686 和 0.923920072。两个行数据包（含频率矩表）分别生成于 0.156、1.496 秒。

- **严格，Lean。** `signedMassBound` 与 `unsignedMassBound` 从原支撑推出常频分子上界，分别为 1.396N²+1408N√N+257234N 和 1.56N+1061√N。所有素数到 1999 的 Euler 积头部由内核用 583.498 秒核验。总合成模块用时 27.061 秒。S7 的 84 笔常频已由下述 dcWindow 实窗装配和冻结数据证完。S5 复用同一实窗装配。[模数质量定理](lean/LegendreP2/Proofs/H28/MomentMass.lean)
- **严格，球算术及有理算术。** S5 的 168 块均找到一组固定阶数与费用分配，129 块用 g-e，39 块用 lcm-out。两组最大（常频+非零频）/原振荡额分别小于 0.118102 和 0.087459。生成测试用时 2.302 秒，常频有理数据 64,531 字节，用时 0.043 秒。S5 的 129 个 g-e 块仅用逐点权包络也能覆盖，S7 的 50 个 g-e 块逐点包络均超额，必须保留局部均方或给出更好的估计。[第二行逐块预算](square_ac468.tsv)
- **严格，Lean。** 第二行的奇树主项、零配对、正配对与原收费的共用实窗桥 `OddRows` 已编译，用时 32.028 秒。S7 的 15 个标记与绝对价分片共 1,038,592 字节，生成及分片用时 2.878149 秒，最大分片为 606 行。该计时包括数据生成，不把待编译的分片算为已证明原格。[分片生成器](generate_price_groups.py)

- **严格，Lean。** `constant339 pe : TightSpectralFees true` 覆盖最紧行全部 84 个冻结分配，见 [DC339.lean](lean/LegendreP2/Proofs/H28/DC339.lean)。共用 `dcWindow` 用时 34.253 秒，S7 有理数据与最终装配用时 33.713、29.996 秒。S5 的 `dcData468` 在 47.123 秒内核验 168 份收据并核对常频加非零频分配不超过原块预算。S5 受限块强化主价 `primary468Restricted` 用时 31.960 秒，其 391 个主项采用原 Gram 和原冻结高度。
- **严格，Lean。** [RosserPrices339.lean](lean/LegendreP2/Proofs/H28/RosserPrices339.lean) 的 `profile339`、`zeroPairPrices339` 及其余四个导出定理均仅三公理。41,232 段覆盖的总证书用时 27.232 秒，固定查询与原格装配用时 32.188 秒。第二行的 `oddPrices468For`、`oddZeroPrices468For` 也已通过，分别对应 556 个有主项的奇树格和其中不再需正配对的 487 格。所有正配对的冻结价仍须独立装配。
- **严格，有理算术。** [局部均方前缀表](mean_prefix.tsv) 中 192 种“小素数类、二进深度”组合只需显式检查 3,568 个短前缀，最大截断点为 137。之后用 G15 的逐类仿射计数 `(8N/d+53)/35` 支付全部余前缀。生成时间 0.923 秒。通用无限前缀定理 `classPrefix_all` 单线程 28.780 秒，四个数据分片均已通过，最末 48 种用时 281.433 秒。尚需要把这些估计连接到两轴原系数及非零频的最终四项费用。

- **严格，Lean。** [第二行奇树振荡](lean/LegendreP2/Proofs/H28/FreqTree468.lean) 的 `treeOsc468 pe` 支付 44/44 个原块，最终模块 26,468 字节、94.283 秒，H28 传递闭包 26 模块、571,633 字节、1,077.308 秒。两套独立内核均接受同一份导出。57,649 个声明，导出耗时 38.212 秒，con-ron 耗时 1,115.738 秒，leanchecker 耗时 1,691.255 秒。[重放记录](logs/odd468-replay.json)。[第二行原格](lean/LegendreP2/Proofs/H28/OddMain468.lean) 的 `oddZeroPrices468 pe` 支付 487/556 个奇树格。
- **严格，Lean。** 已正式编译的 `adaptiveGridNorm` 将符号次平方与无符号次平方归入同一个收据价格函数。S7 以次平方半径上界的平方支付，S5 可在同一接口代入 1.397 倍的带符号模矩上界。[PriceAdaptive.lean](lean/LegendreP2/Proofs/H28/PriceAdaptive.lean)
- **严格，诊断编译。** `selbergMeanAxis` 从原 `selbergCoeff` 得到 (k/φ(k))² 乘以类前缀费和局部 Euler 积的二进箱均方上界。另有 `weightedSpacingBill` 正式编译 33.110 秒。两者至逐块非零频价的求和及费用收据还需完成。

- **严格，Lean。** 共享正配对引理 `oddMeshPair` 与 `oddFixedPair` 已正式编译，源码 14,401 字节，编译 161.651 秒。平方轴正均方的 `meanEulerBound` 和 `axisReceiptOfClass` 已在联合诊断中通过三公理审计。34 个 lcm 布局将除子上界化为 $2+p^{-t}$ 的有色矩，再对深箱使用模 210 的八重除子多项式。保留原阶数、深箱系数仅取 1 时，34 笔有向球算术费用均低于原非零频预算的 86.864%。[逐块预检](square_lcm_no_individual339.tsv)。随后用两行共享的有理收据生成器按真实 Gram 下界和较小的驻相常数重算，S7 的 34/34 块、5,514 个二进箱均通过，最紧费用为原非零频预算的 77.156%。S5 的 39/39 块、10,047 个箱均通过，最紧小于 4.862%，两行合计 2.228 秒，另用 0.047 秒生成 19 份 Lean 箱表。这些逐块费用仍待 Lean 对原实窗核验。[S7 收据](square_lcm_receipts339.tsv) 和 [S5 收据](square_lcm_receipts468.tsv)。

- **严格，Lean。** [PriceAbsoluteAll.lean](lean/LegendreP2/Proofs/H28/PriceAbsoluteAll.lean) 的 `absolutePrices339` 仅使用项目素数估计，直接覆盖第 43–52 块的全部原格。总根源码 1,863 字节，编译 22.633 秒。分片 `PriceSweep43To47`、`PriceSweep48To52` 分别覆盖 22、97 格，耗时 123.883、65.578 秒。数据再生成计时与源码指纹由价格生成器记录。

- **严格，Lean。** 实际两轴相关引理 `lcmRankinMass` 已正式编译，21.727 秒。模 210 的互素谐和界 `coprimeHarmonic_le` 也已正式编译，22.453 秒。深箱的 `harmonicPower_le`、`rankinConvolution`、`primePowerPrefix` 经联合诊断，仅列标准三公理。
- **有理与球算术预检。** 两行 g,e 布局的 50、129 笔收据均使用原 Gram、原半径与截断。四项空间幂各有一组公共三系数。S7 最大费用/原非零频预算小于 0.888023，S5 小于 0.090562。lcm 布局的其余 34、39 笔已生成逐箱范数与四项空间收据。两种布局合计 252 笔，上述比值均是数值预检，实窗装配须另外编译。[S7 数据](ge_receipts339.tsv) 与 [S5 数据](ge_receipts468.tsv)。
- **严格，Lean。** 当前较强的条件行定理为 `registerAfterAbsolute339 : LegendreInputs.PrimeEstimates → MarkRemainder339 → TightOddPositivePairs → WheelFees339 → TightSpectralFees false → NegativeRegistration tightRow tightPlan`。编译 21.133 秒，源码 1,460 字节。轮格前件在冻结计划的 122–162 块逐格取原 `PrimeHeightJob`。[AfterAbsolute339.lean](lean/LegendreP2/Proofs/H28/AfterAbsolute339.lean)

- **严格，有理算术。** `generate_lcm_grants.py` 独立计算 73 个 lcm 块共 292 个 Taylor 上端点，使用与 Lean 的 expPoint 18 相同的整数分片和有理余项，逐项检查 73 个完整 Vaaler 非零频预算，用时 0.468 秒。表中 Gram 均等于原常频见证的斜率乘以 τLₗ。按总根分别统计源码、已编译闭包和计时见 [逐行统计](row_metrics.tsv)，共享模块在单行内只计一次。未完成整行的重放时间保留为空。

## 4　未完成与风险

第二行奇树 44 块的全部 556 格主价已用同一 Rosser 表算出。`oddZeroPrices468 pe` 已在原陈述证完 487 格，另 69 格分属 13 块。用 `oddMeshPair` 原检查器生成 832 个素数子区间的次平方，全部有理预算均通过，耗时 1.323 秒，最小余额 0.0020470936。这批价格仍待 Lean 实窗装配。[主价表](rosser_odd468.tsv) 和[正配对分片](odd_positive468.tsv)。

S7 其余十六行的 450 个奇树块在 465 个有界窗通过预算预检。六个未列阶数的旧 Rosser 块，按原 `direct_rosser_detail` 预算分成 12 窗。整体最紧比为 0.997915737。[逐窗数据](frequency_odd_s7_rollout.tsv)。另有十个 S7 行的平方上端超过原专用折扣引理的 68。按最大值 93.82 将核验上限提高至 96 或 100，继续使用 1.481 位移；从 [365,368] 起要按行读取 a=0.085。大阶数可分片，射线桥最大 K=2^112，2,427 条频率收据分三个模块。

[AfterConstant339.lean](lean/LegendreP2/Proofs/H28/AfterConstant339.lean) 中的 `registerAfterConstant339` 已直接编译通过（25.464 秒），给出带四个局部前件的行定理，精确类型为 `LegendreInputs.PrimeEstimates → MarkRemainder339 → TightOddPositivePairs → PointFees → TightSpectralFees false → NegativeRegistration tightRow tightPlan`。下列较早接口同时列出已付和待付的原始义务。`pe` 是 U2t 骨架本来就接收的项目级输入。下表中每个命题名均引用冻结数据与实数窗定义。源文件 [RegisterWithFees.lean](lean/LegendreP2/Proofs/H28/RegisterWithFees.lean) 导入的 G28 层和 H28 原标记余额定义可直接展开。

```lean
open LegendreP2.Skeleton LegendreP2.Proofs.G28 LegendreP2.Proofs.H28
#check (registerWithFees339 :
  LegendreInputs.PrimeEstimates → MarkRemainder339 → TightOddLongSamples →
  OddFrontSample 3 1 tightOddLayerThree → TightOddPositivePairs → PointFees →
  TightSpectralFees true → TightSpectralFees false → TightOddAC →
  NegativeRegistration tightRow tightPlan)
```

| 前件 | 需核验的原对象 |
|---|---|
| `MarkRemainder339` | 16–42 块每格，对其任意整数窗及格内任意素数 q，将原 `quotientTotal` 压至 `unitMass * reserve / q` |
| `TightOddLongSamples`、`OddFrontSample 3 1 tightOddLayerThree` | 23 个比例与公共 3 点的 `layerSum .upper ... 64`；共享 41,232 段只需核验一表 |
| `TightOddPositivePairs` | 0–15 与 110–118 中正费双标记块的 `OddPairRate` |
| `PointFees` | 剩余绝对块及轮块的原 `PrimeHeightJob`，按每格每个素数的量词核验 |
| `TightSpectralFees true`、`TightSpectralFees false` | 按原 `tightSplit` 的 84 组相同支撑、相同截断的常频及非零频 |
| `TightOddAC` | 已由 `tightOddAC_checked pe` 支付全部 28 个 `OddACJob`，可直接实参化旧装配引理 |

通过 `plan_rows.py` 从 G28 的 `rows.tsv` 重建 [并行派工表](rollout.tsv)，对剩余 78 个行 ID 检查全覆盖及无重复。共 24 个独立批次，最后一个批次单独负责射线。每个批次只建表中专属目录，按行设子目录 `RowNN`，内置 `Plan.lean`、各方法的 `PriceNNN.lean`、`OscNNN.lean`、`Register.lean`。共享检查器由单独维护者发布，整合文件由一人建。每个分片控制在 1,500 行以下。多机可分不同批次，同一工作区用同一把锁，每次只跑一个 Lean 模块。

表中估时是检查器已就绪后的单核排班情景。下、上两列分别按每格 1 / 10 秒、每振荡块 30 / 300 秒、每行装配 120 / 600 秒求和。分析引理研发、独立重放和超时重试须另排；正式校准需一条同类完整行的实测。S8 低部有大量单格块；三个曲率 13/10 的行要从 `r.curve` 读值。另有平滑梯形窗与份额 361/400 的混合平方，须保留交叉项、剩余标记及对应的 G20 平滑频率尾界。S5 有随窗增长的整数截断，需要对 `ceil(exp(κ L))` 和 κ=0 两种情况付费。不能把 S7 的固定整数 K 整表搬到 S5。

S5-08 的 [950,∞) 有 118 块、1,751 格和 114 笔振荡。对各非负项先推出适用于任意 L≥950 的系数、幂次 k、指数隙 d。对满足 `k ≤ 950*d` 的项应用 G26 的 `tail_power`。若正隙太小，先在 [950,k/d] 另做区间上包，自 k/d 起再用 T2c。114–117 的四个绝对平方块满足 τ(t₁+2r)=1/2，必须逐块证明分子模矩和实际 Gram 下界 G≥gτL+d₀，其中 g>0、d₀≥0。用 e=min(d₀,gτ950) 及 G28 的 `rayAbsoluteFee_le` 处理 τL/(gτL+e)²；在 v=t₁ 也成立。最后在 L=950 支付原预算并装配整个射线的窗口命题。

S5 逐格探测见 `logs/wheel_s5_rollout.log`。用模 210、30030 和可更换的平方权，前七个有限行的绝对平方法均通过有理价格测试，其中五行各 181 格，两行各 162 格。[625,950] 整段只有 8/103 通过。拆成五个宽 65 的闭区间再换权，原库覆盖 90/103。增加 (M,B)=(30030,400000) 的同式平方权，全部 103 格通过有理核对；该权有 74,315 个非零系数，须按系数和倍数表分片单独编译。射线四块的原设计均有 cut=radius，可直接使用 G13 的全 Gram 界，取 d₀=max(0,1.332−12 exp(−rτ950/3))。

S5-00 实测可在整段上另选常数 K。按 `frequency_odd468.tsv` 的各块固定阶数重算短模数、常频及非零频，44/44 笔均低于各自原块振荡预算，最大比例小于 0.931123（150 位 Arb）。因此这 44 个块可以沿用 S7 的固定阶数定理。`treeOsc468` 已在整行给出这些块的实窗证明；射线需单独保证对无界 L 的一致性。

其余七个有界 S5 行的奇树总费已逐窗预检。[子区间分配](frequency_odd_rollout.tsv) 按行从 [469,472] 至 [625,950] 分别含 44、44、44、64、77、153、241 个区间证书，覆盖的原奇树块数为 44、44、44、44、58、58、59。各闭区间可另择固定 K，所有标量预算通过，最紧费用/预算小于 0.999631。铺开任务应从该表读取区间端点并用已编译的 `boundedRowOfSlabs` 或 `rowOfSlabsAndRay` 衔接（FreqCover，38.963 秒）。

射线奇树可取 K=⌊exp(κL)⌋。43 块的剩余指数隙均至少 2523/380000，故 950γ≥3。按块选择 T=955、960、965、980、990（分别 21、1、5、1、15 块），用 G26 控制 T 之后的三次多项式乘指数衰减。950 至 T 的 62 个有界桥段均通过费用预检，最大费用/预算小于 0.996534。需把变阶 K 的三个谐和矩上界与真实变换衔接，再作射线重放。[尾段参数](frequency_odd_ray.tsv) 与[有界桥段](frequency_odd_ray_bridge.tsv)。


S8 的 19 个有限 Fourier-Rosser 行（合计 227 块）需要光滑窗的 G20 正确性接口；原 G18 奇轴定理仅支付硬窗。除非已证明层集积分及绝对可和尾项，不能将 S7 的硬窗收据直接用于正 δ。S7 其余 16 行的 4,769 个轮格中，3,319 格可沿用本行的权参数，1,080 格取 B=2，另 370 格只需十套新增非单权参数。[按行参数清单](wheel_s7_inputs.tsv) 和 [平滑与射线的变体](ODD468.md)。

S8 的 [226,228] 有 493 个 local_wheel 格。原平滑窗 δ=8/25。模 9,699,690 的全周期短窗帽可直接尝试固定长度及层集积分两种费用，整数预检互补覆盖 72 格；其余 421 格须引入更强的轮帽或原密度表。[核对记录](logs/wheel_s8_rollout.log)。射线的 62 个有界桥段只需 14 个共用 Fourier 阶；含试点的三个阶段共用 45 个新增阶。生成全铺开目录耗时 2.726 秒，48,819 个箱分为 73 个文件，最大 1,462 行；独立编译及最终装配仍属预计工作。


针对其余十六个 S7 行，已按与 G28 冻结最紧行相同的规则从原 V6 witness 向上取整。与最紧行 334 个轮格的整数高度逐项核对相同；其余行的冻结计划仍需各队实际生成。4,769 格中 3,341 格可用提名的平方矩。长窗及试点已有的 306 对短窗帽合计覆盖 3,864 格；另补 135 对共享短帽可覆盖全部 4,769 格，最大宽度 8,778。这 135 对由一个公共数据作业生成，13 个分片源码共 30,126,239 字节，生成用时 0.515 秒，尚待正式重放。[逐行轮格覆盖](wheel_s7_price_coverage.tsv) 和 [需增加的直径帽](wheel_s7_diameter_caps.tsv)。

其余七个有界 S5 行的 777 个 g,e 布局块共需 802 笔常频加非零频预算。前六行按整行生成；[625,950] 的 85 个块中，60 个使用整行，25 个在 787 拆分，最大费用/原预算 0.998158。共用 12 个空间系数，按真实行 τ 改变日志系数与阶。拆段时应在固定整数 n 的振荡装配中选择 K，再恢复整行的 OscillationJob；不同 K 的两个 Paid 命题不能直接并作同一个固定 split。[各块区间及阶数](ge_rollout_s5.tsv)。

射线在 L=950 的四个绝对块半径约为 10046.705、2058.407、421.734、217.747。每块只有分别到 L=3799、4588、5791、6502 后能直接套用大半径的 1.397 N² 模矩界。取 N=⌊R⌋，前三项归一为 1.396+1408/√R+257234/R，随 L 单调下降。可在足以支付的最早 L₀ 用这一因子与 rayAbsoluteFee_le 支付余下射线，在 [950,L₀] 给中小半径单独分箱。此处端点 R 取近似值，支付仍须内核有理或区间证明。


射线上的 57 个 g,e 布局块采用真实 τ=267/500 与原 κ，取 K=⌊exp(κL)⌋，用 L=950 的 Gram 作统一下界。四项中的 Lᵈexp(−γL) 在 max(950,d/γ) 取上界，所遇最小 γ=13/38000。57 个块的标量最大总费/原预算小于 0.304518；把变阶谐和矩与实际变换联接的形式化仍须完成。[射线分项表](ge_ray_s5.tsv)。


有限平方振荡的派工可直接使用逐块探测结果。其余 16 个 S7 行的 g,e 布局 1,453 块和 lcm 布局 683 块均可保留原 V6 阶数、整行估值。总费/候选原预算的最大比依次为 0.914906、0.864792；lcm 的 34 个紧行对照预算逐整数相同。其余七个有界 S5 行的 229 个 lcm 块需 244 张有限子段收据，最大费用/原预算 0.976318。允许更改子段的证明内阶数，保留原平方外核。S5 及 S7 的两份 lcm 表共耗时 38.749 秒。比值取有理向上包络；省略的正式步骤为实窗编译及全 Abel 冻结。[S7 g,e](ge_rollout_s7.tsv)、[S7 lcm](lcm_rollout_s7_00.tsv)、[S5 lcm](lcm_rollout_s5_00.tsv)。

尾行的 114 笔振荡分为 43 个奇树、57 个 g,e 平方和 14 个 lcm 平方。14 个 lcm 块均可从 950 起采用同一套随 L 缩放的范数。固定有限个浅箱，用单调 Gram 和 1+8τrL/35 使范数至多乘 L/950；所有深箱直接用八次非负多项式，使范数至多乘 (L/950)⁴，余下箱深通过几何级数求和。三类频率矩再按实际相位以 rayMonomialMaximum 在 max(950,d/γ) 计价，14/14 笔标量上包均通过，最大费用/预算 0.282998。生成 0.209 秒；项目中 `rayMonomialMaximum` 已正式编译，逐块变阶原信号装配仍属于尾行实现任务。[14 块阈值与浅箱个数](lcm_ray_s5.tsv)。
