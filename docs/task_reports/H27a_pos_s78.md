# H27a　高段正栏

## 1. 结论

- 派工表共 193 项，Lean 已编译且通过公理清单核对 175 项，其中 S8 为 143/161 项、S7 为 32/32 项。
- 本次 70 个派工行中，61 行的全部待证栏已核对。G27 已完成的 M54（[339,340]）不计入分子或分母。
- 三栏均针对 G27 指定的真实平方窗口和原收据。M22 与 M23 虽同以 200 为左端点，均按各自的原行支付。

## 2. 依据

已对照 G27 的三个参数逐字类型检查。[接口](lean/LegendreP2/Proofs/H27a/Interfaces.lean) · [G27 原分派](../G27_upperpos/dispatch.tsv)

以下签名使用命名空间 `LegendreP2.Proofs.H27a`，并打开 `LegendreP2.Skeleton`、`LegendreP2.Proofs.G27`。每个已证单项的完整类型是将该行的索引及表中对应函数名代入下列签名。

```lean
badNN : MiddleBad ⟨i, by decide⟩
rootNN : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨i, by decide⟩
markNN : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨i, by decide⟩
```

坏平方栏无额外前件。根栏和标记栏使用 U1d 已给的四个参数。S8 和 S7 的派工项属于 U1d。H27b 负责 U1a、U1b 涉及的 S5 参数。

**坏平方栏。** 将平方因子及其商分别按模 30 的可逆剩余类计数。在切点两边各作一次整数计数，并用向下舍入的指数界统一到行端点。53 个有理见证列在 [bad_witnesses.tsv](bad_witnesses.tsv)。

**根栏。** 直接下筛检查器在实际截点 Z 选取 Rosser 树，支付其模数支撑及梯形窗的余项。精细价格表把步长 1/32768 的左矩形按每 256 项压缩，以三个 Bernstein 系数检查整段的一次或二次不等式。前 16 层用该表，高层沿用 G27 的表。[直接下筛](lean/LegendreP2/Proofs/H27a/RootChecker.lean) · [插值证书](lean/LegendreP2/Proofs/H27a/PricePieces.lean)

价格表有 21,504 个区间，其中 18,432 个需要核对二次不等式。每 8 个区间的整数证书合成一个自然数，按二叉树定位，每次内核核对 32 个区间。M01、M02 细分 L 后直接采用 G27 价格，M03、M08、M10、M14、M50 则采用 G27 价格和衰减尾。[压缩见证](generate_price_pieces.py) · [解码与整数检查器](lean/LegendreP2/Proofs/H27a/PricePacked.lean) · [S8 分段见证](logs/original_grid_subrows.txt)

支撑数界 `CountAt z u c` 对任意正实数 y、log y ≥ u 给出计数 ≤ cy。以半单位对数分桶，高素数桶再作四个子段，低素数直接有限求和。40 张表共 10,167 个整数递推见证。M65、M66 将 L 分成共 6 个子段，支付 G27 价格及衰减尾。M67–M70 的 Buchstab 基底截点为 361/2000，每行另付 13 个上筛块的主项和壳费用。[计数递推](lean/LegendreP2/Proofs/H27a/RootIntegerSteps.lean) · [整数预核对](logs/root_integer_preflight.log) · [S7 分段见证](logs/root_s7_subcells.log) · [上筛壳界](lean/LegendreP2/Proofs/H27a/HardRootWitness.lean)

M67–M70 基底按 `286829/100000` 支付，使用 G27 已有下筛价格。各行扣款依次为 0.285872435、0.285734868、0.285576634、0.285416709。相对派工收据的有理余量依次为 0.00044837949803、0.00032440615287、0.00016975960996、0.00000997385464。整行 Lean 验收状态见下表。[扣款生成器](generate_hard_root.py)

**标记栏。** 在每个左闭右开素数区间估计实际带标记商和，再对严格素数倒数前缀作 Abel 分部求和。相邻格的同一端点仅按高度差收费。M00–M19 在小截点使用 3,202 段严格前缀的有向有限界。M01–M52 的生成数据共 24,352 个格，各行格数与净余量见[数值记录](logs/marked_stage_candidates.tsv)。M63–M70 每行选 8 组公用树标签，按 8 个二进壳对负误差素数子集支付 Fourier 费用。[素数轴](lean/LegendreP2/Proofs/H27a/PrimeAxis.lean) · [Abel 求和](lean/LegendreP2/Proofs/H27a/Abel.lean) · [壳费用](lean/LegendreP2/Proofs/H27a/HardSlabCert.lean)

独立根或标记模块列首次成功编译的墙钟秒数。M67–M70 的根栏还计入各行专用的基底与扣款模块。M01–M52 在一个模块编译两栏及整行注册，分栏列 `#time` 秒数，合计采用整个模块的墙钟时间。坏平方列的是该定理的 `#time` 毫秒数。整行合计含本行坏平方项，共享检查器及数据表另见编译日志。空格表示待完成，G27 表示原先已证。

|行|阶段|闭区间|根（秒）|标记（秒）|坏平方（毫秒）|合计（秒）|
|---|---|---|---:|---:|---:|---:|
|M00|S8|[130,135]|[54.143](lean/LegendreP2/Proofs/H27a/Root00.lean)|[178.487](lean/LegendreP2/Proofs/H27a/MarkedRow00.lean)|[192](lean/LegendreP2/Proofs/H27a/BadFrom00.lean)|232.822|
|M01|S8|[135,140]|[0.510](lean/LegendreP2/Proofs/H27a/Row01.lean)|[61.194](lean/LegendreP2/Proofs/H27a/Row01.lean)|[160](lean/LegendreP2/Proofs/H27a/BadFrom00.lean)|93.454|
|M02|S8|[140,145]|[0.513](lean/LegendreP2/Proofs/H27a/Row02.lean)|[62.736](lean/LegendreP2/Proofs/H27a/Row02.lean)|[193](lean/LegendreP2/Proofs/H27a/BadFrom00.lean)|105.084|
|M03|S8|[145,149]|[0.486](lean/LegendreP2/Proofs/H27a/Row03.lean)|[44.526](lean/LegendreP2/Proofs/H27a/Row03.lean)|[180](lean/LegendreP2/Proofs/H27a/BadFrom00.lean)|81.207|
|M04|S8|[149,154]|[0.290](lean/LegendreP2/Proofs/H27a/Row04.lean)|[61.339](lean/LegendreP2/Proofs/H27a/Row04.lean)|[205](lean/LegendreP2/Proofs/H27a/BadFrom00.lean)|99.020|
|M05|S8|[154,158]|[0.639](lean/LegendreP2/Proofs/H27a/Row05.lean)|[170.464](lean/LegendreP2/Proofs/H27a/Row05.lean)|[179](lean/LegendreP2/Proofs/H27a/BadFrom00.lean)|215.056|
|M06|S8|[158,160]|[0.264](lean/LegendreP2/Proofs/H27a/Row06.lean)|[31.713](lean/LegendreP2/Proofs/H27a/Row06.lean)|[181](lean/LegendreP2/Proofs/H27a/BadFrom00.lean)|73.124|
|M07|S8|[160,161]|[0.275](lean/LegendreP2/Proofs/H27a/Row07.lean)|[39.503](lean/LegendreP2/Proofs/H27a/Row07.lean)|[184](lean/LegendreP2/Proofs/H27a/BadFrom00.lean)|85.499|
|M08|S8|[161,163]|[1.526](lean/LegendreP2/Proofs/H27a/Row08.lean)|[56.899](lean/LegendreP2/Proofs/H27a/Row08.lean)|[192](lean/LegendreP2/Proofs/H27a/BadFrom08.lean)|111.175|
|M09|S8|[163,165]|[0.186](lean/LegendreP2/Proofs/H27a/Row09.lean)|[42.487](lean/LegendreP2/Proofs/H27a/Row09.lean)|[172](lean/LegendreP2/Proofs/H27a/BadFrom08.lean)|80.663|
|M10|S8|[165,171]|[0.901](lean/LegendreP2/Proofs/H27a/Row10.lean)|[79.543](lean/LegendreP2/Proofs/H27a/Row10.lean)|[164](lean/LegendreP2/Proofs/H27a/BadFrom08.lean)|128.293|
|M11|S8|[171,175]|||[159](lean/LegendreP2/Proofs/H27a/BadFrom08.lean)||
|M12|S8|[175,177]|||[166](lean/LegendreP2/Proofs/H27a/BadFrom08.lean)||
|M13|S8|[177,180]|||[174](lean/LegendreP2/Proofs/H27a/BadFrom08.lean)||
|M14|S8|[180,184]|||[188](lean/LegendreP2/Proofs/H27a/BadFrom08.lean)||
|M15|S8|[184,187]|||[177](lean/LegendreP2/Proofs/H27a/BadFrom08.lean)||
|M16|S8|[187,190]|||[124](lean/LegendreP2/Proofs/H27a/BadFrom16.lean)||
|M17|S8|[189,192]|||[95](lean/LegendreP2/Proofs/H27a/BadFrom16.lean)||
|M18|S8|[192,194]|||[96](lean/LegendreP2/Proofs/H27a/BadFrom16.lean)||
|M19|S8|[194,198]|||[97](lean/LegendreP2/Proofs/H27a/BadFrom16.lean)||
|M20|S8|[198,199]|[0.178](lean/LegendreP2/Proofs/H27a/Row20.lean)|[46.170](lean/LegendreP2/Proofs/H27a/Row20.lean)|[92](lean/LegendreP2/Proofs/H27a/BadFrom16.lean)|81.824|
|M21|S8|[199,200]|[0.177](lean/LegendreP2/Proofs/H27a/Row21.lean)|[41.192](lean/LegendreP2/Proofs/H27a/Row21.lean)|[92](lean/LegendreP2/Proofs/H27a/BadFrom16.lean)|72.656|
|M22|S8|[200,203]|[0.180](lean/LegendreP2/Proofs/H27a/Row22.lean)|[39.657](lean/LegendreP2/Proofs/H27a/Row22.lean)|[105](lean/LegendreP2/Proofs/H27a/BadFrom16.lean)|66.563|
|M23|S8|[200,204]|[0.181](lean/LegendreP2/Proofs/H27a/Row23.lean)|[42.233](lean/LegendreP2/Proofs/H27a/Row23.lean)|[93](lean/LegendreP2/Proofs/H27a/BadFrom16.lean)|73.535|
|M24|S8|[204,207]|[0.171](lean/LegendreP2/Proofs/H27a/Row24.lean)|[36.961](lean/LegendreP2/Proofs/H27a/Row24.lean)|[157](lean/LegendreP2/Proofs/H27a/BadFrom24.lean)|67.971|
|M25|S8|[207,210]|[0.181](lean/LegendreP2/Proofs/H27a/Row25.lean)|[42.888](lean/LegendreP2/Proofs/H27a/Row25.lean)|[157](lean/LegendreP2/Proofs/H27a/BadFrom24.lean)|74.909|
|M26|S8|[210,212]|[0.193](lean/LegendreP2/Proofs/H27a/Row26.lean)|[36.073](lean/LegendreP2/Proofs/H27a/Row26.lean)|[167](lean/LegendreP2/Proofs/H27a/BadFrom24.lean)|68.313|
|M27|S8|[212,214]|[0.184](lean/LegendreP2/Proofs/H27a/Row27.lean)|[39.531](lean/LegendreP2/Proofs/H27a/Row27.lean)|[148](lean/LegendreP2/Proofs/H27a/BadFrom24.lean)|71.342|
|M28|S8|[214,216]|[0.187](lean/LegendreP2/Proofs/H27a/Row28.lean)|[35.550](lean/LegendreP2/Proofs/H27a/Row28.lean)|[131](lean/LegendreP2/Proofs/H27a/BadFrom24.lean)|67.029|
|M29|S8|[216,218]|[0.171](lean/LegendreP2/Proofs/H27a/Row29.lean)|[38.463](lean/LegendreP2/Proofs/H27a/Row29.lean)|[138](lean/LegendreP2/Proofs/H27a/BadFrom24.lean)|70.535|
|M30|S8|[218,220]|[0.185](lean/LegendreP2/Proofs/H27a/Row30.lean)|[39.201](lean/LegendreP2/Proofs/H27a/Row30.lean)|[153](lean/LegendreP2/Proofs/H27a/BadFrom24.lean)|70.649|
|M31|S8|[220,222]|[0.178](lean/LegendreP2/Proofs/H27a/Row31.lean)|[37.587](lean/LegendreP2/Proofs/H27a/Row31.lean)|[141](lean/LegendreP2/Proofs/H27a/BadFrom24.lean)|68.447|
|M32|S8|[222,224]|[0.182](lean/LegendreP2/Proofs/H27a/Row32.lean)|[39.375](lean/LegendreP2/Proofs/H27a/Row32.lean)|[187](lean/LegendreP2/Proofs/H27a/BadFrom32.lean)|70.743|
|M33|S8|[224,226]|[0.178](lean/LegendreP2/Proofs/H27a/Row33.lean)|[34.577](lean/LegendreP2/Proofs/H27a/Row33.lean)|[149](lean/LegendreP2/Proofs/H27a/BadFrom32.lean)|66.749|
|M34|S8|[226,228]|[0.171](lean/LegendreP2/Proofs/H27a/Row34.lean)|[38.184](lean/LegendreP2/Proofs/H27a/Row34.lean)|[134](lean/LegendreP2/Proofs/H27a/BadFrom32.lean)|70.977|
|M35|S8|[228,230]|[0.196](lean/LegendreP2/Proofs/H27a/Row35.lean)|[33.154](lean/LegendreP2/Proofs/H27a/Row35.lean)|[151](lean/LegendreP2/Proofs/H27a/BadFrom32.lean)|64.530|
|M36|S8|[230,232]|[0.198](lean/LegendreP2/Proofs/H27a/Row36.lean)|[41.883](lean/LegendreP2/Proofs/H27a/Row36.lean)|[159](lean/LegendreP2/Proofs/H27a/BadFrom32.lean)|73.188|
|M37|S8|[232,234]|[0.287](lean/LegendreP2/Proofs/H27a/Row37.lean)|[45.348](lean/LegendreP2/Proofs/H27a/Row37.lean)|[140](lean/LegendreP2/Proofs/H27a/BadFrom32.lean)|80.644|
|M38|S8|[234,236]|[0.204](lean/LegendreP2/Proofs/H27a/Row38.lean)|[38.471](lean/LegendreP2/Proofs/H27a/Row38.lean)|[138](lean/LegendreP2/Proofs/H27a/BadFrom32.lean)|73.499|
|M39|S8|[236,237]|[0.240](lean/LegendreP2/Proofs/H27a/Row39.lean)|[30.682](lean/LegendreP2/Proofs/H27a/Row39.lean)|[145](lean/LegendreP2/Proofs/H27a/BadFrom32.lean)|66.435|
|M40|S8|[237,240]|[0.297](lean/LegendreP2/Proofs/H27a/Row40.lean)|[30.521](lean/LegendreP2/Proofs/H27a/Row40.lean)|[161](lean/LegendreP2/Proofs/H27a/BadFrom40.lean)|63.433|
|M41|S8|[240,244]|[0.202](lean/LegendreP2/Proofs/H27a/Row41.lean)|[27.409](lean/LegendreP2/Proofs/H27a/Row41.lean)|[152](lean/LegendreP2/Proofs/H27a/BadFrom40.lean)|60.028|
|M42|S8|[244,247]|[0.190](lean/LegendreP2/Proofs/H27a/Row42.lean)|[27.148](lean/LegendreP2/Proofs/H27a/Row42.lean)|[169](lean/LegendreP2/Proofs/H27a/BadFrom40.lean)|60.206|
|M43|S8|[247,250]|[0.196](lean/LegendreP2/Proofs/H27a/Row43.lean)|[28.866](lean/LegendreP2/Proofs/H27a/Row43.lean)|[201](lean/LegendreP2/Proofs/H27a/BadFrom40.lean)|61.749|
|M44|S8|[250,254]|[0.197](lean/LegendreP2/Proofs/H27a/Row44.lean)|[27.145](lean/LegendreP2/Proofs/H27a/Row44.lean)|[196](lean/LegendreP2/Proofs/H27a/BadFrom40.lean)|61.037|
|M45|S8|[254,258]|[0.203](lean/LegendreP2/Proofs/H27a/Row45.lean)|[25.295](lean/LegendreP2/Proofs/H27a/Row45.lean)|[206](lean/LegendreP2/Proofs/H27a/BadFrom40.lean)|57.906|
|M46|S8|[258,265]|[0.200](lean/LegendreP2/Proofs/H27a/Row46.lean)|[24.744](lean/LegendreP2/Proofs/H27a/Row46.lean)|[178](lean/LegendreP2/Proofs/H27a/BadFrom40.lean)|56.469|
|M47|S8|[265,268]|[0.234](lean/LegendreP2/Proofs/H27a/Row47.lean)|[24.013](lean/LegendreP2/Proofs/H27a/Row47.lean)|[168](lean/LegendreP2/Proofs/H27a/BadFrom40.lean)|56.566|
|M48|S8|[268,272]|[0.226](lean/LegendreP2/Proofs/H27a/Row48.lean)|[23.101](lean/LegendreP2/Proofs/H27a/Row48.lean)|[146](lean/LegendreP2/Proofs/H27a/BadFrom48.lean)|55.578|
|M49|S8|[272,279]|[0.346](lean/LegendreP2/Proofs/H27a/Row49.lean)|[30.584](lean/LegendreP2/Proofs/H27a/Row49.lean)|[163](lean/LegendreP2/Proofs/H27a/BadFrom48.lean)|70.722|
|M50|S8|[279,290]|[0.719](lean/LegendreP2/Proofs/H27a/Row50.lean)|[35.686](lean/LegendreP2/Proofs/H27a/Row50.lean)|[132](lean/LegendreP2/Proofs/H27a/BadFrom48.lean)|83.347|
|M51|S8|[290,306]|[0.393](lean/LegendreP2/Proofs/H27a/Row51.lean)|[32.707](lean/LegendreP2/Proofs/H27a/Row51.lean)|[112](lean/LegendreP2/Proofs/H27a/BadFrom48.lean)|70.785|
|M52|S8|[306,325]|[0.197](lean/LegendreP2/Proofs/H27a/Row52.lean)|[18.699](lean/LegendreP2/Proofs/H27a/Row52.lean)|[119](lean/LegendreP2/Proofs/H27a/BadFrom48.lean)|55.013|
|M53|S8|[325,339]|[49.644](lean/LegendreP2/Proofs/H27a/Root53.lean)|[50.779](lean/LegendreP2/Proofs/H27a/MarkedRow53.lean)|G27|100.423|
|M55|S7|[340,341]|[31.446](lean/LegendreP2/Proofs/H27a/Root55.lean)|[118.770](lean/LegendreP2/Proofs/H27a/MarkedRow55.lean)|G27|150.216|
|M56|S7|[341,342]|[28.580](lean/LegendreP2/Proofs/H27a/Root56.lean)|[107.354](lean/LegendreP2/Proofs/H27a/MarkedRow56.lean)|G27|135.934|
|M57|S7|[342,343]|[32.443](lean/LegendreP2/Proofs/H27a/Root57.lean)|[208.887](lean/LegendreP2/Proofs/H27a/MarkedRow57.lean)|G27|241.330|
|M58|S7|[343,345]|[28.469](lean/LegendreP2/Proofs/H27a/Root58.lean)|[67.124](lean/LegendreP2/Proofs/H27a/MarkedRow58.lean)|G27|95.593|
|M59|S7|[345,348]|[42.467](lean/LegendreP2/Proofs/H27a/Root59.lean)|[68.991](lean/LegendreP2/Proofs/H27a/MarkedRow59.lean)|G27|111.458|
|M60|S7|[348,352]|[49.542](lean/LegendreP2/Proofs/H27a/Root60.lean)|[68.909](lean/LegendreP2/Proofs/H27a/MarkedRow60.lean)|G27|118.451|
|M61|S7|[352,358]|[39.008](lean/LegendreP2/Proofs/H27a/Root61.lean)|[76.420](lean/LegendreP2/Proofs/H27a/MarkedRow61.lean)|G27|115.428|
|M62|S7|[358,365]|[158.839](lean/LegendreP2/Proofs/H27a/Root62.lean)|[93.695](lean/LegendreP2/Proofs/H27a/MarkedRow62.lean)|G27|252.534|
|M63|S7|[365,368]|[47.966](lean/LegendreP2/Proofs/H27a/Root63.lean)|[64.804](lean/LegendreP2/Proofs/H27a/MarkedRow63.lean)|G27|112.770|
|M64|S7|[368,373]|[45.015](lean/LegendreP2/Proofs/H27a/Root64.lean)|[99.178](lean/LegendreP2/Proofs/H27a/MarkedRow64.lean)|G27|144.193|
|M65|S7|[373,380]|[232.712](lean/LegendreP2/Proofs/H27a/Root65.lean)|[41.692](lean/LegendreP2/Proofs/H27a/MarkedRow65.lean)|G27|274.404|
|M66|S7|[380,390]|[36.388](lean/LegendreP2/Proofs/H27a/Root66.lean)|[39.267](lean/LegendreP2/Proofs/H27a/MarkedRow66.lean)|G27|75.655|
|M67|S7|[390,403]|[337.088](lean/LegendreP2/Proofs/H27a/Root67.lean)|[38.955](lean/LegendreP2/Proofs/H27a/MarkedRow67.lean)|G27|376.043|
|M68|S7|[403,420]|[113.996](lean/LegendreP2/Proofs/H27a/Root68.lean)|[39.460](lean/LegendreP2/Proofs/H27a/MarkedRow68.lean)|G27|153.456|
|M69|S7|[420,440]|[106.948](lean/LegendreP2/Proofs/H27a/Root69.lean)|[44.046](lean/LegendreP2/Proofs/H27a/MarkedRow69.lean)|G27|150.994|
|M70|S7|[440,468]|[109.591](lean/LegendreP2/Proofs/H27a/Root70.lean)|[43.629](lean/LegendreP2/Proofs/H27a/MarkedRow70.lean)|G27|153.220|

以下命令重建数据并检查全部行和阶段定理。已有验收结果见上表。所有 Lean 构建共用单线程编译锁。

```powershell
$py = 'D:\UGit\AI4S\.venv\Scripts\python.exe'
& $py -X utf8 -B restore_bad_cache.py
& $py -X utf8 -B restore_lake_ir.py
& $py -X utf8 -B generate_bad.py
& $py -X utf8 -B generate_small_grid.py
& $py -X utf8 -B generate_small_knots.py
& $py -X utf8 -B generate_price_pieces.py
& $py -X utf8 -B generate_support.py
& $py -X utf8 -B generate_roots.py --selected 55 56 57 58 59 60 61 62
& $py -X utf8 -B generate_refined_roots.py
& $py -X utf8 -B generate_refined_roots.py --bases --selected 67 68 69 70
& $py -X utf8 -B generate_hard_root.py
& $py -X utf8 -B generate_fast_support.py
& $py -X utf8 -B generate_marked.py --prices --caps
& $py -X utf8 -B generate_marked.py
& $py -X utf8 -B generate_marked_fourier.py
& $py -X utf8 -B search_original_roots.py --emit
& $py -X utf8 -B assemble_rows.py --archive
& $py -X utf8 -B generate_stages.py --from-sources
& $py -X utf8 -B build_one.py Stage --lake
& $py -X utf8 -B audit_dispatch.py --verify
```

构建脚本把 `LEAN_NUM_THREADS` 设为 1，单文件复核使用 `lean -j1`。Lake 使用构建缓存内带弱参数 `-j1` 的配置，按本组源文件的实际导入次序逐个调用。初始缓存省略的上游 C 产物，仅在源码、olean 及 Lake 输出指纹匹配后从原任务的构建缓存恢复。

[每项完整 Lean 陈述、模块与编译耗时](theorems.tsv) · [全部编译耗时](logs/timings.tsv) · [逐项公理输出](AXIOMS.txt)

**已编译的阶段接口**

带 `Partial` 的模块记录其编译时刻的阶段接口。当前剩余项列在第 4 节。


[`middleBads`](lean/LegendreP2/Proofs/H27a/BadRows.lean)　24.969 秒

```lean
theorem middleBads : ∀ i : MiddleIndex, i.val < 53 → SelbergAPI → MiddleBad i
```

[`remainingMarks`](lean/LegendreP2/Proofs/H27a/PartialMarks.lean)　39.270 秒

```lean
theorem remainingMarks
    (pending : ∀ i : MiddleIndex, i.val ∈ [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,56,57,58,59,60,61,62,64,65,66,67,68,69,70] → LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked i) :
    ∀ i, i ≠ tightIndex → LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked i
```

[`remainingRoots`](lean/LegendreP2/Proofs/H27a/PartialRoots.lean)　34.534 秒

```lean
theorem remainingRoots
    (pending : ∀ i : MiddleIndex, i.val ∈ [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,60,61,62,64,65,66,67,68,69,70] → LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot i) :
    ∀ i, i ≠ tightIndex → LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot i
```

[`middlePositiveTablePartial`](lean/LegendreP2/Proofs/H27a/PartialStage.lean)　37.415 秒

```lean
theorem middlePositiveTablePartial
    (pendingR : ∀ i : MiddleIndex, i.val ∈ [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,60,61,62,64,65,66,67,68,69,70] → LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot i)
    (pendingM : ∀ i : MiddleIndex, i.val ∈ [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,56,57,58,59,60,61,62,64,65,66,67,68,69,70] → LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked i)
    (stage : UpperStage) (hstage : stage ≠ .s5)
    (h : LegendreInputs.PrimeEstimates) (rosser : RosserAPI) (sq : SelbergAPI) (fourier : FourierAPI)
    (r : BandRow) (hr : r ∈ stage.rows) :
    ∃ p : PositiveReceipt, PositiveRegistration r p
```

[`middleRegistrationAtPartial`](lean/LegendreP2/Proofs/H27a/PartialStage.lean)　37.415 秒

```lean
theorem middleRegistrationAtPartial
    (pendingR : ∀ i : MiddleIndex, i.val ∈ [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,60,61,62,64,65,66,67,68,69,70] → LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot i)
    (pendingM : ∀ i : MiddleIndex, i.val ∈ [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,56,57,58,59,60,61,62,64,65,66,67,68,69,70] → LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked i)
    (i : MiddleIndex) (h : LegendreInputs.PrimeEstimates) (rs : RosserAPI)
    (sq : SelbergAPI) (f : FourierAPI) :
    PositiveRegistration (middleRow i) (middleReceipt i)
```

<details><summary>S8 已核验的 143 个完整 Lean 陈述</summary>

```lean
-- M00-R  [130,135]  Root00.lean
theorem root00 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨0, by decide⟩
-- M00-M  [130,135]  MarkedRow00.lean
theorem mark00 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨0, by decide⟩
-- M00-B  [130,135]  BadFrom00.lean
theorem bad00 : MiddleBad ⟨0, by decide⟩
-- M01-R  [135,140]  Row01.lean
theorem root01 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨1, by decide⟩
-- M01-M  [135,140]  Row01.lean
theorem mark01 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨1, by decide⟩
-- M01-B  [135,140]  BadFrom00.lean
theorem bad01 : MiddleBad ⟨1, by decide⟩
-- M02-R  [140,145]  Row02.lean
theorem root02 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨2, by decide⟩
-- M02-M  [140,145]  Row02.lean
theorem mark02 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨2, by decide⟩
-- M02-B  [140,145]  BadFrom00.lean
theorem bad02 : MiddleBad ⟨2, by decide⟩
-- M03-R  [145,149]  Row03.lean
theorem root03 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨3, by decide⟩
-- M03-M  [145,149]  Row03.lean
theorem mark03 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨3, by decide⟩
-- M03-B  [145,149]  BadFrom00.lean
theorem bad03 : MiddleBad ⟨3, by decide⟩
-- M04-R  [149,154]  Row04.lean
theorem root04 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨4, by decide⟩
-- M04-M  [149,154]  Row04.lean
theorem mark04 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨4, by decide⟩
-- M04-B  [149,154]  BadFrom00.lean
theorem bad04 : MiddleBad ⟨4, by decide⟩
-- M05-R  [154,158]  Row05.lean
theorem root05 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨5, by decide⟩
-- M05-M  [154,158]  Row05.lean
theorem mark05 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨5, by decide⟩
-- M05-B  [154,158]  BadFrom00.lean
theorem bad05 : MiddleBad ⟨5, by decide⟩
-- M06-R  [158,160]  Row06.lean
theorem root06 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨6, by decide⟩
-- M06-M  [158,160]  Row06.lean
theorem mark06 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨6, by decide⟩
-- M06-B  [158,160]  BadFrom00.lean
theorem bad06 : MiddleBad ⟨6, by decide⟩
-- M07-R  [160,161]  Row07.lean
theorem root07 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨7, by decide⟩
-- M07-M  [160,161]  Row07.lean
theorem mark07 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨7, by decide⟩
-- M07-B  [160,161]  BadFrom00.lean
theorem bad07 : MiddleBad ⟨7, by decide⟩
-- M08-R  [161,163]  Row08.lean
theorem root08 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨8, by decide⟩
-- M08-M  [161,163]  Row08.lean
theorem mark08 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨8, by decide⟩
-- M08-B  [161,163]  BadFrom08.lean
theorem bad08 : MiddleBad ⟨8, by decide⟩
-- M09-R  [163,165]  Row09.lean
theorem root09 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨9, by decide⟩
-- M09-M  [163,165]  Row09.lean
theorem mark09 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨9, by decide⟩
-- M09-B  [163,165]  BadFrom08.lean
theorem bad09 : MiddleBad ⟨9, by decide⟩
-- M10-R  [165,171]  Row10.lean
theorem root10 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨10, by decide⟩
-- M10-M  [165,171]  Row10.lean
theorem mark10 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨10, by decide⟩
-- M10-B  [165,171]  BadFrom08.lean
theorem bad10 : MiddleBad ⟨10, by decide⟩
-- M11-B  [171,175]  BadFrom08.lean
theorem bad11 : MiddleBad ⟨11, by decide⟩
-- M12-B  [175,177]  BadFrom08.lean
theorem bad12 : MiddleBad ⟨12, by decide⟩
-- M13-B  [177,180]  BadFrom08.lean
theorem bad13 : MiddleBad ⟨13, by decide⟩
-- M14-B  [180,184]  BadFrom08.lean
theorem bad14 : MiddleBad ⟨14, by decide⟩
-- M15-B  [184,187]  BadFrom08.lean
theorem bad15 : MiddleBad ⟨15, by decide⟩
-- M16-B  [187,190]  BadFrom16.lean
theorem bad16 : MiddleBad ⟨16, by decide⟩
-- M17-B  [189,192]  BadFrom16.lean
theorem bad17 : MiddleBad ⟨17, by decide⟩
-- M18-B  [192,194]  BadFrom16.lean
theorem bad18 : MiddleBad ⟨18, by decide⟩
-- M19-B  [194,198]  BadFrom16.lean
theorem bad19 : MiddleBad ⟨19, by decide⟩
-- M20-R  [198,199]  Row20.lean
theorem root20 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨20, by decide⟩
-- M20-M  [198,199]  Row20.lean
theorem mark20 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨20, by decide⟩
-- M20-B  [198,199]  BadFrom16.lean
theorem bad20 : MiddleBad ⟨20, by decide⟩
-- M21-R  [199,200]  Row21.lean
theorem root21 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨21, by decide⟩
-- M21-M  [199,200]  Row21.lean
theorem mark21 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨21, by decide⟩
-- M21-B  [199,200]  BadFrom16.lean
theorem bad21 : MiddleBad ⟨21, by decide⟩
-- M22-R  [200,203]  Row22.lean
theorem root22 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨22, by decide⟩
-- M22-M  [200,203]  Row22.lean
theorem mark22 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨22, by decide⟩
-- M22-B  [200,203]  BadFrom16.lean
theorem bad22 : MiddleBad ⟨22, by decide⟩
-- M23-R  [200,204]  Row23.lean
theorem root23 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨23, by decide⟩
-- M23-M  [200,204]  Row23.lean
theorem mark23 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨23, by decide⟩
-- M23-B  [200,204]  BadFrom16.lean
theorem bad23 : MiddleBad ⟨23, by decide⟩
-- M24-R  [204,207]  Row24.lean
theorem root24 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨24, by decide⟩
-- M24-M  [204,207]  Row24.lean
theorem mark24 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨24, by decide⟩
-- M24-B  [204,207]  BadFrom24.lean
theorem bad24 : MiddleBad ⟨24, by decide⟩
-- M25-R  [207,210]  Row25.lean
theorem root25 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨25, by decide⟩
-- M25-M  [207,210]  Row25.lean
theorem mark25 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨25, by decide⟩
-- M25-B  [207,210]  BadFrom24.lean
theorem bad25 : MiddleBad ⟨25, by decide⟩
-- M26-R  [210,212]  Row26.lean
theorem root26 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨26, by decide⟩
-- M26-M  [210,212]  Row26.lean
theorem mark26 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨26, by decide⟩
-- M26-B  [210,212]  BadFrom24.lean
theorem bad26 : MiddleBad ⟨26, by decide⟩
-- M27-R  [212,214]  Row27.lean
theorem root27 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨27, by decide⟩
-- M27-M  [212,214]  Row27.lean
theorem mark27 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨27, by decide⟩
-- M27-B  [212,214]  BadFrom24.lean
theorem bad27 : MiddleBad ⟨27, by decide⟩
-- M28-R  [214,216]  Row28.lean
theorem root28 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨28, by decide⟩
-- M28-M  [214,216]  Row28.lean
theorem mark28 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨28, by decide⟩
-- M28-B  [214,216]  BadFrom24.lean
theorem bad28 : MiddleBad ⟨28, by decide⟩
-- M29-R  [216,218]  Row29.lean
theorem root29 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨29, by decide⟩
-- M29-M  [216,218]  Row29.lean
theorem mark29 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨29, by decide⟩
-- M29-B  [216,218]  BadFrom24.lean
theorem bad29 : MiddleBad ⟨29, by decide⟩
-- M30-R  [218,220]  Row30.lean
theorem root30 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨30, by decide⟩
-- M30-M  [218,220]  Row30.lean
theorem mark30 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨30, by decide⟩
-- M30-B  [218,220]  BadFrom24.lean
theorem bad30 : MiddleBad ⟨30, by decide⟩
-- M31-R  [220,222]  Row31.lean
theorem root31 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨31, by decide⟩
-- M31-M  [220,222]  Row31.lean
theorem mark31 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨31, by decide⟩
-- M31-B  [220,222]  BadFrom24.lean
theorem bad31 : MiddleBad ⟨31, by decide⟩
-- M32-R  [222,224]  Row32.lean
theorem root32 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨32, by decide⟩
-- M32-M  [222,224]  Row32.lean
theorem mark32 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨32, by decide⟩
-- M32-B  [222,224]  BadFrom32.lean
theorem bad32 : MiddleBad ⟨32, by decide⟩
-- M33-R  [224,226]  Row33.lean
theorem root33 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨33, by decide⟩
-- M33-M  [224,226]  Row33.lean
theorem mark33 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨33, by decide⟩
-- M33-B  [224,226]  BadFrom32.lean
theorem bad33 : MiddleBad ⟨33, by decide⟩
-- M34-R  [226,228]  Row34.lean
theorem root34 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨34, by decide⟩
-- M34-M  [226,228]  Row34.lean
theorem mark34 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨34, by decide⟩
-- M34-B  [226,228]  BadFrom32.lean
theorem bad34 : MiddleBad ⟨34, by decide⟩
-- M35-R  [228,230]  Row35.lean
theorem root35 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨35, by decide⟩
-- M35-M  [228,230]  Row35.lean
theorem mark35 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨35, by decide⟩
-- M35-B  [228,230]  BadFrom32.lean
theorem bad35 : MiddleBad ⟨35, by decide⟩
-- M36-R  [230,232]  Row36.lean
theorem root36 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨36, by decide⟩
-- M36-M  [230,232]  Row36.lean
theorem mark36 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨36, by decide⟩
-- M36-B  [230,232]  BadFrom32.lean
theorem bad36 : MiddleBad ⟨36, by decide⟩
-- M37-R  [232,234]  Row37.lean
theorem root37 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨37, by decide⟩
-- M37-M  [232,234]  Row37.lean
theorem mark37 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨37, by decide⟩
-- M37-B  [232,234]  BadFrom32.lean
theorem bad37 : MiddleBad ⟨37, by decide⟩
-- M38-R  [234,236]  Row38.lean
theorem root38 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨38, by decide⟩
-- M38-M  [234,236]  Row38.lean
theorem mark38 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨38, by decide⟩
-- M38-B  [234,236]  BadFrom32.lean
theorem bad38 : MiddleBad ⟨38, by decide⟩
-- M39-R  [236,237]  Row39.lean
theorem root39 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨39, by decide⟩
-- M39-M  [236,237]  Row39.lean
theorem mark39 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨39, by decide⟩
-- M39-B  [236,237]  BadFrom32.lean
theorem bad39 : MiddleBad ⟨39, by decide⟩
-- M40-R  [237,240]  Row40.lean
theorem root40 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨40, by decide⟩
-- M40-M  [237,240]  Row40.lean
theorem mark40 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨40, by decide⟩
-- M40-B  [237,240]  BadFrom40.lean
theorem bad40 : MiddleBad ⟨40, by decide⟩
-- M41-R  [240,244]  Row41.lean
theorem root41 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨41, by decide⟩
-- M41-M  [240,244]  Row41.lean
theorem mark41 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨41, by decide⟩
-- M41-B  [240,244]  BadFrom40.lean
theorem bad41 : MiddleBad ⟨41, by decide⟩
-- M42-R  [244,247]  Row42.lean
theorem root42 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨42, by decide⟩
-- M42-M  [244,247]  Row42.lean
theorem mark42 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨42, by decide⟩
-- M42-B  [244,247]  BadFrom40.lean
theorem bad42 : MiddleBad ⟨42, by decide⟩
-- M43-R  [247,250]  Row43.lean
theorem root43 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨43, by decide⟩
-- M43-M  [247,250]  Row43.lean
theorem mark43 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨43, by decide⟩
-- M43-B  [247,250]  BadFrom40.lean
theorem bad43 : MiddleBad ⟨43, by decide⟩
-- M44-R  [250,254]  Row44.lean
theorem root44 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨44, by decide⟩
-- M44-M  [250,254]  Row44.lean
theorem mark44 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨44, by decide⟩
-- M44-B  [250,254]  BadFrom40.lean
theorem bad44 : MiddleBad ⟨44, by decide⟩
-- M45-R  [254,258]  Row45.lean
theorem root45 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨45, by decide⟩
-- M45-M  [254,258]  Row45.lean
theorem mark45 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨45, by decide⟩
-- M45-B  [254,258]  BadFrom40.lean
theorem bad45 : MiddleBad ⟨45, by decide⟩
-- M46-R  [258,265]  Row46.lean
theorem root46 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨46, by decide⟩
-- M46-M  [258,265]  Row46.lean
theorem mark46 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨46, by decide⟩
-- M46-B  [258,265]  BadFrom40.lean
theorem bad46 : MiddleBad ⟨46, by decide⟩
-- M47-R  [265,268]  Row47.lean
theorem root47 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨47, by decide⟩
-- M47-M  [265,268]  Row47.lean
theorem mark47 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨47, by decide⟩
-- M47-B  [265,268]  BadFrom40.lean
theorem bad47 : MiddleBad ⟨47, by decide⟩
-- M48-R  [268,272]  Row48.lean
theorem root48 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨48, by decide⟩
-- M48-M  [268,272]  Row48.lean
theorem mark48 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨48, by decide⟩
-- M48-B  [268,272]  BadFrom48.lean
theorem bad48 : MiddleBad ⟨48, by decide⟩
-- M49-R  [272,279]  Row49.lean
theorem root49 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨49, by decide⟩
-- M49-M  [272,279]  Row49.lean
theorem mark49 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨49, by decide⟩
-- M49-B  [272,279]  BadFrom48.lean
theorem bad49 : MiddleBad ⟨49, by decide⟩
-- M50-R  [279,290]  Row50.lean
theorem root50 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨50, by decide⟩
-- M50-M  [279,290]  Row50.lean
theorem mark50 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨50, by decide⟩
-- M50-B  [279,290]  BadFrom48.lean
theorem bad50 : MiddleBad ⟨50, by decide⟩
-- M51-R  [290,306]  Row51.lean
theorem root51 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨51, by decide⟩
-- M51-M  [290,306]  Row51.lean
theorem mark51 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨51, by decide⟩
-- M51-B  [290,306]  BadFrom48.lean
theorem bad51 : MiddleBad ⟨51, by decide⟩
-- M52-R  [306,325]  Row52.lean
theorem root52 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨52, by decide⟩
-- M52-M  [306,325]  Row52.lean
theorem mark52 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨52, by decide⟩
-- M52-B  [306,325]  BadFrom48.lean
theorem bad52 : MiddleBad ⟨52, by decide⟩
-- M53-R  [325,339]  Root53.lean
theorem root53 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨53, by decide⟩
-- M53-M  [325,339]  MarkedRow53.lean
theorem mark53 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨53, by decide⟩
```

</details>

<details><summary>S7 已核验的 32 个完整 Lean 陈述</summary>

```lean
-- M55-R  [340,341]  Root55.lean
theorem root55 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨55, by decide⟩
-- M55-M  [340,341]  MarkedRow55.lean
theorem mark55 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨55, by decide⟩
-- M56-R  [341,342]  Root56.lean
theorem root56 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨56, by decide⟩
-- M56-M  [341,342]  MarkedRow56.lean
theorem mark56 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨56, by decide⟩
-- M57-R  [342,343]  Root57.lean
theorem root57 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨57, by decide⟩
-- M57-M  [342,343]  MarkedRow57.lean
theorem mark57 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨57, by decide⟩
-- M58-R  [343,345]  Root58.lean
theorem root58 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨58, by decide⟩
-- M58-M  [343,345]  MarkedRow58.lean
theorem mark58 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨58, by decide⟩
-- M59-R  [345,348]  Root59.lean
theorem root59 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨59, by decide⟩
-- M59-M  [345,348]  MarkedRow59.lean
theorem mark59 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨59, by decide⟩
-- M60-R  [348,352]  Root60.lean
theorem root60 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨60, by decide⟩
-- M60-M  [348,352]  MarkedRow60.lean
theorem mark60 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨60, by decide⟩
-- M61-R  [352,358]  Root61.lean
theorem root61 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨61, by decide⟩
-- M61-M  [352,358]  MarkedRow61.lean
theorem mark61 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨61, by decide⟩
-- M62-R  [358,365]  Root62.lean
theorem root62 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨62, by decide⟩
-- M62-M  [358,365]  MarkedRow62.lean
theorem mark62 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨62, by decide⟩
-- M63-R  [365,368]  Root63.lean
theorem root63 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨63, by decide⟩
-- M63-M  [365,368]  MarkedRow63.lean
theorem mark63 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨63, by decide⟩
-- M64-R  [368,373]  Root64.lean
theorem root64 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨64, by decide⟩
-- M64-M  [368,373]  MarkedRow64.lean
theorem mark64 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨64, by decide⟩
-- M65-R  [373,380]  Root65.lean
theorem root65 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨65, by decide⟩
-- M65-M  [373,380]  MarkedRow65.lean
theorem mark65 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨65, by decide⟩
-- M66-R  [380,390]  Root66.lean
theorem root66 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨66, by decide⟩
-- M66-M  [380,390]  MarkedRow66.lean
theorem mark66 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨66, by decide⟩
-- M67-R  [390,403]  Root67.lean
theorem root67 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨67, by decide⟩
-- M67-M  [390,403]  MarkedRow67.lean
theorem mark67 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨67, by decide⟩
-- M68-R  [403,420]  Root68.lean
theorem root68 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨68, by decide⟩
-- M68-M  [403,420]  MarkedRow68.lean
theorem mark68 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨68, by decide⟩
-- M69-R  [420,440]  Root69.lean
theorem root69 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨69, by decide⟩
-- M69-M  [420,440]  MarkedRow69.lean
theorem mark69 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨69, by decide⟩
-- M70-R  [440,468]  Root70.lean
theorem root70 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨70, by decide⟩
-- M70-M  [440,468]  MarkedRow70.lean
theorem mark70 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨70, by decide⟩
```

</details>

<details><summary>已核验的整行收据注册</summary>

```lean
-- Row01.lean
theorem registration01 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → PositiveRegistration
  (middleRow ⟨1, by decide⟩) (middleReceipt ⟨1, by decide⟩)
-- Row02.lean
theorem registration02 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → PositiveRegistration
  (middleRow ⟨2, by decide⟩) (middleReceipt ⟨2, by decide⟩)
-- Row03.lean
theorem registration03 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → PositiveRegistration
  (middleRow ⟨3, by decide⟩) (middleReceipt ⟨3, by decide⟩)
-- Row04.lean
theorem registration04 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → PositiveRegistration
  (middleRow ⟨4, by decide⟩) (middleReceipt ⟨4, by decide⟩)
-- Row05.lean
theorem registration05 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → PositiveRegistration
  (middleRow ⟨5, by decide⟩) (middleReceipt ⟨5, by decide⟩)
-- Row06.lean
theorem registration06 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → PositiveRegistration
  (middleRow ⟨6, by decide⟩) (middleReceipt ⟨6, by decide⟩)
-- Row07.lean
theorem registration07 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → PositiveRegistration
  (middleRow ⟨7, by decide⟩) (middleReceipt ⟨7, by decide⟩)
-- Row08.lean
theorem registration08 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → PositiveRegistration
  (middleRow ⟨8, by decide⟩) (middleReceipt ⟨8, by decide⟩)
-- Row09.lean
theorem registration09 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → PositiveRegistration
  (middleRow ⟨9, by decide⟩) (middleReceipt ⟨9, by decide⟩)
-- Row10.lean
theorem registration10 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → PositiveRegistration
  (middleRow ⟨10, by decide⟩) (middleReceipt ⟨10, by decide⟩)
-- Row20.lean
theorem registration20 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → PositiveRegistration
  (middleRow ⟨20, by decide⟩) (middleReceipt ⟨20, by decide⟩)
-- Row21.lean
theorem registration21 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → PositiveRegistration
  (middleRow ⟨21, by decide⟩) (middleReceipt ⟨21, by decide⟩)
-- Row22.lean
theorem registration22 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → PositiveRegistration
  (middleRow ⟨22, by decide⟩) (middleReceipt ⟨22, by decide⟩)
-- Row23.lean
theorem registration23 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → PositiveRegistration
  (middleRow ⟨23, by decide⟩) (middleReceipt ⟨23, by decide⟩)
-- Row24.lean
theorem registration24 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → PositiveRegistration
  (middleRow ⟨24, by decide⟩) (middleReceipt ⟨24, by decide⟩)
-- Row25.lean
theorem registration25 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → PositiveRegistration
  (middleRow ⟨25, by decide⟩) (middleReceipt ⟨25, by decide⟩)
-- Row26.lean
theorem registration26 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → PositiveRegistration
  (middleRow ⟨26, by decide⟩) (middleReceipt ⟨26, by decide⟩)
-- Row27.lean
theorem registration27 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → PositiveRegistration
  (middleRow ⟨27, by decide⟩) (middleReceipt ⟨27, by decide⟩)
-- Row28.lean
theorem registration28 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → PositiveRegistration
  (middleRow ⟨28, by decide⟩) (middleReceipt ⟨28, by decide⟩)
-- Row29.lean
theorem registration29 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → PositiveRegistration
  (middleRow ⟨29, by decide⟩) (middleReceipt ⟨29, by decide⟩)
-- Row30.lean
theorem registration30 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → PositiveRegistration
  (middleRow ⟨30, by decide⟩) (middleReceipt ⟨30, by decide⟩)
-- Row31.lean
theorem registration31 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → PositiveRegistration
  (middleRow ⟨31, by decide⟩) (middleReceipt ⟨31, by decide⟩)
-- Row32.lean
theorem registration32 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → PositiveRegistration
  (middleRow ⟨32, by decide⟩) (middleReceipt ⟨32, by decide⟩)
-- Row33.lean
theorem registration33 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → PositiveRegistration
  (middleRow ⟨33, by decide⟩) (middleReceipt ⟨33, by decide⟩)
-- Row34.lean
theorem registration34 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → PositiveRegistration
  (middleRow ⟨34, by decide⟩) (middleReceipt ⟨34, by decide⟩)
-- Row35.lean
theorem registration35 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → PositiveRegistration
  (middleRow ⟨35, by decide⟩) (middleReceipt ⟨35, by decide⟩)
-- Row36.lean
theorem registration36 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → PositiveRegistration
  (middleRow ⟨36, by decide⟩) (middleReceipt ⟨36, by decide⟩)
-- Row37.lean
theorem registration37 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → PositiveRegistration
  (middleRow ⟨37, by decide⟩) (middleReceipt ⟨37, by decide⟩)
-- Row38.lean
theorem registration38 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → PositiveRegistration
  (middleRow ⟨38, by decide⟩) (middleReceipt ⟨38, by decide⟩)
-- Row39.lean
theorem registration39 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → PositiveRegistration
  (middleRow ⟨39, by decide⟩) (middleReceipt ⟨39, by decide⟩)
-- Row40.lean
theorem registration40 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → PositiveRegistration
  (middleRow ⟨40, by decide⟩) (middleReceipt ⟨40, by decide⟩)
-- Row41.lean
theorem registration41 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → PositiveRegistration
  (middleRow ⟨41, by decide⟩) (middleReceipt ⟨41, by decide⟩)
-- Row42.lean
theorem registration42 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → PositiveRegistration
  (middleRow ⟨42, by decide⟩) (middleReceipt ⟨42, by decide⟩)
-- Row43.lean
theorem registration43 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → PositiveRegistration
  (middleRow ⟨43, by decide⟩) (middleReceipt ⟨43, by decide⟩)
-- Row44.lean
theorem registration44 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → PositiveRegistration
  (middleRow ⟨44, by decide⟩) (middleReceipt ⟨44, by decide⟩)
-- Row45.lean
theorem registration45 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → PositiveRegistration
  (middleRow ⟨45, by decide⟩) (middleReceipt ⟨45, by decide⟩)
-- Row46.lean
theorem registration46 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → PositiveRegistration
  (middleRow ⟨46, by decide⟩) (middleReceipt ⟨46, by decide⟩)
-- Row47.lean
theorem registration47 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → PositiveRegistration
  (middleRow ⟨47, by decide⟩) (middleReceipt ⟨47, by decide⟩)
-- Row48.lean
theorem registration48 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → PositiveRegistration
  (middleRow ⟨48, by decide⟩) (middleReceipt ⟨48, by decide⟩)
-- Row49.lean
theorem registration49 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → PositiveRegistration
  (middleRow ⟨49, by decide⟩) (middleReceipt ⟨49, by decide⟩)
-- Row50.lean
theorem registration50 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → PositiveRegistration
  (middleRow ⟨50, by decide⟩) (middleReceipt ⟨50, by decide⟩)
-- Row51.lean
theorem registration51 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → PositiveRegistration
  (middleRow ⟨51, by decide⟩) (middleReceipt ⟨51, by decide⟩)
-- Row52.lean
theorem registration52 : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → PositiveRegistration
  (middleRow ⟨52, by decide⟩) (middleReceipt ⟨52, by decide⟩)
```

</details>

每个价格计时样本核验 32 个区间。第一层、内部、短段、末尾样本分别耗时 72、120、62、111 毫秒。[Lean 计时原文](logs/PriceProbe.compiler.log)

## 3. 证据等级

- **严格（Lean 内核）**　上表标有耗时的派工项已分别核验。公理限于 `propext`、`Classical.choice`、`Quot.sound`。
- **浮点搜索**　生成器选择的参数只作见证。完成数取自成功编译模块的原始公理输出。
- **严格性范围**　本任务没有使用 RH 或 GRH。

- **严格（独立内核）**　`BadRows` 的证明闭包经 `con-ron --verified --jobs=1` 核验，通过 37828 个声明，用时 45.578 秒。SHA-256 为 `ec1463e79d3afdef4e5072ea328109fa7fb5a851e62e1e87e97c9bd06431d0f4`。[核验日志](logs/BadRows.crosscheck.log)

- **严格（独立内核）**　`Row49` 的证明闭包经 `con-ron --verified --jobs=1` 核验，通过 49622 个声明，用时 2835.198 秒。SHA-256 为 `334beadb4858aa81cd40f40a93bef65db893b9b7e2d181e151815e120cf1634b`。[核验日志](logs/Row49.crosscheck.log)

## 4. 未完成与风险

未验收 18 项。[剩余项的 ID、精确 Lean 命题、行和参数](remaining.tsv)。

<details><summary>剩余各项在 G27 中的精确参数类型</summary>

```lean
(hM11R : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨11, by decide⟩)
(hM11M : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨11, by decide⟩)
(hM12R : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨12, by decide⟩)
(hM12M : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨12, by decide⟩)
(hM13R : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨13, by decide⟩)
(hM13M : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨13, by decide⟩)
(hM14R : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨14, by decide⟩)
(hM14M : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨14, by decide⟩)
(hM15R : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨15, by decide⟩)
(hM15M : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨15, by decide⟩)
(hM16R : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨16, by decide⟩)
(hM16M : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨16, by decide⟩)
(hM17R : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨17, by decide⟩)
(hM17M : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨17, by decide⟩)
(hM18R : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨18, by decide⟩)
(hM18M : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨18, by decide⟩)
(hM19R : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot ⟨19, by decide⟩)
(hM19M : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked ⟨19, by decide⟩)
```

</details>
