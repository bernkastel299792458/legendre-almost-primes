# H27b　S5 高段正栏的 589 项证明

## 1　结论

九行的 589 项均已通过单线程 Lean 编译，其中 417 项是根格、118 项是标记格、54 项是整行界。
各具名结论逐项匹配 G27 派工表。每行的根格共用一个根模型，标记格共用一个标记模型。
尾行的 60 项覆盖所有 `950 ≤ L`。其中 54 个粗格的 Fourier 费用通过 G26 T2c 和单调性界推广到整条射线。
`rootRows`、`markedRows` 可直接代入 G27。U1a/U1b 阶段定理沿用骨架原陈述，`Stage.lean` 已编译通过。
611 个具名定理均只依赖三项标准公理。独立内核单线程重放通过，接受 46,105 条声明。

## 2　依据

行号是 G27 的零基 `S5Index`。根格将窗口真实筛端之差转成半开带上的最小素因子商窗和。每个根格各选一套同时满足平均损失和模数支撑的 Rosser 标签，该格内的所有素数共用这套标签。数值层价来自 G27 已验证的混合步长表。根模型使用真实严格素数倒数前缀之差乘以有理高度，误差按实际占据的二进壳求和。[窗口与分壳](lean/LegendreP2/Proofs/H27b/RootWindow.lean) · [根高度](lean/LegendreP2/Proofs/H27b/RootDensity.lean)

基底筛端与 G27 相同。内部下树水平单独选择，以获得足够的 Euler 主价并以原误差额度支付实际奇平方自由模数轮筛。标记格的细分和有限行的 Fourier 截断按行选择。所有付款和最终传参均已逐行对照 G27 定义的 `s5Grid` 和 `s5Caps`。有理矩形或浮点搜索只用于提议数据，各判断以 Lean 中的证书为准。[根数据生成器](generate_root.py) · [标记数据生成器](marked_generate.py) · [G27 派工表](../G27_upperpos/dispatch.tsv)

有限根格的对数宽度小于 0.69，真实素数带落在一个半盒内。端点处的严格素数倒数和控制 `card(P)/V`。沿分母轴作几何求和，将小分母、常频、对角、Poisson、零频和正驻相六项合计；空间幂次在有限行取符号决定的端点。检查器用 160 位二进有向舍入验整个实数算式。[有限行归一化](lean/LegendreP2/Proofs/H27b/FiniteScaling.lean) · [六项总价](lean/LegendreP2/Proofs/H27b/FinitePayment.lean) · [区间检查](lean/LegendreP2/Proofs/H27b/FiniteCert.lean)

九行标记模型共用 2,788 个真实严格素数前缀细格；各行细格数依次为 320、320、320、320、320、295、295、299、299。十个绝对收费格取总水平 `1/2−8/r.lo`，按细格上端选择标签水平，以 22050 模轮控制奇平方自由支撑；其余 108 个 B+ 粗格在格内共用一棵下树，只向格点误差为负的素数子集收取 Fourier 费用。细格主项沿整行作一次 Abel 校准，避免重复支付内部端点。约束、树、主高度和格点余项都表示同一个窗口。[标记窗口](lean/LegendreP2/Proofs/H27b/MarkedWindow.lean) · [支撑费](lean/LegendreP2/Proofs/H27b/MarkedSupport.lean) · [有符号费用](lean/LegendreP2/Proofs/H27b/MarkedFourier.lean)

按模块运行 `D:\UGit\AI4S\.venv\Scripts\python.exe -B -X utf8 build_one.py <模块名>`，加 `--lake` 则走 Lake。编译器传入 `-j1`，任务目录的锁使各模块串行。原始时间和返回码见[编译记录](logs/timings.tsv)。

尾行的 Fourier 截断为 `K = 2*(⌊exp(κL)/2⌋₊+1)`。按实际占据的素数半盒求和，对任意该带的素数子集均使用同一上界。六项正规化费用分别归入有指数衰减因子的正函数；用指数凸性和初等单调性把其随 `L` 增长的部分控制在 `(L/950)^4` 以内，然后应用 G26 的 T2c。逐格区间证书同时检查幂隙条件 `4 ≤ 950*gap` 和左端点费用。由该蕴含才能把端点数据用在整个实数射线上。[射线比较](lean/LegendreP2/Proofs/H27b/TailMonotone.lean) · [区间判据](lean/LegendreP2/Proofs/H27b/TailCert.lean) · [尾行生成器](tail_generate.py)

派工编号、行区间、命题的完整 Lean 陈述和对应源模块一一列在[589 项索引](dispatch_proofs.tsv)。`vR`、`vM` 分别实例化为同一行共享的根模型与标记模型。每个格的结论都引用 G27 的原定义与原索引。各根基底显传 `pe, rs`，各格显传 `pe, rs, f`，五种行主项与余项界显传 `pe`；这几个名称依次代表 `LegendreInputs.PrimeEstimates`、`RosserAPI`、`FourierAPI`。对照 G27 的两项合并参数与骨架的两个阶段结论，可运行 `verify.py` 的 `signatures()` 做文本核对。[G27 参数](lean/LegendreP2/Proofs/G27/S5Columns.lean) · [阶段装配](lean/LegendreP2/Proofs/H27b/Stage.lean)

尾行 42 个根格与 12 个标记格的报价取自 `positive_ledger.csv` 所印中心的 `9999/10000` 倍。每一笔都据修改后的真实偶数截断矩重新认证。标记栏模型采用略宽的逐格报价，`tailMarkedFee` 验证这 12 笔实际费用逐笔落在模型额度内。根格报价总额为 `5245396105149787161678741/10^29`，标记格为 `267661682803936920986883/10^28`。把报价换成统一有效的窗界所用的两个引理为 `Tail.shells_sum` 和 `Tail.cell_budget_of_charge`。[解析分壳](lean/LegendreP2/Proofs/H27b/TailSum.lean) · [与真实窗对接](lean/LegendreP2/Proofs/H27b/TailBridge.lean) · [重新生成记录](logs/generator_replay.log)

下游可以直接把以下前两个定理传给 G27。后两个定理是以骨架原名导出的阶段接口，命名空间均为 `LegendreP2.Proofs.H27b`。

```lean
theorem rootRows : ∀ i, LegendreInputs.PrimeEstimates → RosserAPI → FourierAPI → TailControl → S5RootReplay i
theorem markedRows : ∀ i, LegendreInputs.PrimeEstimates → RosserAPI → FourierAPI → TailControl → S5MarkedReplay i

theorem s5RootPrices (h : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI)
    (tail : TailControl) (r : BandRow) (hr : r ∈ s5Rows) : RootJob r (s5Positive r)
theorem s5MarkedPrices (h : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI)
    (tail : TailControl) (r : BandRow) (hr : r ∈ s5Rows) : MarkedJob r (s5Positive r)
```

表内是每个模块首次成功的 Lake 墙钟时间。根栏和标记栏分别核验整栏模型，最后一列编译该行全部具名派工命题。六个整行界计入总项数。共享检查器、数据模块和历次修订的编译用时另见[全部计时](logs/timings.tsv)。

| 行 | 对数区间 | 根格 | 标记格 | 总项数 | 根栏（秒） | 标记栏（秒） | 具名派工模块（秒） |
|---|---|---:|---:|---:|---:|---:|---:|
| S0 | [468, 469] | 51 | 14 | 71 | [51.702](logs/RootRow0.lake.log) | [39.357](logs/MarkedRow0.lake.log) | [29.460](logs/Row0.lake.log) |
| S1 | [469, 472] | 51 | 14 | 71 | [54.711](logs/RootRow1.lake.log) | [81.167](logs/MarkedRow1.lake.log) | [30.626](logs/Row1.lake.log) |
| S2 | [472, 479] | 51 | 14 | 71 | [42.390](logs/RootRow2.lake.log) | [39.372](logs/MarkedRow2.lake.log) | [23.896](logs/Row2.lake.log) |
| S3 | [479, 495] | 51 | 14 | 71 | [43.912](logs/RootRow3.lake.log) | [34.344](logs/MarkedRow3.lake.log) | [29.650](logs/Row3.lake.log) |
| S4 | [495, 515] | 51 | 14 | 71 | [59.825](logs/RootRow4.lake.log) | [32.479](logs/MarkedRow4.lake.log) | [34.569](logs/Row4.lake.log) |
| S5 | [515, 565] | 39 | 12 | 57 | [69.422](logs/RootRow5.lake.log) | [42.711](logs/MarkedRow5.lake.log) | [43.677](logs/Row5.lake.log) |
| S6 | [565, 625] | 39 | 12 | 57 | [71.607](logs/RootRow6.lake.log) | [62.590](logs/MarkedRow6.lake.log) | [40.858](logs/Row6.lake.log) |
| S7 | [625, 950] | 42 | 12 | 60 | [61.196](logs/RootRow7.lake.log) | [66.544](logs/MarkedRow7.lake.log) | [41.169](logs/Row7.lake.log) |
| S8 | [950, ∞) | 42 | 12 | 60 | [43.973](logs/TailRow.lake.log) | [48.110](logs/MarkedRow8.lake.log) | [37.002](logs/Row8.lake.log) |
| 合计 | [468, ∞) | 417 | 118 | 589 | 498.738 | 446.674 | 310.907 |

数据重建顺序为 `base_data.py`、`generate_root.py`、`marked_generate.py`、`marked_rows.py`、`tail_generate.py`、`dispatch_rows.py`。九份根数据、八份有限根栏和八份尾行生成模块经重新生成，内容与交付源码一致。九份标记数据也已单独复算。[根与尾行生成回执](logs/generator_replay.log) · [标记生成回执](logs/marked_generate.log)

从任务目录执行以下命令可逐模块构建并审计。Lean 使用工程固定工具链 v4.35.0。每次 Lake 在局部配置中选择一个模块，构建跟踪保留实际的 `lean.exe -j1` 调用。

```powershell
& 'D:/UGit/AI4S/.venv/Scripts/python.exe' -B -X utf8 build_rows.py Row0 Row1 Row2 Row3 Row4 Row5 Row6 Row7 Row8 Stage
& 'D:/UGit/AI4S/.venv/Scripts/python.exe' -B -X utf8 verify.py
```

`RootAll`、`MarkedAll` 和 `Stage` 的首次成功编译分别用时 40.238、36.199、42.474 秒。两个合并参数逐字匹配 G27 的 `rows` 类型，U1a、U1b 逐字匹配 `Skeleton/Bands.lean` 中的陈述。两个阶段定理只显传骨架自己的四个输入 `h, rs, f, tail` 及所选行 `r, hr`。证明直接引用 G16 的余类质量定理和 G26 的 T2c。全程未另外引入 Dusart、RH 或 GRH 假设。[阶段回执](logs/Stage.lake.log) · [签名核对脚本](verify.py)

<details>
<summary>18 个整栏定理的完整 Lean 陈述</summary>

```lean
theorem rootReplay0 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI)
    (_tail : TailControl) : S5RootReplay 0
theorem markedReplay0 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI)
    (_tail : TailControl) : S5MarkedReplay 0
theorem rootReplay1 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI)
    (_tail : TailControl) : S5RootReplay 1
theorem markedReplay1 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI)
    (_tail : TailControl) : S5MarkedReplay 1
theorem rootReplay2 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI)
    (_tail : TailControl) : S5RootReplay 2
theorem markedReplay2 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI)
    (_tail : TailControl) : S5MarkedReplay 2
theorem rootReplay3 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI)
    (_tail : TailControl) : S5RootReplay 3
theorem markedReplay3 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI)
    (_tail : TailControl) : S5MarkedReplay 3
theorem rootReplay4 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI)
    (_tail : TailControl) : S5RootReplay 4
theorem markedReplay4 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI)
    (_tail : TailControl) : S5MarkedReplay 4
theorem rootReplay5 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI)
    (_tail : TailControl) : S5RootReplay 5
theorem markedReplay5 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI)
    (_tail : TailControl) : S5MarkedReplay 5
theorem rootReplay6 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI)
    (_tail : TailControl) : S5RootReplay 6
theorem markedReplay6 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI)
    (_tail : TailControl) : S5MarkedReplay 6
theorem rootReplay7 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI)
    (_tail : TailControl) : S5RootReplay 7
theorem markedReplay7 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI)
    (_tail : TailControl) : S5MarkedReplay 7
theorem rootReplay8 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI)
    (_tail : TailControl) : S5RootReplay 8
theorem markedReplay8 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI)
    (_tail : TailControl) : S5MarkedReplay 8
```

</details>

## 3　证据等级

- **严格（Lean 内核）**　九行的 589 项、18 个整栏定理、2 个合并参数及 2 个阶段定理全部编译通过。对这 611 个目标分别执行 `#print axioms`，每项恰列 `propext`、`Classical.choice`、`Quot.sound`。[611 项原始公理输出](AXIOMS.txt)
- **严格（射线与数值）**　`shellRay_le_left` 由 G26 的 `tail_power` 控制四次幂。每笔尾行费用的 96 位区间上端均经 `Tail.check_sound` 提升为全射线界，`Tail.cell_budget` 把它用于真实窗口。[尾行上下界](lean/LegendreP2/Proofs/H27b/TailCert.lean) · [最末一行](lean/LegendreP2/Proofs/H27b/Row8.lean)
- **严格（导出核对）**　联合导出包含 611 个具名证明体，共 299,568,174 字节，SHA-256 为 `bbb0747b57d8369c29249b198380e10ce947f551c1e662c2f12a46414818228b`。导出与全闭包公理扫描合计 38.201 秒。[联合导出](lean/.lake/build/Stage-h27b.ndjson) · [核验原文](kernel_replay.log)
- **严格（独立内核）**　`con-ron --verified --jobs=1` 完成全部 45,151 个类型检查，接受 46,105 条声明，退出码 0，墙钟用时 1,782.481 秒。[独立重放回执](kernel_replay.log)
- **浮点**　有限行频率搜索用来选择数据，日志中的根栏初筛余量属于浮点诊断。标记生成日志另以 200 位 Arb 球给出主项余量。正式证明重新检查每份有理数据、费用的区间上界以及与冻结额度的比较。

## 4　未完成与风险

S5 剩余 0 项。九行均已完成逐模块编译、签名核对、公理审计和独立内核重放。原骨架陈述没有需要修正之处，合并时可直接导入 `LegendreP2.Proofs.H27b.Stage`。[阶段入口](lean/LegendreP2/Proofs/H27b/Stage.lean)
