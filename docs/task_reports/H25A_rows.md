# H25A　S9 负格逐行收据

## 1　结论

四行 4,531 格中，已在原冻结高度证明 1,745 格的 `PaidIndex`。其中 990 格新增，755 格引自 H25 已证基线。
原选轮格已付 1,293/1,302，原选平方格已付 452/3,229。
尚差 2,786 个原格。无附加假设的整行收据仍需第四节列出的付款。

L7 已核验 4/4 个整栏和 2/17 个 A 组前缀文件。整栏与 L9 逐格计数分别核算。

## 2　依据


| 行 | 闭区间 L | 总格数 | 基线 | 新增 | 轮格已付 / 总数 | 平方格已付 / 总数 | 已付 | 缺口 |
|---:|:---|---:|---:|---:|---:|---:|---:|---:|
| 38 | [125,130] | 1334 | 182 | 364 | 311 / 311 | 235 / 1023 | 546 | 788 |
| 34 | [112,114] | 1293 | 180 | 224 | 361 / 361 | 43 / 932 | 404 | 889 |
| 30 | [94,100] | 965 | 159 | 217 | 269 / 269 | 107 / 696 | 376 | 589 |
| 26 | [74,78] | 939 | 234 | 185 | 352 / 361 | 67 / 578 | 419 | 520 |
行号从 1 起，格号从 0 起。支付以冻结步和冻结高度覆盖实际素数参数。换半径、截点或分窗时，检查器须证明所有子窗覆盖母窗。轮格与平方格依 G25 原表的 `recipeNumber` 分类，同一格只计一次。[逐包派工表](lean/LegendreP2/Proofs/H25/cost_jobs.tsv)　[上游基线](lean/LegendreP2/Proofs/H25/cost_builds.tsv)　[原命题](lean/LegendreP2/Proofs/H25/RowAssembly.lean)

| 新增格的付款方法 | 38 | 34 | 30 | 26 |
|:---|---:|---:|---:|---:|
| 单素数前缀及分窗 | 2 | 2 | 2 | 2 |
| 层积分 | 9 | 25 | 4 | 0 |
| 模 2310 分窗 | 0 | 0 | 7 | 9 |
| 模 2310 加 13 至 61 的上下界递推 | 98 | 109 | 84 | 110 |
| 模 19# 的整周期位平面 | 62 | 78 | 49 | 64 |
| 模 19# 加后续素数的递推 | 0 | 10 | 0 | 0 |
| 有限一阶矩，系数 3/10 | 12 | 0 | 0 | 0 |
| 有限一阶矩，系数 1/4 | 38 | 0 | 0 | 0 |
| 有限一阶矩，系数 28/125 | 41 | 0 | 0 | 0 |
| 有限一阶矩及非零小素数余项 | 40 | 0 | 0 | 0 |
| 截断 Euler 和的 Gram 下界与分档有限矩 | 62 | 0 | 71 | 0 |

| 行 | 既有短轮与模 210 | 拆窗 | 模 2310 | 细分 2310 | 定宽平方 | 整窗前缀（轮 / 平方） | 分窗前缀（轮 / 平方） |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 38 | 67 | 7 | 11 | 5 | 0 | 27 / 30 | 23 / 12 |
| 34 | 64 | 11 | 12 | 0 | 0 | 41 / 39 | 9 / 4 |
| 30 | 68 | 14 | 4 | 0 | 0 | 7 / 8 | 30 / 28 |
| 26 | 86 | 13 | 11 | 0 | 0 | 24 / 34 | 33 / 33 |

轮上界从模 2310 每个平移窗的最大、最小计数出发。加入素数 p 时，整倍子列的长度在 ⌊B/p⌋ 与 ⌈B/p⌉ 之间，可用已有表界住删去项。需要更紧的界时，在模 19# = 9,699,690 的整周期上用自然数位平面核对所有平移。最高行原 LP 表的 178 个定宽上界及对应的 81 格预算有独立的无条件定理。[FutureLP38Counts](lean/LegendreP2/Proofs/H25/FutureLP38Counts.lean)　[FutureLP19Extrema01](lean/LegendreP2/Proofs/H25/FutureLP19Extrema01.lean)

平方格前缀检查在每个叶窗用有理上下界控制真实截点、梯形权和扣款。17/16 容量表扩展至 1008 档，保存 588 个截点，最大截点 1,048,576。两档、三档及延至 1999 的前缀检查均回到原格的定义。[FutureSquare30Part02](lean/LegendreP2/Proofs/H25/FutureSquare30Part02.lean)　[FutureSquare34Part00](lean/LegendreP2/Proofs/H25/FutureSquare34Part00.lean)

中心平方格在每个闭子窗选取整数半径 R 与相同截点 C。G13 的全 Gram 和给出分母下界，G28 的逐素数系数界用对数端点控制正余对，G15 的一阶绝对矩用有限轮矩阵控制。G16 的相位界与冻结价格在每个叶窗比较，再按闭窗拼接。[FutureSquare26Part02](lean/LegendreP2/Proofs/H25/FutureSquare26Part02.lean)　[FutureSquare26Part03](lean/LegendreP2/Proofs/H25/FutureSquare26Part03.lean)　[FutureSquare38Part06](lean/LegendreP2/Proofs/H25/FutureSquare38Part06.lean)

小半径下另证了定量 Gram 下界。先对不超过 5 的素数筛去平方项，误差绝对值至多 60/R。加入较大素数 p 时，用已证的五素数下界控制 R/p，用上游全 Gram 上界控制 R/p²，再对 p 的有限集求和。得到 R≥100000、20000、10000、5000 时，Gram 至少是 log R 加 1.31、1.30、1.29、1.275。冻结高度不变。[FutureSquare34Part01](lean/LegendreP2/Proofs/H25/FutureSquare34Part01.lean)　[FutureSquare30Part05](lean/LegendreP2/Proofs/H25/FutureSquare30Part05.lean)

L7 的 root / marked 定理分别覆盖本栏全部有效指标。在第 38 行，独立有理脚本核对 55 个根窗、11 个标记窗。在第 34 行，核对 8 个根窗、4 个标记窗。最小正余量乘 10⁹ 向下取整，依次为 6378、10204、3364、51567。17 个 A 组前缀转移接受各自起点的 `At` 证书。四个整栏 `receipt` 自带状态证明。逐项与上游 `cost_hybrid_prefixes.tsv` 比对了 212 个公开转移的输入、输出整数。17 个文件各含 1,024 个素数，共 17,408 个。独立整数筛对每个半开区间 [a,b) 作了复算。

### 时间与内存

跨行共用的支持模块按文件名所属行只计一次，LP 和 L7 前缀另列。墙钟包括导入、精化及内核检查。内核秒为同一次 profiler 的累计 `type checking`，可能有舍入。峰值为一个进程的峰值工作集。

| 模块归属 | 已编 | 成功编译秒 | 累计内核秒 | 峰值 MiB |
|:---|---:|---:|---:|---:|
| 第 38 行 | 12 | 1041.834 | 668.602 | 5714.0 |
| 第 34 行 | 6 | 493.365 | 173.720 | 4382.6 |
| 第 30 行 | 6 | 576.097 | 185.100 | 4263.5 |
| 第 26 行 | 7 | 725.072 | 519.576 | 6200.5 |
| 共享 LP | 7 | 844.262 | 628.110 | 5909.7 |
| 共享 L7 前缀 | 2 | 104.414 | 55.700 | 3548.2 |
| 全部 | 40 | 3785.044 | 2230.808 | 6200.5 |

全部开发与编译尝试的最大实测峰值为 7709.9 MiB。表内只计最终成功版。行合并按每 24 格一个有限命题检查索引，矩估计与素数前缀则在文件内分段。

生成、搜索的实测秒列于下表。同一格可以先后试多种生成器。未单列的生成步骤没有逐行实测。

| 项目 | 38 | 34 | 30 | 26 | 共用或全批 |
|:---|---:|---:|---:|---:|---:|
| 轮位平面选包 | 0.018 | 5.885 | 0.012 | 0.019 | 共用位平面 4.651 |
| 模 2310 递推搜索、打包 | — | — | — | — | 1.727 |
| 两档前缀 | 0.404 | 0.262 | 0.520 | 0.569 | — |
| 三档前缀 | 0.260 | 0.236 | 0.403 | 0.496 | — |
| 二倍容量前缀 | 0.08 | 0.06 | 0.39 | 0.30 | — |
| 混合容量 | — | — | — | — | 六包 30.07 |
| 扩展至 1999 | 20.16 | 28.92 | 34.78 | 39.22 | 各列为从启动的累计秒数 |
| 1008 档补充搜索 | 1.239 | — | 1.081 | 1.151 | — |

中心平方的有理全窗搜索中，保留小素数余对的一批 96 格共 1096 叶，搜索 2.02 秒。第 34 行 21 格的 127 前缀支出共 448 叶，生成 1.59 秒。改用更强 Gram 下界后的四行初筛（184 个新增候选）用时 10.873 秒。第 30、26 行的分档增补搜索分别用时 4.37、5.15 秒。该处秒数记录见证生成。下表给出这些见证在正式文件中的编译成本。

<details><summary>每个模块的文件与计时</summary>

| 文件 | 成功编译秒 | 累计内核秒 | 峰值 MiB |
|:---|---:|---:|---:|
| [FutureHybrid34Marked](lean/LegendreP2/Proofs/H25/FutureHybrid34Marked.lean) | 55.846 | 24.8 | 4026.6 |
| [FutureHybrid34Root](lean/LegendreP2/Proofs/H25/FutureHybrid34Root.lean) | 32.484 | 1.84 | 3306.4 |
| [FutureHybrid38Marked](lean/LegendreP2/Proofs/H25/FutureHybrid38Marked.lean) | 205.022 | 148.0 | 5714.0 |
| [FutureHybrid38Root](lean/LegendreP2/Proofs/H25/FutureHybrid38Root.lean) | 195.072 | 146.0 | 3804.1 |
| [FutureHybridPrefix01](lean/LegendreP2/Proofs/H25/FutureHybridPrefix01.lean) | 58.731 | 28.6 | 3548.2 |
| [FutureHybridPrefix65](lean/LegendreP2/Proofs/H25/FutureHybridPrefix65.lean) | 45.683 | 27.1 | 3398.9 |
| [FutureLP19Extrema01](lean/LegendreP2/Proofs/H25/FutureLP19Extrema01.lean) | 135.060 | 103.0 | 4897.6 |
| [FutureLP19Extrema05](lean/LegendreP2/Proofs/H25/FutureLP19Extrema05.lean) | 31.264 | 2.51 | 5537.5 |
| [FutureLP19Extrema09](lean/LegendreP2/Proofs/H25/FutureLP19Extrema09.lean) | 83.136 | 53.5 | 4412.2 |
| [FutureLP19Extrema13](lean/LegendreP2/Proofs/H25/FutureLP19Extrema13.lean) | 63.563 | 39.8 | 4193.8 |
| [FutureLP19Extrema17](lean/LegendreP2/Proofs/H25/FutureLP19Extrema17.lean) | 115.702 | 87.0 | 4305.6 |
| [FutureLP19Extrema21](lean/LegendreP2/Proofs/H25/FutureLP19Extrema21.lean) | 332.385 | 293.0 | 5909.7 |
| [FutureLP38Counts](lean/LegendreP2/Proofs/H25/FutureLP38Counts.lean) | 83.152 | 49.3 | 3418.4 |
| [FutureSquare26Part01](lean/LegendreP2/Proofs/H25/FutureSquare26Part01.lean) | 21.839 | 1.68 | 3364.7 |
| [FutureSquare26Part02](lean/LegendreP2/Proofs/H25/FutureSquare26Part02.lean) | 22.646 | 0.627 | 3402.1 |
| [FutureSquare26Part03](lean/LegendreP2/Proofs/H25/FutureSquare26Part03.lean) | 298.499 | 273.0 | 6200.5 |
| [FutureSquare26Part04](lean/LegendreP2/Proofs/H25/FutureSquare26Part04.lean) | 296.709 | 219.0 | 5167.9 |
| [FutureSquare30Part01](lean/LegendreP2/Proofs/H25/FutureSquare30Part01.lean) | 58.815 | 1.07 | 3377.4 |
| [FutureSquare30Part02](lean/LegendreP2/Proofs/H25/FutureSquare30Part02.lean) | 130.634 | 78.2 | 4263.5 |
| [FutureSquare30Part05](lean/LegendreP2/Proofs/H25/FutureSquare30Part05.lean) | 80.533 | 50.8 | 4119.3 |
| [FutureSquare34Part01](lean/LegendreP2/Proofs/H25/FutureSquare34Part01.lean) | 26.850 | 5.08 | 3860.5 |
| [FutureSquare38Part01](lean/LegendreP2/Proofs/H25/FutureSquare38Part01.lean) | 35.079 | 0.0871 | 3309.8 |
| [FutureSquare38Part02](lean/LegendreP2/Proofs/H25/FutureSquare38Part02.lean) | 88.697 | 67.9 | 3636.1 |
| [FutureSquare38Part03](lean/LegendreP2/Proofs/H25/FutureSquare38Part03.lean) | 68.491 | 46.5 | 3633.9 |
| [FutureSquare38Part04](lean/LegendreP2/Proofs/H25/FutureSquare38Part04.lean) | 62.246 | 42.4 | 3632.0 |
| [FutureSquare38Part05](lean/LegendreP2/Proofs/H25/FutureSquare38Part05.lean) | 43.486 | 22.8 | 3700.4 |
| [FutureSquare38Part06](lean/LegendreP2/Proofs/H25/FutureSquare38Part06.lean) | 126.023 | 92.5 | 4185.2 |
| [FutureSquare38Part07](lean/LegendreP2/Proofs/H25/FutureSquare38Part07.lean) | 100.576 | 71.4 | 4083.6 |
| [FutureWheel26Part04](lean/LegendreP2/Proofs/H25/FutureWheel26Part04.lean) | 19.239 | 0.669 | 3345.5 |
| [FutureWheel26Part05](lean/LegendreP2/Proofs/H25/FutureWheel26Part05.lean) | 33.470 | 11.6 | 3763.1 |
| [FutureWheel26Part06](lean/LegendreP2/Proofs/H25/FutureWheel26Part06.lean) | 32.670 | 13.0 | 4345.0 |
| [FutureWheel30Part05](lean/LegendreP2/Proofs/H25/FutureWheel30Part05.lean) | 197.850 | 27.6 | 3471.7 |
| [FutureWheel30Part06](lean/LegendreP2/Proofs/H25/FutureWheel30Part06.lean) | 87.219 | 27.2 | 3590.6 |
| [FutureWheel30Part07](lean/LegendreP2/Proofs/H25/FutureWheel30Part07.lean) | 21.046 | 0.23 | 3311.4 |
| [FutureWheel34Part07](lean/LegendreP2/Proofs/H25/FutureWheel34Part07.lean) | 64.807 | 17.7 | 3725.3 |
| [FutureWheel34Part08](lean/LegendreP2/Proofs/H25/FutureWheel34Part08.lean) | 93.731 | 42.6 | 3764.5 |
| [FutureWheel34Part09](lean/LegendreP2/Proofs/H25/FutureWheel34Part09.lean) | 219.647 | 81.7 | 4382.6 |
| [FutureWheel38Part08](lean/LegendreP2/Proofs/H25/FutureWheel38Part08.lean) | 40.692 | 16.5 | 3645.4 |
| [FutureWheel38Part09](lean/LegendreP2/Proofs/H25/FutureWheel38Part09.lean) | 49.993 | 13.9 | 3593.5 |
| [FutureWheel38Part10](lean/LegendreP2/Proofs/H25/FutureWheel38Part10.lean) | 26.457 | 0.615 | 3408.5 |

</details>

### 复现与定理

从任务目录运行。版本为 Lean 4.35.0，Mathlib 提交 `56a005855ea17e0b0958f73ec801ae140b0a1679`。编译记录在 [attempts.jsonl](lean/.lake/build/H25A/attempts.jsonl)，原始 profiler 输出按模块名和源码哈希保存在同目录。

```powershell
$pyA = 'D:\UGit\AI4S\.venv\Scripts\python.exe'
$cacheA = 'lean/.lake/build/H25A'
& $pyA -B -X utf8 "$cacheA/check-assignment.py"
& $pyA -B -X utf8 "$cacheA/replay-2310-widths.py"
& $pyA -B -X utf8 "$cacheA/replay-wheel-moment-A.py"
& $pyA -B -X utf8 "$cacheA/audit-hybrid-witnesses.py"
& $pyA -B -X utf8 "$cacheA/audit-A-prefixes.py"
& $pyA -B -X utf8 "$cacheA/audit-fine-mesh.py"
& $pyA -B -X utf8 "$cacheA/replay-abel.py"
& $pyA -B -X utf8 "$cacheA/join-rows.py"
& $pyA -B -X utf8 "$cacheA/status-A.py"
& $pyA -B -X utf8 "$cacheA/audit-A.py" --export
```

逐模块编译从 `lean/` 运行，先编直接依赖。以下给出共用定宽模块的完整命令。

```powershell
$moduleA = 'FutureLP38Counts'
lake --no-cache env lean -j1 -M 6656 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dprofiler=true -Dprofiler.threshold=100 -o ".lake/build/lib/lean/LegendreP2/Proofs/H25/$moduleA.olean" "LegendreP2/Proofs/H25/$moduleA.lean"
```

见证搜索与生成见 `two_three_search.py`、`dyadic_search.py`、`mixed_search.py`、`extended-1999-search.py`、`fine-square-group.py` 和同目录分包器。`join-rows.py --write` 按原 `cost_jobs.tsv` 重建四份合并文件。

四份行接口在 `LegendreP2.Proofs.H25.FutureJoinNN` 下。`paid`、`count`、`exactCoverage` 无附加假设。`receipt` 接受上游节点的 `PrimeEstimates` 和本任务尚未支付的格。L7 四个 `receipt` 只有有效索引参数。轮包 `paidAll` 及平方包 `complete` 或 `…Paid_index` 只有索引归属前提。

## 3　证据等级

- **严格（Lean 内核）**。第一节只计经内核核验的逐格收据。冻结表、指标归属、每个付款证明均在 Lean 中检查。
- **逐模块公理输出**。已编文件的原始查询见 [AXIOMS.txt](AXIOMS.txt)。集中审计尚未完成。
- **独立内核复核未完成**。第一节给出 Lean 原内核的覆盖。

- **严格（精确有理复算）**。Abel 余量按原 G25 表的上取整误差、相邻高度差和端点项计算。L7 的有理复算覆盖所有证书叶窗。`audit-fine-mesh.py` 从 82,025 个素数重建 588 个状态，逐字核对全部 592,704 对容量界。`replay-wheel-moment-A.py` 用 13.240 秒核对 2,836 个模 19# 宽度、4,823 个模 2310 宽度和 52,565 项递推，并检查所有 735 个新增派发轮格和矩阵常数。
- **浮点**。半径、截点和矩常数的试探只用于选择证书。没有使用 RH 或 GRH。

## 4　未完成与风险

每个缺口 j 尚需原命题 `LegendreP2.Proofs.H25.PaidIndex i j`，四行对应的 `i : Fin 38` 分别是 37、33、29、25。下表给出每个派工包的零基闭索引段。

| 行 | 派工包 | 已付 / 派工 | 缺口 j |
|---:|:---|---:|:---|
| 38 | [FutureSquare38Part00](lean/LegendreP2/Proofs/H25/FutureSquare38Part00.lean) | 0 / 97 | `0..96` |
| 38 | [FutureSquare38Part01](lean/LegendreP2/Proofs/H25/FutureSquare38Part01.lean) | 0 / 73 | `97..169` |
| 38 | [FutureSquare38Part02](lean/LegendreP2/Proofs/H25/FutureSquare38Part02.lean) | 0 / 59 | `170..228` |
| 38 | [FutureSquare38Part03](lean/LegendreP2/Proofs/H25/FutureSquare38Part03.lean) | 0 / 58 | `229..286` |
| 38 | [FutureSquare38Part04](lean/LegendreP2/Proofs/H25/FutureSquare38Part04.lean) | 0 / 59 | `287..345` |
| 38 | [FutureSquare38Part05](lean/LegendreP2/Proofs/H25/FutureSquare38Part05.lean) | 37 / 66 | `346..372,375..376` |
| 38 | [FutureSquare38Part06](lean/LegendreP2/Proofs/H25/FutureSquare38Part06.lean) | 114 / 117 | `507,515,522` |
| 38 | [FutureSquare38Part07](lean/LegendreP2/Proofs/H25/FutureSquare38Part07.lean) | 42 / 118 | `529,537,573..646` |
| 38 | [FutureSquare38Part08](lean/LegendreP2/Proofs/H25/FutureSquare38Part08.lean) | 0 / 117 | `647..763` |
| 38 | [FutureSquare38Part09](lean/LegendreP2/Proofs/H25/FutureSquare38Part09.lean) | 0 / 117 | `764..880` |
| 38 | [FutureSquare38Part10](lean/LegendreP2/Proofs/H25/FutureSquare38Part10.lean) | 0 / 100 | `881..980` |
| 38 | [FutureWheel38Part08](lean/LegendreP2/Proofs/H25/FutureWheel38Part08.lean) | 79 / 79 | 全部已付 |
| 38 | [FutureWheel38Part09](lean/LegendreP2/Proofs/H25/FutureWheel38Part09.lean) | 85 / 85 | 全部已付 |
| 38 | [FutureWheel38Part10](lean/LegendreP2/Proofs/H25/FutureWheel38Part10.lean) | 7 / 7 | 全部已付 |
| 34 | [FutureSquare34Part00](lean/LegendreP2/Proofs/H25/FutureSquare34Part00.lean) | 0 / 100 | `0..99` |
| 34 | [FutureSquare34Part01](lean/LegendreP2/Proofs/H25/FutureSquare34Part01.lean) | 0 / 58 | `100..157` |
| 34 | [FutureSquare34Part02](lean/LegendreP2/Proofs/H25/FutureSquare34Part02.lean) | 0 / 96 | `158..253` |
| 34 | [FutureSquare34Part03](lean/LegendreP2/Proofs/H25/FutureSquare34Part03.lean) | 0 / 117 | `254..370` |
| 34 | [FutureSquare34Part04](lean/LegendreP2/Proofs/H25/FutureSquare34Part04.lean) | 0 / 88 | `371..458` |
| 34 | [FutureSquare34Part05](lean/LegendreP2/Proofs/H25/FutureSquare34Part05.lean) | 0 / 117 | `459..575` |
| 34 | [FutureSquare34Part06](lean/LegendreP2/Proofs/H25/FutureSquare34Part06.lean) | 0 / 118 | `576..693` |
| 34 | [FutureSquare34Part07](lean/LegendreP2/Proofs/H25/FutureSquare34Part07.lean) | 0 / 117 | `694..810` |
| 34 | [FutureSquare34Part08](lean/LegendreP2/Proofs/H25/FutureSquare34Part08.lean) | 0 / 78 | `811..888` |
| 34 | [FutureWheel34Part07](lean/LegendreP2/Proofs/H25/FutureWheel34Part07.lean) | 42 / 42 | 全部已付 |
| 34 | [FutureWheel34Part08](lean/LegendreP2/Proofs/H25/FutureWheel34Part08.lean) | 128 / 128 | 全部已付 |
| 34 | [FutureWheel34Part09](lean/LegendreP2/Proofs/H25/FutureWheel34Part09.lean) | 54 / 54 | 全部已付 |
| 30 | [FutureSquare30Part00](lean/LegendreP2/Proofs/H25/FutureSquare30Part00.lean) | 0 / 112 | `0..111` |
| 30 | [FutureSquare30Part01](lean/LegendreP2/Proofs/H25/FutureSquare30Part01.lean) | 0 / 64 | `112..175` |
| 30 | [FutureSquare30Part02](lean/LegendreP2/Proofs/H25/FutureSquare30Part02.lean) | 0 / 64 | `176..239` |
| 30 | [FutureSquare30Part03](lean/LegendreP2/Proofs/H25/FutureSquare30Part03.lean) | 0 / 64 | `240..303` |
| 30 | [FutureSquare30Part04](lean/LegendreP2/Proofs/H25/FutureSquare30Part04.lean) | 0 / 64 | `304..367` |
| 30 | [FutureSquare30Part05](lean/LegendreP2/Proofs/H25/FutureSquare30Part05.lean) | 71 / 88 | `424..426,432..435,440..444,448..452` |
| 30 | [FutureSquare30Part06](lean/LegendreP2/Proofs/H25/FutureSquare30Part06.lean) | 0 / 128 | `456..583` |
| 30 | [FutureSquare30Part07](lean/LegendreP2/Proofs/H25/FutureSquare30Part07.lean) | 0 / 76 | `584..659` |
| 30 | [FutureWheel30Part05](lean/LegendreP2/Proofs/H25/FutureWheel30Part05.lean) | 35 / 35 | 全部已付 |
| 30 | [FutureWheel30Part06](lean/LegendreP2/Proofs/H25/FutureWheel30Part06.lean) | 107 / 107 | 全部已付 |
| 30 | [FutureWheel30Part07](lean/LegendreP2/Proofs/H25/FutureWheel30Part07.lean) | 4 / 4 | 全部已付 |
| 26 | [FutureSquare26Part00](lean/LegendreP2/Proofs/H25/FutureSquare26Part00.lean) | 0 / 100 | `0..99` |
| 26 | [FutureSquare26Part01](lean/LegendreP2/Proofs/H25/FutureSquare26Part01.lean) | 0 / 66 | `100..165` |
| 26 | [FutureSquare26Part02](lean/LegendreP2/Proofs/H25/FutureSquare26Part02.lean) | 0 / 64 | `166..229` |
| 26 | [FutureSquare26Part03](lean/LegendreP2/Proofs/H25/FutureSquare26Part03.lean) | 0 / 64 | `230..293` |
| 26 | [FutureSquare26Part04](lean/LegendreP2/Proofs/H25/FutureSquare26Part04.lean) | 0 / 64 | `294..357` |
| 26 | [FutureSquare26Part05](lean/LegendreP2/Proofs/H25/FutureSquare26Part05.lean) | 0 / 96 | `358..453` |
| 26 | [FutureSquare26Part06](lean/LegendreP2/Proofs/H25/FutureSquare26Part06.lean) | 0 / 57 | `454..507,510..512` |
| 26 | [FutureWheel26Part04](lean/LegendreP2/Proofs/H25/FutureWheel26Part04.lean) | 5 / 5 | 全部已付 |
| 26 | [FutureWheel26Part05](lean/LegendreP2/Proofs/H25/FutureWheel26Part05.lean) | 128 / 128 | 全部已付 |
| 26 | [FutureWheel26Part06](lean/LegendreP2/Proofs/H25/FutureWheel26Part06.lean) | 52 / 52 | 全部已付 |
| 26 | [FutureWheel26Part07](lean/LegendreP2/Proofs/H25/FutureWheel26Part07.lean) | 0 / 9 | `898..901,908..911,938` |

第 26 行 Part03、Part04 的分档平方付款从 Part05 导入。Part05 的 `part03StrongSlots`、`part04StrongSlots`、`strongSlots` 分别对照三个原派工包。这样避免数学支持模块反向导入自己的使用者。

各行的 Abel 余量为冻结费用上限减实付 Abel 费用，向下取至十八位小数。改变一格高度也会改变相邻高度差费用。

| 行 | 合并的缺口 | 冻结 Abel 余量下界 |
|---:|:---|---:|
| 38 | `0..372,375..376,507,515,522,529,537,573..980` | 0.000246996473303648 |
| 34 | `0..888` | 0.000306149635594851 |
| 30 | `0..367,424..426,432..435,440..444,448..452,456..659` | 0.000825873919684145 |
| 26 | `0..507,510..512,898..901,908..911,938` | 0.002577562872368032 |

四个最前缺口各有一个明确失败的细容量检查点。把该点可用的整张 17/16 表逐层合并后，所得有理价格仍超出原高度。下表给出这项具体检查的超额下界（向下取九位），其他见证可得到不同价格。[精确分数](lean/.lake/build/H25A/first-gap-prices.json)　[复算脚本](lean/.lake/build/H25A/diagnose-first-gaps.py)

| 行 | j | L | 容量编号 k | 此项检查超额下界 |
|---:|---:|:---|---:|---:|
| 38 | 23 | 130 | 896 | 0.021967978 |
| 34 | 19 | 11385593/100000 | 772 | 0.017132096 |
| 30 | 56 | 99736373/1000000 | 678 | 0.009764794 |
| 26 | 66 | 7796717/100000 | 525 | 0.001639531 |

未找到冻结高度下无法支付的反例，最小加高量未确定。带 `Budgets` 的平方装配已提供同一价格下的相位和余对界，还须对所有实际窗证明该价格不超过冻结高度。这些条件接口没有计入第一节。

本版尚未完成编译的文件为 FutureHybridPrefix05, FutureHybridPrefix09, FutureHybridPrefix13, FutureHybridPrefix17, FutureHybridPrefix21, FutureHybridPrefix25, FutureHybridPrefix29, FutureHybridPrefix33, FutureHybridPrefix37, FutureHybridPrefix41, FutureHybridPrefix45, FutureHybridPrefix49, FutureHybridPrefix53, FutureHybridPrefix57, FutureHybridPrefix61, FutureJoin26, FutureJoin30, FutureJoin34, FutureJoin38, FutureSquare26Part00, FutureSquare26Part05, FutureSquare26Part06, FutureSquare30Part00, FutureSquare30Part03, FutureSquare30Part04, FutureSquare30Part06, FutureSquare30Part07, FutureSquare34Part00, FutureSquare34Part02, FutureSquare34Part03, FutureSquare34Part04, FutureSquare34Part05, FutureSquare34Part06, FutureSquare34Part07, FutureSquare34Part08, FutureSquare38Part00, FutureSquare38Part08, FutureSquare38Part09, FutureSquare38Part10, FutureWheel26Part07。
