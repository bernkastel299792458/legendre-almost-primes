# 固定 Selberg 平方的复现与分片

本目录使用 G25 派工表的一基行号，格号从 0 起。每项 `singletonPaid` 都取原始素数截点和原始 Abel 高度。

## 定宽证书

在任务根运行以下 PowerShell 命令。脚本只生成找到的证书，遇到同名文件会比对内容。`build_h25.py` 串行取得编译槽，直接调用单线程 Lean。

```powershell
$py = 'D:\UGit\AI4S\.venv\Scripts\python.exe'
$dir = 'lean/LegendreP2/Proofs/H25'
$env:H25_LEAN_MEMORY_MB = '6000'
& $py -X utf8 -B "$dir/wheel_square.py" --rows 20 19 18 --emit
& $py -X utf8 -B build_h25.py Geometry WheelSquareSupport WheelSquareSingleton WheelSquareAPI WheelSquareCell WheelSquareFrozen WheelSquareScaled WheelSquareChunks
& $py -X utf8 -B build_h25.py WheelSquare20A WheelSquareReuse WheelSquareRow20
& $py -X utf8 -B build_h25.py WheelSquare19A WheelSquare19B WheelSquareRow19
& $py -X utf8 -B build_h25.py WheelSquare18A WheelSquareRow18
```

[定宽扫描](wheel_square_scan.tsv) 包含第 38 至 17 行的六组备选半径。每种支撑取共同分母 D，将支撑上的 D/φ(i) 作为整数打包，每字含 32 项。支撑以外的项为零。`scaledMass_eq` 识别每个素数的整数倍数和，`squareFromChunks` 独立检查 64 个索引上的 φ 和残余素数费用。多个格共用最小振幅的支撑证明，`squareCheck_raise` 处理较大的合法振幅。`squareAt_sound` 使用已证明的行几何把有理型价格转换为真实外扣款。

## 已核验的行与耗时

| 原行 | 已证原格 j | 支撑内核（秒） | 行模块（秒） |
| --- | --- | ---: | ---: |
| 20 | 39 | 155.135 | 27.186 |
| 19 | 21–40、45–52 | 56.297 + 77.955 | 24.771 |
| 18 | 41–48 | 56.430 | 32.264 |

以上 37 格均已给出无条件的 `singletonPaid`。第 19 行的 21–36 已由 G25 支付，按原格去重后新增 21 格。两大半径的实际有符号权阵也已全验。R=1400 的 `bucket1400WeightsChecked` 用时 58.826 秒，R=1600 的 `bucket1600WeightsChecked` 用时 72.883 秒。这两项供应高行条件接口中的 `weights` 参数。高行仍保留 `SquareData.check` 与精确矩界。

## 有符号矩候选

```powershell
& $py -X utf8 -B "$dir/wheel_square_merged.py" --moments "$dir/wheel_square_merged_moments.tsv" --manifest "$dir/wheel_square_merged_slabs.tsv"
& $py -X utf8 -B "$dir/wheel_square_prices.py" --emit-dir $dir
& $py -X utf8 -B build_h25.py Payment WheelSquareMerged WheelSquareBuckets WheelSquareWeight WheelSquarePhaseSlabs WheelSquareSignedRow38 WheelSquareSignedRow36
```

Python 先对相同的 `lcm(i,j)` 合并有符号系数，再取绝对值。[分段价格表](wheel_square_merged_slabs.tsv) 在 7 个最高行得到 103 个原平方格，剔除同期前缀表和大轮表已有证明后余 25 个。第二条命令为第 38 行格 974、975、976 和第 36 行格 934 生成固定支撑、32 等分的 Lean 价格接口。第 38 行的三个格共用 R=C=1600，第 36 行用 R=C=1400。这些接口保留静态支撑检查、真实系数检查和矩上界作为显式参数，未付清时不计入已证原格。

设 T 为支撑上 D/φ 的和，A(i) 为带符号的整数 Selberg 系数分子。逐格余项只需 `LcmPrice R R T M a`，它的整数充分条件为

```
Σ_m m |Σ_{lcm(i,j)=m} A(i) A(j)| ≤ (M T)².
```

精确上整矩 M 在 R=1400 时为 100262，在 R=1600 时为 129170。`integerWeight_of_scaled` 用整数倍数和检查实际带符号的 A(i)，并通过平方自由支撑上的 μ(j/i)μ(j)=μ(i) 改写原 Selberg 系数。支撑向量和系数向量均以 32 项为一字存储。

## 互不冲突的任务

每个半径分三个阶段。`--groups-per-module` 的默认值是 4，参与同一半径的各任务保留此参数。

| 所有者 | 命令参数（另加 `--radius R --emit-dir $dir`） | 唯一写入的模块 |
| --- | --- | --- |
| 支撑准备 | `--bank-only --weights` | `WheelSquareBucketDataR`、`WheelSquareBucketRWeights` |
| 第 k 个矩分片 | `--worker --shard k` | `WheelSquareBucketRBlockKKK`，KKK 是三位十进制 k |
| 汇总 | `--join-only` | `WheelSquareBucketRPrice` |

```powershell
& $py -X utf8 -B "$dir/wheel_square_buckets.py" --radius 1400 --emit-dir $dir --bank-only --weights
& $py -X utf8 -B "$dir/wheel_square_buckets.py" --radius 1400 --emit-dir $dir --worker --shard 1
& $py -X utf8 -B build_h25.py WheelSquareBucket1400Block001
```

R=1400 可派 k=0…55（223 桶），R=1600 可派 k=0…62（252 桶）。所有工人只 import 对应半径的公共数据。每个桶按最大素因子 p 汇集新增支撑 G，并求 G×G、G×已有支撑、已有支撑×G 三部分之和。相同周期都落在同一桶，独立整数费用加回全局。`lcmPrice_of_buckets` 验证支撑的排列及总预算。R=1400 共 365085 个无序对，对应 197477 个周期。最重的 p=41 桶有 4697 个无序对。R=1600 共 477753 个无序对，对应 257338 个周期。最重的 p=43 桶有 6084 个无序对。[R=1400 各桶分子及规模](wheel_square_buckets1400.tsv)

完成所有具体分片并编译 `WheelSquareBucketRPrice` 后，同半径的多个格可以复用该矩。四个原格尚需相应的 `SquareData.check`。可用 `wheel_square_prices.py --support --emit-dir <独立目录>` 生成候选支撑模块。R=1600 该支撑曾在 6000 MiB 上限运行 285.103 秒后达到内存限制。该尝试保留生成器和日志。


R=1400 的第 000 分片覆盖 p=1、2、3、5，内核耗时 34.105 秒。第 003 分片覆盖 p=37、41、43、47，共 18343 个无序对。单线程在 6000 MiB 上限下运行 309.663 秒后主动停止以释放编译槽，未产出该分片的 Lean 证明，也未计入原格支付。

第 001 分片覆盖 p=7、11、13、17，共 2967 个无序对，含 1625 对的 p=17 桶。内核成功检查四个桶和对应的支撑拼接，用时 72.816 秒。已通过的 000、001 两个分片合计占 223 桶中的 8 个。其余 215 桶仍需证明。[全部 27 个交付模块的成功记录](wheel_square_build.tsv)
