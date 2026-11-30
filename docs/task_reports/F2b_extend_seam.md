# F2b · 平方开窗中至多两个素因子的有限前缀

## 1. 结论

已无条件证明每个整数 $1\le n<1,586,013,452,313,431$ 的开区间 $(n^2,(n+1)^2)$ 都含有按重数计至多有两个素因子的整数。
整数截点恰为 $\lceil e^{70/2}\rceil$。从该整数起 Lean 已证明 $\log(n^2)\ge 70$。
相对于 F2 的 $L=40$，可交给有限定理的新增 S9 整行共 8 行。已编译的行边界为 43、46、50、54、58、62、66、70。
截至该边界，计入 F2 历史基线后，可定位的构建时段取并集为 5.469 小时，分档调用保守相加为 6.432 小时（23,154.2 秒）；接口传递导入的项目 Lean 源码 1,629,303,967 字节。
默认 Lean 已编译至 L=70。已有独立 Nanoda 完整闭包成功记录的最高边界为 L=66。
最终统一接口位于 [SeamRangeExt.lean](lean/LegendreP2/Finite2/SeamRangeExt.lean)。

## 2. 依据

### 整数截点与严格覆盖

设一块为 $[l,h)$，取 $T=kh$、$D>0$。粗链相邻素数 $q,r$ 满足 $rT\le q(T+D)$。将粗链在 $n^2/T$ 处切开得到 $qT\le n^2<q(T+D)$。细链从不大于 $T$ 的素数跨到至少 $T+D$，各跳 $p\to s$ 至多 $2k$。再切细链得到 $pq\le n^2<sq$。由 $qkh\le n^2\le nh$ 有 $qk\le n$，故 $sq\le n^2+2n<(n+1)^2$。Lean 用 `ArithmeticFunction.cardFactors_mul` 核验 $sq$ 的 Ω；$s=q$ 也计两个因子。每块与前一块以半开端点拼接。[F2 双链定理](lean/LegendreP2/Finite/Chains.lean)

截点生成器用 200 位 Arb 提议整数 $N$。在 Lean 中对有理端点计算指数包围，逐项检查 $N-1<\exp(L/2)<N$，再用对数的严格单调性证明接缝引理。因此有限段包含所有 $1\le n<e^{L/2}$ 的整数，解析段可从 $N$ 开始。[LogBounds.lean](lean/LegendreP2/Finite2/LogBounds.lean) · [端点表](logs/log-cuts.tsv)

### 编译通过的接口

下列定理都无假设参数。逐行定理以明确的整数端点陈述，接缝引理的行号按预期类型读作实数。[接口类型预检](lean/LegendreP2/Finite2/StatementCheck.lean)

统一入口 [SeamRangeExt.lean](lean/LegendreP2/Finite2/SeamRangeExt.lean)。文件中定义的常量取 $N_1=1586013452313431$、$L_1=70$。

```lean
abbrev LegendreP2.Finite2.N₁ : ℕ := 1586013452313431
abbrev LegendreP2.Finite2.L₁ : ℚ := 70

theorem LegendreP2.Finite2.seam_range_ext :
    ∀ n : ℕ, 1 ≤ n → n < LegendreP2.Finite2.N₁ →
      ∃ a : ℕ, n ^ 2 < a ∧ a < (n + 1) ^ 2 ∧ ArithmeticFunction.cardFactors a ≤ 2
theorem LegendreP2.Finite2.seam_log_ext :
    ∀ n : ℕ, LegendreP2.Finite2.N₁ ≤ n → (LegendreP2.Finite2.L₁ : ℝ) ≤ Real.log ((n : ℝ) ^ 2)
```

**L = 43** · [有限段](lean/LegendreP2/Finite2/Range43.lean) · [对数段](lean/LegendreP2/Finite2/LogBounds.lean)

```lean
theorem LegendreP2.Finite2.seam_range_43 :
    ∀ n : ℕ, 1 ≤ n → n < 2174359554 →
      ∃ a : ℕ, n ^ 2 < a ∧ a < (n + 1) ^ 2 ∧ ArithmeticFunction.cardFactors a ≤ 2

theorem LegendreP2.Finite2.log_lower_43 :
    ∀ n : ℕ, 2174359554 ≤ n → 43 ≤ Real.log ((n : ℝ) ^ 2)
```

**L = 46** · [有限段](lean/LegendreP2/Finite2/Range46.lean) · [对数段](lean/LegendreP2/Finite2/LogBounds.lean)

```lean
theorem LegendreP2.Finite2.seam_range_46 :
    ∀ n : ℕ, 1 ≤ n → n < 9744803447 →
      ∃ a : ℕ, n ^ 2 < a ∧ a < (n + 1) ^ 2 ∧ ArithmeticFunction.cardFactors a ≤ 2

theorem LegendreP2.Finite2.log_lower_46 :
    ∀ n : ℕ, 9744803447 ≤ n → 46 ≤ Real.log ((n : ℝ) ^ 2)
```

**L = 50** · [有限段](lean/LegendreP2/Finite2/Range50.lean) · [对数段](lean/LegendreP2/Finite2/LogBounds.lean)

```lean
theorem LegendreP2.Finite2.seam_range_50 :
    ∀ n : ℕ, 1 ≤ n → n < 72004899338 →
      ∃ a : ℕ, n ^ 2 < a ∧ a < (n + 1) ^ 2 ∧ ArithmeticFunction.cardFactors a ≤ 2

theorem LegendreP2.Finite2.log_lower_50 :
    ∀ n : ℕ, 72004899338 ≤ n → 50 ≤ Real.log ((n : ℝ) ^ 2)
```

**L = 54** · [有限段](lean/LegendreP2/Finite2/Range54.lean) · [对数段](lean/LegendreP2/Finite2/LogBounds.lean)

```lean
theorem LegendreP2.Finite2.seam_range_54 :
    ∀ n : ℕ, 1 ≤ n → n < 532048240602 →
      ∃ a : ℕ, n ^ 2 < a ∧ a < (n + 1) ^ 2 ∧ ArithmeticFunction.cardFactors a ≤ 2

theorem LegendreP2.Finite2.log_lower_54 :
    ∀ n : ℕ, 532048240602 ≤ n → 54 ≤ Real.log ((n : ℝ) ^ 2)
```

**L = 58** · [有限段](lean/LegendreP2/Finite2/Range58.lean) · [对数段](lean/LegendreP2/Finite2/LogBounds.lean)

```lean
theorem LegendreP2.Finite2.seam_range_58 :
    ∀ n : ℕ, 1 ≤ n → n < 3931334297145 →
      ∃ a : ℕ, n ^ 2 < a ∧ a < (n + 1) ^ 2 ∧ ArithmeticFunction.cardFactors a ≤ 2

theorem LegendreP2.Finite2.log_lower_58 :
    ∀ n : ℕ, 3931334297145 ≤ n → 58 ≤ Real.log ((n : ℝ) ^ 2)
```

**L = 62** · [有限段](lean/LegendreP2/Finite2/Range62.lean) · [对数段](lean/LegendreP2/Finite2/LogBounds.lean)

```lean
theorem LegendreP2.Finite2.seam_range_62 :
    ∀ n : ℕ, 1 ≤ n → n < 29048849665248 →
      ∃ a : ℕ, n ^ 2 < a ∧ a < (n + 1) ^ 2 ∧ ArithmeticFunction.cardFactors a ≤ 2

theorem LegendreP2.Finite2.log_lower_62 :
    ∀ n : ℕ, 29048849665248 ≤ n → 62 ≤ Real.log ((n : ℝ) ^ 2)
```

**L = 66** · [有限段](lean/LegendreP2/Finite2/Range66.lean) · [对数段](lean/LegendreP2/Finite2/LogBounds.lean)

```lean
theorem LegendreP2.Finite2.seam_range_66 :
    ∀ n : ℕ, 1 ≤ n → n < 214643579785917 →
      ∃ a : ℕ, n ^ 2 < a ∧ a < (n + 1) ^ 2 ∧ ArithmeticFunction.cardFactors a ≤ 2

theorem LegendreP2.Finite2.log_lower_66 :
    ∀ n : ℕ, 214643579785917 ≤ n → 66 ≤ Real.log ((n : ℝ) ^ 2)
```

**L = 70** · [有限段](lean/LegendreP2/Finite2/Range70.lean) · [对数段](lean/LegendreP2/Finite2/LogBounds.lean)

```lean
theorem LegendreP2.Finite2.seam_range_70 :
    ∀ n : ℕ, 1 ≤ n → n < 1586013452313431 →
      ∃ a : ℕ, n ^ 2 < a ∧ a < (n + 1) ^ 2 ∧ ArithmeticFunction.cardFactors a ≤ 2

theorem LegendreP2.Finite2.log_lower_70 :
    ∀ n : ℕ, 1586013452313431 ≤ n → 70 ≤ Real.log ((n : ℝ) ^ 2)
```

### 链、素性与源码成本

每块先选近似最优相对宽度 $\delta=D/T$，再随实际素数间隙放宽。定块比 $R=h/l$ 时，理想粗链约需 $2\log(R)/\delta$ 跳，理想细链约需 $h\delta/2$ 跳，两者之和最小约 $2\sqrt{h\log R}$。素数搜寻用单进程分段筛及 FLINT。粗链大跳用小素数轮筛，先试细链可提前淘汰跨不过实际素数间隔的 $k$。[生成器](chain_data.py)

各平方开窗两两不交。用 $m$ 个不同素数及两两乘积作见证，至多有 $m+m(m+1)/2$ 种正整数。若需覆盖 $N-1$ 个窗，必有 $m+m(m+1)/2\ge N-1$。因此这类显式列因子方案渐近至少需要 $\Omega(\sqrt N)$ 个互异素数。F2 的早期 $N^{0.4}$ 拟合只适合其观测区间。

F2 把链中相邻素数的差装成 16 位数。验证素性时，设候选乘积为 $P$，公共试除数倍数为 $M$。验证 $M v\equiv1\pmod P$ 即可同时排除整批候选的所有小因子。最小安全试除上限为 $b=\lfloor\sqrt{\max p}\rfloor$，细链常有 $p\approx kh$。每个节点须参与边界及乘积计算。每批另做大整数互素运算，$M$ 的位长随 $b$ 增长。因此每个节点的核验成本还受试除表构建、全局大整数运算和分批数量影响。[F2 原报告](../F2_finite_prefix/REPORT.md) · [原生成器](../F2_finite_prefix/generate_seam.py)

F2b 使用有界文件分片，保留了每个边界的独立入口。L43 的公倍数表按等长小段计算连续整数之积，用一次取模证明整段的每个整数都整除 $M$。L43 细链最大素数的最小试除上限是 646,138，该档将检查器上限取整至 646,144。[整段整除检查器](lean/LegendreP2/Finite2/PrimeCore.lean) · [证书生成](prime_cert.py)

可选常步长批将一批粗边都限制为 $gT\le q_0D$，其中 $q_0$ 是批首项。在 Python 中逐批检查 128 条边时，L43、50、58 的总节点增幅分别为 0.268%、0.028%、0.0044%，三行的最大试除上限均相同。此约束允许按 $u-g$ 打包，以一条不等式证明整批边满足原条件。[分批对照数据](logs/chain_constant128.jsonl) · [整批边证明](lean/LegendreP2/Finite2/Packed.lean)

以下节点数为两条链的节点条目，跨文件接头在同一链只计一次，跨块可重复。累计列从 F2 的 216,106 个节点起算。有生成计划的档使用所选链的实际节点数，其余取已实际生成的链条目数。“仅链”表示整数链已生成。候选素数的生成和源文件的存在均不能代替范围定理通过编译。

单核生成秒数来自独立搜链探测，不含证书数据文件生成、构建和重放。L70 的独立探测使用 128 边定界、允许宽间隙的链。

| L | 首个解析整数 N | 本档节点 | 累计节点 | 最大链候选 p | 最小试除上限 | 搜链探测 s | 证书形式 / 已达状态 |
|---:|---:|---:|---:|---:|---:|---:|---|
| 40 | 485,165,196 | 167,000 | 216,106 | 108,687,573,737 | 329,677 | — | F2，三核通过 |
| 43 | 2,174,359,554 | 156,115 | 372,221 | 417,494,760,317 | 646,138 | [0.226](logs/chain43.jsonl) | inverse，默认内核与 Nanoda 通过 |
| 46 | 9,744,803,447 | 305,154 | 677,375 | 1,871,033,859,341 | 1,367,857 | [0.423](logs/chain46.jsonl) | inverse，默认内核与 Nanoda 通过 |
| 50 | 72,004,899,338 | 901,992 | 1,579,367 | 16,129,213,515,241 | 4,016,119 | [3.695](logs/chain50.jsonl) | packed_fineinv，Lake 已编译 |
| 54 | 532,048,240,602 | 2,437,543 | 4,016,910 | 119,179,120,631,017 | 10,916,919 | [28.739](logs/chain54.jsonl) | packed_fineinv，Lake 已编译 |
| 58 | 3,931,334,297,145 | 5,799,356 | 9,816,266 | 1,132,225,843,355,489 | 33,648,563 | [26.036](logs/chain58.jsonl) | runs_inv，发布接口 Nanoda 通过 |
| 62 | 29,048,849,665,248 | 15,639,982 | 25,456,248 | 11,154,763,982,734,991 | 105,616,116 | [79.583](logs/chain62.jsonl) | runs_local，发布接口 Nanoda 通过 |
| 66 | 214,643,579,785,917 | 42,484,023 | 67,940,271 | 82,423,150,141,409,359 | 287,094,322 | [145.370](logs/chain66.jsonl) | runs_local，发布接口 Nanoda 通过 |
| 70 | 1,586,013,452,313,431 | 115,158,844 | 183,099,115 | 710,534,075,928,694,397 | 842,931,833 | [498.937](logs/chain70.jsonl) | runs_literalwheel，Lake 已编译 |

表中的 `inverse` 每批显式提供一个模逆元。最初的 `packed` 按批编码间隔差额，每 16 批合并节点乘积，再由内核计算最大公约数是否为 1。L50、54 后来改成 `packed_fineinv`：粗链保留分组 gcd，细链至多 64 批即 8,192 条边共享一个模逆元。重编所有受影响的细链及范围入口，修复运行时长列入对应档。大试除表另用恒等式 $F(B)\bmod(B-x)=F(x)$，其中 $F(X)=\prod_{i=0}^{31}(X+i)$，并证明 $F(x)<B-x$。一次取余可算 32 个连续整数的乘积。L50 初版把大整数展开为单一字面量，Lake 原生 C 导出过慢，任务执行者中止进程并改用小肢段。新常量以 `noncomputable def` 保存自然数的移位加法树，命题仍由内核核验。[PrimeFast.lean](lean/LegendreP2/Finite2/PrimeFast.lean) · [PrimeLimbs.lean](lean/LegendreP2/Finite2/PrimeLimbs.lean)

L58 使用 `runs_inv`。每条记录包含步长上界、进位基数、差额数字、跳数和末项，每批 128 跳核验首末点。两条链都以至多 8,192 条边的乘积做一次逆元核验。每个源分片至多 131,072 跳，粗链可用超过 65,535 的绝对间隔，通过编码差额保持紧凑。大试除表将整数数字片、基础定义、最多 $2^{20}$ 个试除因子的证明片及拼接分级构建。[Runs.lean](lean/LegendreP2/Finite2/Runs.lean) · [生成计划](logs/plan58.json)

L62 的 `runs_local` 在粗链上先将公共倍数对组乘积取余，再求 gcd。每个细链分片先求一次 $M\bmod P$，其中 $P$ 是本文件各组节点乘积之积。然后以最多 8 批即 1,024 条边为单位，对余数再取局部模并检查互素。`freezeNat%` 提供待核对的整数，等式证明及共享余数能推出各组互素的引理均由内核验证。[CachedRuns.lean](lean/LegendreP2/Finite2/CachedRuns.lean) · [L62 生成计划](logs/plan62.json)

L70 的生产配置 `runs_literalwheel` 对大细链采用模 30 轮筛。在长 120 的格内验证与 30 互素的 32 个剩余类代表，用 `completeWheel` 的归纳处理因子 2、3、5，最终得到所有 $2\le d\le b$ 的整除结论。L70 实际取 $b=842,932,224$，$\lceil(b+1)/120\rceil=7,024,436$ 个格。按每表 $2^{15}$ 格共 215 张（前 214 张不重叠，末张负责余下 12,084 格），常规模板对应 804 张。上端成本外推按这条轮筛计数公式，未把常规表的耗时当成轮筛实测。

公倍数写成两个因子的乘积。用 `Nat.mul_mod` 作等式变换，分别对两个因子取模，再对余数的乘积取模。`hiddenMul` 用 `Classical.choose` 命名乘积，由 `hiddenMul_eq` 证明其等于通常乘法。这一层防止默认内核在核对定义时将整个超长乘积折叠成一个字面量。分片证书用 `rfl` 核对分开的余数。大细链文件接受该行的试除覆盖条件 `On`；生成的范围拼接证明将本行 `PrimeWheel…cover` 显式传回各细链。这个参数不出现在最终范围定理的陈述中。[轮筛完备性](lean/LegendreP2/Finite2/WheelCover.lean) · [分解取模](lean/LegendreP2/Finite2/SplitRemainder.lean) · [乘积等式](lean/LegendreP2/Finite2/HiddenMultiple.lean) · [生成器](wheel_cert.py)

L70 原先把末尾 12,084 格拆成 8 个二进制长度的片段。该次尝试运行已超过 507.117 秒，观测该进程峰值工作集 22,633,836,544 字节（21.08 GiB）。全机可用内存约 2 GB 时人为中止。整次调用计 508.652 秒，退出码 1。现行末表将完整的 32,768 格检查区间向左平移，使它的右端恰好对齐末端，并用区间包含关系限制到需要的尾段，整个末表只计算一份大余数。旧分拆只计开发成本。[中止原因与内存](logs/pre70-tail-interrupted.json) · [末表源码](lean/LegendreP2/Finite2/PrimeWheel842932224Table214.lean)

L70 的单片余数另有源码字面量试点。生成器用 FLINT 算公共倍数与本片节点的积，再将余数逐 512 个十六进制数字写成 limb，每行八个。相邻 128 边批重复计入连接点，最后仍对原 `multiple_mod` 等式作 `rfl` 核验。实测单线程计算公倍数 47.068 秒，计算本片节点积 0.131 秒，取余 9.437 秒，编码并写样本 0.045 秒。P0 源码从 400,010 增至 2,370,333 字节。按本档实际细链边数放大，预计全行多用 863.3 MB 源码。该条是证书生成的时间与体积预算，作为范围结果须另查正式 Range 构建记录。[FLINT 测量](logs/literal-residue-pilot70.json) · [生成器](literal_residue.py)

单进程将实际 P0 至 P7 的乘积组成平衡树，建公倍数 46.883 秒，解码并计算八个片积 1.381 秒，建立乘积树 0.401 秒，根部一次取余 11.490 秒，向下取余 2.604 秒。八片分摊为 1.984 秒/片（不含仅做一次的公倍数），P0 余数与独立单片 SHA-256 相同。进程峰值工作集 2.09 GiB。该生成过程可以与较低行的 Lean 构建重叠。[八片实测](logs/literal-residue-tree70.json)

实测同一批次的 L70 P0，单文件在 Lean 精化时计算余数的整次调用为 130.253 秒，源码直接提供余数的整次调用为 104.353 秒。八片共享方案将全部八个 Data 调用与一个 Group 调用均摊，再加独立命名 verifier 的调用，得到 120.542 秒/片。本比较使用含驱动的每次调用墙钟；分组检查器的一次性构建另计。[原单片](logs/pre70-fine0.json) · [字面量单片](logs/pre70-literal.json) · [共用余数](logs/pre70-R70B0P0Group.json) · [分组验证](logs/pre70-G70PilotR70B0P0.json)

生产已采用 `runs_literalwheel`。原始 L70 行生成 512.490 秒。将全部 439 个细链文件按 55 组转换，实测各组累计 876.189 秒。这些细链文件从 174,767,222 字节增至 1,037,996,166 字节，实增 863,228,944 字节。最后一组含七片。[整行收据](logs/literal70-convert.json) · [逐文件 SHA-256](logs/literal70-convert.jsonl)
完成转换后另从磁盘读回 439 个文件、共 1,037,996,166 字节，逐一与清单匹配。这一步核对落盘字节；独立重生成数据另见下表。[读回比对](logs/literal70-hashcheck.json)

L70 起的大公倍数可在源中以分段筛的两个端点表示。每个轻量模块只枚举本区间的素数，取它对全局试除上限的最高幂，顶层平衡相乘并乘一次批阶乘。元程序只生成整数，常规试点以 `fastCover` 独立验证试除覆盖，轮筛版本保留同一组素数幂的分片，另按轮筛表的区间长度乘阶乘。试除上限 33,648,640 对照中，五个独立部分、顶层与等值审计串行共 67.458 秒，Lean 以无公理的 rfl 证明完整数值与原十六进制常量相等。[试点拓扑与时长](logs/compact-chunk-plan33648640.json) · [生成器](compact_multiple.py)

证书重生成逐文件比对 SHA-256。下表摘要来自各档当次 `regenerate` 记录；后来修复或替换过的文件，以当前入口源码清单为准。

| L | 当次方法 | 文件数 | 重生成 s | 不一致数 |
|---:|---|---:|---:|---:|
| [43](logs/regenerate43.json) | inverse | 9 | 1.003 | 0 |
| [46](logs/regenerate46.json) | inverse | 11 | 2.839 | 0 |
| [50](logs/regenerate50.json) | packed_fineinv | 21 | 5.691 | 0 |
| [54](logs/regenerate54.json) | packed_fineinv | 44 | 21.209 | 0 |
| [58](logs/regenerate58.json) | runs_inv | 95 | 108.334 | 0 |
| [62](logs/regenerate62.json) | runs_local | 265 | 76.823 | 0 |
| [66](logs/regenerate66.json) | runs_local | 707 | 142.440 | 0 |
| [70](logs/regenerate70.json) | runs_literalwheel | 1200 | 1150.041 | 0 |

末窗整数样本。下列乘法和两个开端点距离已在刷新时用整数重算；一个末窗的见证不会单独认证整行。

| L | n | a 的因子 | 距左端 | 距右端 |
|---:|---:|---|---:|---:|
| [58](logs/last-window58.json) | 3,931,334,297,144 | 13,650,465,629 × 1,132,224,334,023,173 | 29,839,464,081 | 7,832,829,130,208 |
| [62](logs/last-window62.json) | 29,048,849,665,247 | 75,648,028,993 × 11,154,760,779,718,513 | 4,613,843,276,400 | 53,483,856,054,095 |
| [66](logs/last-window66.json) | 214,643,579,785,916 | 558,967,619,983 × 82,423,139,903,370,941 | 203,805,181,154,947 | 225,481,978,416,886 |
| [70](logs/last-window70.json) | 1,586,013,452,313,430 | 3,540,208,398,919 × 710,534,066,776,196,771 | 705,943,049,325,649 | 2,466,083,855,301,212 |

另有二项式试点。对长度 $B$ 的连续乘积除以 $B!$，区间内大于 $B$ 的素数因子保留；小素数由单独的覆盖表处理。$B=32,768$、试除上限 1,000,003 的试点检查器构建 10.587 秒，试点数据构建 24.753 秒。该试点的范围是试除因子，不能计作平方窗覆盖。[BinomialCover.lean](lean/LegendreP2/Finite2/BinomialCover.lean) · [生成器](binomial_cover.py) · [试点日志](logs/binomial-pilot.json)

### 构建与独立重放实测

当前入口 `LegendreP2.Finite2.SeamRangeExt` 实际导入 2,386 个项目源文件，逐文件去重共 1,629,303,967 字节。清单数据行的 SHA-256 为 `b41144dfee059a75f8d374034944fc8c7f24f1b06963f2da3029033628851a03`。清单只描述本次刷新时的源码；开发期间替换过的旧版本不累加。[源码清单](logs/cost-source-current.tsv)

秒数为共享机器的墙钟时间。每档按批依次运行 Lake，组内并行。使用表中的批次墙钟之和衡量累计构建，其中包含 F2 原测 170.216 秒和 LogBounds 本次实测。每档计入所有有成功计时记录的除数表、链文件、拼接和发布调用，包括提前构建的正式分片、退出非零的尝试及缓存命中。已预编译的检查器在下文单列。导出、重放、开发试验与数据生成另计。源码字节为指定末级范围和 LogBounds 传递导入的项目 .lean 文件总和，按路径去重，Mathlib 预编译。F2 原始的 3,983,728 字节仅含 F2 入口自身的项目闭包。

| L | 生成证书 s | 除数模块成功 s | 链模块成功 s | 拼接 s | 发布 s | 失败耗时 s | 本档合计 s | 累计构建 s | 项目源码字节 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 40 | — | — | — | — | — | — | 97.179 | 170.216 | 3,983,728 |
| 43 | 0.689 | 95.474 | 38.610 | 14.489 | 16.595 | 0.000 | 165.168 | 350.713 | 6,665,418 |
| 46 | 2.503 | 132.990 | 69.636 | 12.601 | 17.189 | 0.000 | 232.416 | 583.129 | 11,891,121 |
| 50 | 4.124 | 45.535 | 386.853 | 32.778 | 16.167 | 469.221 | 950.554 | 1533.683 | 22,492,262 |
| 54 | 19.707 | 171.425 | 947.100 | 24.976 | 31.678 | 0.000 | 1175.179 | 2708.862 | 52,042,647 |
| 58 | 105.759 | 326.831 | 649.447 | 11.043 | 16.449 | 0.000 | 1003.770 | 3712.632 | 138,647,865 |
| 62 | 79.832 | 750.438 | 932.829 | 11.032 | 12.236 | 0.000 | 1706.535 | 5419.167 | 221,472,848 |
| 66 | 139.902 | 1739.981 | 2886.438 | 14.441 | 16.559 | 0.000 | 4657.419 | 10076.586 | 446,386,895 |
| 70 | 1,388.679 | 3626.352 | 8713.108 | 25.405 | 29.187 | 677.720 | 13077.582 | 23154.168 | 1,629,303,362 |

LogBounds 构建 15.329 秒。[记录](logs/log-build.json)
通用检查器首次成功构建的 Lake 单模块耗时约为 PrimeCore 19 秒、Packed 8.2 秒、PrimeFast 8.2 秒、PrimeNumeral 1.6 秒（Lake 四舍五入；仅对使用该模块的入口适用）。[PrimeCore](logs/prime-pilot-build.log) · [Packed](logs/packed.log) · [PrimeFast](logs/prime-fast-core.log) · [PrimeNumeral](logs/prime-numeral.log)
当前 Finite2 整个目录有 2418 个 Lean 源文件，共 1,633,965,058 字节，最大单文件 4,133,421 字节。此处包含实验或已生成的后续档。

约每 5 秒一次的资源采样从 2026-11-30T04:20:38+00:00 至 2026-11-30T10:09:46+00:00，共 4,148 次。命令行含本任务工程路径的 lean.exe 同时观测最多 7 个，合计工作集最大 50.877 GiB；全机可用物理内存最小 0.005 GiB。各最大值取自各自样本列。上述数字只描述采样时刻；Lake 驱动、独立内核、其余任务以及采样开始之前的 Lean 进程均未纳入该工作集。[资源样本](logs/resource-samples.csv) · [采样器](monitor_build.py)

**资源预算流水。** 全部时长可用下面的 TSV 按行、阶段和退出码重算。预构建与 repair 重编按实际目标分类；首次与修复后发布各计一次。分级除数表的 Digits、Base、Table 和顶层证明均归到除数阶段。L62、66 每个逻辑层最多六个独立的单线程 Lake worker，L70 的配置上限为 7。并行层只计一次整层墙钟。每个 Lake 调用只记一次，失败耗时也计入预算。[构建流水](logs/cost-build-ledger.tsv)

| 已完成并有记录的操作 | 秒 |
|---|---:|
| F2 原历史构建 | 170.216 |
| F2b 正式构建（含发布、LogBounds、失败及正在推进档的已结束批） | 22,983.952 |
| 其中最高已发布边界之后的构建 | 0.000 |
| 通用检查器与陈述预检 | 85.207 |
| 实验性 Lake 构建（含已记录失败） | 1,360.541 |
| 合计（不重复加“其中”项） | 24,599.916 |

**单机墙钟预算。** 每份有结束时刻、实测耗时的 Lake 调用据此还原区间 `[结束−耗时, 结束]`，在每个统计范围内合并所有重叠或相邻区间。分层并行构建只使用整个逻辑层的收据。优先取收据的 `finished`，普通收据以 JSON 末次写入时间近似退出时刻。明确按原始日志计时的补录使用日志末次写入；L54 初次发布以后来被覆盖的原收据的 Windows 创建时刻近似。F2 历史构建另加 170.216 秒。研究时的 Python 生成与独立重放另列。

| Lake 构建统计范围 | 已定位调用数 | 合并后时段数 | F2b 占用并集 s | 并集加 F2 h | 未定位的记录耗时 s | 保守逐项相加含 F2 h |
|---|---:|---:|---:|---:|---:|---:|
| 已交付 L≤70，含本行实际预构建、重试、通用检查器和对数引理 | 275 | 44 | 19,518.777 | 5.469 | 47.800 | 6.455 |
| 全部分档正式构建、预构建和重试，含正在推进的档 | 275 | 44 | 19,518.777 | 5.469 | 47.800 | 6.455 |
| 全部上述构建及研究试验 | 306 | 45 | 19,533.312 | 5.473 | 359.199 | 6.833 |

最后一列将同一时间运行的不同 Lake 调用分别相加，含失败重试、对应范围的研究试验和无起止时刻的模块内部计时。可把未定位秒数全部加到并集上，得到已记录活动的保守墙钟上界。文件时间法受写入延迟影响；尚未退出或缺少耗时记录的调用无法计入。[每个调用的原始区间与来源](logs/cost-build-ledger.tsv) · [合并区间及其调用清单](logs/cost-build-intervals.tsv)

**完成层的实际并发。** 每个 worker 启动一个 `LEAN_NUM_THREADS=1` 的 Lake 子调用。将层内所有子调用的实测秒数相加，再除以整层外部墙钟，得到该层平均同时在运行的 Lake 调用数。它计入缓存命中的调用、驱动及 I/O 等待。上限是配置值，峰值是已提交未收回的任务数，缺字段写作“—”。L62、66 最多六路；L70 配置最多七路，并为独立核验保留一个进程。L70 调度器将全机可用字节与本任务在用 Lean 工作集相加，向下取整到 GiB。在这个池中预留 7 GiB，每满 6 GiB 放行一项，上下界为 1 与 7，只约束下一次新提交。整层耗时只计一次。[调度器](parallel_build.py) · [L70 启动参数](logs/build70-go.json)

| L | 已结束层 | 已计时子调用 | 退出码 | 配置上限 / 提交峰值 | worker 秒之和 | 层墙钟 s | 平均有效并发 |
|---:|---|---:|---:|---:|---:|---:|---:|
| 62 | [chainsAll](logs/build62-chainsAll.json) | 121 | 0 | 6 / — | 5,283.749 | 885.693 | 5.97 |
| 62 | [coverLevel0-all](logs/build62-coverLevel0-all.json) | 39 | 0 | 6 / — | 159.514 | 28.077 | 5.68 |
| 62 | [coverLevel1-all](logs/build62-coverLevel1-all.json) | 1 | 0 | 6 / — | 4.645 | 4.646 | 1.00 |
| 62 | [coverLevel2-all](logs/build62-coverLevel2-all.json) | 101 | 0 | 6 / — | 2,519.693 | 430.496 | 5.85 |
| 62 | [coverLevel3-all](logs/build62-coverLevel3-all.json) | 2 | 0 | 6 / — | 14.723 | 10.626 | 1.39 |
| 62 | [range0](logs/build62-range0.json) | 1 | 0 | 1 / — | 11.032 | 11.032 | 1.00 |
| 66 | [chainsAll](logs/build66-chainsAll.json) | 325 | 0 | 6 / — | 17,296.693 | 2,886.438 | 5.99 |
| 66 | [coverLevel0-all](logs/build66-coverLevel0-all.json) | 104 | 0 | 6 / — | 540.561 | 92.681 | 5.83 |
| 66 | [coverLevel1-all](logs/build66-coverLevel1-all.json) | 1 | 0 | 6 / — | 10.846 | 10.847 | 1.00 |
| 66 | [coverLevel2-all](logs/build66-coverLevel2-all.json) | 274 | 0 | 6 / — | 9,180.660 | 1,543.766 | 5.95 |
| 66 | [coverLevel3-all](logs/build66-coverLevel3-all.json) | 2 | 0 | 6 / — | 108.103 | 92.687 | 1.17 |
| 66 | [range0](logs/build66-range0.json) | 1 | 0 | 1 / — | 14.441 | 14.441 | 1.00 |
| 70 | [chainsAll](logs/build70-chainsAll.json) | 880 | 0 | 7 / 7 | 50,748.412 | 8,296.717 | 6.12 |
| 70 | [coverLevel0-all](logs/build70-coverLevel0-all.json) | 101 | 0 | 7 / 6 | 352.125 | 61.629 | 5.71 |
| 70 | [coverLevel1-all](logs/build70-coverLevel1-all.json) | 1 | 0 | 7 / 1 | 4.751 | 4.771 | 1.00 |
| 70 | [coverLevel2-all](logs/build70-coverLevel2-all.json) | 215 | 0 | 7 / 7 | 13,011.697 | 2,281.823 | 5.70 |
| 70 | [coverLevel3-all](logs/build70-coverLevel3-all.json) | 2 | 0 | 7 / 2 | 16.891 | 12.690 | 1.33 |
| 70 | [range0](logs/build70-range0.json) | 1 | 0 | 1 / 1 | 25.404 | 25.405 | 1.00 |

L62 已结束层共 265 次子调用，合计 7,993.356 worker 秒，顺序层的墙钟合计 1,370.570 秒，按墙钟加权的有效并发 5.83。
L66 已结束层共 707 次子调用，合计 27,151.304 worker 秒，顺序层的墙钟合计 4,640.860 秒，按墙钟加权的有效并发 5.85。
L70 已结束层共 1200 次子调用，合计 64,159.280 worker 秒，顺序层的墙钟合计 10,683.035 秒，按墙钟加权的有效并发 6.01。

能还原起止时刻的 306 个构建调用，从第一个开始至最后一个结束跨 19,900.7 秒。独立重放的时间和内存见下方审计表。
从本次任务启动记录至上述最后一个有整段计时的 Lake 调用结束，日历跨度为 5.612 小时（2026-11-30T03:25:24.415+00:00 到 2026-11-30T09:02:06.183+00:00）。这段时间也包括其他任务争用、编写证明和等待。

L50 的旧大字面量方案占用 469.221 秒，调用退出码 1。执行者为切换到 limbs 中止了该编译，默认内核的数学结论未据此记为成功。替换后正式大表重新构建；提前完成的粗链分片也进入上表。[旧方案](logs/build50-largecovers.json) · [替换方案](logs/build50-limbcovers.json) · [粗链预构建 0](logs/pre50coarse0.json) · [粗链预构建 1](logs/pre50coarse1.json)

上端预构建失败的实际资源占用如下。保留副本与原名若仍是同一份收据，仅计一次；后续重试成功按新的收据另计。两因子取模的生产实现保持默认内核配置。失败尝试只计开发成本。

| 调用 | 目标 | 秒 | 退出码 | 原始诊断 |
|---|---|---:|---:|---|
| [pre70-first-base](logs/pre70-first-base.json) | PrimeCover842932224Base | 39.680 | 1 | 默认内核无法归约完整闭合自然数 |
| [pre70-split-first-wheelbase](logs/pre70-split-first-wheelbase.json) | PrimeWheel842932224Base | 79.342 | 1 | 自然数字面量超出默认内核大小限制 |
| [pre70-unsplit-wheelSample0](logs/pre70-unsplit-wheelSample0.json) | PrimeWheel842932224Table0 | 50.046 | 1 | 自然数字面量超出默认内核大小限制 |
| [pre70-wheelSample2](logs/pre70-wheelSample2.json) | PrimeWheel842932224Table214 | 508.652 | 1 | 旧末表八子段遇到全机可用内存不足，主动中止 |

针对独立内核重放开销作出的证书修复，已计入阶段账。L=50 修复调用共 168.907 秒；L=54 修复调用共 385.746 秒。L54 首次发布的原始墙钟另外保留，归入该档发布列。[首次发布原记录](logs/first-publish54.json)

仅比较 Lake 在原始日志中显示的单模块成功时间，约一百万试除上限的原始连续乘积 `PrimeCover1000000` 用 169 秒，多项式余数版 `PrimeCover1000001` 用 48 秒，余数与 limbs 版 `PrimeCover1000002` 用 12 秒。三个上限相差至多 2，运行时的机器负载不同。[原始](logs/prime-pilot-build.log) · [余数](logs/prime-fast-pilot.log) · [limbs](logs/prime-limbs-pilot.log)

F2 原报告的对照测量如下。前四档的构建和重放数据均来自 F2 的冷构建日志，有限前缀扩大时，重复利用之前档位的模块。

| F2 严格上界 | 累计链节点 | 项目源码字节 | 累计构建 s | 默认重放 s |
|---:|---:|---:|---:|---:|
| 11,790 | 0 | 131,976 | 27.689 | 2.562 |
| 100,000 | 4,975 | 197,283 | 43.703 | 3.997 |
| 1,000,000 | 18,174 | 365,847 | 54.172 | 6.871 |
| 10,000,000 | 49,106 | 799,292 | 73.037 | 12.067 |
| 485,165,196 | 216,106 | 3,983,728 | 170.216 | 59.156 |

L43 的除数表用了 95.474 秒，占该档发布前构建的 64.3%；链核验用了 38.610 秒。对比之下，终点与链数据生成只用了 0.689 秒。下表将实际分档时间折算为吞吐量，保留 Lake 进程启动和并行空闲时间。“链字节/节点”只计该档链数据 .lean，除数表与总拼接单列统计。

| L | 链核验 s/十万节点 | 除数阶段耗时占比 | 链数据字节 | 链字节/节点 | 本档所用除数表源码字节 |
|---:|---:|---:|---:|---:|---:|
| 43 | 24.73 | 64.3% | 2,207,178 | 14.14 | 457,131 |
| 46 | 22.82 | 61.8% | 4,288,569 | 14.05 | 934,856 |
| 50 | 42.89 | 9.8% | 8,041,714 | 8.92 | 2,549,608 |
| 54 | 38.85 | 15.0% | 22,838,233 | 9.37 | 6,708,666 |
| 58 | 11.20 | 33.1% | 73,126,912 | 12.61 | 13,472,134 |
| 62 | 5.96 | 44.3% | 41,827,511 | 2.67 | 40,984,180 |
| 66 | 6.79 | 37.5% | 115,172,851 | 2.71 | 109,719,055 |
| 70 | 7.57 | 29.3% | 1,181,850,429 | 10.26 | 971,275 |

重放针对所指声明的完整导出闭包。表中只列退出码为 0 的阶段。默认内核和 Nanoda 共同通过即为多内核通过，Nanoda 以三项公理为硬白名单。可选的第三套检查器 con-ron 使用 verified 模式。

| 入口 | 导出 s | leanchecker s | con-ron s | Nanoda s |
|---|---:|---:|---:|---:|
| F2 SeamRange | 15.093 | 59.156 | 54.722 | 16.216 |
| [LogBounds](logs/log-replay.json) | 8.558 | 6.967 | 1.122 | 4.313 |
| [Range43](logs/replay43.json) | 53.493 | 134.025 | — | 27.164 |
| [Range46](logs/replay46.json) | 222.336 | 365.986 | — | 65.630 |
| [Range50](logs/replay50.json) | — | — | — | — |
| [Range54](logs/replay54.json) | — | — | — | — |
| [Range58](logs/replay58.json) | — | — | — | — |
| [Range62](logs/replay62.json) | — | — | — | — |
| [Range66](logs/replay66.json) | — | — | — | — |
| [Range70](logs/replay70.json) | — | — | — | — |

L70 的一张真实轮表单独导出声明 `LegendreP2.Finite2.PrimeWheel842932224.portion0`。依赖闭包 410,182,032 字节，导出 761.713 秒；独立 Nanoda 用 198.750 秒完成，退出码 0。此样本核验一张完整表；整行 215 张表共享许多基础定义，各表单独导出的字节数或时间不能直接相加为整行联合导出成本。[轮表实际重放](logs/replayWheel70Table0.json)
同一 SHA-256 导出由可选第三核 con-ron 运行 16.066 秒后退出，退出码 3221225725，日志记载检查线程栈溢出。该轮表的多内核通过依据为通常 Lean 构建与 Nanoda。[con-ron 收据](logs/replay-wheel-conron.json) · [原始诊断](logs/replay-wheel-conron.log)
本次 Nanoda 进程所见峰值工作集 6,170,427,392 字节（5.747 GiB），为采样所得下界。[轮表重放内存](logs/replay-wheel-peak.json)

发布接口另做联合审计：一次导出 `seam_range_ext` 和 `seam_log_ext` 两个声明共享的完整依赖。`replayPublishedL.json` 的 L 和发布 trace 指定当时的接口版本。L70 正式收据被导出交接进程锁定时，表中链接转至该行预导出进度。预导出只列导出状态和耗时，独立核验成功须有正式联合审计收据。

| 发布时 L | 发布 trace SHA-256 前 12 位 | 联合审计状态 | 导出成功 s | Nanoda 成功 s |
|---:|---|---|---:|---:|
| [50](logs/replayPublished50.json) | 24e05b8b6c7f | 发布被替换，已中止 | — | — |
| [54](logs/replayPublished54.json) | d7d9ad9f0a8a | 发布被替换，已中止 | 271.391 | — |
| [58](logs/replayPublished58.json) | eb38b0a7502f | 成功 | 537.580 | 497.866 |
| [62](logs/replayPublished62.json) | a26bb3c535c8 | 成功 | 974.505 | 2,264.371 |
| [66](logs/replayPublished66.json) | ca6842c0be0d | 成功 | 2,072.415 | 12,669.220 |
| [70](logs/replayPrefetch70.json) | 96f3acb9e277 | 预导出进行中（export） | — | — |

L43 首次可选 con-ron 重放运行 508.827 秒，退出码 4294967295。这项尝试只计为未通过的重放。后续核验可按导出流的 SHA-256 复用已经成功的阶段。[首次尝试](logs/replay43/1/record.json)

同一 2,048 项算术试点的对照给出了重放差异的一个来源。con-ron 的整组 gcd 测试为 65.031 秒（timeout），模逆乘同余为 5.787 秒（退出 0），直接 Bézout 等式为 0.611 秒（退出 0）。Nanoda 的整组 gcd 为 0.459 秒（退出 0）。这些是小样本算术声明的重放，表中范围定理另核。[算术对照逐次计时](logs/prime-unit-timings.jsonl)

### F2 基线对照与继续外推

先把 F2 的累计构建 170.216 秒按各档实际累计节点数线性放大。若再将每节点成本按最大试除上限之比放大，得到第二种基线。两种基线都直接照搬 F2 实现的平均耗时；F2b 已编译档的累计墙钟与二者并列校准。

| L | F2 同比节点估计 h | F2 再乘试除上限比 h | F2b 分档累计实测 h |
|---:|---:|---:|---:|
| 43 | 0.081 | 0.160 | 0.097 |
| 46 | 0.148 | 0.615 | 0.162 |
| 50 | 0.346 | 4.210 | 0.426 |
| 54 | 0.879 | 29.103 | 0.752 |
| 58 | 2.148 | 219.207 | 1.031 |
| 62 | 5.570 | 1,784.296 | 1.505 |
| 66 | 14.865 | 12,944.768 | 2.799 |
| 70 | 40.061 | 102,428.569 | 6.432 |

**旧段当前源码的单次构建估计。** 取每个仍在入口依赖闭包内的 Finite2 模块、且日志晚于当前源文件的最近一次成功 `Built` 时间。每行只加入首次出现的模块，假设相同层最多五个同时构建，按耗时从长到短分配。基础检查器按顺序计，数字、基础定义、除数表、合并及链文件依次分层，最后计范围入口。这排除了被替换的旧源码、重复发布和试验；它是单次从源码复现成本的重建估计，未实际清缓存重建整个工程。表中缺少计时的模块不虚填。F2 的历史重建为 170.216 秒，LogBounds 调用另见前表。

| L | 新增依赖模块数 | 有当前源码对应计时 | 各层已测模块的估计墙钟 s |
|---:|---:|---:|---:|
| 43 | 10 | 10 | 136.2 |
| 46 | 12 | 12 | 164.2 |
| 50 | 24 | 24 | 126.0 |
| 54 | 44 | 44 | 305.4 |
| 58 | 96 | 96 | 328.9 |

计入上述可比模块、F2 和 LogBounds 共 0.346 小时。局部模块缺测及每个 Lake 驱动的开销会使完整从源复现用时发生变化。

### 高行分相实测与从源码构建估计

下表仅收录成功的 Lake `Built` 模块行，按当前源文件去重。缓存命中、缩短的末分片和生成后被改写的旧模块不入样。Q、P 分别表示 131,072 边的完整粗链和细链文件。Table 是常规 $2^{20}$ 个连续试除因子，WheelTable 是 32,768 个长 120 的模 30 轮筛格，各格有 32 个互素候选。轮筛末项单列为 WheelTail。CompactPart 筛一个 $2^{23}$ 长的整数区间。PLiteral 是把每片余数直接嵌入源码的 P 分片。PData、PGroup、PVerifier 分别记录八分片共享余数方案的数据、分组与验证模块。当余数表尚无整层收据时，已完成的模块仍是样本；这一档的范围状态以主表为准。

| 行 | 阶段 | 实测模块数 | 单模块内部耗时 P25 / 中位数 / P75（秒） | 有计时的独立 Lake 调用数 |
|---:|---|---:|---:|---:|
| 62 | MultipleDigits | 38 | 1.4 / 1.6 / 1.8 | 38 |
| 62 | Table | 100 | 17.0 / 18.0 / 20.0 | 100 |
| 62 | Q | 60 | 21.0 / 22.0 / 26.0 | 60 |
| 62 | P | 59 | 45.0 / 50.0 / 56.0 | 59 |
| 66 | MultipleDigits | 103 | 1.6 / 1.7 / 1.8 | 103 |
| 66 | Table | 273 | 25.0 / 26.0 / 29.0 | 273 |
| 66 | Q | 162 | 24.0 / 26.0 / 27.0 | 162 |
| 66 | P | 161 | 64.0 / 66.0 / 75.0 | 161 |
| 70 | CompactPart | 100 | 3.4 / 3.7 / 4.4 | 100 |
| 70 | Table | 2 | 57.2 / 58.5 / 59.8 | 2 |
| 70 | WheelTable | 214 | 51.0 / 52.0 / 55.0 | 214 |
| 70 | WheelTail | 1 | 66.0 / 66.0 / 66.0 | 1 |
| 70 | Q | 440 | 24.0 / 26.0 / 28.0 | 440 |
| 70 | PLiteral | 439 | 71.0 / 76.0 / 83.0 | 439 |
| 70 | PData | 8 | 56.8 / 57.5 / 59.8 | 8 |
| 70 | PGroup | 1 | 105.0 / 105.0 / 105.0 | 1 |
| 70 | PVerifier | 1 | 35.0 / 35.0 / 35.0 | 1 |

L70 轮表和单文件细链的首批完整样本如下。调用可以顺带编译尚未缓存的公用依赖，因此单次 Lake 总耗时可能明显超过目标模块本身。

| 模块 | 模块内部 | 调用整段 | 原始证据 |
|---|---:|---:|---|
| PrimeWheel842932224Table0 | 57s | 113.169 s | [收据](logs/pre70-hidden-wheel0.json) · [Lake 日志](logs/pre70-hidden-wheel0.log) |
| PrimeWheel842932224Table107 | 55s | 61.336 s | [收据](logs/pre70-wheelSample1.json) · [Lake 日志](logs/pre70-wheelSample1.log) |
| R70B0P0 | 124s | 130.253 s | [收据](logs/pre70-fine0.json) · [Lake 日志](logs/pre70-fine0.log) |
| LiteralResiduePilot70 | 98s | 104.353 s | [收据](logs/pre70-literal.json) · [Lake 日志](logs/pre70-literal.log) |

**八分片共用一个大余数。** 本行已选字面量余数，以下保留备选方案的 A/B 对照。每个 Data 模块在内核中核对其本片乘积，每个 Group 模块核对共至多八片乘积的余数。最后每个 verifier 将余数限制到自己的乘积，再验证原有整条细链的条件。

| L70 细链方案 | 阶段 | 预计模块数 | 成功样本 | 模块构建中位 s | 单件调用中位 s | 7 路阶段估算 h |
|---|---|---:|---:|---:|---:|---:|
| 原单片 | P | 439 | 1 | 124.00 | 130.253 | 2.267 |
| 八片共享 | PData | 439 | 8 | 57.50 | 64.575 | 1.109 |
| 八片共享 | PGroup | 55 | 1 | 105.00 | 110.952 | 0.243 |
| 八片共享 | PVerifier | 439 | 1 | 35.00 | 41.502 | 0.717 |

7 路估算按 Lake 目标模块耗时中位数加全体单件驱动中位开销计算。试验的独立命名 verifier 只能作为耗时样本，范围证明以该行 Range 的编译和重放记录为准。[分组证书生成器](grouped_fine.py) · [数学引理](lean/LegendreP2/Finite2/GroupResidue.lean)

按已测数据层和分组层，八片方案要缩短细链阶段，每份 verifier 连同驱动的等效耗时需低于 52.58 秒。
三相按实测中位数合成约 2.068 小时，单文件基线约 2.267 小时，均为满载估计。

样本中独立 Lake 调用耗时减其目标模块内部耗时的中位数为 6.14 秒。以下估计一次从源码生成所有当前分片，假设 Mathlib 已编译，L62、66 六路，L70 和更高行以 7 路满载作模型。每一相按模块数乘单模块中位数加驱动开销，再除以该行工作进程上限；关键路径至少是一份最大分片。PLiteral 有整次成功调用样本时直接取这些调用的中位数，已含驱动。内存压力或层尾空闲会降低实际并发，完成层的实测外部时间和有效并发见构建流水。不同试除上限的单件耗时按最近两行同相可比样本的 log–log 斜率外推，幂次裁切到 [0,1]。仅有一行样本时固定单件耗时。较慢情景以 P75 代替中位数，对于尚无本行实测的试除表和细链，再令单件成本按试除上限同比增长。仅一个大整数基表、总拼接、I/O 峰值和最后一批的闲置未计入四相估计。L70 有真实链条目数；更高行的粗细链节点数按最高实际行的 $\sqrt N$ 比例放大，试除上限按该行步长乘 N 后开平方。[逐模块样本](logs/cost-phase-samples.tsv)

| L | 数字/筛片 h | 试除表 h | 粗链 h | 细链 h | 本档四相合计 h | 从 F2 起累计模型 h（中位 / 慢情景） | 累计源码 MB |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 62 | 0.01 | 0.11（101 常规表） | 0.08 | 0.16 | 0.36 | 0.71 / 0.75 | 221.5（当前文件） |
| 66 | 0.04 | 0.41（274 常规表） | 0.24 | 0.54 | 1.23 | 1.94 / 2.09 | 446.4（当前文件） |
| 70 | 0.04 | 0.50（215 轮表） | 0.56 | 1.43 | 2.52 | 4.46 / 4.81 | 1,629.3（当前文件） |
| 74 | 0.11 | 1.35（583 轮表） | 1.53 | 3.87 | 6.85 | 11.31 / 21.69 | 4,842.4（估计） |
| 78 | 0.29 | 3.65（1584 轮表） | 4.15 | 10.52 | 18.62 | 29.93 / 137.59 | 13,576.5（估计） |

L70 仅用首次字面量样本的 104.353 秒整次调用校准，439 片按 7 路估算为 1.818 小时，从 F2 起的相同冷建模型为 4.853 小时。主表的 PLiteral 列随以后实际生产分片的成功收据更新。

两种源码预算均从已生成的真实 L70 闭包出发。后续行可以继续嵌入每个分片的余数，也可改回在精化时计算余数的短源码。短源码方案按实测 L70 转换前的细链字节/节点换算，前面所有档采用现行交付文件。

| 上端 L | 继续嵌入余数的累计 MB | 本行若用短源码的增量 MB | 后续行均用短源码的累计 MB |
|---:|---:|---:|---:|
| 74 | 4,842.4 | 866.6 | 2,495.9 |
| 78 | 13,576.5 | 2,355.7 | 4,851.6 |

要进一步减少累计源码，还需重生成较低档或减少证明数据。这里计十进制 MB，2 GB 对应 2,000 MB。

**独立完整核验。** 最近完整发布的 L=66 联合闭包用了 1,616,953,991 字节，导出 2,072.415 秒，独立 Nanoda 核验 12,669.220 秒。以下先按累计节点数比估计新闭包字节，若已导出则取实际字节及导出时间，再按最近完整闭包的秒/字节估计重放。不同证书的声明数与内核运算可能改变这两项比例。峰值内存以 L=66 的 Nanoda 进程采样峰值/导出字节比外推。

| L | 闭包 MB | 导出 h | 独立 Nanoda h | Nanoda 峰值 GiB | 依据 |
|---:|---:|---:|---:|---:|---|
| 66 | 1,617.0 | 0.576 | 3.519 | 14.91（观测） | 完整实测 |
| 70 | 4,357.7 | 1.551 | 9.484 | 40.18（模型） | 模型 |
| 74 | 11,807.8 | 4.204 | 25.699 | 108.88（模型） | 模型 |
| 78 | 32,059.3 | 11.414 | 69.776 | 295.62（模型） | 模型 |

L70 的短源码方案经 `freezeNat%` 精化，已在 .olean 中保存该分片的数值余数；字面量方案通过 `primeLimbs` 写入同一个自然数。两者均用不超过 32,768 比特的自然数字面量及移位加法树，树的划分方式可以不同。相同余数已经存在于两种核验闭包中，不能将源码多出的十六进制文本字节直接加到导出大小。精确闭包字节、耗时和内存以实际联合导出及独立重放为准。[原精化器](lean/LegendreP2/Finite2/PrimeFreeze.lean) · [字面量精化器](lean/LegendreP2/Finite2/PrimeLimbs.lean)

下表来自独立的导出与核验进程观测。每五秒采样已识别进程的操作系统工作集及该进程自启动以来的峰值。只展示观察到的进程；每行按可执行文件和命令标签聚合。重复的统一导出模块标签可能包含多个发布版本。L58 核验发生在这套监控启用之前。

| 进程 | 命令标签 | 采样数 | 最大合格进程峰值 GiB |
|---|---|---:|---:|
| con-ron.exe |  | 3 | 2.075 |
| leanexport.exe | legendrep2.finite2.primewheel842932224table0 | 152 | 2.854 |
| leanexport.exe | legendrep2.finite2.seamrangeext | 1402 | 6.118 |
| nanoda_bin.exe |  | 39 | 5.747 |
| nanoda_bin.exe | replaypublished62 | 451 | 6.797 |
| nanoda_bin.exe | replaypublished66 | 2512 | 14.910 |

[独立进程资源数据](logs/replay-resource-samples.csv) · [采样器](sample_replay_resources.py)

### 复现

工具链为 Lean v4.35.0，Mathlib 固定在 `56a005855ea17e0b0958f73ec801ae140b0a1679`。项目只依赖预装 Mathlib。
在本任务根目录以 PowerShell 执行。读取现有证书可直接运行 Lake 的各档构建。分档重生成时沿用表中所列方法。早期行每组至多 5 目标；L62、66 至多六路，L70 至多 7 路并随可用内存调整。机器标称 32 核、94 GB。磁盘中的 .olean、导出和日志均与源码大小分开。

```powershell
$py = 'D:\UGit\AI4S\.venv\Scripts\python.exe'
$env:Path = "$env:USERPROFILE\.elan\bin;$env:Path"
& $py -X utf8 -B generate_log_bounds.py
& $py -X utf8 -B extend.py 43 --method inverse --jobs 5 --build
& $py -X utf8 -B publish.py 43
& $py -X utf8 -B extend.py 46 --method inverse --jobs 5 --build
& $py -X utf8 -B publish.py 46
& $py -X utf8 -B extend.py 50 --method packed_fineinv --jobs 5 --build
& $py -X utf8 -B publish.py 50
& $py -X utf8 -B extend.py 54 --method packed_fineinv --jobs 5 --build
& $py -X utf8 -B publish.py 54
& $py -X utf8 -B extend.py 58 --method runs_inv --jobs 5 --build
& $py -X utf8 -B publish.py 58
& $py -X utf8 -B run_rows.py 62 62 --jobs 6
& $py -X utf8 -B run_rows.py 66 66 --jobs 6
& $py -X utf8 -B run_rows.py 70 70 --jobs 7
Push-Location lean
lake build LegendreP2.Finite2.LogBounds
lake build LegendreP2.Finite2.SeamRangeExt
Pop-Location
& $py -X utf8 -B verify_log_bounds.py
& $py -X utf8 -B replay_rows.py 43 46 50 54 58 62 66 70
& $py -X utf8 -B replay_rows.py --follow --through 70 --threads 6
& $py -X utf8 -B cost_report.py
```

若只想复核，保留预编译模块后直接用 `replay_rows.py`；若重复使用已经核验过的 trace，它会按 trace 的 SHA-256 识别既有记录。在日志的每个 attempt 目录可找到原始检查器输出、参数和白名单。[重放脚本](replay_rows.py) · [分档构建](extend.py)

## 3. 证据等级

- **严格**。L 至 70 的整数有限覆盖已通过 Lean 默认内核。全部结论均无条件，未用 Dusart56、RH 或 GRH。
- **严格**。LogBounds 的 16 个 S9 边界均有内核验证的指数上下界和对数单侧引理。独立运行的默认内核、con-ron 和 Nanoda 均以退出码 0 收束。[原始阶段记录](logs/log-replay.json)
- **严格**。发布 58 的导出中直接检出以下中间有限定理，已由 Nanoda 在同一闭包重放：43、46、50、54、58。[导出声明记录](logs/replayPublished58.json)
- **严格**。发布 62 的导出中直接检出以下中间有限定理，已由 Nanoda 在同一闭包重放：43、46、50、54、58、62。[导出声明记录](logs/replayPublished62.json)
- **严格**。发布 66 的导出中直接检出以下中间有限定理，已由 Nanoda 在同一闭包重放：43、46、50、54、58、62、66。[导出声明记录](logs/replayPublished66.json)
- **严格**。下列整数前缀的完整证明闭包经默认内核和独立 Nanoda 复核：43、46。
- **严格**。下列已发布版本的两个统一接口定理通过 Lake 与独立的 Nanoda 联合审计：58、62、66。
- **严格**。全目录 QA 在 120.211 秒内用 `lake --no-build build` 检查了 `Finite2` 全部 2,418 个模块，涉及 1,633,965,058 字节 Lean 源码，最终失败批次为零。该检查确认已有产物与各模块当前源代码一致，耗时在规范构建预算之外单列。[全目录最终检查](logs/final-module-checks.json)
- **严格**。第一次全目录检查发现需刷新旧试验产物。随后按原源码依次重建 `CompactPilot1000002`、`CompactPilot33648640`、`PrimeAutoPilot`，重建调用共 45.951 秒，再执行上述全目录复查。[首轮检查](logs/first-all-module-checks.json) · [重建 1](logs/qa-refresh-0.json) · [重建 2](logs/qa-refresh-1.json) · [重建 3](logs/qa-refresh-2.json)
- **严格**。对 `Finite2` 全部 2,418 个模块执行禁止关键字扫描，耗时 1.097 秒。记录中的正则覆盖 `sorry`、`admit`、`native_decide`、`unsafe`、`implemented_by`、extern 属性和 axiom 声明，ripgrep 退出码为 1、无匹配输出。最终定理的公理依赖另由 Lean 的 `#print axioms` 核查。[全目录源码扫描](logs/final-source-check.json)
- **严格**。公理核查以 `#print axioms` 的原始输出为准。[AXIOMS.txt](AXIOMS.txt)
- **浮点**。计时来自墙钟，外推表使用经验模型。外推提供资源预算参考，不能提升已证边界。
- **未核实为 Lean 定理**。仅生成链或仅写完源数据的档未计入覆盖范围。各行实际节点数、候选整数及试除上限可从整数生成器重算。

## 4. 未完成与风险

最高已编译整数有限段为 $1\le n<1586013452313431$。更高行仍须完成各块素性、链覆盖与范围拼接后才能替代 S9 的筛法行。本任务只给出有限前缀和对数接缝，后续解析段另行证明。

下列已编译前缀尚无该档独立 Range 的双重放或该档发布接口联合闭包的成功记录：70。后续更高档的审计覆盖其依赖声明；逐档证据见上表。

L74 沿用 L70 的 $k=448$ 时，试除上限估计 2,291,326,206，由 $\log\operatorname{lcm}(1,\ldots,b)=\psi(b)\sim b$，单是最小公倍数约有 3.31 十亿比特。即使理想均分，两段各约 1.65 十亿比特，已超过 L70 实际遇到的默认自然数字面量上限。L74 的表格是数学规模和资源情景估计。要在默认内核下复现，预计须将公倍数至少四分，分块取余后再乘，并对最高分片及完整主表重新校准。[L70 默认内核诊断](logs/pre70-unsplit-wheelSample0.log)

L78 的资源外推沿用最高实测行步长 448。此时细链起点 $T=kN$ 超过 $2^{64}-1$，当前 Python 生成器的 `array('Q')` 无法容纳这些节点。要按该模型生成 L78，需改用支持更大整数的表示或分开保存基点和差额。
