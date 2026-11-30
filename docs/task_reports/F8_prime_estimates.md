# F8　由 Dusart 5.6 推出证书的素数估计

## 1　结论

- 输入冻结为刊本 Theorem 5.6 的闭截点倒数和不等式。M 的定义级数在 Lean 中已证绝对可和。
- 单端与半开格按对数门槛 7、11、23 分档。门槛以下的两档由 1,530 个闭格覆盖，最高档直接来自 Dusart。
- 乘积和两端可变的维数费用使用原证书常数。维数扫描同时记录先前端点的最大值和当前格的下界。
- 对每个实数 `x > 1` 的 `π(x) < (63/50)x/log x` 已无条件证明。
- `lake build LegendreP2.Primes.All` 通过。132 条公开定理的依赖闭包同时通过 Lean、con-ron 和 nanoda，公理审计仅见三项白名单公理。

## 2　依据

### 原式和端点

逐项查阅了 PDF 第 17 页（刊本 p. 243，§5.3）和第 2 页（p. 228）。p. 243 的条件为 $x\ge 2\,278\,383$，求和下标为 $p\le x$，主项为 `ln ln x + M`，误差为 $\mathcal O^*(0.2/\ln^3 x)$。p. 228 明定星号表示绝对值小于等于括号中的量。常数取 $M=\gamma+\sum_p(\ln(1-1/p)+1/p)$。来源为 Pierre Dusart, *Explicit estimates of some functions over primes*, Ramanujan J. 45 (2018), 227–251。[刊本 PDF](../L0b_minimal_inputs/Dusart2018.pdf#page=17)

`LegendreP2.primeH` 求和至 `Nat.floor x`，`primesLT` 再筛 `(p:ℝ) < x`。`dusart56_statement` 以 `Iff.rfl` 核对翻译。`strict_seven` 核对 7 的左端，`threshold_prime_jump` 核对合法域内 2278421 的非零跳跃。`input_threshold` 证明门槛 2278383 本身的两种和相等。对于更大的实数，在 `ceil x − 1` 与 `x` 之间闭截点和恒等于 `Hleft x`，可在定义域内取左极限，误差常数仍为 1/5。[输入](lean/LegendreP2/Inputs.lean) · [端点](lean/LegendreP2/Primes/Endpoints.lean) · [抽查](lean/LegendreP2/Primes/Checks.lean)

### 从倒数和到四组接口

| 项 | 边界、方向及证明 |
|---|---|
| A / P3　单端与双端 | 对 `log x ≥ 7,11,23` 的单端常数分别为 `5/2, 1, 21/100`。相减消掉 M，在较小的分母收费得到 `5, 2, 42/100`。半开格包含左端素数，排除右端素数。`cell_mass` 将差识别为实际集合差的和。常数 `5/2` 的有限档直接从 1000 开始，亦可恢复 1000 以上的区间费。|
| A / P3　台阶和半盒 | `abel_steps` 把有符号高度的误差写成首尾与相邻高度差的费用。60001 参考点费用为 `1/11³`。`suffix_from_prime` 对指定素数到 60001 的各跳前、跳后取最大，与解析尾相接，覆盖此后所有实数端点。 `halfBox` 用有限分部求和对闭半盒的任意素数子集证明计数上界 `U(1/(2l)+0.42/l³)`，其中 `l>23` 且 `exp(l)≤U/2`，故同时适用于两种半开约定。其核心凹性比较为 `a(log p−log a) ≤ p−a`。 |
| B / P2　绝对乘积 | 对 `x>1`，每个素数的修正项 `−log(1−1/p)−1/p` 非负且可由 `1/(2p(p−1))` 控制。望远镜求和给尾项 `0 ≤ Q(x) ≤ 1/(2(x−1))`，从而 `log F(x)=−E₋(x)+Q(x)`。若 `abs E₋ ≤ δ`，即有强化下界 `exp(−δ)≤F(x)`。`log x ≥ 7` 档已足以推出 `1±1/(2 log²x)` 的两侧要求，小端用 53 个格核到 1100。146 个有理前缀检查点把精确乘积拆成每次最多 16 个整数的更新。绝对上界从 `1<x` 开始，下界从 `285≤x` 开始。|
| C / P4　可变端点 | 使用 `3≤u≤v`，阈值依次为 100000、350000、463181、4000000000，严格上界分别取 1.00028、1.00027、1.00027、1.0001。高档的 1.0001 对所有合格 u 一致，涵盖既有的 1.00016 分支。大端 `log x≥14`、远大端 `log x≥22` 的有理比较来自上述尾界。归一化等价式、奇素数积 `oddV=2V`、低标签帽及混合势的比值见相应定理。|
| D / P1　全域计数 | 记 `J(x)=log(⌊x⌋!)`。对阶乘组合 `J(x)−J(x/2)−J(x/3)−J(x/5)+J(x/30)` 逐一检查 30 个余类，得到各系数均非负，且在 `1≤k<6` 时等于 1。对 θ 的增量做两次迭代，余下 `θ(x/36)` 用 Mathlib 已证明的初等界 `Chebyshev.theta_le_log4_mul_x`，得到 `x≥65536 ⇒ θ(x)≤(28/25)x`。再用 π–θ 分部求和。183 个整数块给出 `π(65536)=6542` 与 `θ(65536)≥6005310·log 2/64`。最后用 `log x/x` 在 `x≥3` 上递减补全非整数，1 到 3 单验。|

表中 `E₋(t)=Hleft(t)−log(log t)−M`，`F(t)=exp(γ)·log(t)·V(t)`，`Q(t)` 为从 `ceil(t)` 开始的素数修正项尾和。各定理采用的 `endpointBudget`、`productUpper`、`productLower`、`dimension`、`countUpper` 都在输入文件内定义。报告下方保留这些目标的完整 Lean 签名和参数；归约引理中的有限或区间参数可在签名中逐个看到。[L0b §2 的消费清单](../L0b_minimal_inputs/INPUTS.md) · [汇总入口](lean/LegendreP2/Primes/All.lean)

### 有限桥的重放与成本

1. 对 `n≤1510²`，超出小分母范围后以 `gcd(n,lcm(1,…,1510))=1` 判素，完备性由合数有小素因子证明。整数块使用半开端点，定点比例为 $2^{50}$。逐项对倒数下取整后用块长补回上误差，乘积逐步下取与上取。程序中的素数列表只供应候选值，检查器自己验证覆盖及块间衔接。[整数核](lean/LegendreP2/Primes/Finite.lean) · [乘积更新](lean/LegendreP2/Primes/FiniteProduct.lean)
2. 对数缩域到二的幂和有理正数；用 atanh 的奇幂部分和作下界并加几何尾作上界。倒数和格 `[a,b]` 中使用 `H₋(a)` 的下界、`H₊(b)` 的上界、左右端的 `log log` 和右端最小预算。两档相继覆盖 `[1000,59874]` 与 `[59874,2278383]`，分别 310 和 1220 格。令 `T=2278383`，格末的内核证书给出 `3316055052661415 ≤ 2^50·H₊(T) ≤ 3316055054939799`，再用唯一输入在 T 的取值得 `0.261496 ≤ M ≤ 0.261626`，最后把 M 的区间代回每一格。这个依赖次序避免用待证的单端估计给自身定标。[对数核](lean/LegendreP2/Primes/FiniteLog.lean) · [闭格引理](lean/LegendreP2/Primes/GridCell.lean) · [M 锚点](lean/LegendreP2/Primes/GridMertens.lean)
3. C 格采用 `(a,b]`。上界用 a 跳后的乘积乘 `log b`，下界用 b 跳后的乘积乘 `log a`。每一行还验证此前的最大上界，以及对应门槛启用后的严格交叉乘法。覆盖整段需 7246 格，最大格宽 887。浮点对数与向后搜索只决定候选切分，读入的两侧对数与每个素数乘积更新都要重新证明。有限归一化另用 32768 项调和和及其截尾不等式内证 `1.78104≤exp γ≤1.78110`。[候选生成](dimension_data.py) · [区间与前缀最大值的证明](lean/LegendreP2/Primes/DimensionScan.lean) · [欧拉常数界](lean/LegendreP2/Primes/ProductGamma.lean)
4. 小规模内核计时中，靠近 34 万和 220 万的 4096 整数倒数块分别为 601、469 ms。按这两个采样线性外推，整段单次倒数累加约 4.35–5.57 分钟。32 个高端素数的三次有理对数共 4.921 秒；若逐一核 168071 个素数或特殊分点，仅这部分对数外推约 7.18 小时，改为 1531 个共享端点则约 3.92 分钟。C 的单个有理对数实测 26–43 ms，高段 442、886 整数的乘积块分别 26、82 ms。按这两档外推，7246 格的对数加 2278380 个整数的乘积约 5.4–8.7 分钟。外推均为串行估算，未计 Lake 依赖加载、证明拼接、并发或内存压力。[倒数块](finite_bench.log) · [倒数和对数](finite_log_bench.log) · [维数格](dimension_bench.log)
5. 独立的整数与 Arb 重算给出有限段三档比值上界 1.000275856、1.000182561、1.000113026，最大归一化积低于 0.999980155。γ 和 M 的区间也可由调和夹逼及修正项尾界求出。此重算与 Lean 表使用了不同的切分。[逐跳重算](finite_replay.log) · [逐整数格重算](product_rows.log)

### 编译、交叉检查与定理索引

工程使用 Lean 4.35.0 及 Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`。从本任务的 `lean` 目录运行 `& "$env:USERPROFILE\.elan\bin\lake.exe" build LegendreP2.Primes.All`。从任务根目录用公共约定的 `D:\UGit\AI4S\.venv\Scripts\python.exe -X utf8 -B` 依次调用所需脚本。 `dimension_data.py` 生成 C 的候选证书，`finite_prefix_data.py`、`finite_grid_data.py` 和 `count_slabs.py` 分别生成倒数和锚点与掩码、A 的网格和 D 的整数块，`audit_theorems.py` 在实际导入闭包逐个运行 `#print axioms`。`verify_all.py` 串起构建、公理审计与多内核复验。`verify_kernel.py` 核对导出文件中的定理记录，再交给 `con-ron --verified` 与设有严格公理白名单的 nanoda。[公理原始输出](AXIOMS.txt) · [公理审计脚本](audit_theorems.py) · [交叉检查脚本](verify_kernel.py)

汇总构建通过，已有分模块产物时墙钟 18.131 秒，其中 `All.lean` 为 13 秒。分开计时，两档倒数和网格分别为 312 和 313 秒，53 格乘积证书为 88 秒（乘积分支连同下游共 122.492 秒），7,246 格维数扫描及收束为 792.365 秒。各时间来自不同构建，存在并行和依赖复用。四个数据生成器在独立目录重建了 21 个 Lean 文件，与交付文件逐字节相同。另运行 `product_checkpoint_data.py --check` 核对 B 的 53 个端点格和 146 个有理前缀检查点。[乘积表生成器](product_checkpoint_data.py) · [重建对照](data_repro.log) · [汇总构建](build.log) · [倒数和两档](finite_grid_build.log) · [倒数和收束](finite_grid_final.log) · [分段乘积](product_split_build.log) · [维数](dimension_full.log)

公开的 132 条定理均已逐条运行 `#print axioms`，三项白名单为 `propext`、`Classical.choice`、`Quot.sound`。其中 29 条显式接收 `h : Dusart56`，103 条不接收，第一组另列了传入该假设的 6 条内部引理。审计模块和两个计时模块也单独构建通过（21.961 秒）。源文件扫描检查了 `sorry`、`axiom`、`native_decide` 和其他禁用手段。独立类型检查按导出流里的定理声明逐项核对全部 132 个目标。[原始公理列表](AXIOMS.txt) · [源码和公理审计结果](audit.log) · [附加模块构建](auxiliary_build.log) · [完整重验入口](verify_all.py)

导出的 132 项及其完整传递依赖共 292,360,483 字节。保留可解压重放的 gzip，已核对解压流与原导出的 SHA-256。将其解压至 `tmp/f8.ndjson` 即可直接运行日志中的两条检查器命令，`verify_all.py` 也可从 Lean 源码重新导出。[压缩证明流](tmp/f8.ndjson.gz) · [文件大小与 SHA-256](proof_export.log)

`con-ron --verified --jobs=8` 对完整证明流接受 47,495 个声明，耗时 202.281 秒。同一 53 格乘积表最初写成一次整体化简，con-ron 在该证明上达到表达式容量上限。改成有理前缀后，小端乘积单独导出的依赖闭包也被其接受（3,021 个声明，43.106 秒）。[完整 con-ron 日志](cross_f8_conron.log) · [乘积独立日志](product_split_conron.log)

nanoda 使用同一份导出和三项公理白名单，达到 `Checked 49408 declarations with no errors`，耗时 593.998 秒。两个检查器各自按其声明口径计数，实际导出目标均为同一组 132 条定理。含构建、审计、导出与两路并行复验的 `verify_all.py` 总耗时为 654.088 秒，退出码 0。[nanoda 日志](cross_f8_nanoda.log) · [两内核与导出覆盖](cross_f8.log) · [完整重验结果](verification.log)

签名按源文件排列，主命名空间为 `LegendreP2.Primes`；子命名空间和内部用到的记号沿用链接源文件。单独给出的归约允许任取已证单端费用、有限格或有理界，汇总入口负责传入相应证明。

<!-- SIGNATURES -->

<details><summary>使用 Dusart56 的定理（含内部归约及其额外参数）</summary>

[All.lean](lean/LegendreP2/Primes/All.lean)

```lean
theorem product_bounds (h : Dusart56) : productUpper ∧ productLower

theorem absolute_V_upper (h : Dusart56) {x : ℝ} (hx : 1 < x) :
    V x ≤ Real.exp (-Real.eulerMascheroniConstant) / Real.log x *
      (1 + 1/(2*(Real.log x)^2))

theorem absolute_V_lower (h : Dusart56) {x : ℝ} (hx : 285 ≤ x) :
    Real.exp (-Real.eulerMascheroniConstant) / Real.log x *
      (1 - 1/(2*(Real.log x)^2)) ≤ V x

theorem dimension_budgets (h : Dusart56) :
    dimension 100000 1.00028 ∧ dimension 350000 1.00027 ∧
    dimension 463181 1.00027 ∧ dimension 4000000000 1.0001

theorem frozen_mixed_dimension (h : Dusart56) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    s * mixedPotential 463181 s ≤ 1.00027 * (t * mixedPotential 463181 t)
```

[Bounds.lean](lean/LegendreP2/Primes/Bounds.lean)

```lean
theorem absolute_large (h : Dusart56) {x : ℝ} (hx : 2278383 ≤ x) :
    1 - 1/(2*(Real.log x)^2) ≤ productNorm x ∧
    productNorm x ≤ 1 + 1/(2*(Real.log x)^2)

theorem product_upper (h : Dusart56) (hf : finiteProductUpper) : productUpper

theorem product_lower (h : Dusart56) (hf : finiteProductLower) : productLower

private theorem dim_upper (h : Dusart56) {u : ℝ} (hf : u < 2278383 → productNorm u ≤ 1) :
    productNorm u ≤ 1 / (1 - ((1/5 : ℝ)/14^3 + 1/4000000))

private theorem dim_lower (h : Dusart56) {v b : ℝ} (hv : 2278383 ≤ v)
    (hb : 0 < b) (hv' : b ≤ Real.log v) : 1 - (1/5)/b^3 ≤ productNorm v

theorem dimension_large (h : Dusart56) (hf : finiteMaximum) {u v : ℝ}
    (hu : 3 ≤ u) (hv : 2278383 ≤ v) :
    productNorm u < (1.00016 : ℝ) * productNorm v

theorem dimension_two_large (h : Dusart56) {u v : ℝ} (hu : 2278383 ≤ u) (hv : 2278383 ≤ v) :
    productNorm u < (1.00016 : ℝ) * productNorm v

theorem dimension4b (h : Dusart56) (hf : finiteMaximum) :
    dimension 4000000000 1.0001

private theorem dim_glue (h : Dusart56) (hm : finiteMaximum) {t K : ℝ}
    (hK : 1.00016 ≤ K) (hf : finiteDimension t K) : dimension t K

theorem dimension100000 (h : Dusart56) (hm : finiteMaximum)
    (hf : finiteDimension 100000 1.00028) : dimension 100000 1.00028

theorem dimension350000 (h : Dusart56) (hm : finiteMaximum)
    (hf : finiteDimension 350000 1.00027) : dimension 350000 1.00027

theorem dimension463181 (h : Dusart56) (hm : finiteMaximum)
    (hf : finiteDimension 463181 1.00027) : dimension 463181 1.00027
```

[Endpoints.lean](lean/LegendreP2/Primes/Endpoints.lean)

```lean
theorem strict_of_dusart (h : Dusart56) {x : ℝ} (hx : 2278383 ≤ x) :
    |Hleft x - Real.log (Real.log x) - mertensConstant| ≤ (1/5 : ℝ) / (Real.log x)^3

private theorem extend_endpoint (h : Dusart56) {s c : ℝ} (hs : 0 < s)
    (hc : 1 / 5 ≤ c) (hf : finiteEndpoint s c) : endpointBudget s c

theorem endpoint7 (h : Dusart56) (hf : finiteEndpoint 7 (5/2)) : endpointBudget 7 (5/2)

theorem endpoint11 (h : Dusart56) (hf : finiteEndpoint 11 1) : endpointBudget 11 1

theorem endpoint23 (h : Dusart56) : endpointBudget 23 (21/100)

theorem cell7 (h : Dusart56) (hf : finiteEndpoint 7 (5/2)) : cellBudget 7 5

theorem cell11 (h : Dusart56) (hf : finiteEndpoint 11 1) : cellBudget 11 2

theorem cell23 (h : Dusart56) : cellBudget 23 (42/100)

theorem anchor60001 (h : Dusart56) (hf : finiteEndpoint 11 1) :
    |Hleft 60001 - Real.log (Real.log 60001) - mertensConstant| ≤ 1 / (11 : ℝ)^3
```

[GridMertens.lean](lean/LegendreP2/Primes/GridMertens.lean)

```lean
theorem mertens_grid_bounds (h : Dusart56) :
    (261496 : ℝ)/1000000 ≤ mertensConstant ∧ mertensConstant ≤ (261626 : ℝ)/1000000
```

[HalfBox.lean](lean/LegendreP2/Primes/HalfBox.lean)

```lean
private theorem closed_mass (h : Dusart56) {t b l : ℝ} (hl : 23 ≤ l)
    (ht : Real.exp l ≤ t) (hb : t ≤ b) (S : Finset ℕ)
    (hS : ∀ p ∈ S, t ≤ (p : ℝ) ∧ (p : ℝ) ≤ b ∧ p.Prime) :
    ∑ p ∈ S, (p : ℝ)⁻¹ ≤ (Real.log b - Real.log t)/l + (42/100)/l^3

private theorem residual (h : Dusart56) {b l : ℝ} (hl : 23 ≤ l) (S : Finset ℕ)
    {a : ℝ} (ha : Real.exp l ≤ a) (hab : a ≤ b)
    (hS : ∀ p ∈ S, a ≤ (p : ℝ) ∧ (p : ℝ) ≤ b ∧ p.Prime) :
    (S.card : ℝ) - a * (∑ p ∈ S, (p : ℝ)⁻¹) ≤
    ((b-a) - a*(Real.log b - Real.log a))/l + (b-a)*((42/100)/l^3)

theorem halfBox (h : Dusart56) {U l : ℝ} (hl : 23 < l) (hU : Real.exp l ≤ U/2)
    (S : Finset ℕ) (hS : ∀ p ∈ S, U/2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ U ∧ p.Prime) :
    (S.card : ℝ) ≤ U * (1/(2*l) + (42/100)/l^3)
```

[Reciprocal.lean](lean/LegendreP2/Primes/Reciprocal.lean)

```lean
theorem endpoint_budgets (h : Dusart56) :
    endpointBudget 7 (5/2) ∧ endpointBudget 11 1 ∧ endpointBudget 23 (21/100)

theorem cell_budgets (h : Dusart56) : cellBudget 7 5 ∧ cellBudget 11 2 ∧ cellBudget 23 (42/100)

theorem cell_from_1000 (h : Dusart56) : cellBudget (Real.log 1000) 5

theorem anchored_error (h : Dusart56) (x : ℝ) :
    |Hleft x - Real.log (Real.log x) - mertensConstant| ≤
      |(Hleft x - Hleft 60001) - (Real.log (Real.log x) - Real.log (Real.log 60001))| +
      1/(11 : ℝ)^3

theorem suffix_from_prime (h : Dusart56) {p : ℕ} (hp : p.Prime) {x : ℝ} (hx : (p : ℝ) ≤ x) :
    |Hleft x - Real.log (Real.log x) - mertensConstant| ≤ smallEndpointSuffix p
```

</details>


<details><summary>无须 Dusart56 的定理及检查器（参数逐项列在签名中）</summary>

[Abel.lean](lean/LegendreP2/Primes/Abel.lean)

```lean
theorem abel_steps (n : ℕ) (t w δ : ℕ → ℝ)
    (hδ : ∀ j ≤ n+1, |Hleft (t j) - Real.log (Real.log (t j)) - mertensConstant| ≤ δ j) :
    |∑ j ∈ range (n+1), w j * ((Hleft (t (j+1)) - Hleft (t j)) -
      (Real.log (Real.log (t (j+1))) - Real.log (Real.log (t j))))| ≤
    |w 0| * δ 0 + |w n| * δ (n+1) + ∑ j ∈ range n, |w (j+1)-w j| * δ (j+1)
```

[Checks.lean](lean/LegendreP2/Primes/Checks.lean)

```lean
theorem dusart56_statement : Dusart56 ↔ ∀ x : ℝ, 2278383 ≤ x →
    |primeH x - Real.log (Real.log x) - mertensConstant| ≤ (1/5 : ℝ)/(Real.log x)^3

theorem threshold_prime_jump :
    primeH 2278421 - primeH 2278420 = (2278421 : ℝ)⁻¹

theorem cell_mass {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∑ p ∈ primesLT b \ primesLT a, (p : ℝ)⁻¹ = Hleft b - Hleft a
```

[Count.lean](lean/LegendreP2/Primes/Count.lean)

```lean
theorem primeCountUpper : countUpper
```

[CountBlocks.lean](lean/LegendreP2/Primes/CountBlocks.lean)

```lean
theorem countPrefix_start : CountPrefix 2 1 0

theorem countPrefix_step {k b c s d l : ℕ} (prev : CountPrefix k c s)
    (hk : 2 ≤ k) (hb : k ≤ b) (hB : b ≤ 65536)
    (hc : countBlock (divisorMask 256) k (b-k) = d)
    (hlo : 2^l ≤ (k+1)^64) (hhi : (k+1)^64 < 2^(l+1))
    (hs : (c+d)*(l+1)*693148*50 < 63*1000000*64*(k+1)) :
    CountPrefix b (c+d) (s+d*l)
```

[CountData.lean](lean/LegendreP2/Primes/CountData.lean)

```lean
theorem countPrefix65536 : CountPrefix 65536 6542 6005310
```

[CountFactorial.lean](lean/LegendreP2/Primes/CountFactorial.lean)

```lean
theorem thetaUpper {x : ℝ} (hx : 65536 ≤ x) : Chebyshev.theta x ≤ (28/25) * x
```

[CountRay.lean](lean/LegendreP2/Primes/CountRay.lean)

```lean
theorem countUpperRay
    (hAnchor : (Nat.primeCounting 65536 : ℝ) - Chebyshev.theta 65536 / log 65536 <
      (7/50) * 65536 / log 65536) {x : ℝ} (hx : 65536 ≤ x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) < (63/50) * x / log x

theorem countUpper_of_finite
    (hSmall : ∀ x : ℝ, 1 < x → x < 65536 →
      (Nat.primeCounting ⌊x⌋₊ : ℝ) < (63/50)*x/log x)
    (hAnchor : (Nat.primeCounting 65536 : ℝ) - Chebyshev.theta 65536 / log 65536 <
      (7/50)*65536 / log 65536) : countUpper
```

[DimensionData.lean](lean/LegendreP2/Primes/DimensionData.lean)

```lean
theorem checked_finiteMaximum : finiteMaximum

theorem checked_finiteDimension100000 : finiteDimension 100000 1.00028

theorem checked_finiteDimension350000 : finiteDimension 350000 1.00027

theorem tag463181 {p : ℕ} (h₃ : 3 ≤ p) (hp : p < 463181) :
    Real.log p * oddV p ≤ Real.log 463181 * oddV 463181
```

[DimensionRows00.lean](lean/LegendreP2/Primes/DimensionRows00.lean)

```lean
theorem through_31494 : Valid ⟨31494,14,103575521,103575525,61009619061437,61009619064425,6320775918461379543880⟩
```

[DimensionRows01.lean](lean/LegendreP2/Primes/DimensionRows01.lean)

```lean
theorem through_90233 : Valid ⟨90233,16,114101502,114101506,55385862150460,55385862158347,6320780443053460006350⟩
```

[DimensionRows02.lean](lean/LegendreP2/Primes/DimensionRows02.lean)

```lean
theorem through_155113 : Valid ⟨155113,17,119519089,119519093,52877133251026,52877133264001,6321148370743218769120⟩
```

[DimensionRows03.lean](lean/LegendreP2/Primes/DimensionRows03.lean)

```lean
theorem through_275291 : Valid ⟨275291,18,125255837,125255841,50461157578280,50461157600240,6321266542972844555048⟩
```

[DimensionRows04.lean](lean/LegendreP2/Primes/DimensionRows04.lean)

```lean
theorem through_413884 : Valid ⟨413884,18,129333408,129333412,48874171879939,48874171911842,6321268291423954800215⟩
```

[DimensionRows05.lean](lean/LegendreP2/Primes/DimensionRows05.lean)

```lean
theorem through_463180 : Valid ⟨463180,18,130458708,130458712,48454162715839,48454162751205,6321268291423954800215⟩
```

[DimensionRows06.lean](lean/LegendreP2/Primes/DimensionRows06.lean)

```lean
theorem through_704705 : Valid ⟨704705,19,134655343,134655347,46942148736424,46942148788727,6321372643927157514084⟩
```

[DimensionRows07.lean](lean/LegendreP2/Primes/DimensionRows07.lean)

```lean
theorem through_994311 : Valid ⟨994311,19,138098051,138098055,45773512148556,45773512220452,6321373130672899891020⟩
```

[DimensionRows08.lean](lean/LegendreP2/Primes/DimensionRows08.lean)

```lean
theorem through_1244035 : Valid ⟨1244035,20,140338704,140338708,45042115918513,45042116007093,6321373853613485252989⟩
```

[DimensionRows09.lean](lean/LegendreP2/Primes/DimensionRows09.lean)

```lean
theorem through_1600118 : Valid ⟨1600118,20,142855877,142855881,44249291075686,44249291187602,6321373853613485252989⟩
```

[DimensionRows10.lean](lean/LegendreP2/Primes/DimensionRows10.lean)

```lean
theorem through_1823695 : Valid ⟨1823695,20,144163750,144163754,43847758984778,43847759111163,6321373895739039843768⟩
```

[DimensionRows11.lean](lean/LegendreP2/Primes/DimensionRows11.lean)

```lean
theorem through_2278383 : Valid ⟨2278383,21,146389763,146389767,43179719797932,43179719953476,6321373895739039843768⟩
```

[DimensionScan.lean](lean/LegendreP2/Primes/DimensionScan.lean)

```lean
theorem logOK_sound {s : Point} (hs : logOK s) :
    (s.ll : ℝ) ≤ L*Real.log s.n ∧ L*Real.log s.n ≤ (s.lu : ℝ)

theorem step_sound {s z : Point} (hs : Valid s) (hok : stepOK s z) : Valid z

theorem chain_sound {a z : Point} (bs : List Point) (ha : Valid a)
    (hc : chainOK a bs z) : Valid z

theorem initial_valid : Valid initial

theorem finiteDim_of_local {t k : ℕ} (h : LocalDim 2278383 t k) :
    finiteDimension (t : ℝ) ((k : ℝ)/100000)

theorem maximum_of_cap {s : Point} (hs : Valid s) (ht : s.n = 2278383)
    (hc : s.cap*178110 ≤ Q*L*100000)
    (hγ : Real.exp Real.eulerMascheroniConstant ≤ 178110/100000) : finiteMaximum
```

[EndpointGrid.lean](lean/LegendreP2/Primes/EndpointGrid.lean)

```lean
theorem strict_on_cell {x : ℝ} {k : ℕ} (hk : (k : ℝ) < x) (hk' : x ≤ (k : ℝ)+1) :
    Hleft x = primeH k

theorem finiteEndpoint_of_grid {s c : ℝ} (hs : 3 ≤ s) (hc : 0 ≤ c)
    (h : endpointGrid s c) : finiteEndpoint s c
```

[Endpoints.lean](lean/LegendreP2/Primes/Endpoints.lean)

```lean
theorem mem_primesLE_real {x : ℝ} {p : ℕ} (hx : 0 ≤ x) :
    p ∈ primesLE ⌊x⌋₊ ↔ (p : ℝ) ≤ x ∧ p.Prime

theorem mem_primesLT_real {x : ℝ} {p : ℕ} (hx : 0 ≤ x) :
    p ∈ primesLT x ↔ (p : ℝ) < x ∧ p.Prime

theorem input_threshold : Hleft 2278383 = primeH 2278383

theorem prime_jump {n : ℕ} (hp : (n + 1).Prime) :
    primeH ((n + 1 : ℕ) : ℝ) - primeH (n : ℝ) = ((n + 1 : ℕ) : ℝ)⁻¹

theorem strict_seven : Hleft 7 = primeH 6

theorem eventually_primeH_left {x : ℝ} (hx : 0 < x) :
    ∀ᶠ y in 𝓝[<] x, primeH y = Hleft x

theorem cell_of_endpoint {s c : ℝ} (hs : 0 < s) (hc : 0 ≤ c)
    (h : endpointBudget s c) : cellBudget s (2*c)
```

[Finite.lean](lean/LegendreP2/Primes/Finite.lean)

```lean
theorem blockPrime_correct {b n : ℕ} (hb : 1 ≤ b) (hn : n ≤ b ^ 2) :
    blockPrime b (divisorMask b) n = true ↔ n.Prime

theorem fixedBlock_bounds {q b a n : ℕ} (hb : 1 ≤ b) (hn : a + n ≤ b^2 + 1) :
    let S := ∑ i ∈ Finset.range n,
      if (a+i).Prime then (q : ℝ) * ((a+i : ℕ) : ℝ)⁻¹ else 0
    ((fixedBlock q b (divisorMask b) a n : ℕ) : ℝ) ≤ S ∧
      S ≤ (fixedBlock q b (divisorMask b) a n : ℝ) + n

theorem fixedBlock_append (q b mask a m n : ℕ) :
    fixedBlock q b mask a (m+n) =
      fixedBlock q b mask a m + fixedBlock q b mask (a+m) n

theorem fixedTree_eq (q b mask k a n : ℕ) :
    fixedTree q b mask k a n = fixedBlock q b mask a n

theorem fixedBlock_primeH {q b n : ℕ} (hb : 1 ≤ b) (hn : n ≤ b^2) :
    let h : ℝ := fixedBlock q b (divisorMask b) 0 (n+1)
    h ≤ (q : ℝ) * primeH n ∧ (q : ℝ) * primeH n ≤ h + (n+1 : ℕ)
```

[FiniteAnchor.lean](lean/LegendreP2/Primes/FiniteAnchor.lean)

```lean
theorem primeH_anchor : (2994996599809844:ℝ) ≤ 1125899906842624 * primeH 60000 ∧
    (1125899906842624:ℝ) * primeH 60000 ≤ 2994996599869845
```

[FiniteBudgetAssembly.lean](lean/LegendreP2/Primes/FiniteBudgetAssembly.lean)

```lean
theorem finite_endpoint_grids_of_covers
    (seven : Covers point1000 point59874 (5/2)) (eleven : Covers point59874 point2278383 1)
    (hm₁ : (261496:ℝ)/1000000 ≤ mertensConstant)
    (hm₂ : mertensConstant ≤ (261626:ℝ)/1000000) :
    finiteEndpoint 7 (5/2) ∧ finiteEndpoint 11 1
```

[FiniteBudgets.lean](lean/LegendreP2/Primes/FiniteBudgets.lean)

```lean
theorem finite_endpoint_grids
    (hm₁ : (261496:ℝ)/1000000 ≤ mertensConstant)
    (hm₂ : mertensConstant ≤ (261626:ℝ)/1000000) :
    finiteEndpoint 7 (5/2) ∧ finiteEndpoint 11 1
```

[FiniteCheckpoints.lean](lean/LegendreP2/Primes/FiniteCheckpoints.lean)

```lean
theorem anchor_from_state (init : point59874.State) : (2994996599809844:ℝ) ≤ 1125899906842624 * primeH 60000 ∧
    (1125899906842624:ℝ) * primeH 60000 ≤ 2994996599869845

theorem threshold_from_state (init : point2278383.State) : (3316055052661415:ℝ) ≤ 1125899906842624 * primeH 2278383 ∧
    (1125899906842624:ℝ) * primeH 2278383 ≤ 3316055054939799
```

[FiniteFast.lean](lean/LegendreP2/Primes/FiniteFast.lean)

```lean
theorem bridgeSum_eq (q a n : ℕ) (h : a+n ≤ 1510^2+1) :
    bridgeSum q a n = fixedBlock q 1510 bridgeMask a n
```

[FiniteGrid.lean](lean/LegendreP2/Primes/FiniteGrid.lean)

```lean
theorem h_bounds {p : GridPoint} (s : p.State) :
    (p.hLo:ℝ) ≤ Hleft p.x ∧ primeH p.x ≤ (p.hHi:ℝ)

theorem edgeOK_sound {a b : GridPoint} {c : ℚ} (he : edgeOK a b c = true) :
    Covers a b c

theorem GridTree.sound (t : GridTree) (a b : GridPoint) (c : ℚ)
    (h : t.check c a b = true) : Covers a b c

theorem covers_trans {a m b : GridPoint} {c : ℚ} (l : Covers a m c) (r : Covers m b c) :
    Covers a b c
```

[FiniteGridEleven.lean](lean/LegendreP2/Primes/FiniteGridEleven.lean)

```lean
theorem coversEleven : Covers point59874 point2278383 1
```

[FiniteGridLog.lean](lean/LegendreP2/Primes/FiniteGridLog.lean)

```lean
theorem logsOK_sound {p : GridPoint} (hp : p.logsOK = true) : p.LogBoxes

theorem log_threshold_boxes :
    (146389764:ℝ)/10^7 ≤ Real.log 2278383 ∧ Real.log 2278383 ≤ (146389767:ℝ)/10^7 ∧
    (26836873:ℝ)/10^7 ≤ Real.log (Real.log 2278383) ∧
      Real.log (Real.log 2278383) ≤ (26836877:ℝ)/10^7
```

[FiniteGridSeven.lean](lean/LegendreP2/Primes/FiniteGridSeven.lean)

```lean
theorem coversSeven : Covers point1000 point59874 (5/2)
```

[FiniteGridStart.lean](lean/LegendreP2/Primes/FiniteGridStart.lean)

```lean
theorem state1000 : point1000.State
```

[FiniteLog.lean](lean/LegendreP2/Primes/FiniteLog.lean)

```lean
theorem logBaseBounds_correct (y : ℚ) (hy : 1 ≤ y) (n : ℕ) :
    ((logBaseBounds y n).1 : ℝ) ≤ Real.log (y : ℝ) ∧
    Real.log (y : ℝ) ≤ ((logBaseBounds y n).2 : ℝ)

theorem scaledLogBounds_correct (k n : ℕ) (y : ℚ) (hy : 1 ≤ y) :
    ((scaledLogBounds k n y).1 : ℝ) ≤ Real.log (2^k * (y:ℝ)) ∧
    Real.log (2^k * (y:ℝ)) ≤ ((scaledLogBounds k n y).2 : ℝ)
```

[FiniteMask.lean](lean/LegendreP2/Primes/FiniteMask.lean)

```lean
theorem bridgeMask_eq : divisorMask 1510 = bridgeMask
```

[FiniteProduct.lean](lean/LegendreP2/Primes/FiniteProduct.lean)

```lean
theorem stepProduct_correct {p : ℕ} (hp : 0 < p) {v : ℕ × ℕ} {z : ℝ}
    (hlo : (v.1 : ℝ) ≤ z) (hhi : z ≤ (v.2 : ℝ)) :
    ((stepProduct p v).1 : ℝ) ≤ z * (1-(p : ℝ)⁻¹) ∧
      z * (1-(p : ℝ)⁻¹) ≤ ((stepProduct p v).2 : ℝ)

theorem productBlock_correct {b a n : ℕ} (hb : 1 ≤ b) (hn : a+n ≤ b^2+1)
    (v : ℕ × ℕ) (z : ℝ) (hl : (v.1 : ℝ) ≤ z) (hu : z ≤ (v.2 : ℝ)) :
    let P := z * ∏ i ∈ Finset.range n, if (a+i).Prime then 1-((a+i:ℕ):ℝ)⁻¹ else 1
    ((productBlock b (divisorMask b) a v n).1 : ℝ) ≤ P ∧
      P ≤ ((productBlock b (divisorMask b) a v n).2 : ℝ)
```

[FiniteThreshold.lean](lean/LegendreP2/Primes/FiniteThreshold.lean)

```lean
theorem primeH_threshold : (3316055052661415:ℝ) ≤ 1125899906842624 * primeH 2278383 ∧
    (1125899906842624:ℝ) * primeH 2278383 ≤ 3316055054939799
```

[GridCell.lean](lean/LegendreP2/Primes/GridCell.lean)

```lean
theorem grid_cell {a b x c A B mLo mHi la lb u : ℝ}
    (ha : 1 < a) (hax : a ≤ x) (hxb : x ≤ b) (hc : 0 ≤ c) (hu : 0 < u)
    (hm₁ : mLo ≤ mertensConstant) (hm₂ : mertensConstant ≤ mHi)
    (hA : A ≤ Hleft a) (hB : primeH b ≤ B)
    (hla : la ≤ Real.log (Real.log a)) (hlb : Real.log (Real.log b) ≤ lb)
    (hub : Real.log b ≤ u)
    (h₁ : -c ≤ (A-lb-mHi)*u^3) (h₂ : (B-la-mLo)*u^3 ≤ c) :
    |Hleft x - Real.log (Real.log x) - mertensConstant| ≤ c / (Real.log x)^3
```

[Normalization.lean](lean/LegendreP2/Primes/Normalization.lean)

```lean
theorem V_upper_of_normalized (hU : productUpper) {x : ℝ} (hx : 1 < x) :
    V x ≤ Real.exp (-Real.eulerMascheroniConstant) / Real.log x *
      (1 + 1/(2*(Real.log x)^2))

theorem V_lower_of_normalized (hL : productLower) {x : ℝ} (hx : 285 ≤ x) :
    Real.exp (-Real.eulerMascheroniConstant) / Real.log x *
      (1 - 1/(2*(Real.log x)^2)) ≤ V x

theorem dimension_ratio {t K u v : ℝ} (h : dimension t K) (hu : 3 ≤ u)
    (huv : u ≤ v) (ht : t ≤ v) :
    V u * Real.log u / (V v * Real.log v) < K

theorem oddV_eq {x : ℝ} (hx : 2 < x) : oddV x = 2 * V x

theorem mixed_dimension {B K s t : ℝ} (hB : 3 ≤ B) (hK : 1 ≤ K)
    (h : dimension B K) (hs : 0 < s) (hst : s ≤ t) :
    s * mixedPotential B s ≤ K * (t * mixedPotential B t)
```

[Product.lean](lean/LegendreP2/Primes/Product.lean)

```lean
theorem V_pos (x : ℝ) : 0 < V x

theorem V_ceil (x : ℝ) : V (⌈x⌉₊ : ℝ) = V x

theorem V_nat_add (a n : ℕ) :
    V ((a + n : ℕ) : ℝ) = V (a : ℝ) *
      ∏ i ∈ range n, if (a+i).Prime then 1 - ((a+i : ℕ) : ℝ)⁻¹ else 1

theorem productNorm_pos {x : ℝ} (hx : 1 < x) : 0 < productNorm x

theorem log_productNorm {x : ℝ} (hx : 1 < x) :
    Real.log (productNorm x) =
      -(Hleft x - Real.log (Real.log x) - mertensConstant) + primeCorrectionTail x

theorem productNorm_enclosure {x δ : ℝ} (hx : 1 < x)
    (hE : |Hleft x - Real.log (Real.log x) - mertensConstant| ≤ δ) :
    Real.exp (-δ) ≤ productNorm x ∧
    productNorm x ≤ Real.exp (δ + 1 / (2 * (x - 1)))
```

[ProductCore.lean](lean/LegendreP2/Primes/ProductCore.lean)

```lean
theorem primeCorrection_nonneg (n : ℕ) : 0 ≤ primeCorrection n

theorem primeCorrection_summable : Summable primeCorrection

theorem mertensConstant_summable :
    Summable (fun p : {p : ℕ // Nat.Prime p} =>
      Real.log (1 - ((p.val : ℝ)⁻¹)) + (p.val : ℝ)⁻¹)

theorem primeCorrectionTail_bounds {x : ℝ} (hx : 1 < x) :
    0 ≤ primeCorrectionTail x ∧ primeCorrectionTail x ≤ 1 / (2 * (x - 1))
```

[ProductFinite.lean](lean/LegendreP2/Primes/ProductFinite.lean)

```lean
theorem cellProduct_mono (n : ℕ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    cellProduct n s ≤ cellProduct n t

theorem productNorm_eq_cell (x : ℝ) : productNorm x = cellProduct ⌈x⌉₊ x

theorem ceil_pred_lt {x : ℝ} (hx : 0 < x) : (⌈x⌉₊ : ℝ) - 1 < x

theorem logFee_anti {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    1 / (2 * (Real.log y)^2) ≤ 1 / (2 * (Real.log x)^2)

theorem finiteProductUpper_of_rows
    (rows : ∀ n : ℕ, 2 ≤ n → n ≤ 2278383 →
      productNorm (n : ℝ) ≤ 1 + 1 / (2 * (Real.log (n : ℝ))^2)) : finiteProductUpper

theorem finiteProductLower_of_rows
    (rows : ∀ n : ℕ, 285 ≤ n → n ≤ 2278383 →
      1 - 1 / (2 * (Real.log (n : ℝ))^2) ≤ cellProduct n (max 285 ((n : ℝ) - 1))) :
    finiteProductLower

theorem finiteMaximum_of_rows
    (rows : ∀ n : ℕ, 3 ≤ n → n ≤ 2278383 → productNorm (n : ℝ) ≤ 1) : finiteMaximum

theorem finiteDimension_of_rows {vMin K : ℝ} (hMin : 0 < vMin) (hK : 1 < K)
    (cap : ℕ → ℝ) (mono : Monotone cap)
    (upper : ∀ n : ℕ, 3 ≤ n → n ≤ 2278383 → productNorm (n : ℝ) ≤ cap n)
    (rows : ∀ n : ℕ, vMin ≤ (n : ℝ) → n ≤ 2278383 →
      cap (n - 1) < K * cellProduct n (max vMin ((n : ℝ) - 1))) : finiteDimension vMin K
```

[ProductFromSeven.lean](lean/LegendreP2/Primes/ProductFromSeven.lean)

```lean
theorem productUpper_of_endpoint7 (ha : endpointBudget 7 (5/2)) : productUpper

theorem productLower_of_endpoint7 (ha : endpointBudget 7 (5/2)) : productLower
```

[ProductGamma.lean](lean/LegendreP2/Primes/ProductGamma.lean)

```lean
theorem exp_euler_bounds :
    (178104 / 100000 : ℝ) ≤ Real.exp Real.eulerMascheroniConstant ∧
    Real.exp Real.eulerMascheroniConstant ≤ 178110 / 100000
```

[ProductSevenGrowth.lean](lean/LegendreP2/Primes/ProductSevenGrowth.lean)

```lean
theorem absolute_from_log7 (ha : endpointBudget 7 (5/2)) {x : ℝ} (hx : Real.exp 7 ≤ x) :
    1-1/(2*(Real.log x)^2) ≤ productNorm x ∧ productNorm x ≤ 1+1/(2*(Real.log x)^2)

theorem exp7_bound : Real.exp 7 ≤ 1100
```

[ProductSmall.lean](lean/LegendreP2/Primes/ProductSmall.lean)

```lean
theorem productUpper_small {x : ℝ} (hx : 1 < x) (hT : x ≤ 1100) :
    productNorm x ≤ 1 + 1/(2*(Real.log x)^2)

theorem productLower_small {x : ℝ} (hx : 285 ≤ x) (hT : x ≤ 1100) :
    1 - 1/(2*(Real.log x)^2) ≤ productNorm x
```

[ProductSmallCheck.lean](lean/LegendreP2/Primes/ProductSmallCheck.lean)

```lean
theorem productBands_checked : productBands 1 productBandEnds = true
```

[SmallEndpoints.lean](lean/LegendreP2/Primes/SmallEndpoints.lean)

```lean
theorem primeH_eq_Hleft_add {p : ℕ} (hp : p.Prime) : primeH p = Hleft p + (p:ℝ)⁻¹

theorem centeredEnvelope_of_jumps {p : ℕ} (hp : p.Prime) {e : ℝ} (he : 0 ≤ e)
    (hj : ∀ q : ℕ, p ≤ q → (q:ℝ) < 60001 → q.Prime → centeredJumpCost q ≤ e)
    {x : ℝ} (hx : (p:ℝ) ≤ x) (hr : x < 60001) :
    |Hleft x - log (log x) - referenceCenter| ≤ e

theorem smallEndpointSuffix_bound (h11 : endpointBudget 11 1) {p : ℕ} (hp : p.Prime)
    {x : ℝ} (hx : (p:ℝ) ≤ x) :
    |Hleft x - log (log x) - mertensConstant| ≤ smallEndpointSuffix p
```

</details>

<!-- END SIGNATURES -->

## 3　证据等级

- **严格**　刊本两页的端点、级数、误差符号与输入类型逐项相符。Dusart 5.6 本身以唯一显式假设传入。没有调用 RH、GRH、Vanlalngaia、RS 或额外的外部素数分布结论。
- **严格**　Lean、con-ron、nanoda 均已接受完整导出目标的证明。全部公开定理的公理依赖见 `AXIOMS.txt`。`primeCountUpper` 无条件。整数除法、闭格的外向舍入、半开区间的拼接各有 Lean 正确性证明。
- **严格（独立数值复核）**　两个 Arb 重算的区间包含及比较，运行精度、定点尺度与断言见各脚本。
- **浮点／实测外推**　选取候选格的浮点步骤与墙钟时间外推；候选生成器只控制搜索成本。

## 4　未完成与风险

- L0b 指出，Dusart 原证明引用的零密度估计有一处常数争议。本任务按授权把 Theorem 5.6 的刊本原式作为前提，独立内核验证的结论均按定理签名理解。L0b 另记有从修正后的 θ 界重建该输入的路线。[L0b 出处审计](../L0b_minimal_inputs/INPUTS.md)
- 保持冻结常数有实际意义。若将 $K$ 放宽至 1.002，蓝图给出的 S5 首段余量变为 −0.00356536242364，S7 首段变为 −0.00206387230175。S9 的 31 个全标签行则已有 $K=1$ 的专用支路。这些是上游扰动实验，本次没有据此更改证书。[逐段余量](../L0_lean_blueprint/DIMENSION_SLABS.md)
- P1–P4 请求的最终接口全部闭合。唯一外部前提是明确授权的 `Dusart56`。各归约签名中出现的有限网格、M 的界、端点预算等参数均已在汇总链中给出证明。
