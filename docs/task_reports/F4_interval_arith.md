# F4 · 内核可核验的有理区间算术

## 1. 结论

- 已在 `lean/LegendreP2/Interval/` 实现 C0 和任务书指定的 C1 函数。整数幂、四则运算、比较及有向舍入均有实数语义定理。
- `log`、`exp`、平方根、正底数的有理幂、π、Euler–Mascheroni 常数 γ 均可返回有理包围区间，精度参数见下表。
- 表达式求值器支持变量区间和两端严格比较。闭合实数目标可直接调用 `interval_cert`。
- 单工作线程 复测中，内核将 `log 2 + exp(-1)` 与 `exp(-3/2)` 分别夹进宽 `10⁻¹⁰⁰` 的十进小数格，归约耗时分别为 **267.61 ms** 与 **29.57 ms**。
- 30 条接口定理和 8 条基准定理均无外部假设。全部 38 条的证明闭包已通过 Lean、nanoda 和 con-ron 核验。

## 2. 依据

### 区间语义与精度

`Box` 的两个端点均为 `ℚ`。实数属于该区间当且仅当它同时满足两个端点的不等式。上下端倒置表示空集。实值输入可以是端点之间的任意实数。取倒数要求区间严格处于零的同一侧，取对数和实指数幂要求底数区间下端严格为正。定义域检查失败通过 `none` 传播，比对返回 `false`。正指数的整数幂也支持负底数和跨零区间。

| 入口 | 精度参数与计算方法 |
|---|---|
| `Box.round p` | 下端向下、上端向上舍入到 `2⁻ᵖ` 网格，分别证明位移严格小于一个网格。`p = 0` 给出整数网格上的上下取整。基础四则返回精确有理端点，调用者可选择舍入点。|
| `logBox t I` | 若点小于 1，先取倒数并在还原时交换上下界。对 `q ≥ 1` 取 `k = floor(log₂(floor(q)))`，写成 `k log 2 + log(q/2ᵏ)`。缩域后令 `u = (y−1)/(y+1)`，有 `0 ≤ u ≤ 1/3`。累加奇次项至 `2t−1`，余项用 `2u^(2t+1)/(1−u²)` 上盖。Horner 递推在整数分子分母上运行。|
| `expBox t I` | 对端点 `q` 取 `k=max(1,ceil(abs(q)))`，在 `q/k` 上用整数 Horner 计算 Taylor 和，两侧余量为 `2/(t+1)!`。将下界截为非负后取两端的 `k` 次幂。|
| `sqrtBox p I` | 正端点 `q` 用 `k = Nat.sqrt(floor(q·2^(2p)))`，返回 `[k/2^p,(k+1)/2^p]`。非正端点直接返回 0，符合 Mathlib 的 `Real.sqrt`。|
| `rpowBox t I E` | 通过 `exp(log(x)·y)` 包住整个指数区间。设 `E = Box.point q` 即得有理幂。内部乘积先按 `4t+16` 个二进小数位向外舍入。|
| `piBox n` | 用内接正多边形的嵌套平方根公式。迭代 `r₀ = 0, rᵢ₊₁ = √(2+rᵢ)`，包住 `A=2^(n+1)√(2−rₙ)`，由 Mathlib 的 `A < π < A+4⁻ⁿ` 得到两界。平方根保留 `4n+12` 个工作位以应对减法。|
| `gammaBox index t` | 取 `n=index+1`，计算有理调和数 `Hₙ` 和区间 `[n,n+1]` 的对数，利用 `Hₙ−log(n+1) < γ < Hₙ−log n`。两个参数分别控制调和截断与对数截断。|

实际读过固定版本的 `IntervalDyadicReal/Basic.lean`、`Rational.lean`。前者为实数的二进区间注册了四则中加、减、乘以及自然数幂、比较等包含规则。后者通过 `Rat.toDyadic` 给出有理数的有向包络。本库的乘法与自然数幂调用它们底层的泛型 `Inclusion.Interval.mul/pow` 与语义定理，舍入复用 `Rat.toDyadic` 的两条界。对数余项使用 `Real.sum_range_le_log_div` 和 `Real.log_div_le_sum_range_add`，指数余项使用 `Real.exp_bound`。π 与 γ 分别使用 `Mathlib.Analysis.Real.Pi.Bounds` 和 `Mathlib.NumberTheory.Harmonic.EulerMascheroni`。

### 调用与复现

```lean
import LegendreP2.Interval.Tactic

example : Real.log 1290 * (3 / 25) < 155 := by
  interval_cert 20 4
```

`Expr.eval bits terms env` 在每个运算节点向外舍入。变量语义通过 `∀ i, v i ∈ env i` 传入。`Expr.checkLT_sound` 处理双侧表达式，`Expr.negative_of_check` 判断负号，`Expr.checkCell_sound` 用一次求值核对两个外界。整数幂有独立的表达式节点，可避开对底数取对数。程序中用于找十进端点的候选数字只作为有理输入，证明由 `decide +kernel` 归约成功产生。

从任务目录运行以下命令，固定 Lean v4.35.0 与 Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`。

```powershell
& 'D:\UGit\AI4S\.venv\Scripts\python.exe' -X utf8 -B verify.py
& 'D:\UGit\AI4S\.venv\Scripts\python.exe' -X utf8 -B crosscheck.py AuditImports --all-public --checker nanoda --checker con-ron
```

`verify.py` 在 `lean/` 执行 `lake build LegendreP2.Interval.AuditImports LegendreP2.Interval.KernelBench`，再用 `lake env lean -j1` 对两个基准文件逐一定时，另用 `KernelBench.lean` 测纯内核归约。最后对公开定理运行 `#print axioms` 并检查白名单。详细输出见 [build.log](build.log)、[bench.log](bench.log)、[bench_exp.log](bench_exp.log) 与 [AXIOMS.txt](AXIOMS.txt)。

### 实测耗时

AMD Ryzen 9 9950X，Windows。单位均为毫秒。“内核归约”一列由 `KernelBench.lean` 在 Lean 得到有类型的闭合表达式后启动时钟，直接调用 `Lean.Kernel.whnf`，并检查输出构造子为 `true`。“定理命令”一列由 Lean 的 `#time theorem` 记录，包含 tactic 执行与证明处理。每列来自独立测量。破折号表示只测了定理命令。

| 样本 | 内核归约，单工作线程 复测 | 定理命令，单工作线程 复测 | 内核归约，Lake 构建记录 | 定理命令，Lake 构建记录 |
|---|---:|---:|---:|---:|
| `log 1290 · (3/25) < 155` | 30.94 | 1298 | 90.11 | 533 |
| `1 ≤ x ≤ 2 → x² < 5` | — | 514 | — | 96 |
| `2^(3/2) < 3` | 33.91 | 644 | 114.24 | 50 |
| 拒绝分母区间 `[-1,1]` | — | 5 | — | 8 |
| `log 2 + exp(-1)`，百位双侧 | 267.61 | 2369 | 613.39 | 697 |
| `√2 < π/2` | — | 4334 | — | 1341 |
| `1/2 < γ < 3/5` | — | 1458 | — | 120 |
| `exp(-3/2)`，百位双侧 | 29.57 | 17 | 11.85 | 294 |

百位组合使用 352 个二进小数位和截断参数 112。`exp(-3/2)` 使用截断参数 74 并直接核对两端。两项的网格宽度均恰为 `10⁻¹⁰⁰`，两次内核计时都包含实际求界和端点比较。启动新进程、载入依赖并核验整个文件的单工作线程 墙钟时间分别为 Bench **220.610 s**、BenchExp **98.395 s**、KernelBench **160.664 s**。增量 Lake 构建用时 **226.791 s**，复用了已编译的 Mathlib 与部分本地模块。[内核归约原始输出](kernel_bench.log)

### 逐模块构建

在 `lean/` 运行 `lake build LegendreP2.Interval.<模块名>`。下表为开发中成功构建对应模块时 Lake 显示的耗时，含当时负载。各模块的构建可并行，各行不能相加作为总耗时。公理清单模块和计时模块也已作为最终构建目标通过。

| 模块 | 用时 | 模块 | 用时 |
|---|---:|---|---:|
| Box | 7.2 s | Basic | 26 s |
| Log | 49 s | Exp | 18 s |
| Root | 32 s | Power | 46 s |
| Pi | 49 s | Gamma | 58 s |
| Expr | 55 s | Tactic | 75 s |
| Bench | 66 s | BenchExp | 63 s |
| AuditImports | 56 s | KernelBench | 101 s |

从任务目录运行 `& 'D:\UGit\AI4S\.venv\Scripts\python.exe' -X utf8 -B time_modules.py` 可另测 Box、Basic、Log 三份源文件。本次对应墙钟时间为 55.489 s、104.854 s、154.914 s。脚本按清单设置相同的预编译依赖，对每份源文件启动全新的 `lean -j1` 进程，记录墙钟时间、命令、退出码与源文件 SHA-256。[逐文件抽测原始数据](module_times.json)

### 交叉核验

选择全部 38 个公开定理作为导出根，逐个核对导出记录中确有对应的定理声明。联合闭包 163,286,547 字节，导出 76.430 s。nanoda 使用 4 个线程并硬性检查三项公理白名单，重放 26.314 s。con-ron 的 `--verified` 重放用时 8.883 s，三项进程退出码均为 0。[全量核验记录](crosscheck_AuditImports.json)

单独导出百位 `exp(-3/2)` 及其依赖，闭包为 56,516,510 字节。Lean 的 `leanchecker --from-export` 用时 51.929 s，nanoda 用时 9.331 s。这项测量包含依赖定理从头重放，与表中的单项布尔归约口径不同。[百位 exp 闭包记录](crosscheck_BenchExp.json)

本地 Lean 源码扫描覆盖所有交付文件，显式公理、占位证明和绕过内核的入口均为零处。

### 公开定理的完整 Lean 陈述

下列签名按源文件排列，保留原命名空间、隐式参数和数学前提，省略证明体。全部定理均已在库内给出证明。成员关系、定义域检查成功以及布尔比较返回 `true` 等参数，是使用相应推论时须满足的条件。所有定理的外部假设参数均为空。

#### [Box.lean](lean/LegendreP2/Interval/Box.lean)

```lean
namespace LegendreP2.Interval.Box

theorem mem_iff {x : ℝ} {I : Box} : x ∈ I ↔ (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

theorem point_sound (q : ℚ) : (q : ℝ) ∈ point q

end LegendreP2.Interval.Box
```

#### [Basic.lean](lean/LegendreP2/Interval/Basic.lean)

```lean
namespace LegendreP2.Interval.Box

variable {I J K : Box} {x y : ℝ}

theorem add_sound (hx : x ∈ I) (hy : y ∈ J) : x + y ∈ add I J

theorem sub_sound (hx : x ∈ I) (hy : y ∈ J) : x - y ∈ sub I J

theorem mul_sound (hx : x ∈ I) (hy : y ∈ J) : x * y ∈ mul I J

theorem pow_sound (n : ℕ) (hx : x ∈ I) : x ^ n ∈ pow I n

theorem inv_sound (hx : x ∈ I) (h : inv I = some K) : x⁻¹ ∈ K

theorem div_sound (hx : x ∈ I) (hy : y ∈ J) (h : div I J = some K) : x / y ∈ K

theorem zpow_sound {n : ℤ} (hx : x ∈ I) (h : zpow I n = some K) : x ^ n ∈ K

theorem lt_sound (hx : x ∈ I) (hy : y ∈ J) (h : lt I J = true) : x < y

theorem le_sound (hx : x ∈ I) (hy : y ∈ J) (h : le I J = true) : x ≤ y

theorem down_le (p : ℕ) (q : ℚ) : down p q ≤ q

theorem le_up (p : ℕ) (q : ℚ) : q ≤ up p q

theorem lt_down_add_step (p : ℕ) (q : ℚ) : q < down p q + (2 ^ p : ℚ)⁻¹

theorem up_lt_add_step (p : ℕ) (q : ℚ) : up p q < q + (2 ^ p : ℚ)⁻¹

theorem round_sound (p : ℕ) (hx : x ∈ I) : x ∈ round p I

end LegendreP2.Interval.Box
```

#### [Log.lean](lean/LegendreP2/Interval/Log.lean)

```lean
namespace LegendreP2.Interval

theorem logBox_pos {prec : ℕ} {I J : Box} (h : logBox prec I = some J) : 0 < I.lo

theorem logBox_sound {prec : ℕ} {I J : Box} {x : ℝ} (hx : x ∈ I)
    (h : logBox prec I = some J) : Real.log x ∈ J

end LegendreP2.Interval
```

#### [Exp.lean](lean/LegendreP2/Interval/Exp.lean)

```lean
namespace LegendreP2.Interval

theorem expPoint_sound (prec : ℕ) (q : ℚ) : Real.exp (q : ℝ) ∈ expPoint prec q

theorem expBox_sound (prec : ℕ) {I : Box} {x : ℝ} (hx : x ∈ I) :
    Real.exp x ∈ expBox prec I

end LegendreP2.Interval
```

#### [Root.lean](lean/LegendreP2/Interval/Root.lean)

```lean
namespace LegendreP2.Interval

theorem sqrtPoint_sound (bits : ℕ) (q : ℚ) : Real.sqrt (q : ℝ) ∈ sqrtPoint bits q

theorem sqrtBox_sound (bits : ℕ) {I : Box} {x : ℝ} (hx : x ∈ I) :
    Real.sqrt x ∈ sqrtBox bits I

end LegendreP2.Interval
```

#### [Power.lean](lean/LegendreP2/Interval/Power.lean)

```lean
namespace LegendreP2.Interval

theorem rpowBox_sound {terms : ℕ} {I E J : Box} {x y : ℝ} (hx : x ∈ I) (hy : y ∈ E)
    (h : rpowBox terms I E = some J) : x ^ y ∈ J

end LegendreP2.Interval
```

#### [Pi.lean](lean/LegendreP2/Interval/Pi.lean)

```lean
namespace LegendreP2.Interval

theorem piBox_sound (n : ℕ) : Real.pi ∈ piBox n

end LegendreP2.Interval
```

#### [Gamma.lean](lean/LegendreP2/Interval/Gamma.lean)

```lean
namespace LegendreP2.Interval

theorem gammaBox_sound (index logTerms : ℕ) :
    Real.eulerMascheroniConstant ∈ gammaBox index logTerms

end LegendreP2.Interval
```

#### [Expr.lean](lean/LegendreP2/Interval/Expr.lean)

```lean
namespace LegendreP2.Interval.Expr

theorem eval_sound (bits terms : ℕ) {v : ℕ → ℝ} {env : ℕ → Box} (hv : ∀ i, v i ∈ env i)
    (e : Expr) {I : Box} (he : eval bits terms env e = some I) : denote v e ∈ I

theorem checkLT_sound (bits terms : ℕ) {v : ℕ → ℝ} {env : ℕ → Box} (hv : ∀ i, v i ∈ env i)
    (a b : Expr) (h : checkLT bits terms env a b = true) : denote v a < denote v b

theorem negative_of_check (bits terms : ℕ) {v : ℕ → ℝ} {env : ℕ → Box} (hv : ∀ i, v i ∈ env i)
    (e : Expr) (h : checkLT bits terms env e (.lit 0) = true) : denote v e < 0

theorem closedLT (bits terms : ℕ) (a b : Expr)
    (h : checkLT bits terms (fun _ => Box.point 0) a b = true) :
    denote (fun _ => 0) a < denote (fun _ => 0) b

theorem checkCell_sound (bits terms : ℕ) {v : ℕ → ℝ} {env : ℕ → Box} (hv : ∀ i, v i ∈ env i)
    (e : Expr) (l u : ℚ) (h : checkCell bits terms env e l u = true) :
    (l : ℝ) < denote v e ∧ denote v e < (u : ℝ)

end LegendreP2.Interval.Expr
```

#### [Bench.lean](lean/LegendreP2/Interval/Bench.lean)

```lean
namespace LegendreP2.Interval.Bench

theorem log1290 : Real.log 1290 * (3 / 25) < 155

theorem squareWindow {x : ℝ} (h : 1 ≤ x ∧ x ≤ 2) : x ^ (2 : ℤ) < 5

theorem rationalPower : (2 : ℝ) ^ ((3 : ℝ) / 2) < 3

theorem rejectPole :
    Expr.checkLT 16 4 (fun _ => ⟨-1, 1⟩)
      (.sub (.div (.lit 1) (.var 0)) (.lit 10)) (.lit 0) = false

def cellNumerator : ℕ :=
  10610266217313876310127558916196374355213112653920230886285168111908551177145945189630106013423383312

theorem logExp100 :
    (cellNumerator : ℝ) / 10^100 < Real.log 2 + Real.exp (-1) ∧
    Real.log 2 + Real.exp (-1) < ((cellNumerator : ℝ) + 1) / 10^100

theorem piSqrt : Real.sqrt 2 < Real.pi / 2

theorem gammaWindow : (1 : ℝ) / 2 < Real.eulerMascheroniConstant ∧
    Real.eulerMascheroniConstant < 3 / 5

end LegendreP2.Interval.Bench
```

#### [BenchExp.lean](lean/LegendreP2/Interval/BenchExp.lean)

```lean
namespace LegendreP2.Interval

def expNegNumerator : ℕ :=
  2231301601484298289332804707640125213421716293610793287438353187603251666313144411775637303325775907

theorem exp_neg_three_halves_100 :
    (expNegNumerator : ℝ) / 10 ^ 100 < Real.exp (-3 / 2) ∧
      Real.exp (-3 / 2) < ((expNegNumerator : ℝ) + 1) / 10 ^ 100

end LegendreP2.Interval
```

## 3. 证据等级

- **严格**。C0 算术、舍入与步长界，以及 C1 六类函数的输出包含性都有 Lean 证明。表达式正确性对每个满足变量区间的实赋值成立。构造中未用 RH、GRH、Dusart56 或其他分析假设。
- **严格**。两个百位小数格都同时核验严格下界和严格上界，格宽精确为 `10⁻¹⁰⁰`。其余基准分别核验闭合表达式、全实区间变量、有理幂、拒绝零分母、π 与平方根的组合及 γ 上下界。公开定理及其所用公理由内核输出，[原始输出见 AXIOMS.txt](AXIOMS.txt)。
- **实测（计时）**。表中耗时为本机墙钟记录，包含范围由各列定义。数学不等式的证据等级为严格，计时随导入缓存、调度及其他负载变化。

## 4. 未完成与风险

- γ 的解析夹逼宽度为 `log(1+1/n)`，大于 `1/(n+1)`。若希望用本实现认证宽度为 `10⁻¹⁰⁰` 的格，仅调和截断就至少需要 `n ≥ 10¹⁰⁰`。要在百位精度下实际使用 γ，还需更快的带严格误差界的算法。此次 γ 的严格基准是 `1/2 < γ < 3/5`。
- `bits` 指二进网格精度，`terms` 指截断阶数。对任意宽输入或接近零的比较都没有统一成功阶数。`false` 也可能来自区间交叠。指数还原中的准确有理数幂对大 `|q|` 会产生较大的中间整数。报告中的秒级结果只覆盖命名样本，没有测试千万行分片吞吐。
- 第一次建立重放工作区时留下临时目录 `closure_wk2rwj4_`，未向其中写入证明文件。当前 Windows 权限拒绝清理该目录，构建与重放均不引用它。
