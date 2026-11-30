# F1 · 平方开窗形式化整编与 Lean 骨架

## 1. 结论

主入口是 `LegendreP2.Skeleton.main (h : Dusart56) : LegendreAlmostPrime`，直接使用项目原陈述与 Mathlib 的计重数定义。
有限窗口、92 行梯形窗、26 行硬窗共用同一个见证类型；118 个解析行已录入有理参数表，最后一行覆盖 L≥950 的整条射线。
主定理、各阶段分派与从正权和取见证均已有 Lean 证明体。解析叶子和内格数据仍用本任务准许的 `sorry`。
本版保留 n<11790 及全部 118 行。合并 F2 千万前缀后建议接到 L=32，可省 13 行。库外换费试验支持再接到 35，以删除整个 small 专用分支。
一条 Dusart 输入还给出把全连续标签推广到所有奇素数的统一常数；能否在高段同时维持正余量，需要重算。[整编方案](FORMAL_PROOF_PLAN.md) · [引理清单与派工](SKELETON_INDEX.md)

## 2. 依据

唯一最终定理的完整声明如下。命名空间为 `LegendreP2.Skeleton`，`open LegendreInputs`。唯一调用者假设是素数倒数和界 `LegendreInputs.Dusart56`。目标定义在全局命名空间。求证过程不使用 RH/GRH。[主定理](lean/LegendreP2/Skeleton/Main.lean) · [唯一输入](lean/LegendreP2/Inputs.lean) · [原目标](lean/LegendreP2/Statement.lean)

```lean
theorem main (h : Dusart56) : LegendreAlmostPrime
```

目标展开为

```lean
∀ n : ℕ, 1 ≤ n → ∃ a : ℕ,
  n ^ 2 < a ∧ a < (n + 1) ^ 2 ∧ ArithmeticFunction.cardFactors a ≤ 2
```

主要中间交付的完整类型如下。前三个存在性接口位于 `LegendreP2.Skeleton`，最后一个位于 `LegendreInputs`。其中 Good n 是上面存在量词的定义缩写。prefixWitness 只有自然数范围前提。s9 与 upperRay 另需内部派生的素数估计包；derive 从唯一外部输入构造它。四个入口及 main 的原始公理输出一并保存。[有限入口](lean/LegendreP2/Skeleton/Prefix.lean) · [S9 入口](lean/LegendreP2/Skeleton/Low.lean) · [上方射线](lean/LegendreP2/Skeleton/Bands.lean) · [公理输出](AXIOMS.txt)

```lean
theorem prefixWitness (n : ℕ) (hn : 1 ≤ n) (hs : n < 11790) : Good n
theorem s9 (h : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1 ≤ n)
    (hl : 75/4 ≤ logX n) (hu : logX n ≤ 130) : Good n
theorem upperRay (h : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1 ≤ n)
    (hl : 130 ≤ logX n) : Good n
theorem derive (h : Dusart56) : PrimeEstimates
```

在 Lean v4.35.0、Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` 上，`lake build LegendreP2.Skeleton.Main` 成功完成（9066 项）。已有依赖缓存时，Lake 记录主模块编译用时 21 秒。再次运行同一命令，墙钟用时 8.23 秒，退出码为 0。新增模块只有 `sorry` 警告，另有原 `Statement.lean` 的模块格式提示。五个入口的公理清单均为 `[propext, sorryAx, Classical.choice, Quot.sound]`。[构建日志](build.log) · [原始公理清单](AXIOMS.txt)

从任务目录运行以下命令即可复查构建和公理清单。

```powershell
$env:Path = "$env:USERPROFILE\.elan\bin;$env:Path"
Set-Location lean
lake build LegendreP2.Skeleton.Main
@'
import LegendreP2.Skeleton.Main
#print axioms LegendreInputs.derive
#print axioms LegendreP2.Skeleton.prefixWitness
#print axioms LegendreP2.Skeleton.s9
#print axioms LegendreP2.Skeleton.upperRay
#print axioms LegendreP2.Skeleton.main
'@ | lake env lean --stdin
```

中高段的有理抄表可用下列命令复现。脚本以 Fraction 向外舍入。S9 前 31 行也分别保存了根、标记、坏平方和外扣列。每个数学叶子上方给出来源、前件、规模和难度。[80 行转录器](extract_bands.py) · [S9 原始账](../V8_review_S9/slab_prices.tsv)

```powershell
& 'D:\UGit\AI4S\.venv\Scripts\python.exe' -X utf8 -B .\extract_bands.py
```

另以 Fraction 从 Lean 字面量读回 118 行，与 L0 登记的原闭段逐个匹配。向外舍入后，S9、S8、S7、S5 表内最小有理差依次为 175457/25000000、60169/50000000、6007/100000000、6121/50000000。F2 的千万定理另行从其编译产物检查了类型与公理。将 S9 最后三个 small 段的坏平方费换为标准费用后，前一段失败，后两段仍严格为正。两次重算命令如下。[行清单校验](verify_design.py) · [换费输出](check_s9_standard_square.log) · [F2 实际接口](F2_INTERFACE.txt)

```powershell
& 'D:\UGit\AI4S\.venv\Scripts\python.exe' -X utf8 -B .\verify_design.py
& 'D:\UGit\AI4S\.venv\Scripts\python.exe' -X utf8 -B .\check_s9_standard_square.py
```

全连续标签试验的固定常数可以独立重算。128 位 Arb 输出为 [1.1229908048561263545416815606437583252 ± 5.04·10⁻³⁸]，与 1.123 的严格差超过 9.19514387·10⁻⁶。若新树按同一 log Y 计筛比，则新旧筛比之比是 2exp(−γ)F(Z)/1.123，可用已有筛积接口给整格下界。[推导及重算条件](FORMAL_PROOF_PLAN.md)

```python
from flint import arb, ctx
ctx.prec = 128
T = arb(2278383)
z = 2 * (-arb.const_euler()).exp() * (1/(5*T.log()**3) + 1/(2*(T-1))).exp()
assert z < arb(1123)/1000
```

## 3. 证据等级

|等级|范围|
|---|---|
|严格|Dusart 的陈述与原刊第 243 页逐项核对。Lean 的类型、已写装配、F2 接口和实际执行的有理有限检查限于各自输出。128 位区间只认证一个固定常数。112 位换费试验认证在给定 V8 分栏上下界下的三次替换结果。|
|书面证明未复核|从 Dusart 推出所需素数估计的完整数学证明、筛树积分、显式常数及账本依据，按所列原稿和 V5–V9 审阅整理。原论文及原审阅不作为额外 Lean 公理。|
|浮点|接缝吞吐量推算、机器运行的墙钟秒数。未用作判定正号的证据。|
|未核实|全部占位叶子的无占位实现、逐个内格在 Lean 的回放、新全连续标签行的余量，以及全定理的无占位跨内核验证。|

## 4. 未完成与风险

* 原始 `#print axioms` 中的 `sorryAx` 来自设计任务允许保留的叶子。替换完这些叶子之后，才能按项目正式证明的公理清单验收。
* 公共规范冻结了 Statement.lean 和 lakefile.toml。原 Statement.lean 直接 import Mathlib 而没有 Lean 4.35 的 module 头，因此标准 Lake 命令还会重放该文件的一条模块格式提示。它出自既有文件，本次未改公共陈述或 Lake 配置。
* 高风险接口集中在真实素数两侧极限、标签测度的混合截止/终点、64 层收缩尾、受限 Gram 的方向、原支撑常频与整格有符号振荡。逐格收据的有理预算、半开覆盖和全局净正号可以独立核算；其与真实窗的联系仍须每个局部估计给证。估计行数为人工规划，具体导出字段和分片方式可随首次紧格重放调整。
* 两个通用域问题已在源码修正。Fourier 空轴若允许负的盒上端，平滑费用可成为负数，现在每轴都要求下端不超过上端。Abel 的单结点检查若只对右端作上界，在右端为负时，Lean 的实对数仍可取正值，现在要求 0<lo<hi。后续移植要保留这些条件。[Fourier 盒](lean/LegendreP2/Skeleton/Oscillation.lean) · [结点检查](lean/LegendreP2/Skeleton/BandsTasks.lean)
* 新全连续标签路线与 32/35 接缝均未作为本次主定理前提。多个并行任务各在自己的工程编译。合并时要将其定理适配到本索引的域、计价单位、窗权和实际支撑。[索引与依赖](SKELETON_INDEX.md)
