# G11　Rosser 递推表、标签支撑与光滑模数计数

## 1. 结论

R4、R25、F3 的名字、参数和结论与冻结骨架逐字一致，三条证明均通过 Lean 4.35.0 编译。
R4 保留骨架原有的 `h64`。另证整个 $1\le K\le1.00027$ 可统一取 $N=12391163/10^{15}$，并给出同一筛端上的完整表价。
R25 给出严格支撑界 $0.10331Y$。F3 允许任意实数筛端 $z$ 和任意实数 $y\ge1$。
三条定理均无新增假设，已通过 Lean 和独立内核 Nanoda 交叉验证。证明未使用 Dusart56、RH 或 GRH。

## 2. 依据

以下定理位于 `LegendreP2.Proofs.G11`，引用原骨架定义。`verify.py` 对比每个定理从 `theorem` 到证明体前的原文，并用 `example : type_of% LegendreP2.Skeleton.<name> := ...` 检查实际类型。

### R4　[envelope_tail](lean/LegendreP2/Proofs/G11/EnvelopeTail.lean)

```lean
theorem envelope_tail (side : TreeSide) (K s N : ℝ) (j : ℕ)
    (hK : 1 ≤ K ∧ K ≤ 1.00027) (hs : (if side = .lower then 2 else 1 : ℝ) ≤ s) (hN : 0 ≤ N)
    (h64 : ∀ u : ℝ, 2 ≤ u → lossLayer K 64 u ≤ N * rosserH u) :
    layerSum side K s j ≤ layerSum side K s 64 +
      N * rosserH s * (if side = .lower then (0.99:ℝ)^2 else 0.99)/(1-0.99^2)
```

奇层的定义域从 1 起，偶层从 2 起。先证明各层在相应域上非负，因此可将任意截点延至完整的一对奇偶层。令 $H(s)=\int_s^\infty h(y-1)\,dy$。在 $y>5$ 上用 $3e^{1-y}/4$ 盖住被积函数，得到 $H(3)\le(39/40)e^{-2}$。在 $[2,3]$ 与 $[3,\infty)$ 分别估计后有 $H(s)\le(79/80)s h(s)$，另有 $h(s-1)\le4h(s)$。直接分支的系数至多 $4(K-1)+79K/80<0.99$。在奇层短区间 $1\le s<3$，使用第 3 列并乘 $3K/s$，由 $s h(s)\ge e^{-2}$ 得到系数至多 $3K(K-1)+39K^2/40<0.99$。从第 64 层归纳并按两层一组求和，下树从 $0.99^2$ 起，上树从 $0.99$ 起。

原参数为 `hK`、`hs`、`hN`、`h64`。单步收缩证明见 [Contraction.lean](lean/LegendreP2/Proofs/G11/Contraction.lean)。

### R25　[tag_support](lean/LegendreP2/Proofs/G11/TagSupport.lean)

```lean
theorem tag_support (side : TreeSide) (z Y : ℝ) (S : Finset ℕ) (t : ℕ → ℝ)
    (hY : 100 ≤ Y) (hz : side = .lower → z ≤ Real.sqrt Y) (hS : S ⊆ oddPrimes z)
    (ht : ∀ p ∈ S, Real.log p ≤ t p)
    (hsmall : ∀ p ∈ S, p ≤ 7 → (1.12288:ℝ)/oddEuler p ≤ t p)
    (hk : kept side t Y S) : (∏ p ∈ S, (p : ℝ)) < 0.10331 * Y
```

空积为 1。若最小素数为受检位置，直接用该位置的严格前缀条件。否则检验它的前驱。没有前驱时是下树单素数，用 $p<z\le\sqrt Y$ 和 $Y\ge100$。小素数分案使用 $V_o(3)=1$、$V_o(5)=2/3$、$V_o(7)=8/15$。六个界为 $3e^{-3c}$、$1/25$、$15e^{-9c/2}$、$35e^{-45c/8}$、$1/11$、$1/10$，其中 $c=1.12288$。闭指数比较使用项目区间库的内核证明。原参数为 `hY`、`hz`、`hS`、`ht`、`hsmall`、`hk`。

### F3　[smooth_support_count](lean/LegendreP2/Proofs/G11/SmoothSupportCount.lean)

```lean
theorem smooth_support_count (z y : ℝ) (hy : 1 ≤ y) :
    roughModuliCount z y * Real.log y ≤
      (∑ p ∈ oddPrimes z, Real.log p * roughModuliCount z (y/p)) +
        ∫ t in (1:ℝ)..y, roughModuliCount z t / t
```

平方自由性给出 $\log d=\sum_{p\mid d}\log p$。固定素数，以 $d\mapsto d/p$ 将被计倍数单射到 $y/p$ 处的支撑。对计数权使用 Abel 分部求和，$\log$ 的导数 $1/t$ 给出积分项。自然数上取整保留了严格端点 $p<z$。例如 $z=3$ 时只数 1，两侧均为 $\log y$。在 $z=4,y=9$ 时只数 1、3，右侧比左侧多 $\log 3$。原参数只有 `hy`。


### 前 64 层的实际筛端与余尾

写 $g=2048$、$S=2^{180}$、$K=a/b$。首层在 $g\le j<3g$ 取 $\lceil S(3ag-bj)/(bj)\rceil$，其余列为零。设上一行的整数高度为 $A(k)$、从 $k$ 到支撑末端的后缀和为 $T(k)$。直接分支取

$$
A_{\rm new}(j)=\left\lceil\frac{(a-b)j\,A(j-g)+aT(j-g)}{bj}\right\rceil.
$$

奇层短段用本行已取整的 $A_{\rm new}(3g)$，再对 $3ag A_{\rm new}(3g)/(bj)$ 向上取整。查询列是 $\lfloor gs\rfloor$。在 $s=3$ 正好取直接分支，每层从 $s=n+2$ 起为零。因此 $s>16$ 也能用原筛端查询，是否降低实际筛水平由调用方决定。Lean 通过半开格矩形的积分、逐层归纳和有理数嵌入证明规范表的上界。可直接查询两侧奇偶和。[GridCertificate.lean](lean/LegendreP2/Proofs/G11/GridCertificate.lean) · [GridQuery.lean](lean/LegendreP2/Proofs/G11/GridQuery.lean)

下表中的 $N$ 是 $\sup_{u\ge2} B_{64}(u)/h(u)$ 的上界。两张原表逐格复算，并由独立方向的整数扫描核验每次除法的上下界 $(A-1)d<n\le Ad$。另查每行递减、右端为零，以及两组第 64 层整数采样与 Lean 字面量一致。每个单位段用左端的整数高度和右端的 $h$ 界住范数，两个最大上包都出现在 $[3,4)$。[rosser_table.py](rosser_table.py) · [重放原始输出](table-check.log) · [GridNorm.lean](lean/LegendreP2/Proofs/G11/GridNorm.lean)

| $K$ | 有效列合计（含各行右端零） | 第 64 层原表所得 $N$ |
|---|---:|---:|
| $1$ | 4,325,440 | $12391163/10^{15}$ |
| $100027/100000$ | 4,325,440 | $13518125/10^{15}$ |

`one_norm64` 和 `mixed_norm64` 分别核验 64 项明确整数的指数比较，输入参数是各单位区间的上包 `UnitBounds64`。独立的小表证明给出整个 $1\le K\le 1.00027$ 上统一的 $N=12391163/10^{15}$。它用格宽 $1/64$、整数分母 $2^{320}$、五张高度行及相应后缀和。前 3 行显式更新。第 4 层进入固定偶行，此后偶行到奇行系数为 1，奇行到偶行为 $267/500$。到第 64 层恰乘 $(267/500)^{30}$。格点 $j$ 的最后比较取 $m=\lfloor j/8\rfloor+1$，以 $m/8$ 上包该格右端，使用已证 $e^{1/8}<2833/2500$。大于等于 66 的实数由支撑引理覆盖。[整数见证生成器](compact_data.py) · [有限比较](lean/LegendreP2/Proofs/G11/CompactData.lean) · [单步整数检查的语义](lean/LegendreP2/Proofs/G11/CompactBridge.lean) · [末行范数换算](lean/LegendreP2/Proofs/G11/CompactNorm.lean)

`lossLayer64_bound` 不要求外传 `h64`。`envelope_table_bound` 在同一个实数 $s$ 上装配原 $1/2048$ 表的前 64 层和与已付的奇偶余尾。完整附加接口如下。[Layer64.lean](lean/LegendreP2/Proofs/G11/Layer64.lean)

```lean
theorem one_norm64 (hcell : UnitBounds64 1 oneSamples64.get) :
    ∀ u : ℝ, 2 ≤ u → lossLayer 1 64 u ≤ (12391163/10^15) * rosserH u

theorem mixed_norm64 (hcell : UnitBounds64 (100027/100000) mixedSamples64.get) :
    ∀ u : ℝ, 2 ≤ u → lossLayer (100027/100000) 64 u ≤ (13518125/10^15) * rosserH u
```

```lean
theorem layerSum_le_rounded (side : TreeSide) (K : ℚ) (s : ℝ) (g scale depth : ℕ)
    (hg : 0 < g) (hscale : 0 < scale) (hK : 1 ≤ K)
    (hs : (if side = .lower then 2 else 1 : ℝ) ≤ s) :
    layerSum side (K : ℝ) s depth ≤
      (roundedLayerSum side g scale K ⌊(g : ℝ)*s⌋₊ depth : ℝ)
```

```lean
theorem lossLayer64_bound (K : ℝ) (hK : 1 ≤ K ∧ K ≤ 1.00027) :
    ∀ u : ℝ, 2 ≤ u → lossLayer K 64 u ≤ (12391163/10^15) * rosserH u

theorem envelope_table_bound (side : TreeSide) (K : ℚ) (s : ℝ) (j : ℕ)
    (hK : 1 ≤ K ∧ K ≤ 100027/100000)
    (hs : (if side = .lower then 2 else 1 : ℝ) ≤ s) :
    layerSum side (K : ℝ) s j ≤
      (roundedLayerSum side 2048 (2^180) K ⌊(2048:ℝ)*s⌋₊ 64 : ℝ) +
        (12391163/10^15) * rosserH s *
          (if side = .lower then (0.99:ℝ)^2 else 0.99)/(1-0.99^2)
```

### 环境与复现

Lean 固定为 v4.35.0，Mathlib 为 `56a005855ea17e0b0958f73ec801ae140b0a1679`。从本任务目录运行以下 PowerShell 命令。构建驱动依次执行 `lake build LegendreP2.Proofs.G11.<模块>`，公理检查和独立内核均限单线程。

```powershell
$py = 'D:\UGit\AI4S\.venv\Scripts\python.exe'
& $py -B -X utf8 build.py
& $py -B -X utf8 rosser_table.py --reference 1 2 6143/2048 3 16 17 66 67
& $py -B -X utf8 verify.py
```

紧凑证书保存在交付目录，普通构建直接读取整数见证。需要重生成时，先运行 `& $py -B -X utf8 compact_data.py` 再构建。见证搜索中的浮点迭代只用于产生候选。接受条件全部是自然数不等式，并分成 132 块在 Lean 内核中检查。原 $1/2048$ 表另对照了 S9 的 32,769 个下筛价格列，以及 S5 的 65,538 个奇偶价格列，逐个相等，还核对了原脚本所给尾项的方向。[S9 原实现](../S9_below_130/tag9.py) · [S5 原实现](../S5_greaves_end_to_end/main_s5.py) · [本次结果](table-check.log)

三条目标的成功构建耗时如下。Lake 模块时间来自各自的原始日志，墙钟时间含 Lake 启动及依赖检查。完整整数证书 `CompactData` 在 96 格预检后检查了全部 4,224 格，正式模块耗时 179 秒。最终装配 `Layer64` 耗时 29 秒。[编译时间记录](build-times.json)

| 引理 | 模块 | Lake 模块时间 | 命令墙钟时间 |
|---|---|---:|---:|
| R4 | [EnvelopeTail](build-EnvelopeTail.log) | 34 秒 | 56.17 秒 |
| R25 | [TagSupport](build-TagSupport.log) | 35 秒 | 58.57 秒 |
| F3 | [SmoothSupportCount](build-SmoothSupportCount.log) | 33 秒 | 58.52 秒 |

`verify.py` 在导出后逐一寻找定理声明，核实导出包含所选根，再把同一闭包交给 Nanoda。配置仅允许 `propext`、`Classical.choice`、`Quot.sound`，遇其他公理即报错。三个骨架定理的联合闭包为 274,477,215 字节，Nanoda 耗时 35.86 秒。另五个网格及范数接口的联合闭包为 275,577,529 字节，耗时 97.84 秒。两次复核均以 0 退出。[公理原始输出](AXIOMS.txt) · [闭包 SHA-256 及复核结果](kernel-checks.json)

## 3. 证据等级

| 对象 | 等级 | 核验范围 |
|---|---|---|
| R4、R25、F3 | 严格 | 声明逐字比对、Lean 类型和公理检查、Nanoda 重放三条证明的完整依赖闭包。三条均无 `sorryAx`。 |
| 有理表查询、两组原表采样的范数换算、统一第 64 层上界、含余尾的最终表价 | 严格 | 五个附加根均通过 Lean 和 Nanoda。紧凑证书已消去实际使用统一范数时的所有表格假设。 |
| 两张原始定点表重放及与 S5/S9 留存价格列的比对 | 严格（整数计算） | 逐行检查向上取整和边界，逐列比对原脚本的整数分子。原表范数的指数上包使用有证明的有理 Taylor 余项。 |
| 紧凑母行的候选搜索 | 浮点 | NumPy 选择见证。写入 Lean 的整数见证经过独立的全格核验，两个内核均不调用 Python 或 NumPy。 |

## 4. 未完成与风险

三条分派引理及两种指定 $K$ 所需的实际 `h64` 均已完成。R4 中任意 $N$ 的一般接口继续保留其原有假设。使用 `lossLayer64_bound` 或 `envelope_table_bound` 即可取上文的显式常数。

原 S5/S9 冻结价格列与重放结果的逐列相等在 Python 中核验。Lean 的查询定理直接针对规范有理表。本组没有为下游每一个账本参数另建价格字面量定理。骨架文件按派工约定保持原样，整合时可按相同类型替换三个叶子。
