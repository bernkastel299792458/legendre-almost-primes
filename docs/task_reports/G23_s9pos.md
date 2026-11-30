# G23 · S9 全标签正栏

## 1　结论

L1、L2 已按骨架原签名无条件证明。L5 已证明从剩余各格的显式前提到原结论的归约。
按冻结的 `grant − cost`，38 行中唯一最紧的是第 19 行 `[46,50]`，余量精确为 `175457/25000000`。
对这行的每个合法整数窗，根栏达到 `24537047/12500000`，标记栏达到 `10583839/100000000`，单位均为原行的 `unitMass n`。整行仅显传 G16 的 F2a、F2b。
前六行的零标记价也已证明。剩余 30 个根栏、24 个标记栏，对应 2,632 和 2,528 个闭区间任务。现有结果不含 RH、GRH 或新增项目外假设。
全组 56 个公开定理均通过 Lean 公理审计和 Nanoda 独立内核重放。

## 2　依据

### 骨架对照和交付签名

L1 使用严格的奇素前乘积，测试素数本身不在积内。F8 的 `DimensionScan.through_90233.past` 已覆盖本域。由 `oddEuler t = 2 * V t`（`2 < t`）得到显式上界
`2 · 6320780443053460006350 / (10^7 · 2^50) < 1123/1000`。因此原签名中的素性前提还可放宽。V10 的独立枚举把真正最大点定位在 `p=19373`。L2 对每个 `0<u≤v≤top` 用 `t·min(1,c/t)=min(t,c)` 的单调性和 `W(v)>0`。对实际正筛顶及任意内部端点均有效。[L1](lean/LegendreP2/Proofs/G23/Domain.lean) · [L2](lean/LegendreP2/Proofs/G23/Ratio.lean) · [V10 有限枚举](../V10_review_skeleton/low_checks.log)

L5 的方法测试恰好选中前 31 行。窗是自然数开平方窗，筛端用半开带 `z ≤ p < Z`。根栏给窗中没有小于 Z 的素因子的整数加权计数，标记栏对真实素因子删去一次后再筛商。分母为 `τ log(n²)`，两栏的梯形及归一化相同。审阅所补的 71 行中段正表和 36,301 个低段外格分别服务其他组。本组用 V8 的 31 行正部四栏。已对照全部行的参数、偏移、舍入方向，并在 Lean 核验每行的 `3 ≤ Z ≤ 65536`、闭段覆盖和两笔 `main − fee` 到骨架报价的不等式。未发现三条陈述需要修正。[S9 §§3–4](../S9_below_130/PROOF.md) · [V8 正部表](../V8_review_S9/slab_prices.tsv) · [V9 适用域审计](../V9_review_S9_second/CERTIFICATE_AUDIT.md) · [V10 整体缺口](../V10_review_skeleton/REPORT.md#整体缺口) · [逐行读回](audit_rows.log)

以下是交付定理的完整陈述，命名空间均为 `LegendreP2.Proofs.G23`，打开 `LegendreP2.Skeleton`。L1、L2 的参数和结论逐字对应原声明。L5 在原参数列之前增加 `residue`、`rootCells`、`markedCells`。其中 `residue` 的类型是 F2a 的原类型，后两项是本组未完成的真实筛证书。填入这三项后，Lean 直接按 `type_of% Skeleton.allTagColumns` 检查。保留了原有的 `pe rs dom ratio smooth`。分发器在格证书已给定后只需执行余项收费和求和，标签及素数估计供生产证书时使用。[总装配](lean/LegendreP2/Proofs/G23/Low.lean) · [三项原类型检查](lean/LegendreP2/Proofs/G23/Audit.lean)

```lean
theorem finiteTagDomain (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) (hu : p ≤ 65536) :
    Real.log p * oddEuler p < (1123/1000 : ℝ)

theorem continuousTagRatio (c top : ℝ) (hc : 0 < c) :
    PositiveRatio (fun t => min 1 (c/t)) 1 top

theorem allTagColumns
    (residue : type_of% residue_mass)
    (rootCells : ∀ i : TagIndex, i ≠ 18 → ∀ j, RootCell i j)
    (markedCells : ∀ i : TagIndex, 6 ≤ i.val → i ≠ 18 → ∀ j, MarkedCell i j)
    (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI)
    (dom : type_of% Skeleton.finiteTagDomain) (ratio : type_of% Skeleton.continuousTagRatio)
    (smooth : type_of% lattice_smooth)
    (s : LowRow) (hs : s ∈ lowRows) (sm : Bool) (x y b : ℚ)
    (hf : s.method = .allTags sm x y b) (n : ℕ) (hn : 1 ≤ n)
    (hc : s.band.Contains (logX n)) :
    s.band.unitMass n * x ≤ weightedTotal n s.band.delta (rootPart (s.band.kernel n)) ∧
    s.band.unitMass n * y ≤ weightedTotal n s.band.delta (markedPart (s.band.kernel n))
```

### 从符号多项式到实际窗

固定 `p,d>0`，余类 `m % (2*(p*d)) = p*d` 等价于 `p*d ∣ m` 且 `m/(p*d)` 为奇数。取 `H=(1−δ)2n`。F2a 给出这条实窗格的质量与 `H/(2pd)` 的确切有符号差，F2b 上盖其绝对值。对有限系数 `λd`，若多项式在窗内逐点下包 `p∣m` 且 `m/p` 过筛的指示，则其真实总质量下界为

```text
H · Σd λd/(2pd) − Σd |λd| · min(1, 2pd/(4δ·2n)).
```

`oddPolynomial_lower` 已证明这一步及其有限换序。可取 `p=1` 计根栏。标记栏只选真实带内的素数和非负下包权，其余项由 `low_weight_nonneg` 支付零下界。`marked_subsum_lower` 保留 `p∣d` 的情形，商中再出现 `p` 时继续筛。[奇格桥](lean/LegendreP2/Proofs/G23/OddLattice.lean) · [标记换序及零树](lean/LegendreP2/Proofs/G23/Marked.lean)

原标签路线可用 `lower_boundary_finite` 将 L1、L2 和 R23 接到 `B=z, c=1123/1000, K=1` 的有限偶层和。`lower_boundary_64` 调用 R4 时显传 `0 ≤ N` 及 `∀ u ≥ 2, lossLayer 1 64 u ≤ N * rosserH u`。主库 G11 的 `lossLayer64_bound` 已给出 `N=12391163/10^15`，其 `envelope_table_bound` 也给出了同一筛比的 1/2048 格价与尾项。G11 对照过 S9 的 32,769 个下筛价格列。整编时可用这些结果，剩余工作是把每个根或标记水平的实际筛比、端点与向外舍入接到所选报价。[本组标签边界](lean/LegendreP2/Proofs/G23/TagBoundary.lean) · [G11 已证层表及范数](../../lean/LegendreP2/Proofs/G11/Layer64.lean) · [G11 表格读回](../G11_rossertable/table-check.log)

### 第 19 行的端到端证明

此行选择了确定性的截断容斥。对任意 `d>0`，令 `M(d,P)` 为窗中 `d∣m` 且 `m/d` 避开 `P` 中所有素数的梯形质量。对新素数 `q` 与 `P` 中各元素互素，内核证明了 `M(d,q::P)=M(d,P)−M(dq,P)`，允许 `q∣d`。空轮取 F2a 的余数 0，再用 F2b 取硬误差 1。对小轮 `A` 做精确容斥，得主密度 `ρ=∏(1−1/q)` 和误差 `2^|A|`。对剩余素数逐个递推，三阶给下界，二阶给上界。`bonBounds` 保证两者都约束同一个窗。轮含素数 2，所以删除偶商时实际扣除了模 `2pd` 的倍数。[商窗质量恒等式与三阶容斥](lean/LegendreP2/Proofs/G23/TightRootSieve.lean) · [余下素数的并集上界](lean/LegendreP2/Proofs/G23/TightRootUnion.lean)

* **几何。** 16 个长度 `1/4` 的闭段覆盖 `[46,50]`，最右端属于末格。每格的指数区间证书给出 `Z≤cellTop`、`n≥cellN`，筛顶整数上盖从 429 到 702。根权取骨架的 `W=(1+10⁻⁸)/(259/500)−1`。[端点证书](lean/LegendreP2/Proofs/G23/TightGeometry.lean)
* **根栏。** 小轮取至 19 的八个素数，剩余筛到本格筛顶的所有素数（严格小于整数上盖）取三阶下界。过筛条件比实际窗要求更强，故计数方向向下。每格以 `cellN` 支付绝对误差，再以 `τ·cellLo` 归一。16 格的最小有理下包向下取八位为 `1.99110769`，超过冻结的 `1.96296376`。Lean 直接比较足以支付冻结价的有理预算。[根栏证明](lean/LegendreP2/Proofs/G23/TightRootRow.lean) · [独立有理读回](audit_rows.py)
* **标记栏。** 小轮为 `{2,3,5,7}`，中层取 11 到 103 的全部素数。先对中层作三阶下筛，再按每个剩余 `103<q<cellTop` 以同一中层的二阶上界扣除商中含 `q` 的质量。各格选用三段真实素数，其权分别至少为 `154/1000,179/1000,204/1000`。候选的每一项都用指数界确认 `z≤p<Z`。`q=p` 的扣除在模 `p²` 上。这给出归一额至少 `0.11150692`，冻结价是 `0.10583839`。Lean 将逐素数商的下界实际加回同一窗。[标记筛预算](lean/LegendreP2/Proofs/G23/TightMarkedSieveData.lean) · [真实带和权](lean/LegendreP2/Proofs/G23/TightMarkedGeometry.lean) · [逐素数与整行](lean/LegendreP2/Proofs/G23/TightMarked.lean) · [有理读回](tight_marked.log)

`tight_columns (residue : type_of% residue_mass) (smooth : type_of% lattice_smooth) : RootColumn 18 ∧ MarkedColumn 18` 是最紧行的交付入口。两个前件严格沿用 G16 的签名。整编时用 G16 的同名已审计定理填入。G23 的文件只依赖本地骨架定义、已证叶子库和显式参数。L5 对行中每个实际窗分别量化。[G16 公理输出](../G16_lattice/AXIOMS.txt)

两种方法通过同一对逐格结论交付。对任意 `j : Fin (cellCount 18)`，`tight_cell_bounds residue smooth j` 给出 `RootCellBound 18 j ∧ MarkedCellBound 18 j`，覆盖 128 个步长为 1/32 的细格。其余行可逐格用 `root_bound_of_certificate`、`marked_bound_of_certificate` 从 V8 分栏证书得到同一结论，也可直接证明该格的实窗下界。`allTagColumns_of_cell_bounds` 使用这些下界完成 L5。最紧行的 Lean 证明使用截断容斥与实际余类质量，其验收常数是骨架要求的两栏净价。[格结论与单格转换](lean/LegendreP2/Proofs/G23/Columns.lean) · [按格装配](lean/LegendreP2/Proofs/G23/Low.lean)

独立有理读回还核对了 V8 将主项、费用分别冻结的四个预算。用 `oddClass` 先筛去偶商，展开奇轮后的单项数比包含 2 的轮减半。以各细分段的下端归一主项、上端和最小窗长归一费用，得到根主项 ≥ 2.00942996、根费用 ≤ 0.01318356、标记主项 ≥ 0.11431236、标记费用 ≤ 0.00243848。对应 V8 四价为 1.978328201380070、0.015364439390268、0.110678882898741、0.004840488687299。这项复算验证了费用分拆的数值裕量。将这组奇轮展开系数构造成第 19 行的 Lean `DivisorPoly`、`MarkPlan` 仍是可选的另一条证明。[有理检查及舍入](audit_rows.py) · [结果末行](audit_rows.log)

### 复现

从任务根目录运行以下命令。脚本将本组模块按导入顺序逐个交给 Lake，环境取 `LEAN_NUM_THREADS=1`。随后以 `lean -j1` 再读审计文件。`Audit.lean` 对三条骨架类型做逐项检查，并打印本组公开定理的传递公理。

```powershell
$pythonG23 = 'D:\UGit\AI4S\.venv\Scripts\python.exe'
& $pythonG23 -B -X utf8 audit_rows.py
& $pythonG23 -B -X utf8 tight_marked.py
& $pythonG23 -B -X utf8 verify.py
& $pythonG23 -B -X utf8 crosscheck.py
```

最终构建目标为 `lake --no-cache build LegendreP2.Proofs.G23.Audit`。本次逐模块增量构建耗时 558.46 秒。另行执行 `lake env lean -j1 LegendreP2/Proofs/G23/Audit.lean` 耗时 26.83 秒。56 个公开定理均与公理输出清单对应，只见 `propext`、`Classical.choice`、`Quot.sound`。上次暂停留下的导出缺少声明。本次从构建完成的 Audit 模块重新导出，读回 56/56 个具名定理记录。[构建日志](build_g23.log) · [计时](verification.log) · [公理原文](AXIOMS.txt) · [导出及 SHA-256](cross_export.log)

Nanoda 对同一份 230,681,429 字节的证明闭包返回 `Checked 40315 declarations with no errors`，退出码为 0。首次单线程运行在 347.494 秒时触及 Windows 主线程栈上限。复核脚本改用工作线程栈，将整个进程固定在一个逻辑核心上，重放耗时 1,026.325 秒。两次日志记载相同的 SHA-256，独立内核的公理白名单与 Lean 审计一致。[初次运行](cross_nanoda.log) · [成功回执](cross_nanoda_pinned.log) · [复核脚本](crosscheck.py)

## 3　证据等级

|等级|对象与范围|
|---|---|
|严格 · Lean 与 Nanoda|L1、L2 无条件。L5 在明列的三个新增参数下与原类型一致。奇格质量桥、逐标记换序、有效行定位、1/32 闭格覆盖、V8 给价到骨架净价的有理不等式均有核内证明。|
|严格 · Lean，显传 F2a/F2b|第 19 行两栏覆盖每个合法整数窗，使用的所有素数覆盖、指数界、阶次费用和最后的归一化已打通。前六行的零标记界无此依赖。|
|严格 · 指定数值|有理读回重建 16 个子段的保守下界。31 行实际筛顶也用 Arb 外包复核。V10 的实窗数字只覆盖其明示的两个整数。|
|书面证明未逐步形式化|其余行原 S9 标签期望、层表、按支撑计数和带符号滑动端点估计。S9、V8、V9 给出的候选是这些待证工作的依据。|
|未核实为无条件 Lean 定理|L5 剩余的 54 个栏。项目其余组和全局主定理不在这次验收范围。|

## 4　未完成与风险

以 `i = r−1 : Fin 31` 编号，`j : Fin (cellCount i)` 从零开始。每个 `Rrr.j` 交付 `RootCellBound i j`，每个 `Mrr.j` 交付 `MarkedCellBound i j`。两者对每个满足 `1 ≤ n`、原行包含 `logX n`、`InCell i j n` 的整数窗给出该栏冻结净价。采用 S9 原方法时，分别交付下方的 `RootCell i j`、`MarkedCell i j` 即可。两种方法可以逐格混用。若已有整行证明，也可将 `RootColumn i`、`MarkedColumn i` 直接交给 `assemble_columns`。[单格与整行精确陈述](lean/LegendreP2/Proofs/G23/Columns.lean) · [格端点及四栏常数](lean/LegendreP2/Proofs/G23/Rows.lean)

每个派工格的实窗验收命题为

```lean
def RootCellBound (i : TagIndex) (j : Fin (cellCount i)) : Prop :=
  let s := tagRow i
  ∀ n : ℕ, 1 ≤ n → s.band.Contains (logX n) → InCell i j n →
    s.band.unitMass n * rootQuote s ≤ weightedTotal n s.band.delta (rootPart (s.band.kernel n))

def MarkedCellBound (i : TagIndex) (j : Fin (cellCount i)) : Prop :=
  let s := tagRow i
  ∀ n : ℕ, 1 ≤ n → s.band.Contains (logX n) → InCell i j n →
    s.band.unitMass n * markedQuote s ≤ weightedTotal n s.band.delta (markedPart (s.band.kernel n))
```

S9 多项式证书的完整 Lean 陈述如下。主项和费用的下标均取 V8 同一行。

```lean
def RootCell (i : TagIndex) (j : Fin (cellCount i)) : Prop :=
  ∀ n : ℕ, 1 ≤ n → (tagRow i).band.Contains (logX n) → InCell i j n →
    ∃ c : DivisorPoly, c.Minorizes n 1 ((tagRow i).band.kernel n).Z ∧
      RootMainOK i n c ∧ RootFeeOK i n c

def MarkedCell (i : TagIndex) (j : Fin (cellCount i)) : Prop :=
  ∀ n : ℕ, 1 ≤ n → (tagRow i).band.Contains (logX n) → InCell i j n →
    ∃ c : MarkPlan, c.Supports n ((tagRow i).band.kernel n) ∧
      MarkedMainOK i n c ∧ MarkedFeeOK i n c
```

|方法子任务|精确陈述位置|每个任务的规模|按 S9 原路线消费的其他组|
|---|---|---|---|
|R-P / M-P，逐点下筛|Columns 的 `DivisorPoly.Minorizes` / `MarkPlan.Supports`|每个根格一份多项式。每个标记格一套实际素数、下包权及逐商多项式|G09 R1a。取标签平均还须证明期望系数保序。标记非负和换序已在本组证明。|
|R-M / M-M，主项|Columns 的 `RootMainOK` / `MarkedMainOK`|根每格一次。标记在下表所列的各个轴格上对移动的严格素数前缀求和|G09 R1b、G10 R23、G11 R4，以及本组 L1/L2 和有限奇素数积。G11 已交付 64 层范数和表的通用界。每个筛比处实际采用的表价、严格素数倒数前缀的台阶和归一化仍需核验。|
|R-F / M-F，余项|Columns 的 `RootFeeOK` / `MarkedFeeOK`|根每格一项绝对收费。标记对入选真实素数累加各模的绝对收费|G11 R25/F3 给出支撑及计数递推。31 行均有 `τ·b·hi ≤ 11`，S9 原支撑算法至多用 22 个宽为 1/2 的有限 `log p` 盒，逐盒累加 `log(p)/p`。须验证上整、积分上包和递推的 `C_i`。这些盒均落在直接枚举域。G03 的解析端点档用于更大的盒。G16 F2a/F2b 在本组接到实窗。|

按行并行时，同一行的根、标记可分派。按方法并行时三项必须对同一份多项式及同一组标记权出具证明。原标记算法用步长 `1/1600` 的共享有理网，裁切到该行 `[a,b]`。表中为裁切后的轴格数。网格列入 `a` 和 `b` 两个结点，实际素数带取 `z ≤ p < Z`。根、标记水平用 `T=1/2−offset/lo`。数值 0 对应水平 1/2，零树另列。每一行的其他组依赖见上表同名前缀，进入 `allTagColumns` 的新增外组参数只有 G16 F2a。

|待派编号|L 闭段|每栏的 L 格数|每个标记 L 格的轴格数|根 / 标记偏移|
|---|---:|---:|---:|---|
|R01|75/4–19|8|—|-1/2 / 零树|
|R02|19–77/4|8|—|-1/2 / 零树|
|R03|77/4–39/2|8|—|-1/4 / 零树|
|R04|39/2–20|16|—|-1/4 / 零树|
|R05|20–21|32|—|-1/4 / 零树|
|R06|21–22|32|—|-1/4 / 零树|
|R07、M07|22–23|32|39|-1/4 / -1/4|
|R08、M08|23–24|32|55|-1/4 / -1/4|
|R09、M09|24–25|32|72|-1/4 / -1/4|
|R10、M10|25–26|32|80|-1/4 / -1/4|
|R11、M11|26–28|64|80|-1/4 / -1/4|
|R12、M12|28–30|64|72|-1/2 / -1/2|
|R13、M13|30–32|64|72|-1/2 / -1/2|
|R14、M14|32–35|96|56|-1/2 / -1/2|
|R15、M15|35–37|64|56|-1/2 / -1/2|
|R16、M16|37–40|96|72|-1/2 / -1/2|
|R17、M17|40–43|96|100|-1/2 / -1/2|
|R18、M18|43–46|96|106|-1/2 / -1/2|
|R20、M20|50–54|128|127|-1/2 / -1/4|
|R21、M21|54–58|128|144|-1/2 / -1/2|
|R22、M22|58–62|128|160|-1/2 / -1/4|
|R23、M23|62–66|128|160|-1/2 / -1/4|
|R24、M24|66–70|128|154|-1/2 / -1/2|
|R25、M25|70–74|128|160|-1/2 / -1/4|
|R26、M26|74–78|128|160|-1/2 / -1/4|
|R27、M27|78–83|160|178|-1/4 / -1/4|
|R28、M28|83–88|160|176|-1/4 / 0|
|R29、M29|88–94|192|172|0 / 0|
|R30、M30|94–100|192|181|-1/4 / -1/4|
|R31、M31|100–105|160|186|-1/4 / -1/4|

合计 5,160 个待证栏格。各原始行的根、标记净价都已核对。要消去 `rootCells` 和 `markedCells`，仍需在上列实际窗中分别证明主项及余项。即便某格的归一化净额为正，仍须保留各项乘上同一正单位的方向。G24 的坏平方、G25 的混合行及外扣收据均保持各自的派工范围。
