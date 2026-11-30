# G14　同一最小公倍数的二次矩与 Möbius 分离

## 1　结论

G4a 按最小公倍数重排带符号的双和，对任意有限支撑和任意实权成立。
G4b 用 Möbius 除数和筛出唯一的最大公因子。分离后的两轴独立，相位参数为 `g*e^2*a*b`。
G4c 对每个右闭二进盒使用该盒权幅的四次方，取八次调和多项式界和小素数修正 Rankin 界的较小者。
三条定理均保留骨架原文与全部原有条件，未添加假设参数。七个模块逐个编译通过，独立 Nanoda 内核重放三条定理的共同证明闭包，44,271 个声明全部通过。

## 2　依据

三个定理位于 `LegendreP2.Proofs.G14`。下列声明沿用 `open Finset LegendreP2.Skeleton` 下的骨架定义。[骨架源码](lean/LegendreP2/Skeleton/SieveSquare.lean)

### G4a　按最小公倍数分组

```lean
theorem lcm_group (S : Finset ℕ) (w F : ℕ → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, w i * w j * F (Nat.lcm i j)) =
    ∑ m ∈ lcmSupport S, lcmCoeff S w m * F m
```

把 `S ×ˢ S` 的每个有序对映到其最小公倍数。对每个值 $m$，权积 $w_iw_j$ 的纤维和恰为 `lcmCoeff S w m`，相位 $F(m)$ 可提出求和。空支撑或包含零时同样适用。定理没有假设参数。[LcmGroup.lean](lean/LegendreP2/Proofs/G14/LcmGroup.lean)

### G4b　按最大公因子分离

```lean
theorem gcd_separate (S : Finset ℕ) (M : ℕ) (hb : S ⊆ Finset.Icc 1 M) (w F : ℕ → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, w i * w j * F (Nat.lcm i j)) =
    ∑ g ∈ Finset.Icc 1 M, ∑ e ∈ Finset.Icc 1 M,
    ∑ a ∈ (Finset.Icc 1 M).filter (fun a => g*e*a ∈ S),
    ∑ b ∈ (Finset.Icc 1 M).filter (fun b => g*e*b ∈ S),
      (ArithmeticFunction.moebius e : ℝ) * w (g*e*a) * w (g*e*b) * F (g*e^2*a*b)
```

固定 $g,e$，用 $i=gea, j=geb$ 分别把两轴改按支撑中的倍数求和。此时 $ge^2ab=(i/g)j$。交换求和后，写 $d=\gcd(i,j)$。若 $g\nmid d$，内和为空。若 $g\mid d$，内和是 $d/g$ 的 Möbius 除数和，仅在 $g=d$ 时等于 1。此时 $(i/g)j=\operatorname{lcm}(i,j)$。`hb` 是骨架给出的支撑域条件，保证所有商为正且至多为 $M$。除数和来自 F6 已证的 `sum_moebius_divisors_real`，无需外加项目假设。[GcdSeparate.lean](lean/LegendreP2/Proofs/G14/GcdSeparate.lean) · [F6 除数和](lean/LegendreP2/Selberg/Quadratic.lean)

### G4c　盒上的二次矩

```lean
theorem lcm_box_L2 (S : Finset ℕ) (hS : divClosed S) (R w : ℝ) (j : ℕ)
    (hR : 1 < R) (hsize : ∀ i ∈ S, (i:ℝ) < R) (hw : 0 ≤ w)
    (hamp : ∀ i ∈ S, R/2^(j+1) < (i:ℝ) → |selbergCoeff S i| ≤ w) :
    let X := R^2 / 2^j
    let y := 2*Real.log R
    let s := 1+8/y
    let poly := ∑ k ∈ Finset.range 9, (Nat.choose 8 k : ℝ)*y^k / k.factorial
    let rankin := Real.exp 8*(1+y/8)^8 * ∏ p ∈ (Finset.range 98).filter Nat.Prime,
      (1+8*(p:ℝ)^(-s)) * (1-(p:ℝ)^(-s))^8
    (∑ m ∈ (lcmSupport S).filter (fun m : ℕ => X/2 < (m:ℝ) ∧ (m:ℝ) ≤ X),
      (lcmCoeff S (selbergCoeff S) m)^2) ≤ X*w^4*min poly rankin
```

令 $m=\operatorname{lcm}(a,b)$。由 $R^2/2^{j+1}<m\le ab$ 及 $a,b<R$，得到 $a,b>R/2^{j+1}$，因此两轴都满足 `hamp`。平方自由的 $m$ 对每个素因子有三种选择，即仅属第一轴、仅属第二轴或同时属两轴。这些标签唯一确定有序对，故纤维大小至多为 $3^{\omega(m)}$，系数平方至多为 $w^4 9^{\omega(m)}$。若 $X<1$，正整数支撑与该盒的交为空。[LcmFiber.lean](lean/LegendreP2/Proofs/G14/LcmFiber.lean) · [BoxCoefficient.lean](lean/LegendreP2/Proofs/G14/BoxCoefficient.lean) · [LcmBox.lean](lean/LegendreP2/Proofs/G14/LcmBox.lean)

在平方自由 $m$ 上，九重约数函数 $d_9(m)=9^{\omega(m)}$。八次迭代正整数上的调和前缀估计，以 Pascal 递推得到 $X\sum_{k=0}^8\binom{8}{k} y^k/k!$。另一界把 $9^{\omega(m)}$ 展开为素因子子集的权和。其乘积 $d\le X\le e^y$ 给出 $d^{s-1}\le e^8$。对 $z=p^{-s}$，有 $0<(1+8z)(1-z)^8\le1$。保留所有 $p\le97$ 的修正因子，以 $\zeta(s)\le1+1/(s-1)=1+y/8$ 控制几何因子的八次幂。两界对于同一个盒同时成立。[Poly.lean](lean/LegendreP2/Proofs/G14/Poly.lean) · [Rankin.lean](lean/LegendreP2/Proofs/G14/Rankin.lean) · [S5 矩的对象与 Euler 积的方向](../S5_greaves_end_to_end/AUDIT_LCM_S5.md)

骨架的条件依次为 `hS`（含 1、正、平方自由且约数封闭）、`hR`、`hsize`（支撑严格小于 $R$）、`hw` 及 `hamp`（盒所需的权幅界）。`hamp` 由调用者按原陈述传入。

### 独立数值回归

`R=17,C=11` 时支撑为 `[1,2,3,5,6,7,10,14,15]`，Gram 和为 $95/24$。有 $\lambda_3=-81/95, \lambda_7=-56/95$。最小公倍数为 21 的有序对恰为 `(3,7)` 与 `(7,3)`，故 $A_{21}=2\lambda_3\lambda_7=9072/9025>1$。这给出了把合并系数一律界为 1 的反例。另以 V10 独立脚本重跑 $2\le R\le30$ 的 174 组参数，用有理数核对两种重排与盒幅，用 160 位 Arb 球算术核对每格两个上界的较小者。[本次原始输出](regression.log) · [V10 有限核查](../V10_review_skeleton/audit_sieve.py) · [V5 原例](../V5_review_greaves/BILINEAR_AUDIT.md)

另取带符号的有理权 $w(d)=(-1)^d(2d+1)/(d+2)$ 和非恒相位 $F(m)=(m^2+3m+2)/5$。G4a 在空支撑、单点零及同时含零与正数的支撑上逐项比较。对 $S=\{0,2,4,9\}$，两式同为 $-369471/220$。G4b 在 $M=0$ 及 $M=4$ 的空支撑上均得零。对含平方因子且非约数闭的 $S=\{4,8,9,12\}$，取 $M=12$，按原签名直接展开四重和，两式同为 $-4517361/550$。[回归脚本](regression.py) · [全部八个边界实例](regression.log)

从任务目录复现上述回归的 PowerShell 命令如下。

```powershell
& 'D:\UGit\AI4S\.venv\Scripts\python.exe' -X utf8 -B regression.py
```

### 编译与公理复核

由 `lean` 目录逐模块编译 `LegendreP2.Proofs.G14.<模块名>`。从任务根目录运行下列命令核对三个声明的原文、三个类型的定义相等性和每条定理的公理依赖，再对三个定理共同导出的闭包运行独立 Nanoda 内核。Nanoda 只用一个线程，遇到白名单外公理即报错。[复核脚本](replay.py)

```powershell
& 'D:\UGit\AI4S\.venv\Scripts\python.exe' -X utf8 -B replay.py
```

工具链为 Lean 4.35.0，Mathlib 提交为 `56a005855ea17e0b0958f73ec801ae140b0a1679`。以下 PowerShell 命令在 `lean` 目录运行，每次编译一个模块。

```powershell
$env:LEAN_NUM_THREADS = '1'
foreach ($name in 'LcmGroup','GcdSeparate','LcmFiber','BoxCoefficient','Poly','Rankin','LcmBox') {
    lake build "LegendreP2.Proofs.G14.$name"
    if ($LASTEXITCODE -ne 0) { throw "Build failed for $name" }
}
```

| 模块 | 成功构建的实测耗时（秒，含 Lake 启动） |
| --- | ---: |
| [LcmGroup](build-LcmGroup.log) | 47.92 |
| [GcdSeparate](build-GcdSeparate.log) | 52.28 |
| [LcmFiber](build-LcmFiber.log) | 58.12 |
| [BoxCoefficient](build-BoxCoefficient.log) | 45.96 |
| [Poly](build-Poly.log) | 62.21 |
| [Rankin](build-Rankin.log) | 54.65 |
| [LcmBox](build-LcmBox.log) | 84.41 |

`LcmBox` 中的三个 `rfl` 检查均通过。三条 `#print axioms` 输出各自只列 `propext`、`Classical.choice`、`Quot.sound`。导入的原骨架会在 Lake 日志中回显占位警告，交付定理的公理闭包均无 `sorryAx`。[构建计时](build-times.log) · [聚合模块输出](build-LcmBox.log)

复核脚本逐字比较三个声明，重新导入聚合模块并运行签名及公理检查，用时 42.13 秒。`leanexport` 只选取三个目标，用时 41.39 秒，共导出 260,391,313 字节，SHA-256 为 `d47258ea3780e5289744b0b2203df5d8280b281bf054ff9ac02ce167600a2669`。Nanoda 单线程复核用时 31.38 秒，输出 `Checked 44271 declarations with no errors`，退出码为 0；三个目标全名均出现在重放结果中。[公理原始输出](AXIOMS.txt) · [重放日志](replay.log) · [Nanoda 配置](lean/.lake/build/g14-replay/nanoda.json)

## 3　证据等级

| 项目 | 等级 | 核查对象 |
| --- | --- | --- |
| G4a `lcm_group` | 严格 | 原签名，无额外假设，Lean 与 Nanoda 均通过 |
| G4b `gcd_separate` | 严格 | 原签名，支撑条件 `hb`，Lean 与 Nanoda 均通过 |
| G4c `lcm_box_L2` | 严格 | 原签名，仅用原有 `hS, hR, hsize, hw, hamp`，Lean 与 Nanoda 均通过 |
| $R=17,C=11$ 回归 | 严格 | 有限支撑的精确有理数等式 |
| G4a、G4b 八个边界实例 | 严格 | 有理数直接展开，含空和、零及非平方自由因子 |
| 174 组参数的回归 | 严格（限所检参数） | 两种有限和、盒幅及 Arb 包含判定 |

## 4　未完成与风险

三条派工引理均已证得原陈述，无需修改骨架或下游接口。

V10 审阅指出，下游 G25/G28 使用的 S7/S8 定价还涉及前 48 盒的精细二次矩及深盒估计。G4c 的签名给出两种通用上界。实际调用精细定价时，还要给出对应参数的更强估计和表值解释。[V10 审阅 §2「整体缺口」](../V10_review_skeleton/REPORT.md) · [S7 联合平方](../S7_close_to_130/JOINT_PROOF.md)
