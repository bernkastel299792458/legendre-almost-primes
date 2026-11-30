# G16 格点与相位

## 1. 结论

F2a `residue_mass` 给出了同余类在硬窗和梯形窗中的精确质量，两个端点采用相同的相位偏移 \(-r/d\)。  
F2b `lattice_smooth` 给出了单一正实步长的误差上界 \(\min(1,d/(4\delta h))\)。  
F2c `phase_block` 对任意实系数的整个约数和给出硬窗界 \(K_0\) 及平滑界 \(\min(K_0,2K_1q/(\delta h))\)。  
三条定理均与冻结陈述逐字一致，新增假设为零。Lean 和 Nanoda 均已验过全部三条证明。证明独立于 Dusart56、RH 和 GRH。

## 2. 依据

三条定理位于 `LegendreP2.Proofs.G16`。下列声明均与 [SieveSquare.lean](lean/LegendreP2/Skeleton/SieveSquare.lean) 的对应声明逐字一致。Lean 中的 `windowWeight`、`latticeError`、`phaseEdge`、`phasePrimitive`、`phaseTest` 均直接引用骨架定义。

| 引理 | 骨架自带的假设 | 新增假设参数 |
|---|---|---|
| F2a | `hn`、`hd`、`hr`、`hδ` 规定正整数、剩余类代表元和平移范围 | 无 |
| F2b | `hh`、`hd`、`hδ` 规定正窗长、正步长和正平滑宽度 | 无 |
| F2c | `hM`、`hq`、`hh`、`hd` 规定参数域，`hedges`、`hcrit` 给出两个有限检验界 | 无 |

### F2a　同余类计数与梯形权

```lean
theorem residue_mass (n d r : ℕ) (δ : ℝ) (hn : 0 < n) (hd : 0 < d) (hr : r < d)
    (hδ : 0 ≤ δ ∧ δ ≤ 1/2) :
    weightedTotal n δ (fun m => if m % d = r then 1 else 0) =
      (1-δ)*(2*n)/d + latticeError ((n:ℝ)^2) (2*n) d (-(r:ℝ)/d) δ
```

设 \(x=n^2,\ h=2n\)。对于包含在 \((x,x+h]\) 的平移窗 \((u,v]\)，写 \(m=r+dk\)，则可行的 \(k\) 正好是 \((\lfloor(u-r)/d\rfloor,\lfloor(v-r)/d\rfloor]\) 内的整数。由 \(0\le r<d\) 和 \(u\ge0\)，负 \(k\) 不会漏入计数。把两个地板换成整数部与小数部，得到窗长除以 \(d\) 加有符号残差。A0 的已证 `window_end` 将自然数条件 \(m<(n+1)^2\) 化为 \(m\le x+h\)。[F2a.lean](lean/LegendreP2/Proofs/G16/F2a.lean) · [Core.lean](lean/LegendreP2/Skeleton/Core.lean)

当 \(\delta>0\) 时令 \(B=\delta h,\ A=(1-\delta)h\)。整数 \(m\) 在平移窗 \((x+s,x+s+A]\) 内的条件等价于 \(s\in[m-x-A,m-x)\)。此区间与 \([0,B]\) 的交长除以 \(B\) 正好是 `windowWeight`。对有限和逐项积分就得到声明的两项。硬窗直接用地板差，因此右端为整数时也计入。例如 \(n=2,d=3,r=2,\delta=0\) 的窗口内有 \(5,8\) 两个点，对应 \(4/3+2/3=2\)。当 \(n=d=1,r=0\) 时，\(\delta=0,1/2\) 的质量分别为 \(2,1\)。[S8 梯形权](../S8_close_seam/SMOOTH_PROOF.md)

### F2b　单模残差

```lean
theorem lattice_smooth (x h d θ δ : ℝ) (hh : 0 < h) (hd : 0 < d)
    (hδ : 0 < δ ∧ δ ≤ 1/2) :
    |latticeError x h d θ δ| ≤ min 1 (d/(4*δ*h))
```

记 \(\psi(t)=\{t\}-1/2\)，取连续周期原函数 \(P(t)=(\{t\}^2-\{t\})/2\)。先在单位格的开区间积分，再用整周期积分为零将端点公式推广到任意两实数。整数跳点处的值与这条积分公式兼容。由 \(-1/8\le P\le0\)，步长 \(d\) 的每个端点积分的绝对值至多 \(d/8\)。两端相减再除以 \(B=\delta h\) 得到 \(d/(4\delta h)\)。直接用两锯齿之差绝对值至多 \(1\) 则给出另一界。例如 \(x=\theta=0,\ h=d=1,\ \delta=1/2\) 时，误差等于 \(-1/2\)，达到第二界。[F2b.lean](lean/LegendreP2/Proofs/G16/F2b.lean) · [S8 格点误差](../S8_close_seam/SMOOTH_PROOF.md)

### F2c　周期相位的有限极值检验

```lean
theorem phase_block (M : ℕ) (a : ℕ → ℝ) (K₀ K₁ x h q δ : ℝ)
    (hM : 0 < M) (hq : 0 < q) (hh : 0 < h) (hd : 0 ≤ δ ∧ δ ≤ 1/2)
    (hedges : ∀ i ≤ M, ∀ j ≤ M, ∀ b c : Bool,
      |phaseEdge M a i b - phaseEdge M a j c| ≤ K₀)
    (hcrit : ∀ i ≤ M, ∀ j ≤ M, ∀ b c : Bool,
      |phasePrimitive M a (phaseTest M a i b) -
        phasePrimitive M a (phaseTest M a j c)| ≤ K₁) :
    |∑ d ∈ M.divisors, a d * latticeError x h (q*d) 0 δ| ≤
      if δ = 0 then K₀ else min K₀ (2*K₁*q/(δ*h))
```

对每个 \(d\mid M\)，将相位同时按周期 \(M\) 约化，写成 \(i+s\)，其中 \(0\le i<M\)、\(0\le s<1\)。合并后的锯齿在该格上仿射，其两端分别取 `phaseEdge i false` 和 `phaseEdge (i+1) true`（均省略 \(M,a\)）。后者加回所有 \(d\mid i+1\) 的跳幅，故 `hedges` 控制所有相位对。合并原函数在闭格上等于 \(P(i)+Es+Cs^2/2\)，其中 \(E\) 为左端的右值、\(C=\sum_{d\mid M}a(d)/d\)。最大、最小值均可用两端及截到 \([0,1]\) 的驻点夹住。\(C=0\) 时线性函数的两个端点已经充分。相邻单元共享的右端由 \(i+1\le M\) 的样本覆盖。[F2c.lean](lean/LegendreP2/Proofs/G16/F2c.lean) · [S8 相位分组 §2](../S8_close_seam/PHASE8.md)

硬窗直接代入合并锯齿之差。平滑窗先对有符号有限和积分，再取绝对值。逐点用合并的锯齿振幅得 \(K_0\)，用原函数则两个端点的积分各至多 \(qK_1\)。取 \(M=1,a(1)=1\) 时，整数两侧为 \(1/2,-1/2\)，原函数在半整数取 \(-1/8\)，所以可取 \(K_0=1,K_1=1/8\)。取 \(M=2,a(1)=1,a(2)=-2\) 则 \(C=0\)，两整数端点覆盖线性情形。[PhaseAverage.lean](lean/LegendreP2/Proofs/G16/PhaseAverage.lean)

### 验证与复现

本次复用了重启前的四份证明原稿。以下命令在本任务目录下执行，对锁定的 Lean v4.35.0 和 Mathlib `56a00585…` 验证。脚本先逐字比对声明，再按表中顺序每次构建一个模块。`Audit.lean` 通过 `type_of%` 将三个新证明分别赋给骨架的原类型，随后对新定理运行 `#print axioms`。[复现脚本](verify.py) · [类型与公理检查](lean/LegendreP2/Proofs/G16/Audit.lean)

```powershell
& 'D:\UGit\AI4S\.venv\Scripts\python.exe' -X utf8 verify.py
```

在 `lean` 目录中，单模块命令为 `lake build LegendreP2.Proofs.G16.<模块名>`。下表给出实际编译时间及包含 Lake 准备阶段的命令耗时。[原始验证日志](verification.log)

| 模块 | Lake 报告编译时间 | 命令耗时 |
|---|---:|---:|
| F2a | 29 秒 | 51.09 秒 |
| F2b | 27 秒 | 48.13 秒 |
| PhaseAverage | 27 秒 | 45.10 秒 |
| F2c | 34 秒 | 55.50 秒 |
| Audit | 35 秒 | 60.88 秒 |

三条 `#print axioms` 均精确返回 `[propext, Classical.choice, Quot.sound]`，均不含 `sorryAx`。导入 `Skeleton` 时，Lake 会重放冻结骨架中已有的占位警告。上述公理检查逐条针对 G16 命名空间的证明。[公理原始输出](AXIOMS.txt)

用 `leanexport` 指定三个 G16 定理全名，导出其证明及全部传递依赖，共 259,193,884 字节，耗时 40.60 秒。Nanoda 以单线程和上述三公理白名单重放，耗时 30.11 秒，输出 `Checked 43415 declarations with no errors`，退出码为 0。脚本同时核对了 Nanoda 打印的三个目标名。[验证日志](verification.log) · [Nanoda 打印的声明](lean/.lake/build/g16-replay/theorems.txt)

## 3. 证据等级

| 引理 | 等级 | 已验证的范围 |
|---|---|---|
| F2a | 严格 | 全部允许的剩余类与平滑参数，含硬窗的右闭计数和梯形权恒等式 |
| F2b | 严格 | 任意实起点和相位、正窗长、正实步长及原参数域内的双上界 |
| F2c | 严格 | 任意正整数周期及实系数，在骨架所列有限检验前件下的硬窗与平滑窗振幅界 |

三个等级均依据同一套源码逐字比对、Lean 类型与公理检查、Nanoda 独立内核重放。[复现脚本](verify.py) · [验证日志](verification.log)

## 4. 未完成与风险

G16 三条叶子引理均已完成，可分别填入 `SelbergAPI.residue`、`.smooth`、`.phase`。G23、G25 的 L5/L7 涉及真实同余窗时，可调用 F2a 将窗口质量写成残差，再调用 F2b，并在奇商窗代入实际步长 \(2pd\)。下游使用 F2c 为具体表格计价时，仍需为选定的 \(M,a,K_0,K_1\) 验证 `hedges` 和 `hcrit`。[V10 审阅 §2「整体缺口」](../V10_review_skeleton/REPORT.md)
