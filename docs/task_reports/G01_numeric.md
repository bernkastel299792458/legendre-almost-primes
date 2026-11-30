# G01　有理区间检查器的实数语义

## 1. 结论

- N1 证明任意项数的非负有理 Taylor 部分和都是实指数的下界。
- N2 证明每个通过 `expOK` 的证书都给出包含 `Real.exp q` 的闭区间，包含负有理数输入。
- N3 证明 `checkOp` 的六种操作都保持实数包含关系。加法、取负、乘法和倒数复用 F4 的区间库。
- 三条均无条件完成原陈述，未添加项目引理假设，也未使用 Dusart、RH 或 GRH。
- 三条证明均通过 Lean、nanoda 和 con-ron 核验，无 `sorryAx`。

## 2. 依据

三个定理均在 `LegendreP2.Proofs.G01` 命名空间，`open LegendreP2.Skeleton`。以下列出完整签名。每条都逐字沿用骨架签名，无新增假设参数，无外部数论输入。

**N1** 的唯一条件是原有的 `ht`。将有理数部分和强制转换为实数后，直接应用 Mathlib 的 `Real.sum_le_exp_of_nonneg`。当 `terms = 0` 时部分和为零，当 `t = 0` 且项数为正时部分和为一。[N1.lean](lean/LegendreP2/Proofs/G01/N1.lean)

```lean
theorem expLowerSum_sound (t : ℚ) (terms : ℕ) (ht : 0 ≤ t) :
    (expLowerSum t terms : ℝ) ≤ Real.exp (t : ℝ)
```

**N2** 的原有条件 `h` 给出 `0 < k`、`0 < m`、`|q| ≤ k`。令 `u = |q| / k`，则 `0 ≤ u ≤ 1`。下界来自本组 N1。Mathlib 的 `Real.exp_bound'` 给出余项上界 `u^m · (m+1)/(m! · m)`，由 `m ≥ 1` 可放宽到骨架指定的 `2u^m/m!`。常数项为一，其余项非负，所以部分和严格为正。用 `exp(k·u) = exp(u)^k` 还原；负输入取倒数时交换端点。当 `q = 0` 时返回单点一。F4 的指数实现自行选择分段数并使用对称余量，骨架则将分段数、项数和单侧余量写进证书，本证明直接验证该证书的实际端点。[N2.lean](lean/LegendreP2/Proofs/G01/N2.lean) · [F4 指数算法](lean/LegendreP2/Interval/Exp.lean)

```lean
theorem expBox_sound (q : ℚ) (k m : ℕ) (h : expOK q k m = true) :
    (expBox q k m).Holds (Real.exp q)
```

**N3** 保留原有条件 `hx`、`hy`（两个输入实数属于给定的盒）以及 `hc`（检查通过）。将 `RatBox` 的有理端点原样传给 F4 的 `Interval.Box`，两种成员关系按定义相同。`fits` 允许输出端点向外放宽。六个分支如下。[N3.lean](lean/LegendreP2/Proofs/G01/N3.lean) · [F4 基础运算](lean/LegendreP2/Interval/Basic.lean)

```lean
theorem checkOp_sound (op : CalcOp) (a b out : RatBox) (x y : ℝ)
    (hx : a.Holds x) (hy : b.Holds y) (hc : checkOp op a b out = true) :
    out.Holds (op.eval x y)
```

| 操作 | 从检查条件到实数结论 |
|---|---|
| 加 | 应用 F4 的 `Box.add_sound`。 |
| 负 | 用 F4 的点盒 `[0,0]` 减去输入盒，得到端点 `[-a.hi,-a.lo]`。 |
| 乘 | 按 F4 的符号分支证明其乘积盒包含于骨架的四角极值盒，再应用 `Box.mul_sound`。 |
| 倒数 | 检查要求 `0 < a.lo ∨ a.hi < 0`，恰好可用 `Box.inv_sound`。例如 `[-4,-2]` 得到 `[-1/2,-1/4]`。 |
| 指数 | 在输入的两个端点分别用 N2，加上指数的单调性。 |
| 对数 | 在输出的两个端点用 N2，结合输入包含关系得到 `exp(out.lo) ≤ x ≤ exp(out.hi)`。左界保证 `0 < x`，两侧可用对数与指数的等价不等式。 |

**复核命令。** 从任务目录在 PowerShell 中运行。验证脚本逐字比较三个签名，通过 `#print axioms` 读取每条定理的公理，并以这三条定理为根导出联合闭包。它复用 F4 的导出记录读取函数来核对根名，然后依次运行 nanoda（单线程，遇到白名单以外的公理即失败）和 `con-ron --verified`。[验证脚本](verify_g01.py)

```powershell
Set-Location lean
$env:LEAN_NUM_THREADS = '1'
lake build LegendreP2.Proofs.G01.N1
lake build LegendreP2.Proofs.G01.N2
lake build LegendreP2.Proofs.G01.N3
lake env 'D:\UGit\AI4S\.venv\Scripts\python.exe' -X utf8 -B ..\verify_g01.py
```

Lean v4.35.0，Mathlib 版本 `56a005855ea17e0b0958f73ec801ae140b0a1679`。N1、N2、N3 最终成功的单模块构建分别耗时 80.53、58.91、61.45 秒（墙钟时间，含 Lake 启动及依赖检查），Lake 报告模块本身分别用时 50、33、37 秒。

导出文件共 72,001,782 字节，三个根名全部匹配。导出、nanoda、con-ron 分别用时 18.488、5.077、1.158 秒，退出码均为 0。con-ron 输出 `accepted 15854 declarations (--verified)`。[交叉核验原始记录及闭包 SHA-256](crosscheck.json)

## 3. 证据等级

| 引理 | 等级 | Lean 内核与公理审计 |
|---|---|---|
| N1 | 严格 | 已编译，证明闭包只含 `propext`、`Classical.choice`、`Quot.sound`。 |
| N2 | 严格 | 已编译，公理同 N1，调用本组的 `expLowerSum_sound`。 |
| N3 | 严格 | 已编译，公理同 N1，指数及对数分支调用本组的 `expBox_sound`。 |

导入原骨架时 Lake 回放其中占位声明的警告。三个交付定理的逐条公理输出均无 `sorryAx`。[AXIOMS.txt](AXIOMS.txt)

## 4. 未完成与风险

V10 审阅指出，现有 `main` 的声明依赖闭包可达 N1，尚未引用 N2、N3。按分工，三个证明在独立命名空间交付，由整合者替换骨架占位。N3 的保证限于通过检查的节点及满足输入盒的实数；具体数表仍需各自提供上述前提。[V10 审阅](../V10_review_skeleton/REPORT.md)
