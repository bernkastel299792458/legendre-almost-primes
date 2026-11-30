# G08　混合势的奇素标签纪录与内部端点比值

## 1　结论

- P4a `hybrid_record` 无条件证明了 `1.12288 ≤ hybridC`，以及每个奇素数 `p < 463181` 的标签下端均不小于 `log p`。[P4a.lean](lean/LegendreP2/Proofs/G08/P4a.lean)
- P4b `hybrid_ratio` 仅以原有的 `dim : LegendreInputs.dimension 463181 (100027/100000)` 为假设。对任意实数 `top` 和任意 `0 < u ≤ v ≤ top`，混合势满足 `0 < W v` 及 `W u ≤ (100027/100000) * (v/u) * W v`。[P4b.lean](lean/LegendreP2/Proofs/G08/P4b.lean)
- 两个定理均在 `LegendreP2.Proofs.G08` 命名空间，声明逐字沿用骨架。两条证明均未调用 RH 或 GRH。[骨架原文](lean/LegendreP2/Skeleton/SieveRosser.lean)
- 两条定理的传递闭包均通过 Lean、con-ron 和 nanoda 检查，公理仅有 `propext`、`Classical.choice`、`Quot.sound`。[公理输出](AXIOMS.txt) · [多内核日志](cross_g08.log)

## 2　依据

### 完整声明与前件

以下是两个文件在 `namespace LegendreP2.Proofs.G08` 下的声明，均打开了骨架命名空间。P4a 无参数。P4b 的 `dim` 是唯一的命题参数，`top` 是任意实数变量。逐字比较从 `theorem` 到证明体之前的文本，并以两个 `example : type_of% …` 对照原声明。[类型核对](lean/LegendreP2/Proofs/G08/Audit.lean)

```lean
theorem hybrid_record :
    (1.12288:ℝ) ≤ hybridC ∧
      ∀ p : ℕ, p ∈ oddPrimes 463181 → Real.log p ≤ hybridC / oddEuler p

theorem hybrid_ratio (dim : LegendreInputs.dimension 463181 (100027/100000))
    (top : ℝ) : PositiveRatio (tagPotential hybridC 463181) (100027/100000) top
```

记 $B=463181$、$K=100027/100000$、$V_o(x)=\prod_{2<p<x}(1-1/p)$、$c=\log B\,V_o(B)$。积遍历奇素数。桥接引理对任意实数 $x$ 识别骨架与 F8 的严格素数集，从中删去 2 得到相同的奇素数积，并逐因子证明 $V_o(x)>0$。当 $x>2$ 时有 $V_o(x)=2V(x)$，其中 $V$ 是包括 2 的严格素数积。[EulerBridge.lean](lean/LegendreP2/Proofs/G08/EulerBridge.lean)

**P4a 的截点。** F8 的 `through_463180.prodlo` 给出 $2^{50}V(B)\ge48454162715839$。这是因为 `Valid.prodlo` 的截点是行号加一，故乘积恰好排除 $B$。`logOK_sound` 对 $B$ 本身给出 $10^7\log B\ge130458729$。相乘并乘 2 得到的有理下界超过 $1.12288$，差为 $16045690315923031/5629499534213120000000$。另一合取项直接取已验的 `tag463181`，它证明所有整数 $3\le p<B$ 都有 $(\log p)V_o(p)\le c$。以正数 $V_o(p)$ 相除即得所需不等式。有限表和有向舍入检查由 F8 提供，本引理无需另传 N3、N4 或表的正确性。[扫描不变量](lean/LegendreP2/Primes/DimensionScan.lean) · [截点行](lean/LegendreP2/Primes/DimensionRows05.lean) · [纪录定理](lean/LegendreP2/Primes/DimensionData.lean)

**P4b 的两个端点。** 骨架与 F8 的 `dimension` 具有相同的归一化积。对 $0<t<\log B$，$tW(t)=\min(t,c)$ 非减；当 $\log B\le u\le v$ 时，将维数界用于 $e^u,e^v$；当 $u<\log B\le v$ 时，先用 $uW(u)\le c$，再将维数界用于 $B,e^v$。由于 $W(\log B)=V_o(B)$，跨界只引入一个 $K$。F8 的 `mixed_dimension` 给出的三种情形包括 $u=v$ 以及任一端点恰为 $\log B$。再证 $W(v)>0$ 并除以 $u>0$ 即得骨架的形式。这里直接从 $c$ 的定义得到其正性，无需另传 P4a。[F8 混合势定理](lean/LegendreP2/Primes/Normalization.lean) · [L0b §2](../L0b_minimal_inputs/INPUTS.md) · [R1 §1–2](../R1_review_repair/audit_hybrid.md)

**独立数值复算。** 在任务根目录运行以下命令，200 位二进制精度的 Arb 运算给出 38,683 枚奇素数，前纪录点为 $302831$，$c$ 在 $1.12288287526428490959$ 附近，新旧纪录之差严格大于 $9.89544\times10^{-7}$。逐素数比较先取乘积再加入本素数，复现了严格截点。[本次重放日志](record_replay.log) · [R1 检查脚本](../R1_review_repair/hybrid_tag_record.py)

```powershell
& 'D:\UGit\AI4S\.venv\Scripts\python.exe' -B -X utf8 ..\R1_review_repair\hybrid_tag_record.py
```

### 编译、公理与独立内核

环境为 Lean 4.35.0、Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`，使用工程内已有的依赖缓存。在任务的 `lean` 目录依次执行如下命令。各次 Lake 调用的墙钟耗时包含装载已有依赖。

```powershell
$bin = Join-Path $env:USERPROFILE '.elan\toolchains\leanprover--lean4---v4.35.0\bin'
$env:Path = "$bin;$env:Path"
$env:LEAN_NUM_THREADS = '1'
lake --no-ansi build LegendreP2.Proofs.G08.EulerBridge
lake --no-ansi build LegendreP2.Proofs.G08.P4a
lake --no-ansi build LegendreP2.Proofs.G08.P4b
lake --no-ansi build LegendreP2.Proofs.G08.Audit
lake env lean -j1 LegendreP2\Proofs\G08\Audit.lean
& 'D:\UGit\AI4S\.venv\Scripts\python.exe' -B -X utf8 ..\verify_kernel.py LegendreP2.Proofs.G08.Audit LegendreP2.Proofs.G08.hybrid_record LegendreP2.Proofs.G08.hybrid_ratio --name g08
```

| 模块 | Lake 耗时（秒） | 退出码 |
|---|---:|---:|
| [EulerBridge](build_bridge.log) | 89.184 | 0 |
| [P4a](build_P4a.log) | 60.939 | 0 |
| [P4b](build_P4b.log) | 53.130 | 0 |
| [Audit](build_Audit.log) | 52.742 | 0 |

两条 `#print axioms` 的原始输出均为 `[propext, Classical.choice, Quot.sound]`。构建日志回放的占位警告来自原骨架，G08 两条定理的传递依赖中均无 `sorryAx`。[原始公理输出](AXIOMS.txt) · [类型及公理核对](lean/LegendreP2/Proofs/G08/Audit.lean)

`leanexport` 用时 29.249 秒，导出 158,781,171 字节。脚本在导出流的定理记录中查到两个完整限定名（2/2）。该文件的 SHA-256 为 `0c69a36b7daf3a48ecd524b12f97c0c52f875772c84e38101e53419e338db5b3`。`con-ron --verified --jobs=1` 接受 27,763 个声明，用时 392.194 秒，退出码 0。[导出与覆盖检查](cross_g08.log) · [con-ron 日志](cross_g08_conron.log)

nanoda 首次以单线程运行时主线程栈溢出。改用 F8 的四线程配置后，以同一导出文件和同一份三项公理白名单复核，输出 `Checked 29280 declarations with no errors`，用时 244.755 秒，退出码 0。两个独立检查器顺次运行。[首次日志](cross_g08_nanoda.log) · [重试日志](cross_g08_nanoda_retry.log) · [复核脚本](verify_kernel.py)

## 3　证据等级

- **严格（Lean 及独立内核）。** P4a 的数值下界及对所有所需奇素数的全称不等式、P4b 在原维数假设下的正性和全端点比值，都已通过 Lean 内核和原声明类型检查。同一闭包已获 con-ron 与 nanoda 接受。[构建与公理审计](build_Audit.log) · [交叉验证](cross_g08.log)
- **严格（区间算术）。** R1 的 200 位 Arb 重放给出前纪录点和严格间隔，输出与中断前日志一致。两条 Lean 定理均不依赖这份外部输出。[重放](record_replay.log) · [原日志](record_arb.log)

## 4　未完成与风险

G08 两条陈述均未发现骨架错误，无需修正下游签名。装配 P4b 时须传入 I4 或 `PrimeEstimates.dim` 提供的维数界。V10 审阅所列第 64 层范数属于后续 R4 的前件。[I4 与维数字段](lean/LegendreP2/Skeleton/Inputs.lean) · [V10 审阅](../V10_review_skeleton/REPORT.md)
