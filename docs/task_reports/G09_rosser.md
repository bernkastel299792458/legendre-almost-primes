# G09 · 固定标签 Rosser 树

## 1. 结论

- R1a `rosser_pointwise` 证明下树不超过互素指示函数，且互素指示函数不超过上树，涵盖空筛集和 $m=0$。
- R1b `first_failure` 把密度主项写成 Euler 积与首败质量的有符号和。上树加首败质量，下树减首败质量。
- 两条定理的名字、参数和结论均与骨架逐字一致。唯一的原有前件是 `hp : ∀ p ∈ P, p.Prime`，新增假设参数为零。均无需 RH、GRH 或 Dusart56。
- Lean 默认内核与独立内核 con-ron 均接受两条定理的同一证明闭包，两条定理的公理清单都不含 `sorryAx`。

## 2. 依据

**共用的前缀检验。** 对每个 $p∈S$，骨架与 F7 都以 $S$ 中严格大于 $p$ 的元素为前驱，以前驱个数加一为降序位次。`Nat.even_iff`、`Nat.odd_iff` 将骨架的奇偶条件换为 F7 的模二条件。两者对同一标签和、同一个 `Real.log Y` 使用严格小于，故支撑和截断权逐项相等。这对任意实标签和实数 $Y$ 都成立。[共用桥接](lean/LegendreP2/Proofs/G09/Bridge.lean) · [手稿 §4.1](../P2_manuscript_v2/MANUSCRIPT_v2.md) · [混合标签审计 §1](../R1_review_repair/audit_hybrid.md)

**R1a。** 筛素数互异，其子集乘积遍历筛积的全部约数。用 F7 的 `sum_divisors_eq_powerset` 改写求和，再用 `rosserWeight_prod` 改写权。约数整除 $m$ 的筛选条件保持逐项相同。`pointwise_sieve` 的中项是最大公因数等于一的指示函数，与骨架的 `treeIndicator` 一致。[R1a 证明](lean/LegendreP2/Proofs/G09/Pointwise.lean) · [F7 点态界](lean/LegendreP2/Rosser/Sieve.lean)

**R1b。** 将 F7 关于密度的有限恒等式专门化到 $g(p)=1/p$。非空子集 $S$ 首败，当且仅当它自身失败而删去最小素数 $q=\min S$ 后的父节点通过。`boundaryMass_eq_min` 把尾积写成所有严格小于 $q$ 的筛素数的 Euler 积。再将 $S$ 上倒数的积改写为除以 $S$ 上元素的积，得到骨架的边界质量。空集没有末位，对边界贡献零。这个密度恒等式本身无需用到 `hp`，公开签名按骨架保留该参数。[R1b 证明](lean/LegendreP2/Proofs/G09/FirstFailure.lean) · [F7 首败恒等式](lean/LegendreP2/Rosser/Boundary.lean)

**端点和符号抽查。** 取 $P=\{2,3\}$，令 $t≡0$、$Y=1$。每个受检位都在等号处失败。上树的首败子集为 `{2}`、`{3}`，质量分别为 $1/2$、$(1-1/2)/3=1/6$。下树的首败子集为 `{2,3}`，质量为 $1/6$。完整 Euler 积为 $1/3$，所以上树主项为 $1$，下树主项为 $1/6$。取 $m=6$ 或 $m=0$ 时点态界为 $-1≤0≤1$。取 $P=∅$ 时两树和互素指示函数均为一，两侧首败质量均为零。

**完整 Lean 陈述。** 以下均位于 `namespace LegendreP2.Proofs.G09`，筛树、密度与指示函数来自 `LegendreP2.Skeleton`。

```lean
theorem rosser_pointwise (P : Finset ℕ) (t : ℕ → ℝ) (Y : ℝ) (m : ℕ)
    (hp : ∀ p ∈ P, p.Prime) :
    fixedLower P t Y m ≤ treeIndicator P m ∧
      treeIndicator P m ≤ treeAt .upper P t Y m

theorem first_failure (side : TreeSide) (P : Finset ℕ) (t : ℕ → ℝ) (Y : ℝ)
    (hp : ∀ p ∈ P, p.Prime) :
    densityMain side P t Y = (∏ p ∈ P, (1-1/(p : ℝ))) +
      (if side = .upper then 1 else -1) * boundaryMass side P t Y
```

**复验。** 在 G09 任务目录运行下列命令。脚本比较定理签名原文、编译 G09 模块、采集两条 `#print axioms` 的原始输出，并校验导出闭包内的两条目标定理记录。两个内核都读取同一个导出文件。[复验脚本](verify_g09.py) · [类型与公理检查](lean/LegendreP2/Proofs/G09/Verification.lean)

```powershell
$env:LEAN_NUM_THREADS = '1'
& 'D:\UGit\AI4S\.venv\Scripts\python.exe' -B -X utf8 verify_g09.py
```

使用 Lean 4.35.0 和工程锁定的 Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`。下列四次构建在 `lean` 目录依次运行，复用已编译依赖；时间为每条命令的墙钟耗时。[逐命令日志](verification.log)

| 构建命令 | 耗时 | 结果 |
| --- | ---: | --- |
| `lake build LegendreP2.Proofs.G09.Bridge` | 22.02 秒 | 通过，复用上次构建 |
| `lake build LegendreP2.Proofs.G09.Pointwise` | 55.13 秒 | 通过 |
| `lake build LegendreP2.Proofs.G09.FirstFailure` | 61.94 秒 | 通过 |
| `lake build LegendreP2.Proofs.G09.Verification` | 83.84 秒 | 两个 `type_of%` 签名检查通过 |

`lake env lean -j1 LegendreP2/Proofs/G09/Verification.lean` 用时 38.78 秒。两条定理各自的 `#print axioms` 均为 `[propext, Classical.choice, Quot.sound]`，无 `sorryAx`。[原始输出](AXIOMS.txt)

`leanexport` 在 30.37 秒内导出两条定理及依赖，脚本核实两条目标均有 theorem 记录。导出文件共 76,673,295 字节，SHA-256 为 `d1e5a71695deb2c707ca28a723c03bcc99a82e66bfd65f4a139db75b9c7f2338`。两个内核对同一导出文件的退出码均为 0。[验证日志](verification.log)

| 内核命令（在 `lean` 目录运行） | 耗时 | 原始输出 |
| --- | ---: | --- |
| `lake env leanchecker --from-export .lake/build/g09-proofs.ndjson` | 14.61 秒 | `Lean default kernel accepts the solution` |
| `lake env con-ron --verified .lake/build/g09-proofs.ndjson` | 6.19 秒 | `con-ron: accepted 17218 declarations (--verified)` |

## 3. 证据等级

| 引理 | 证据等级 | 已验证的陈述范围 |
| --- | --- | --- |
| R1a | 严格（Lean） | 任意有限素数集、实标签与实数 $Y$，对每个自然数 $m$ 的双侧点态界 |
| R1b | 严格（Lean） | 同一参数域的密度恒等式，首败尾积严格取小于末素数的筛素数 |

## 4. 未完成与风险

G09 两条引理均已完成，原陈述可直接用于下游。整编时，R6 可将 `LegendreP2.Proofs.G09.rosser_pointwise` 和 `LegendreP2.Proofs.G09.first_failure` 分别填入 `RosserAPI.pointwise` 和 `RosserAPI.failure`。共享骨架仍含原占位，构建日志会回放其警告。R1b 的未使用参数提示对应原签名中的 `hp`。[骨架接口](lean/LegendreP2/Skeleton/SieveRosser.lean)

V10 指出的后续缺口在固定标签之后。R23 处理标签平均，R4 的尾界还需实际采用的两种 $K$ 各自的第 64 层范数界及层表正确性。两项均未作为 G09 的假设。[V10 审阅 §2「整体缺口」](../V10_review_skeleton/REPORT.md)
