# F2 · 平方窗口的有限前缀

## 1. 结论

`LegendreP2.Finite.small_range` 证明了每个整数 $1 ≤ n < 11790$ 的开平方窗都有一个按重数计至多含两个素因子的整数。定理没有假设参数。
同范围还证明了 `prime_range`，11,789 个窗口的见证全部是素数，因而 Ω 恰为 1。
双素数链把 Ω ≤ 2 的严格上界扩展到 485,165,196，另保留 100,000、1,000,000 和 10,000,000 三个可单独导入的截点。
最大截点等于 $\lceil e^{20}\rceil$。取 $L=2\log n$，这使有限证明恰好覆盖蓝图 $L=40$ 接缝以下的所有正整数。
M1 的四个本地模块从源码构建用时 27.689 秒，分档构建到最大截点共 170.216 秒。M1 和最大截点的完整证明闭包均通过默认内核、con-ron 和 Nanoda 复核。

## 2. 依据

**最终接口。** 前两条在 [SmallRange.lean](lean/LegendreP2/Finite/SmallRange.lean)。四个扩展截点分别在 [HundredThousand.lean](lean/LegendreP2/Finite/HundredThousand.lean)、[Million.lean](lean/LegendreP2/Finite/Million.lean)、[TenMillion.lean](lean/LegendreP2/Finite/TenMillion.lean) 和 [SeamRange.lean](lean/LegendreP2/Finite/SeamRange.lean)。六条定理都没有假设参数。M1 可单独导入 `LegendreP2.Finite.SmallRange`。

```lean
theorem LegendreP2.Finite.small_range :
    ∀ n : ℕ, 1 ≤ n → n < 11790 →
      ∃ a : ℕ, n ^ 2 < a ∧ a < (n + 1) ^ 2 ∧ ArithmeticFunction.cardFactors a ≤ 2

theorem LegendreP2.Finite.prime_range :
    ∀ n : ℕ, 1 ≤ n → n < 11790 →
      ∃ p : ℕ, n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧ p.Prime

theorem LegendreP2.Finite.range100000 :
    ∀ n : ℕ, 1 ≤ n → n < 100000 →
      ∃ a : ℕ, n ^ 2 < a ∧ a < (n + 1) ^ 2 ∧ ArithmeticFunction.cardFactors a ≤ 2

theorem LegendreP2.Finite.range1000000 :
    ∀ n : ℕ, 1 ≤ n → n < 1000000 →
      ∃ a : ℕ, n ^ 2 < a ∧ a < (n + 1) ^ 2 ∧ ArithmeticFunction.cardFactors a ≤ 2

theorem LegendreP2.Finite.range10000000 :
    ∀ n : ℕ, 1 ≤ n → n < 10000000 →
      ∃ a : ℕ, n ^ 2 < a ∧ a < (n + 1) ^ 2 ∧ ArithmeticFunction.cardFactors a ≤ 2

theorem LegendreP2.Finite.seam_range :
    ∀ n : ℕ, 1 ≤ n → n < 485165196 →
      ∃ a : ℕ, n ^ 2 < a ∧ a < (n + 1) ^ 2 ∧ ArithmeticFunction.cardFactors a ≤ 2
```

**原提示中的 1,426。** 不同平方开窗两两不交。最早的两个窗口 $(1,4)$ 与 $(4,9)$ 已无法共用任何见证。蓝图实际在 `prefix_probe.py` 中执行 `used.update((q,primes[j]))`，记入的是乘积见证的两个素因子。单素数例外另行计入。因此 1,426 是可复用的互异素因子数。若要每窗都有素数见证，至少需要 11,789 个不同素数。[原生成脚本](../L0_lean_blueprint/prefix_probe.py) · [原汇总](../L0_lean_blueprint/prefix_direct.json)

**M1 的逐窗证书。** 每批最多 128 个连续下标。生成器寻找大于 $n^2$ 的首个素数 $p$，把 $p-n^2-1$ 存为一个字节。Lean 解码得到 $p=n^2+1+b$，逐项验证 $p<(n+1)^2$。设 $P$ 是批内候选的乘积，$M$ 是该段试除上界以内各正整数的公倍数。内核逐项检查 $d\mid M$，并用证书中的逆元 $v$ 检查 $Mv\equiv1\pmod P$。于是每个候选都与 $M$ 互素。如果 $2\le d\le\sqrt p$，由严格右窗端得到 $d\le n$，故 $d\mid M$ 且 $d\nmid p$。`Nat.prime_def_le_sqrt` 给出 `p.Prime`，再由 `ArithmeticFunction.cardFactors_apply_prime` 得 Ω = 1。`join` 拼接半开段，批内归纳对任意给定的 $n$ 提取其见证。最小段取 $M=1$，涵盖 $n=1$ 的素数见证 2。[检查器](lean/LegendreP2/Finite/Certificate.lean) · [小样本](lean/LegendreP2/Finite/Pilot.lean) · [主证书](lean/LegendreP2/Finite/Prefix.lean)

**扩展段的双链证书。** 对一块 $[l,h)$ 取 $T=kh$。第一条素数链的首末项 $a,b$ 满足 $aT\le l^2$ 和 $h^2<bT$，每一跳 $q\to r$ 满足 $rT\le q(T+D)$。将链放大 $T$ 倍，在 $n^2$ 处切开，可得 $qT\le n^2<q(T+D)$。第二条素数链从不大于 $T$ 处开始，终点至少为 $T+D$，每跳至多 $2k$。放大 $q$ 倍后再于 $n^2$ 处切开，即有相邻项 $p,s$ 满足 $pq\le n^2<sq$。由 $qkh\le n^2\le nh$ 得 $qk\le n$，从而 $sq\le pq+2kq\le n^2+2n<(n+1)^2$。两个因子的素性都由内核核验，`cardFactors_mul` 给出按重数计的素因子个数。证书还检查链的首末项、每条边和各批次的公共端点。[双链引理](lean/LegendreP2/Finite/Chains.lean) · [整数生成器](generate_chains.py)

主段最后一个窗口的实际见证满足 $138980521<138980549<139004100$。扩展四档分别增加 4,975、13,199、30,932 和 167,000 个链节点。相应新增块用到的最大链素数分别是 8,180,509、80,369,801、960,946,501 和 108,687,573,737。扩展证书用 16 位整数记录实际间隔。最大一档把试除因子按 1,024 个一批分组，先验证它们都整除批内公倍数，再验证各批公倍数整除同一个全局整数。[末六块数据生成器](generate_seam.py) · [两层整除证明](lean/LegendreP2/Finite/SeamDivisors.lean)

**成本曲线。** 下表以秒计。源码列为从对应入口传递导入的本任务 Lean 源码总字节数，公共 Mathlib 依赖已预编译。扩展段的链节点数含跨块、跨链的重复项，同一链的分批连接点只计一次。

从 $n=11790$ 到最终截点共用 18 个双链块、216,106 个节点条目。最大链素数只需排除到 329,677 的试除因子。例如最后一窗 $n=485165195$ 可取 $a=2165773\times108684181927$，它高出左平方 305,196,546，距右平方还有 665,133,845。[最后一窗](logs/last-window.txt)

| 严格上界 | 累计链节点 | Lean 源码字节 | 本档构建 | 累计构建 | 导出 | 默认内核重放 | con-ron 重放 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 11,790 | 0 | 131,976 | 27.689 | 27.689 | 5.651 | 2.562 | 1.048 |
| 100,000 | 4,975 | 197,283 | 16.014 | 43.703 | 7.279 | 3.997 | 1.377 |
| 1,000,000 | 18,174 | 365,847 | 10.469 | 54.172 | 8.371 | 6.871 | 1.934 |
| 10,000,000 | 49,106 | 799,292 | 18.865 | 73.037 | 7.907 | 12.067 | 6.993 |
| 485,165,196 | 216,106 | 3,983,728 | 97.179 | 170.216 | 15.093 | 59.156 | 54.722 |

先在 255 个窗口上测时，已有通用检查器时，首次小样本 Lake 构建用时 81.640 秒，默认内核和 con-ron 单独重放用时 4.039、5.941 秒。最终成本曲线由 `benchmark.py` 只作废 F2 自有模块的构建指纹后重新测量。每一档复用上一档刚生成的模块，累计列是各次 Lake 墙钟耗时之和。另一轮负载较高时，相同 M1 四模块重建耗时 261.813 秒。完整性可从各份构建日志中的 `Built` 行核对。[小样本记录](logs/Pilot-build.json) · [最终 M1 构建](logs/fresh-SmallRange.log) · [高负载记录](logs/byte-chain-pilot/fresh-SmallRange.json) · [最大截点构建](logs/fresh-SeamRange.log)

重放列计入检查器读入导出文件与从头核验依赖的时间，单独调用工具链内的 `leanchecker --from-export` 和 `con-ron --verified`。导出耗时单列，Mathlib 的传递依赖也在导出闭包中。数值生成器再次运行时逐文件比较生成源码，一致性记录列有每个数据模块的 SHA-256。[验证脚本](verify.py) · [重生成记录](logs/regeneration.log)

**复现。** 固定 Lean v4.35.0，Mathlib 提交 `56a005855ea17e0b0958f73ec801ae140b0a1679`。以下 PowerShell 命令从本任务目录执行。生成证书只在需要重建 Lean 源数据时运行，直接构建可从第二组命令开始。

```powershell
$py = 'D:\UGit\AI4S\.venv\Scripts\python.exe'
& $py -X utf8 -B generate.py pilot
& $py -X utf8 -B generate.py main
foreach ($upper in 100000, 1000000, 10000000) { & $py -X utf8 -B generate_chains.py $upper }
& $py -X utf8 -B generate_seam.py
```

```powershell
$py = 'D:\UGit\AI4S\.venv\Scripts\python.exe'
$env:Path = "$env:USERPROFILE\.elan\bin;$env:Path"
Push-Location lean
lake build LegendreP2.Finite.SmallRange
lake build LegendreP2.Finite.SeamRange
Pop-Location
& $py -X utf8 -B benchmark.py
& $py -X utf8 -B verify.py SmallRange small_range prime_range --replay --tag M1 --nanoda
& $py -X utf8 -B verify.py HundredThousand range100000 --replay
& $py -X utf8 -B verify.py Million range1000000 --replay
& $py -X utf8 -B verify.py TenMillion range10000000 --replay --nanoda
& $py -X utf8 -B verify.py SeamRange seam_range --replay --nanoda
& $py -X utf8 -B verify.py Audit --axioms
```

## 3. 证据等级

- **严格**。六个最终陈述均为 Lean 定理，数学结论无条件，未用 Dusart56、RH 或 GRH。M1 的原类型另在 [StatementCheck.lean](lean/LegendreP2/Finite/StatementCheck.lean) 直接对照。
- **严格，库外球算术**。以 128 位精度计算 `arb(20).exp()`，所得球严格包含在 $(485165195,485165196)$ 内。这个计算只说明该整数截点对应的对数尺度。所有 Lean 定理均以整数端点直接陈述。[Arb 原始输出](logs/seam-exp.txt)
- **严格**。数值证书以内核等式和归纳引理核验。Python 和 FLINT 只负责产生整数，交付的 Lean 文件可独立构建。公理归属以 [AXIOMS.txt](AXIOMS.txt) 的原始输出为准。
- **严格**。所有截点均通过默认内核与独立的 `con-ron --verified` 重放。con-ron 在 M1 两条定理的联合闭包中接受了 3,508 条声明，在最大截点的闭包中接受了 7,465 条声明。六个最终定理的公理输出都只有 `propext`、`Classical.choice`、`Quot.sound`。[M1 独立重放](logs/M1-con-ron.log) · [最大截点独立重放](logs/SeamRange-con-ron.log)
- **严格**。Nanoda 开启上述三项公理的硬白名单，对 M1、千万截点及最大截点的闭包均返回退出码 0，耗时分别为 0.949、3.042、16.216 秒。[M1 记录](logs/M1-nanoda.json) · [最大截点白名单](logs/SeamRange-nanoda-config.json) · [最大截点记录](logs/SeamRange-nanoda.json)
- **浮点**。秒数是墙钟计时，受共享机器负载和文件缓存影响。整数边界、素性及覆盖证明不使用浮点运算。

## 4. 未完成与风险

本次实测止于蓝图推荐的 $L=40$ 接缝，最大已证底数是 485,165,195。后段若从 $n=485165196$ 起步，可以直接按整数不等式拼接。后段的解析定理及其预算仍需单独证明。构建与重放时间只对应本机和固定版本。
