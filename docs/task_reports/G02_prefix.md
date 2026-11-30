# G02　有限前缀与素数证书

## 1　结论

- N4、C3b、C3d 均有与骨架逐字相同的证明签名，沿用骨架定义。三条均无条件，无新增假设参数。
- C3c `prefixWitness` 直接由 F2 的 `Finite.small_range` 得到，覆盖全部 `1 ≤ n < 11790`，两端窗口均为开区间。
- 采用直接证明后，前缀入口省去 C3a 和 C3b。C3d 原为备用双链接口，N4 原也在该入口之外。C3b 与 C3d 仍按原陈述单独交付；C3d 使用已证的 C3a。
- 四条定理的 `#print axioms` 均只列出 `propext`、`Classical.choice`、`Quot.sound`，无 `sorryAx`。[原始公理输出](AXIOMS.txt)

## 2　依据

以下四条均位于 `LegendreP2.Proofs.G02`，打开 `LegendreP2.Skeleton`。从 `theorem` 到证明体前逐字比较，包括参数名、量词、换行和端点。表中所列前提均是原陈述的组成部分。

| 编号 | 文件 | 与骨架逐字一致 | 原陈述中的命题前提 | 额外假设 |
|---|---|---|---|---|
| N4 | [Numeric.lean](lean/LegendreP2/Proofs/G02/Numeric.lean) | 是 | `h`，素性位检查通过 | 无 |
| C3b | [Prefix.lean](lean/LegendreP2/Proofs/G02/Prefix.lean) | 是 | 无 | 无 |
| C3c | [Prefix.lean](lean/LegendreP2/Proofs/G02/Prefix.lean) | 是 | `hn`、`hs`，前缀范围 | 无 |
| C3d | [PrimeBlock.lean](lean/LegendreP2/Proofs/G02/PrimeBlock.lean) | 是 | `hc`、`hl`、`hu`，检查通过且下标在闭块内 | 无 |

```lean
theorem primeBitOK_sound (n d : ℕ) (b : Bool) (h : primeBitOK n b d = true) :
    n.Prime ↔ b = true

theorem directPrefixData :
    ∃ ws : Array DirectWitness, ws.size = 11789 ∧
      ∀ i : Fin 11789, directCheck (i.val + 1) (ws[i.val]?.getD default) = true

theorem prefixWitness (n : ℕ) (hn : 1 ≤ n) (hs : n < 11790) : Good n

theorem primeBlock_sound (b : PrimeBlock) (hc : b.check = true) (n : ℕ)
    (hl : b.lo ≤ n) (hu : n ≤ b.hi) : Good n
```

**N4。** 真位由 `decide n.Prime` 直接给出。假位通过时，若 `n < 2` 则与素数至少为 2 矛盾，否则检查器给出严格真因子 `1 < d < n`。素数的正因子只能是 1 或自身。边界上 0、1 均可用假位，4 可用因子 2，取因子 4 则假位检查失败。

**C3b 与 C3c。** 对每个 `i : Fin 11789`，F2 的 `prime_range` 给出第 `i.val + 1` 个平方窗内的素数。取此素数为 `p`，配 `q = 1`，用 `Array.ofFn` 汇成骨架要求的数组。`i.isLt` 保证可选下标返回对应项，故 `getD default` 取到该行。首末行分别对应 1、11789，两个具体素数见证为 2、138980549。C3c 则直接复用 F2 的 `small_range`，其结论与 `Good n` 定义相等。两个证明均只需 F2 的 11790 截点。[F2 接口](lean/LegendreP2/Finite/SmallRange.lean)

**C3d。** 私有引理 `chainOfChecks` 沿列表用 `Finite.splice` 拼接已验相邻边，对缩放坐标使用左闭右开的夹逼。令 `T = k * hi`。粗链选出素数 `q,r`，满足 `qT ≤ n² < rT ≤ q(T + span)`。细链因此能选出 `p,s`，使 `pq ≤ n² < sq` 且 `s ≤ p + 2k`。又有 `qk·hi ≤ n² ≤ n·hi`，由 `hi > 0` 消去得到 `qk ≤ n`，于是 `sq ≤ n² + 2n < (n+1)²`。用 C3a 把两个素数的乘积转成 `Good n`。此推导容许 `n = hi`；例如 `lo = hi = 4, k = 2, span = 4`，粗链 `[2,3]`、细链 `[7,11,13]` 给出 `16 < 22 < 25`。F2 的 `Chain` 与 `splice` 可直接复用，S9 的闭块右端由上述不等式覆盖。[F2 双链](lean/LegendreP2/Finite/Chains.lean) · [S9 闭块证明](../S9_below_130/PREFIX9_PROOF.md)

**复验。** 在本任务目录运行以下命令。脚本逐一构建三个模块，按全限定名打印四条定理的公理，再按模块导出这些定理的传递依赖，用 `leanchecker --from-export` 和 `con-ron --verified` 顺序重放。各子命令、退出码及墙钟耗时写入日志。

```powershell
& 'D:\UGit\AI4S\.venv\Scripts\python.exe' -B -X utf8 verify.py
```

构建命令均在 `lean\` 下运行。下表是本次从对应交付源码编译成功的墙钟秒数，含 Lake 启动和依赖检查；Numeric 再次命中缓存时为 23.726 秒。

| 编译命令 | 墙钟秒 | 退出码 |
|---|---:|---:|
| `lake build LegendreP2.Proofs.G02.Numeric` | 74.73 | 0 |
| `lake build LegendreP2.Proofs.G02.Prefix` | 53.162 | 0 |
| `lake build LegendreP2.Proofs.G02.PrimeBlock` | 51.056 | 0 |

三个最终闭包均得到 `Lean default kernel accepts the solution`。`con-ron --verified` 分别接受 Numeric 的 1666 条声明、Prefix 两个定理合计的 3601 条声明，以及 PrimeBlock 的 5734 条声明，三个退出码均为 0。[串行复验脚本](verify.py) · [命令与原始结果](verification.log)

## 3　证据等级

- **严格**。四条陈述的源码签名逐字核对。N4、C3b、C3c、C3d 的整数界、素性和存在量词均由 Lean 证明。未使用 Dusart、RH 或 GRH。
- **严格**。导出仅指定本组的四个全限定定理名。这样能复核它们实际使用的整个证明闭包，包括 F2 证书和 C3d 所用的 C3a。Lake 导入原骨架时会重放其他声明的占位告警；本组四条定理的公理明细和独立内核重放结果见验收记录。[公理输出](AXIOMS.txt) · [验证日志](verification.log)
- **浮点**。编译与重放秒数是共享机器上的墙钟计时。计时不参与证明。

## 4　未完成与风险

本组已完成。整合时，导入本组 Prefix 模块，在 `LegendreP2.Skeleton.main` 的小范围分支调用 `LegendreP2.Proofs.G02.prefixWitness n hn small`，或在整合副本中以本组证明体替换同名骨架证明。当前骨架的非限定名仍指向原 C3c，并经原 C3b 引入占位。V10 所列的其他组解析与数值缺口属于大范围分支。[骨架入口](lean/LegendreP2/Skeleton/Main.lean) · [独立审阅](../V10_review_skeleton/REPORT.md)
