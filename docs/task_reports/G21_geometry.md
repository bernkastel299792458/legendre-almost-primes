# G21 · T2a 行几何

## 1. 结论

T2a `LegendreP2.Proofs.G21.band_geometry` 给出同一行的三项结论：Greaves 参数有效，开平方窗的最后一个整数严格小于 `D ^ g`，且行单位质量为正。
定理声明与骨架逐字一致。证明仅使用原声明中的 `hn`、`hc`、`ha`、`hd`，没有新增假设参数。
左端点的严格裕量适用于整行，包括有限闭段的两个端点及无右端的射线；在重叠处可对每个包含该点的行分别应用。

## 2. 依据

交付文件为 [Proofs/G21/Band.lean](lean/LegendreP2/Proofs/G21/Band.lean)。以下为命名空间 `LegendreP2.Proofs.G21` 下的完整声明，其中 `open LegendreP2.Skeleton` 引入骨架定义。

```lean
theorem band_geometry (r : BandRow) (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n))
    (ha : r.Admissible) (hd : r.DegreeOK) :
    (r.kernel n).Valid ∧ ((n^2 + 2*n : ℕ) : ℝ) < (r.kernel n).D ^ (r.kernel n).g ∧
    0 < r.unitMass n
```

**窗末的严格界。** 记 $L=\log(n^2)$。由 $n\ge1$ 得 $e^{L/2}=n$。行包含条件给出 $r.\mathrm{lo}\le L$，而 `DegreeOK` 给出下式中间的严格不等号。

$$
\frac{2}{n}=2e^{-L/2}\le 2e^{-r.\mathrm{lo}/2}
<\varepsilon r.\mathrm{lo}\le\varepsilon L .
$$

于是 $1+2/n<1+\varepsilon L\le e^{\varepsilon L}$。乘以 $n^2>0$，再用 $D=e^{\tau L}$、$\tau g=1+\varepsilon$，得到 $n^2+2n<e^{(1+\varepsilon)L}=D^g$。这直接控制 $(n+1)^2-1$，对应 [S5 §1](../S5_greaves_end_to_end/ASSEMBLY.md)、[S9 §1](../S9_below_130/PROOF.md) 与 [V10 的 T2a 端点审阅](../V10_review_skeleton/REPORT.md)。

**参数与单位质量。** $0<r.\mathrm{lo}\le L$ 和 $\tau>0$ 给出 $D>1$。由行的有理定义推出 $g=2U+V$、$1=U+2V$。实幂随指数严格递增，故 $V<a\le b<1/3<U$ 同时给出切点次序及 $(D^b)^3<D$，允许 $a=b$。其余 `Valid` 字段直接来自 `Admissible`。最后 $\delta\le1/2$、$n>0$、$\tau L>0$ 给出 $(1-\delta)2n/(\tau L)>0$。

**复现。** 在任务目录运行下列命令。[verify.py](verify.py) 先逐字符比较两个声明，从 `theorem` 比至 `:= by` 之前。随后只构建 G21 模块，依次执行公理检查、定理依赖导出和内核检查。各步的命令、退出码和实测耗时见 [verify.log](verify.log)。

```powershell
$env:LEAN_NUM_THREADS = '1'
& 'D:\UGit\AI4S\.venv\Scripts\python.exe' -X utf8 verify.py
```

在 `lean\` 目录执行的构建命令为 `lake build LegendreP2.Proofs.G21.Band`。Lake 返回 `Build completed successfully (9053 jobs).`，命令耗时 49.144 秒，其中目标模块耗时 28 秒。对交付定理执行 `#print axioms` 耗时 30.281 秒，原始输出见 [AXIOMS.txt](AXIOMS.txt)。

```text
'LegendreP2.Proofs.G21.band_geometry' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`leanexport` 用 18.832 秒导出目标定理的依赖闭包（73,126,057 字节）。脚本在导出文件的定理记录中查到了目标全名。对同一文件，`con-ron --verified` 用 1.497 秒接受 16,276 条声明；Nanoda 启用三项公理白名单和未许可公理硬错误模式，用 2.334 秒返回 `Checked 17498 declarations with no errors`。首次 Nanoda 检查已通过类型检查，补设公理打印输出后复跑，最终打印的三项与 Lean 一致。

## 3. 证据等级

- **严格｜陈述一致。** 脚本对交付文件与骨架中的定理声明逐字比较通过。
- **严格｜T2a 的三项结论。** Lean 编译通过，con-ron 和 Nanoda 对包含目标定理的依赖闭包复核通过。公理仅有 `propext`、`Classical.choice`、`Quot.sound`，无 `sorryAx`。未使用 Dusart56、RH 或 GRH。

## 4. 未完成与风险

T2a 已完成，无待证前件或骨架修正。交付位于独立命名空间；整编时可用本证明替换骨架的 T2a 占位，现有 `bandWitness` 的调用签名相同。闭段拼接由骨架已有的 `chainCovers` 负责。
