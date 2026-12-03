# Almost primes between consecutive squares

For every integer $n\ge 1$, there is an integer $a$ in the open interval $(n^2,(n+1)^2)$ with $\Omega(a)\le 2$. Here $\Omega$ counts prime factors with multiplicity. This is the $P_2$ version of Legendre's conjecture. The argument is unconditional in the usual mathematical sense and uses neither RH nor GRH. [Paper (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex)

**Formal result, 3 December 2026.** Lean 4 verifies the implication from Dusart's published Theorem 5.6 to the stated result for **every positive integer**. The five formerly outstanding S8 windows are proved. The final signature exposes one mathematical input. The project and paper have so far been reviewed by AI under human direction and await independent human peer review. [Main theorem](lean/LegendreP2/Final/S8Progress.lean) · [Verification record](docs/lean-audit/README.md)

```lean
import LegendreP2

#check LegendreP2.S8Progress.main
-- LegendreP2.S8Progress.main : LegendreInputs.Dusart56 → LegendreAlmostPrime
```

The project defines `LegendreAlmostPrime` using Mathlib's `ArithmeticFunction.cardFactors`. Its two strict inequalities, quantifier over $n\ge 1$, and factor count are visible in the declaration. Mathlib is the only direct external Lake dependency. [Target declaration](lean/LegendreP2/Statement.lean) · [Package configuration](lean/lakefile.toml)

## What Lean verified

| Check | Result |
|---|---|
| Full theorem | The audit traversed 1,423,725 reachable declarations. The axiom report lists exactly `propext`, `Classical.choice` and `Quot.sound`. The explicit Dusart argument is visible in the type. |
| Five S8 windows | All five closed intervals in $L=\log(n^2)$ are covered, including both endpoints for each window. The intervals are $[161,184]$, $[190,198]$, $[200,230]$, $[232,254]$, $[258,265]$. Each has its own audit log. |
| Coverage outside S8 | The finite witness proof, the remaining sieve intervals and the unbounded final interval are assembled into the same theorem. |
| Alternative input | A separate entry proves the same result from the third and fourth bounds in Vanlalngaia's Corollary 20. Its audit traversed 1,423,699 declarations and found zero references to either project definition of `Dusart56`. |
| Source verification | The published entry points were recompiled against previously built dependencies. A clean build of the entire final source tree remains unverified. |
| Independent kernel | Earlier component proofs have independent-kernel records. Independent second-kernel replay of the final theorem remains open. |

[Audit sources, output and window records](docs/lean-audit/README.md) · [Formalization status](docs/LEAN_STATUS.md) · [Alternative entry point](lean/LegendreP2/Final/Vanlalngaia.lean)

## Why Dusart 5.6 is the main input

For every real $x\ge 2{,}278{,}383$, the estimate is

$$
\left|\sum_{p\le x}\frac{1}{p}-\log\log x-B_1\right|
\le \frac{1}{5(\log x)^3},
$$

where $B_1$ is the Meissel–Mertens constant and the sum includes a prime at $x$. The Lean declaration uses this threshold, endpoint convention and constant. [Lean input](lean/LegendreP2/Skeleton/Inputs.lean) · [Dusart, Theorem 5.6](https://doi.org/10.1007/s11139-016-9839-4)

An error in an upstream estimate affected Dusart's original proof. Broadbent, Kadiri, Lumley, Ng and Wilk supplied the necessary unconditional bounds for the Chebyshev function. Bayless, Kinlaw and Lichtman explicitly identify the issue and its resolution for the reciprocal-prime estimate in Lemma 8.2, equation (40), footnote 2. [Broadbent et al., *Mathematics of Computation*](https://doi.org/10.1090/mcom/3643) · [Bayless et al., lemma and footnote](https://arxiv.org/pdf/2103.09866#page=18)

The release also gives a reconstruction independent of Dusart's original proof. A segmented prime sieve, integer bounds for reciprocals and Arb interval arithmetic verify every real $x$ from $2{,}278{,}383$ to $767{,}135{,}587$. From that endpoint onward, partial summation with the published Chebyshev bound gives a coefficient strictly below $19/96<1/5$. This calculation and tail derivation are external to Lean. [Reconstruction and replay](docs/lean-audit/README.md) · [Finite verifier](docs/lean-audit/finite.py)

## Reproducing the results

1. For Lean, use the pinned Lean 4.35.0 and Mathlib revision. Download the generated finite-range sources, then build the targets and run the audits according to the linked instructions. [Lean build guide](lean/README.md) · [Audit guide](docs/lean-audit/README.md)
2. For the supporting numerical work, the original four sieve stages have archived Python/Arb logs covering 118 of 118 slabs. The document specifies the commands, versions and per-slab results of the 30 November 2026 run. [Computational evidence](docs/COMPUTATIONAL_EVIDENCE.md) · [Certificate data](certificates/)
3. For the mathematical argument, start with the paper. Working reports document the sieve constructions, earlier thresholds, reviews and discarded approaches. [Paper](paper/main.pdf) · [Working reports](docs/task_reports/) · [Reviews](reviews/)

## Contributors and licence

bernkastel299792458 directed the project. Claude (Anthropic) and GPT-6.2 via Codex (OpenAI) contributed to the derivations, code, integration and reviews. The code uses Apache-2.0 and the text and data use CC BY 4.0. [Contributions](CONTRIBUTORS.md) · [Licence](LICENSE)

The sister project studies [primes between consecutive powers](https://github.com/bernkastel299792458/legendre-kth-powers).

## 中文摘要

对每个整数 $n\ge 1$，开区间 $(n^2,(n+1)^2)$ 中都有一个整数，其素因子数按重数计至多为二。论文主线采用 Dusart 第 5.6 定理及后续发表的修复依据，全程无需假设 RH 或 GRH。[论文 PDF](paper/main.pdf)

Lean 总定理 `LegendreP2.S8Progress.main : LegendreInputs.Dusart56 → LegendreAlmostPrime` 已覆盖所有正整数。S8 的五个原窗口均已闭合。主定理审计遍历 1,423,725 个可达声明，只列出三条标准 Lean 公理。Dusart 估计本身仍是显式前提。我们在 Lean 外用严格区间计算和已刊切比雪夫函数界重建了它。另有以 Vanlalngaia 推论 20 为前提的 Lean 入口。最终总定理的第二内核复核及项目论文的独立人工同行评审仍待完成。[核验资料与复现方法](docs/lean-audit/README.md)
