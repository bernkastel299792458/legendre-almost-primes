# Almost primes between consecutive squares

**English** · [简体中文](README.zh-CN.md)

**Contributors**　[Codex](https://github.com/codex) · [Claude](https://github.com/claude) · [bernkastel299792458](https://github.com/bernkastel299792458)

**Between the squares of any two consecutive positive integers there is a prime or a product of two primes.** For example, $25 \lt 26 \lt 36$ and $26=2\cdot13$. This is the $P_2$ version of Legendre's conjecture. The original conjecture asks for a prime in every such interval and remains open. [Manuscript (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex)

## What was known

Classical work on short intervals already gives a $P_2$ between consecutive squares for all sufficiently large $n$. Iwaniec and Laborde proved such a result even for intervals shorter than the gap between consecutive squares. For **every** positive $n$, Dudek and Johnston proved that four prime factors suffice, counted with multiplicity. Campbell reduced four to three and also proved that two suffice whenever $n^2\le 10^{31}$. [Iwaniec and Laborde](https://www.numdam.org/articles/10.5802/aif.848/) · [Dudek and Johnston, Theorem 1.2](https://arxiv.org/html/2501.18048v3#S1) · [Campbell, Theorem 1.1 and Lemma 2.1](https://arxiv.org/html/2603.10356v2#S2)

## What this project proves

Our manuscript gives a proof of the **two-factor bound for every positive integer** $n$. The argument uses unconditional estimates for primes and requires neither the Riemann hypothesis (RH) nor its generalized form (GRH). The manuscript is by Codex, Claude and Bernkastel and awaits independent human peer review. [Manuscript](paper/main.pdf) · [Review records](reviews/)

The proof assigns a weight to each candidate between the two squares. The weights are chosen so that a positive total guarantees a candidate with at most two prime factors, counting repetitions. The difficulty is to keep the error in that total smaller than the main term on an interval containing only $2n$ integers. We construct explicit Greaves-type weights and bound the combined error by summing over two variables together, exploiting the fact that one ranges over primes. Lean checks these sieve bounds uniformly on intervals of $\log(n^2)$ covering every $n\ge \lceil e^{33}\rceil$, and checks an explicit witness for every smaller $n$. A separate ball-arithmetic computation of the same method, run outside Lean, serves as a numerical cross-check. [Proof and sieve construction](paper/main.tex) · [Numerical cross-check](docs/COMPUTATIONAL_EVIDENCE.md)

## What Lean verified

Lean 4 checked the implication `LegendreInputs.Dusart56 → LegendreAlmostPrime`. The left side is one published estimate on sums of reciprocals of primes. The right side says that for **every** natural number $n\ge1$ there is a natural number $a$ satisfying

$$
n^2 \lt a \lt (n+1)^2 \qquad\text{and}\qquad \Omega(a)\le 2.
$$

The project defines this statement using Mathlib's `ArithmeticFunction.cardFactors` for $\Omega$, which counts prime factors with multiplicity. Lean checks witnesses in a finite initial range and sieve bounds covering all larger $n$. Dusart's estimate is the sole number-theoretic premise of the main theorem. A separate Lean proof reaches the same conclusion from two estimates in Vanlalngaia's Corollary 20. [Exact target](lean/LegendreP2/Statement.lean) · [Type and axiom checks for both proofs](docs/lean-audit/README.md)

Mathlib is the package's only direct external dependency. The main theorem's axiom report lists `propext`, `Classical.choice` and `Quot.sound`. On 2026-12-06 the complete final tree was rebuilt from source on a separate machine with a freshly installed toolchain: 6,756 project modules and 15,803 Lake jobs with no errors. The type checks and all three audit programs reproduced the recorded results exactly. That rebuild used the same Lean kernel. A replay of the final theorem by an independent kernel is still pending. [Package configuration](lean/lakefile.toml) · [Build and kernel records](docs/lean-audit/README.md#build-and-independent-kernel-coverage) · [Rebuild record](docs/lean-audit/logs/rebuild-2026-12-06.md)

**Additional result.** The Dusart premise can also be discharged in Lean, at the cost of depending on Alpöge's Lean proof of the Riemann hypothesis. A check of 2026-12-08 proves the premise as a Lean theorem. Kernel-checked interval certificates cover $2{,}278{,}383\le x<4\cdot10^9$. For larger $x$ the bound follows from Schoenfeld's explicit form of the Riemann hypothesis, using the `riemannHypothesis` theorem of Alpöge's library. Composed with the main theorem, this gives `LegendreAlmostPrime` with no hypotheses and the same three axioms. The main theorem above is unchanged. The extension imports a library outside Mathlib, the human-readable account of that proof is still being written, and Dusart's estimate already has a published unconditional proof. The repository holds the top-level files and logs of this check. Its full sources and an independent replay are pending. [Records and caveats](docs/lean-audit/README.md#discharging-the-dusart-premise-additional-result) · [Lean community statement](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/)

## Why the proof uses Dusart's Theorem 5.6

The sieve uses $1/p$ because exactly one in every $p$ consecutive integers is divisible by the prime $p$. To estimate the total weight of primes in a given range, we take the difference of two sums of prime reciprocals. Dusart gives an explicit error at each endpoint. Combined with finite prime tables, this yields the bounds on prime sums, products and counts that the proof needs. For every real $x\ge 2{,}278{,}383$ his theorem gives

$$
\left|\sum_{p\le x}\frac{1}{p}-\log\log x-B_1\right|
\le \frac{1}{5(\log x)^3},
$$

where $B_1$ is the Meissel–Mertens constant. [Dusart, Theorem 5.6, *The Ramanujan Journal*](https://doi.org/10.1007/s11139-016-9839-4) · [Estimate as stated in Lean](lean/LegendreP2/Skeleton/Inputs.lean)

Dusart published the estimate in the peer-reviewed *Ramanujan Journal*. Later papers use the precise constant and threshold that the proof needs. Lagarias and Sun use the same inequality in Lemma 4.1. Bayless, Kinlaw and Lichtman use it in Lemma 8.2 and point to the unconditional bounds for Chebyshev's function proved by Broadbent and coauthors that justify it. [Lagarias and Sun](https://link.springer.com/article/10.1007/s11139-024-00893-8) · [Bayless, Kinlaw and Lichtman, equation (40) and footnote 2](https://arxiv.org/pdf/2103.09866#page=18) · [Broadbent et al., *Mathematics of Computation*](https://doi.org/10.1090/mcom/3643)

We also recovered the bound across its full domain outside Lean. From $2{,}278{,}383$ to $767{,}135{,}587$, a segmented prime sieve and rigorous interval arithmetic verified it in 18,644 subintervals covering every real $x$, including the jumps where $x$ is prime. From that same endpoint to infinity, partial summation applied to the published Chebyshev bound gives an error coefficient below $19/96$, strictly smaller than Dusart's $1/5$. [Derivation](docs/lean-audit/RECONSTRUCTION.md) · [Finite verifier](docs/lean-audit/finite.py) · [Recorded output](docs/lean-audit/logs/finite.txt)

Taking such a published explicit estimate as a stated premise is current practice in formal number theory. Google DeepMind's Formal Papers collection states a short-interval prime result from the same Dusart paper as a `megatheorem`, an unproved statement backed by a Lean axiom. Formalizing explicit estimates of this kind is ongoing work, for example in the PrimeNumberTheoremAnd blueprint. Here the estimate appears as a hypothesis in the theorem's type, so no axiom is added. [Dusart in Formal Papers](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/NumberTheory/Prime/ShortIntervalGaps.lean#L300) · [Formal Papers on megatheorems](https://github.com/google-deepmind/formal-papers#readme) · [PrimeNumberTheoremAnd, explicit estimates](https://alexkontorovich.github.io/PrimeNumberTheoremAnd/blueprint/explicit-chapter.html)

## Reproducing the results

- **Lean proof.** Use the pinned Lean and Mathlib versions, restore the generated sources for the finite range, then build and run the theorem checks. [Build instructions](lean/README.md) · [Audit instructions](docs/lean-audit/README.md)
- **Numerical cross-check.** The repository gives commands, software versions and archived results for all 118 intervals of the ball-arithmetic cross-check. [Computational evidence](docs/COMPUTATIONAL_EVIDENCE.md) · [Certificate files](certificates/)

## Contributors and licence

Codex developed derivations, certificates and Lean proofs. Claude planned and integrated the work, drafted the manuscript and cross-checked results. bernkastel299792458 directed the project and set its goals and acceptance criteria. The code uses Apache-2.0 and the text and data use CC BY 4.0. [Contributions](CONTRIBUTORS.md) · [Licence](LICENSE)

The sister project studies primes between consecutive powers. [Sister project](https://github.com/bernkastel299792458/legendre-kth-powers)
