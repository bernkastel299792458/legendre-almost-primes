# Evidence for the two Lean entry points

For every positive integer $n$, the formal conclusion supplies an integer strictly between $n^2$ and $(n+1)^2$ with at most two prime factors counted with multiplicity. Each proof takes one explicit hypothesis. The Dusart hypothesis states one estimate. The Vanlalngaia hypothesis contains two estimates from the same corollary. All five S8 windows are discharged in both proofs.

| Theorem | Hypothesis | Reachable declarations |
|---|---|---:|
| `LegendreP2.S8Progress.main` | Dusart (2018), Theorem 5.6 | 1,423,725 |
| `LegendreP2.Vanlalngaia.main` | Vanlalngaia (2017), Corollary 20, third and fourth displays | 1,423,699 |

Both audits require the axiom list to contain exactly `propext`, `Classical.choice` and `Quot.sound`. They traverse the types and bodies of declarations reachable from the respective theorem, including opaque proofs. The Dusart audit additionally checks a list of names associated with RH, zero tables and earlier external routes. The Vanlalngaia audit checks that neither project definition of `Dusart56` occurs in its closure. The recorded checks found zero matches. [Dusart output](logs/dusart.txt) · [Vanlalngaia output](logs/vanlalngaia.txt)

## Reproducing the Lean checks

Use the pinned Lean 4.35.0 toolchain and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. Follow the [source-build instructions](../../lean/README.md), including the build of the alternate entry point. Run these commands from the repository's `lean/` directory after the build.

```sh
lake env lean -j1 -M 11500 ../docs/lean-audit/CheckDusart.lean
lake env lean -j1 -M 11500 ../docs/lean-audit/CheckVanlalngaia.lean
lake env lean -j1 -M 11500 ../docs/lean-audit/CheckWindows.lean
```

The first two files contain type assertions for the entry points. The third contains separate type, axiom and dependency checks for each former window. Each window takes the same `LegendreInputs.PrimeEstimates` parameter. The two entry points derive these estimates from their respective published hypotheses before applying the window proofs. Endpoints are included, with $L=\log(n^2)$.

| Closed $L$ interval | Checked theorem | Reachable declarations |
|---|---|---:|
| [161,184] | `LegendreP2.S8Progress.low161to184` | [118,209](logs/Window161to184-closure-audit.txt) |
| [190,198] | `ClosedCusp.MiddleRecovery.paid190to198` | [130,262](logs/Window190to198-closure-audit.txt) |
| [200,230] | `LegendreP2.S8Progress.paid200to230` | [338,364](logs/Window200to230-closure-audit.txt) |
| [232,254] | `LegendreP2.S8Progress.paid232to254` | [207,296](logs/Window232to254-closure-audit.txt) |
| [258,265] | `ClosedCusp.Hybrid258.Collected.interval` | [103,118](logs/Window258to265-closure-audit.txt) |

The five counts overlap because the windows share dependencies. [Combined window audit](logs/five-windows.txt)

## Independent arithmetic check of the two literature inputs

Write $H(x)=\sum_{p\le x}1/p$, let $M$ denote the Meissel–Mertens constant, and put $E(x)=H(x)-\log\log x-M$. The Python program tests the inclusive sum for every real $x$ in the stated finite ranges, including both sides of prime jumps. The default upper endpoint is 767,135,587. [Program](finite.py) · [Interval enclosures and analytic reconstruction](RECONSTRUCTION.md)

From this directory run

```sh
python -m pip install numpy python-flint
python finite.py --estimate dusart
python finite.py --estimate van20-third
python finite.py --estimate van20-fourth
```

| Mode | Lower endpoint | Coefficient of the absolute error bound $1/\log^3 x$ | Interval boxes |
|---|---:|---:|---:|
| `dusart` | 2,278,383 | 1/5 | 18,644 |
| `van20-third` | 50,000 | 82/100 | 5,095 |
| `van20-fourth` | 2,000,000 | 21/100 | 18,206 |

Each run sieves the same 39,540,726 primes up to the upper endpoint. Integer lower approximations `floor(2^60/p)` with a per-term error below $2^{-60}$ enclose the reciprocal sums. Arb at 160-bit precision encloses the logarithms and the constant. The upper and lower comparison functions are increasing on the stated domains. Interval subdivision checks each entire interval against endpoint enclosures. The archived run used NumPy 2.5.5 and python-flint 0.9.0. [Computation output](logs/finite.txt)

For the infinite tail, take $X=767{,}135{,}587$ and $L=\log x$. For $t≥X$ the published estimate bounds the absolute difference between $θ(t)$ and $t$ by $t/(2\log^3 t)$. Substituting that estimate in the partial-summation identity for $H(x)$ gives

```text
|E(x)| ≤ 1/(2 L⁴) + (1/2) ∫[L,∞) (u⁻⁴ + u⁻⁵) du
       = 1/(6 L³) + 5/(8 L⁴).
```

Since $L>20$, this bounds $|E(x)|L^3$ by a number strictly below $19/96<1/5$. Together with the finite checks it independently recovers both literature inputs, including the full interval $[10^8,e^{22}]$ excluded from Vanlalngaia's fourth display. The alternate Lean entry retains the published domains. This numerical check and analytic deduction use the published Chebyshev estimate outside Lean. [BKLNW, Corollary 11.2, equation (3.39)](https://arxiv.org/pdf/2002.11068#page=16) · [Dusart, Theorem 5.6](https://doi.org/10.1007/s11139-016-9839-4) · [Vanlalngaia, Corollary 20](https://math.colgate.edu/~integers/r11/r11.pdf#page=15)

## Build and independent-kernel coverage

The two final entry points passed targeted Lean source builds and the closure audits above using compiled dependencies. The release check recompiles the entry-point modules against existing dependency objects. On 2026-12-06 a from-scratch rebuild of the entire final tree (commit `b1137da`) on a separate machine, with a freshly installed toolchain, completed with no errors and reproduced both type checks and all seven audit counts above. Mathlib was taken from its official prebuilt cache. That rebuild used the same Lean kernel; a full second-kernel replay of either final proof remains unverified. [Release source inventory](logs/source-inventory.txt) · [Release entry-point check](logs/published-entrypoints.txt) · [Rebuild of 2026-12-06](logs/rebuild-2026-12-06.md) · [Instructions for an independent source build](../../lean/README.md)

## Discharging the Dusart premise (additional result)

The Dusart premise can also be discharged in Lean, at the cost of depending on Alpöge's Lean proof of the Riemann hypothesis. A check of 2026-12-08 proves `GapAggregate.dusart56 : LegendreInputs.Dusart56` as a theorem, for the same definition of the premise as above. It splits the domain at $B=4{,}000{,}000{,}000$.

- For $2{,}278{,}383\le x<B$, chained interval certificates are checked by the Lean kernel. The final prefix joins the last spans and ends exactly at $B$.
- For $x\ge B$, the bound follows from Schoenfeld's explicit form of the Riemann hypothesis. That route takes the theorem `riemannHypothesis : RiemannHypothesis`, with Mathlib's definition, from Alpöge's Lean library.

Applying the main theorem gives `legendreAlmostPrime_of_checked_dusart : LegendreAlmostPrime`, which has no hypotheses. Its axiom report lists exactly `propext`, `Classical.choice` and `Quot.sound`.

This is an additional result, and the main theorem above is unchanged. It imports a Lean library outside Mathlib. The human-readable account of that proof of the Riemann hypothesis is still being written. Dusart's estimate itself has a published unconditional proof, so the gain is a formal statement with no premise, not a more reliable mathematical input.

So far this directory holds only the top-level Lean files, logs and checksums. The full sources of the extension and an independent replay are still pending. [Records](dusart-elimination/) · [Lean community statement on the Riemann hypothesis proof](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/) · [Independent checks of the GRH library](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/)

| File | Content |
|---|---|
| [FinalMain.lean](dusart-elimination/FinalMain.lean) · [log](dusart-elimination/FinalMain.log) | Composition with the main theorem and axiom report |
| [final-definition-audit.log](dusart-elimination/final-definition-audit.log) | Printed definitions of the premise and axiom reports |
| [GapAggregate.lean](dusart-elimination/GapAggregate.lean) · [log](dusart-elimination/GapAggregate.log) · [checksums](dusart-elimination/GapAggregate.receipt.json) | Splitting of the domain at $B$ |
| [WavePrefix4000000000_fe44dee1c549b5e0.lean](dusart-elimination/WavePrefix4000000000_fe44dee1c549b5e0.lean) · [log](dusart-elimination/WavePrefix4000000000_fe44dee1c549b5e0.log) · [checkpoint](dusart-elimination/complete.json) | Last certified finite prefix |
| [SmoothedFinal.lean](dusart-elimination/SmoothedFinal.lean) · [log](dusart-elimination/SmoothedFinal.log) | Tail $x\ge B$ from the Riemann hypothesis |

## Earlier checks

Two earlier checks used different targets. The five-premise predecessor `LegendreP2.Merged.main` completed a source build with 14,499 Lake jobs. Its exported closure contained 936,763 declarations. The independent con-ron replay stopped before completion. The older J1 reduction `main_modulo`, with a 22-field certificate argument, belongs to a 74,925-declaration export accepted by con-ron. These are historical checks of the respective predecessor theorems. [Historical build and checker records](../LEAN_STATUS.md)
