# Lean proof of the almost-prime theorem for consecutive squares

For every integer `n ≥ 1`, the open interval `(n², (n+1)²)` contains an integer with at most two prime factors, counted with multiplicity. The definition of `LegendreAlmostPrime` uses Mathlib’s `ArithmeticFunction.cardFactors`. All five S8 windows have proofs. The development has two entry points, each with one explicit analytic hypothesis.

| Import | Theorem | Analytic hypothesis |
|---|---|---|
| `LegendreP2` | `LegendreP2.S8Progress.main` | `LegendreInputs.Dusart56`, Theorem 5.6 of Dusart (2018) |
| `LegendreP2.Final.Vanlalngaia` | `LegendreP2.Vanlalngaia.main` | `LegendreP2.Vanlalngaia.Corollary20`, the third and fourth estimates of Corollary 20 in Vanlalngaia (2017) |

Both routes use `LegendreP2.S8Progress.fromEstimates` to turn explicit prime estimates into the conclusion. The alternate route derives those estimates directly from Vanlalngaia, including the excluded interval in the fourth estimate. Both proofs have been checked with exactly `propext`, `Classical.choice`, and `Quot.sound`. The literature estimates appear as hypotheses in their respective theorem types. [Dusart, Theorem 5.6](https://doi.org/10.1007/s11139-016-9839-4) · [Vanlalngaia, Corollary 20, p. 15](https://math.colgate.edu/~integers/r11/r11.pdf#page=15) · [Formalization status](../docs/LEAN_STATUS.md)

## Restore the finite-prefix sources

Run the following commands from this `lean/` directory. The published `Finite2` asset contains 1,162 Lean source files (442,397,642 bytes unpacked) for the finite prefix `1 ≤ n < 214643579785917`. All other local modules used by the two entry points are in the repository. [Download the pinned source archive](https://github.com/bernkastel299792458/legendre-almost-primes/releases/download/v2026-12-03/LegendreP2-Finite2-src.tar.gz)

```sh
archive=LegendreP2-Finite2-src.tar.gz
curl -fL --retry 3 -o "$archive" \
  https://github.com/bernkastel299792458/legendre-almost-primes/releases/download/v2026-12-03/LegendreP2-Finite2-src.tar.gz
printf '%s  %s\n' 82524ed5c25f5f441578bb38d2aeccc1d5c5b46ff6a50422e8982ab4d5dc039a "$archive" | sha256sum -c -
tar -xzf "$archive"
```

The compressed archive is 212,262,545 bytes. It extracts under `LegendreP2/Finite2/`. On macOS, `shasum -a 256 -c -` performs the same hash check.

## Build and check the two theorems

The project pins Lean `v4.35.0` and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. Use an Elan installation with `lake` on `PATH`. The Mathlib cache step fetches the dependencies for the committed manifest. The next step builds this project’s proof modules from their sources, including the S8 windows and finite tables.

```sh
lake exe cache get
LEAN_NUM_THREADS=4 lake build LegendreP2 LegendreP2.Final.Vanlalngaia
lake env lean --stdin <<'LEAN'
import LegendreP2
import LegendreP2.Final.Vanlalngaia

example : LegendreInputs.Dusart56 → LegendreAlmostPrime := LegendreP2.S8Progress.main
example : LegendreP2.Vanlalngaia.Corollary20 → LegendreAlmostPrime := LegendreP2.Vanlalngaia.main

#print axioms LegendreP2.S8Progress.main
#print axioms LegendreP2.Vanlalngaia.main
LEAN
```

The source build takes hours. Some generated modules need about 10–13 GiB each. Adjust `LEAN_NUM_THREADS` to match available memory. Lake reuses completed modules when a build is resumed. The historical skeleton emits warnings for placeholder declarations. The axiom checks above traverse the actual terminal proofs and their dependencies.

## Source layout

| Path | Purpose |
|---|---|
| `LegendreP2/Statement.lean` | Defines the consecutive-squares statement. |
| `LegendreP2/Final/S8Progress.lean` | Joins the closed S8 windows with the low and high ranges. Exports `fromEstimates` and the Dusart route. |
| `LegendreP2/Primes/Vanlalngaia.lean`, `LegendreP2/Final/Vanlalngaia.lean` | Define both published inequalities with their domains, derive the prime estimates, and export the alternate route. |
| `LegendreP2/Skeleton/Inputs.lean`, `LegendreP2/Proofs/G03/` | Define the prime estimates and derive them from the Dusart hypothesis. |
| `Work/` | Source of the `P2Work` Lake library, including the window-specific bounds, checked tables and links to the global sieve. Its module roots are registered in `lakefile.toml`. |
| `LegendreP2/Finite2/` | Generated finite-prefix source files provided by the pinned archive above. |
| `LegendreP2/Final/Merged.lean`, `LegendreP2/Assembly/` | Earlier assembly theorems reused by the current proof. |
