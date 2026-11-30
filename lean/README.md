# LegendreP2 — Lean sources

Lean 4 + Mathlib development towards

```lean
theorem main (h : Dusart56) : LegendreAlmostPrime
```

**This formalization is not complete.** What compiles today is
`LegendreP2.Assembly.main_modulo (h : LegendreInputs.Dusart56) (rest : Remaining) : LegendreAlmostPrime`,
where `Remaining` lists 22 numerical-certificate fields that are not yet proved in the assembly.
The exact statements, the field list, the axiom audit and the state of each acceptance criterion are in
[`../docs/LEAN_STATUS.md`](../docs/LEAN_STATUS.md).

## Toolchain

- Lean `leanprover/lean4:v4.35.0` (`lean-toolchain`)
- Mathlib at revision `56a005855ea17e0b0958f73ec801ae140b0a1679` (`lakefile.toml`, `lake-manifest.json`)
- No other dependency. Do not run `lake update`.

## Build

This directory contains sources only (no `.lake`).

```sh
lake exe cache get                                  # prebuilt Mathlib for the pinned revision
lake build LegendreP2.Assembly.Main                 # main_modulo and its 584-module closure
lake build LegendreP2.Assembly.AuditLeaves LegendreP2.Assembly.Audit   # prints the axiom lists
lake build LegendreP2.Proofs.H27b.Stage             # S5 positive columns (separate from Assembly)
lake build LegendreP2.Proofs.H25.RowAssembly        # S9 negative cells, partial (separate from Assembly)
```

`LegendreP2.lean` imports only `LegendreP2.Statement`, so a bare `lake build` builds just the
statement; name the targets as above. A from-scratch build of the assembly closure has not been timed
as a whole; expect hours on one core and several GiB of memory for the large table modules. The build
prints `declaration uses 'sorry'` warnings from `LegendreP2/Skeleton/`: those modules are imported for
their definitions, and the sorried theorems are not used by `main_modulo` (its axioms are
`[propext, Classical.choice, Quot.sound]`; see `../docs/AXIOMS_main_modulo.txt`).

## Layout

| Path | Content |
|---|---|
| `LegendreP2/Statement.lean` | The target statement `LegendreAlmostPrime`. |
| `LegendreP2/Inputs.lean` | `LegendreP2.Dusart56` (Dusart 2018, Theorem 5.6) and prime-estimate interfaces. |
| `LegendreP2/Assembly/` | `main_modulo`, the structure `Remaining`, the seam at log(n²) = 40, axiom-audit files. |
| `LegendreP2/Skeleton/` | The original proof skeleton with 67 `sorry` leaves. Reference only; its definitions and proved steps are reused. |
| `LegendreP2/Finite/` | Finite range: every `1 ≤ n < 485165196`. |
| `LegendreP2/Greaves/`, `Interval/`, `Vaaler/`, `Selberg/`, `Rosser/`, `Primes/` | Foundational libraries: weighted-sieve detection, interval arithmetic, Vaaler's lemma, Selberg square, Rosser tags, explicit prime estimates. |
| `LegendreP2/Proofs/G01` … `G28` | Proofs of the skeleton leaves, one directory per task group. G25, G27, G28 and one theorem of G23 are conditional on explicit cell-level hypotheses. |
| `LegendreP2/Proofs/H23` | S9 positive columns for 40 ≤ log(n²) ≤ 105. |
| `LegendreP2/Proofs/H25` | S9 negative cells, partial. Not imported by `Assembly`. The `.py`, `.tsv` and `.md` files in this directory are its data generators, tables and working notes. |
| `LegendreP2/Proofs/H27b` | S5 positive columns (log(n²) ≥ 468), complete. Proves the `Remaining` fields `s5Roots` and `s5Marks`; not yet imported by `Assembly`. |

## Omitted: the extended finite range `LegendreP2.Finite2`

A longer finite prefix exists in a separate workspace: every `n < 214643579785917`
(log(n²) < 66), and, compiled but without a completed independent kernel replay, every
`n < 1586013452313431` (log(n²) < 70). It consists of machine-generated prime-chain certificates,
about 446 MB of Lean source up to 66 and about 1.6 GB up to 70, and is **not** included here. Nothing
in this tree depends on it; `main_modulo` uses the prefix `n < 485165196` in `LegendreP2/Finite/`.

It is regenerated from a small set of Python generators (python-flint required) described in
[`../docs/task_reports/F2b_extend_seam.md`](../docs/task_reports/F2b_extend_seam.md), section "复现":

- `generate_log_bounds.py` — the seam lemmas (`Finite2/LogBounds.lean`);
- `extend.py <L> --method <inverse|packed_fineinv|runs_inv> --jobs N --build`, then `publish.py <L>` —
  rows 43, 46 (`inverse`), 50, 54 (`packed_fineinv`), 58 (`runs_inv`);
- `run_rows.py <L> <L> --jobs N` — rows 62, 66 (`runs_local`) and 70 (`runs_literalwheel`);
- underlying generators: `chain_data.py` (prime chains), `prime_cert.py`, `wheel_cert.py`,
  `literal_residue.py`, `compact_multiple.py` (primality and trial-division certificates);
- entry point after generation: `lake build LegendreP2.Finite2.SeamRangeExt`
  (`seam_range_ext`, `seam_log_ext`); replay with `replay_rows.py`.

The generator scripts and the hand-written checker modules of `Finite2` (`PrimeCore`, `Packed`,
`PrimeFast`, `Runs`, `CachedRuns`, `WheelCover`, …) are in the original working tree of task F2b and
are not part of this release copy. The report records a file-by-file SHA-256 comparison of regenerated
against delivered certificates for every row (0 mismatches).
