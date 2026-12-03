# Status of the Lean formalization

## 0. Update of 2026-12-03 (current state)

The current entry point is `lean/LegendreP2/Final/Merged.lean`:

```lean
theorem main (h : LegendreInputs.Dusart56)
    (gap161to184 : Paid 161 184) (gap190to198 : Paid 190 198) (gap200to230 : Paid 200 230)
    (gap232to254 : Paid 232 254) (gap258to265 : Paid 258 265) : LegendreAlmostPrime
```

with

```lean
def ConsecutiveSquares.WindowUnion.Paid : ℚ → ℚ → Prop :=
  fun a b => ∀ (n : ℕ), 1 ≤ n → ↑a ≤ Skeleton.logX n → Skeleton.logX n ≤ ↑b → Skeleton.Good n
-- logX n = Real.log (n ^ 2);  Good n = ∃ a, n ^ 2 < a ∧ a < (n + 1) ^ 2 ∧ cardFactors a ≤ 2
```

(`Paid` in `Merged.lean` is an abbreviation of this.) Writing L = log(n²):

| Range of L | In Lean |
|---|---|
| L ≤ 161 (finite range, S9 and the start of S8) | proved |
| (161,184) | **open** (hypothesis `gap161to184`) |
| [184,190] | proved |
| (190,198) | **open** (hypothesis `gap190to198`) |
| [198,200] | proved |
| (200,230) | **open** (hypothesis `gap200to230`) |
| [230,232] | proved |
| (232,254) | **open** (hypothesis `gap232to254`) |
| [254,258] | proved |
| (258,265) | **open** (hypothesis `gap258to265`) |
| [265,339] | proved |
| L ≥ 339, including the infinite range | proved |

How it is built. Every window theorem in `lean/Work/` is proved for an arbitrary
`pe : LegendreInputs.PrimeEstimates`; `Merged.fromEstimates` joins them, and `Merged.main` instantiates
`pe` with `Assembly.derive h`, the prime estimates derived in Lean from `Dusart56` (task F8, unchanged).
The window proofs establish the statement on their ranges directly; they do not replay the Python
certificates one by one, and for several ranges they use their own row tables and numerical bookkeeping.

Audit (2026-12-02):

- built from source: `lake build LegendreP2.Final.Merged`, about 14,500 jobs, exit 0;
- `#print axioms LegendreP2.Merged.main`: `[propext, Classical.choice, Quot.sound]`;
- a traversal of all 938,465 constants used by the proof of `main` found none whose name refers to RH, GRH,
  zeta zeros or to any library outside Mathlib;
- the sources under `lean/Work/` contain no `sorry`, `axiom`, `native_decide`, `ofReduceBool`, `unsafe`,
  `implemented_by` or `extern`.

Not done:

- Lean proofs of the five windows above;
- an independent second-kernel replay of `Merged.main`. Its closure was exported (936,763 declarations,
  only the three standard axioms), but the replay with con-ron was stopped before completion.

Everything below this section describes the state of 2026-11-30 (the reduction `main_modulo`) and is kept
for the record.

**The formalization is not complete.** The target `theorem main (h : Dusart56) : LegendreAlmostPrime` has
not been proved in Lean. What exists, compiles and has been audited is

```lean
theorem main_modulo (h : LegendreInputs.Dusart56) (rest : Remaining) : LegendreAlmostPrime
```

where `Remaining` is a structure with 22 explicitly listed fields (numerical-certificate statements for
individual sieve rows and cells). None of the 22 fields is supplied inside the assembly project. Two of
them (`s5Roots`, `s5Marks`) have since been proved in a separate directory of this tree (`Proofs/H27b`) but
are not yet wired into the assembly; the other 20 are open, with partial progress described below.
All general lemmas (sieve identities, weights, Fourier estimates, prime estimates, row geometry, ledger
and assembly) are proved without `sorry`.

Everything below is dated 2026-11-30. Lean `v4.35.0`, Mathlib revision
`56a005855ea17e0b0958f73ec801ae140b0a1679`. Paths starting with `lean/` and `docs/` are relative to the
repository root. The per-task reports cited as `docs/task_reports/<name>.md` are in Chinese and are the
primary record; local paths inside them refer to the original working tree. Statements quoted in code
blocks are copied from the Lean sources. Where a fact comes only from a report and was not re-derived
from the sources for this document, it is marked "as reported in".

## 1. Statements

### 1.1 Target

`lean/LegendreP2/Statement.lean` (the whole declaration):

```lean
open ArithmeticFunction in
/-- Between any two consecutive positive squares there is an integer with at most
two prime factors, counted with multiplicity. -/
def LegendreAlmostPrime : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ a : ℕ, n ^ 2 < a ∧ a < (n + 1) ^ 2 ∧ cardFactors a ≤ 2
```

`cardFactors` is Mathlib's `ArithmeticFunction.cardFactors` (Ω). The intended final theorem is
`theorem main (h : Dusart56) : LegendreAlmostPrime`. A theorem with that name and shape exists only in the
skeleton (`lean/LegendreP2/Skeleton/Main.lean`, `LegendreP2.Skeleton.main (h : Dusart56) : LegendreAlmostPrime`),
where it depends on `sorryAx` (as reported in `docs/task_reports/F1_lean_design.md` and
`reviews/V10_review_skeleton`). It is kept for reference and is not imported by the assembly.

### 1.2 The external input `Dusart56`

There are two definitions, proved equivalent.

`lean/LegendreP2/Inputs.lean`, namespace `LegendreP2`:

```lean
def primesLE (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter Nat.Prime

noncomputable def primeH (x : ℝ) : ℝ :=
  ∑ p ∈ primesLE ⌊x⌋₊, (p : ℝ)⁻¹

noncomputable def mertensConstant : ℝ :=
  Real.eulerMascheroniConstant +
    ∑' p : {p : ℕ // Nat.Prime p},
      (Real.log (1 - ((p.val : ℝ)⁻¹)) + (p.val : ℝ)⁻¹)

noncomputable def reciprocalBound (c x : ℝ) : Prop :=
  |primeH x - Real.log (Real.log x) - mertensConstant| ≤ c / (Real.log x)^3

/-- Dusart (2018), Theorem 5.6, journal p. 243. -/
def Dusart56 : Prop :=
  ∀ x : ℝ, 2278383 ≤ x → reciprocalBound (1 / 5) x
```

`lean/LegendreP2/Skeleton/Inputs.lean`, namespace `LegendreInputs` (line 19):

```lean
def Dusart56 : Prop := ∀ x : ℝ, 2278383 ≤ x → reciprocalBound (1/5) x
```

The bridge is `lean/LegendreP2/Proofs/G03/Bridge.lean`:

```lean
theorem dusart56_iff : LegendreInputs.Dusart56 ↔ LegendreP2.Dusart56
```

`Dusart56` is a hypothesis of the theorems, not an `axiom`. It is the statement of Dusart,
*Ramanujan J.* 45 (2018), Theorem 5.6. See `docs/EXTERNAL_INPUT.md` for its status in the literature.

### 1.3 The assembled theorem

`lean/LegendreP2/Assembly/Main.lean`, namespace `LegendreP2.Assembly`, `open Skeleton`:

```lean
/-- Outstanding jobs when S9 starts at the left endpoint of row `first`. -/
structure RemainingFrom (first : Fin 38) extends LowRemaining first, HighRemaining

/-- Row 16 in zero-based indexing starts at 40. -/
abbrev Remaining := RemainingFrom 16

theorem main_modulo (h : LegendreInputs.Dusart56) (rest : Remaining) : LegendreAlmostPrime :=
  main_at_seam 16 (by decide) 485165196 LegendreP2.Finite.seam_range currentSeam h rest

theorem main_modulo_dusart (h : LegendreP2.Dusart56) (rest : Remaining) : LegendreAlmostPrime :=
  main_modulo (dusart56_iff.mpr h) rest
```

Other entry points in the same file (statements only):

```lean
theorem main_of_windows (first : Fin 38) (cutoff : ℕ)
    (finitePart : ∀ n : ℕ, 1 ≤ n → n < cutoff → Good n)
    (seam : ∀ n : ℕ, cutoff ≤ n → ((Proofs.G25.frozenRow first).band.lo : ℝ) ≤ logX n)
    (low : ∀ n : ℕ, 1 ≤ n → ((Proofs.G25.frozenRow first).band.lo : ℝ) ≤ logX n →
      logX n ≤ 130 → Good n)
    (high : ∀ n : ℕ, 1 ≤ n → 130 ≤ logX n → Good n) : LegendreAlmostPrime

theorem main_at_seam (first : Fin 38) (hfirst : 16 ≤ first.val) (cutoff : ℕ)
    (finitePart : ∀ n : ℕ, 1 ≤ n → n < cutoff → Good n)
    (seam : ∀ n : ℕ, cutoff ≤ n → ((Proofs.G25.frozenRow first).band.lo : ℝ) ≤ logX n)
    (h : LegendreInputs.Dusart56) (rest : RemainingFrom first) : LegendreAlmostPrime

theorem main_of_receipts (h : LegendreInputs.Dusart56)
    (low : LegendreInputs.PrimeEstimates → LowReceipts 16)
    (positive : LegendreInputs.PrimeEstimates → ∀ (stage : UpperStage) (r : BandRow),
      r ∈ stage.rows → ∃ p : PositiveReceipt, PositiveRegistration r p)
    (negative : LegendreInputs.PrimeEstimates → ∀ (stage : UpperStage) (r : BandRow),
      r ∈ stage.rows → ∃ p : OuterPlan, NegativeRegistration r p) : LegendreAlmostPrime
```

How `main_modulo` splits the integers (L denotes `logX n = Real.log ((n : ℝ)^2)`):

| Range | Source of the witness | Lean status |
|---|---|---|
| 1 ≤ n < 485165196 (L < 40) | `LegendreP2.Finite.seam_range` (`lean/LegendreP2/Finite/SeamRange.lean`) | proved, no hypotheses |
| n ≥ 485165196 ⇒ L ≥ 40 | `seam_lower_40` (`lean/LegendreP2/Assembly/Seam.lean`) | proved |
| 40 ≤ L ≤ 130 (stage S9, rows 16–37 of 38, zero-based) | `s9From` with `rest.toLowRemaining` | reduced to 4 fields |
| L ≥ 130 (stages S8, S7, S5; 54 + 17 + 9 = 80 rows) | `Assembly.upperRay` with `rest.toHighRemaining` | reduced to 18 fields |

### 1.4 The structure `Remaining` (22 fields)

`Remaining = RemainingFrom 16` extends `LowRemaining 16` (4 fields) and `HighRemaining`, which extends
`HighPositiveRemaining` (5 fields) and `HighNegativeRemaining` (13 fields). 21 fields are propositions;
`plans` is data (`RowId → OuterPlan`), so `Remaining` lives in `Type`.

`lean/LegendreP2/Assembly/LowRemaining.lean` (`open LegendreP2.Skeleton LegendreP2.Proofs.G25`):

```lean
def hybridIndex (first : Fin 38) (j : Fin (7 - (first.val - 31))) : Fin 7 :=
  ⟨j.val + (first.val - 31), by have := j.isLt; omega⟩

structure LowRemaining (first : Fin 38) : Prop where
  root : ∀ j, LegendreInputs.PrimeEstimates → RosserAPI → ColumnJob (hybridIndex first j) .root
  marked : ∀ j, LegendreInputs.PrimeEstimates → RosserAPI → ColumnJob (hybridIndex first j) .marked
  wheels : ∀ i : Fin 38, first.val ≤ i.val →
    (type_of% wheelMask_bound) → (type_of% wheelLP_bound) →
    (type_of% wheelCap_sound) → RemainingWheelJobs i
  squares : ∀ i : Fin 38, first.val ≤ i.val →
    LegendreInputs.PrimeEstimates → SelbergAPI → RemainingSquareJobs i
```

`lean/LegendreP2/Assembly/HighRemaining.lean` (`open Skeleton Proofs.G27 Proofs.G28`):

```lean
structure HighPositiveRemaining : Prop where
  s5Roots : ∀ i, LegendreInputs.PrimeEstimates → RosserAPI → FourierAPI →
    TailControl → S5RootReplay i
  s5Marks : ∀ i, LegendreInputs.PrimeEstimates → RosserAPI → FourierAPI →
    TailControl → S5MarkedReplay i
  roots : ∀ i, i ≠ tightIndex → LegendreInputs.PrimeEstimates → RosserAPI →
    SelbergAPI → FourierAPI → MiddleRoot i
  marks : ∀ i, i ≠ tightIndex → LegendreInputs.PrimeEstimates → RosserAPI →
    SelbergAPI → FourierAPI → MiddleMarked i
  bads : ∀ i : MiddleIndex, i.val < 53 → SelbergAPI → MiddleBad i

structure HighNegativeRemaining where
  early : WithInputs EarlyLcmFees
  long : TightOddLongSamples
  three : OddFrontSample 3 1 tightOddLayerThree
  pairs : WithInputs TightOddPositivePairs
  point : WithInputs PointFees
  dc : WithInputs (TightSpectralFees true)
  ac : WithInputs (TightSpectralFees false)
  oddAC : WithInputs TightOddAC
  plans : RowId → OuterPlan
  checked : ∀ id, priorityPlan id = none → (plans id).check (rowAt id) = true
  prices : ∀ id, id ≠ row339 → ∀ m, WithInputs
    (CellPrices (rowAt id) ((priorityPlan id).getD (plans id)) m)
  square : ∀ id, id ≠ row339 → WithInputs
    (SquareOscillations (rowAt id) ((priorityPlan id).getD (plans id)))
  tree : ∀ id, id ≠ row339 → WithInputs
    (TreeOscillations (rowAt id) ((priorityPlan id).getD (plans id)))

structure HighRemaining extends HighPositiveRemaining, HighNegativeRemaining
```

Auxiliary abbreviations used above (`lean/LegendreP2/Proofs/G28/Rows.lean`, `Priorities.lean`,
`lean/LegendreP2/Proofs/G27/MiddleData.lean`, `Tight.lean`, `S5Data.lean`):

```lean
abbrev RowId := (stage : UpperStage) × Fin stage.rows.length
abbrev WithInputs (P : Prop) : Prop :=
  LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → WheelAPI →
    FourierAPI → TailControl → P
def row339 : RowId := ⟨.s7, 0, by decide⟩
def middleRows : List BandRow := s8Rows ++ s7Rows
abbrev MiddleIndex := Fin middleRows.length
abbrev tightIndex : MiddleIndex := ⟨54, by decide⟩
abbrev S5Index := Fin 9
```

The hypotheses of the form `PrimeEstimates`, `RosserAPI`, `SelbergAPI`, `WheelAPI`, `FourierAPI`,
`TailControl`, and the three `type_of%` wheel statements are already proved in the assembly
(`Assembly.derive`, `rosserAPI`, `selbergAPI`, `wheelAPI`, `fourierAPI` in
`lean/LegendreP2/Assembly/Analytic.lean`; `G26.tail_power`; `G24.wheelMask_bound`, `wheelLP_bound`,
`wheelCap_sound`). They appear in the field types only so that a proof of a field may use them.

Field by field. "Certificate" names the directory of the informal (Python/Arb) certificate for the
stage; see `docs/COMPUTATIONAL_EVIDENCE.md`. Row numbers for S9 are zero-based Lean indices
(the reports' 1-based "row k" is index k−1). Progress figures are as reported in the cited task
reports unless a Lean check is stated.

| # | Field | Meaning | L-range | Certificate | Progress |
|---:|---|---|---|---|---|
| 1 | `root` | For each of the 7 hybrid S9 rows: a signed odd polynomial minorising the root part of the weight on every real window of the row, with main term and fee within the frozen row prices (`ColumnJob _ .root`, `Proofs/G25/Positive.lean`). Skeleton leaf L7. | 105 ≤ L ≤ 130 (indices 31–37) | `certificates/S9_below_130` | Open. Reduced to two families of lower bounds on 800 closed intervals, checked outside Lean and still passed as explicit hypotheses in Lean (`docs/task_reports/H25_negcells.md`). `H25A_rows.md` reports 4/4 whole columns of its rows verified. |
| 2 | `marked` | Same for the marked part (`ColumnJob _ .marked`). Leaf L7. | 105 ≤ L ≤ 130 | `certificates/S9_below_130` | Open, same state as `root`. |
| 3 | `wheels` | For each S9 row from index 16 on: the wheel-count job of every frozen outer cell that uses the wheel recipe, is not a short cell and is not among the already paid priority cells (`RemainingWheelJobs`, `Proofs/G25/PriorityProfile.lean`). Leaf L9. | 40 ≤ L ≤ 130 (indices 16–37, 22 rows) | `certificates/S9_below_130` | Open. Of 23,061 original cells in these 22 rows (wheel and square together), 5,464 are proved in Lean cell by cell: wheel cells paid 4,128, remaining 4,712; no row is fully paid (`H25_negcells.md`). Further cells in `H25A_rows.md` (1,745 of 4,531 cells of its four rows, including the H25 baseline) and `H25B_rows.md` (row [122,125]: 360 of 1,327). The H25 theorems are stated on a row-receipt interface (`PaidIndex`, `FrozenRowReceipt`) that feeds `main_of_receipts`, not this field directly (`J1_assembly.md`). |
| 4 | `squares` | For each S9 row from index 16 on: the Selberg-square job of every remaining frozen outer cell (`RemainingSquareJobs`, `Proofs/G25/LowOuter.lean`). Leaf L9. | 40 ≤ L ≤ 130 | `certificates/S9_below_130` | Open. Square cells paid 1,336, remaining 12,885 (`H25_negcells.md`). |
| 5 | `s5Roots` | For each of the 9 S5 rows: a model with base, per-cell, main and error bounds for the root column (`S5RootReplay`, `Proofs/G27/S5Columns.lean`). Leaf U1a. | L ≥ 468 (rows [468,469] … [950,∞)) | `certificates/S5_greaves_end_to_end` | **Proved elsewhere in this tree, not yet wired in.** `LegendreP2.Proofs.H27b.rootRows` (`lean/LegendreP2/Proofs/H27b/RootAll.lean`) has exactly this type; checked today, axioms `[propext, Classical.choice, Quot.sound]` (`docs/AXIOMS_main_modulo.txt`, step 4). |
| 6 | `s5Marks` | Same for the marked column (`S5MarkedReplay`). Leaf U1b. | L ≥ 468 | `certificates/S5_greaves_end_to_end` | **Proved elsewhere, not yet wired in.** `LegendreP2.Proofs.H27b.markedRows` (`Proofs/H27b/MarkedAll.lean`); same check. |
| 7 | `roots` | Root-column job `RootJob (middleRow i) (middleReceipt i)` for each of the 71 S8/S7 rows except the tight row [339,340] (index 54), which is proved. Leaf U1d. | 130 ≤ L ≤ 468 (70 rows) | `certificates/S8_close_seam`, `certificates/S7_close_to_130` | Open. `H27a_pos_s78.md`: of 193 dispatched items (root, marked and bad columns together) 163 are compiled and axiom-checked (S8 131/161, S7 32/32); 55 of 70 rows have all their columns done. The H27a Lean sources are not in this release tree. |
| 8 | `marks` | Marked-column job `MarkedJob …` for the same 70 rows. Leaf U1d. | 130 ≤ L ≤ 468 | same | Open; see `roots`. |
| 9 | `bads` | Bad-square job `BadSquareJob …` for middle rows with index < 53 (the other 18 bad-square columns are proved in G27). Leaf U1d. | S8 rows 0–52 (130 ≤ L ≤ 325, the left endpoint of row 53 being [325,339] as reported in `R28_redesign.md`) | `certificates/S8_close_seam` | Open; see `roots`. |
| 10 | `early` | Tight row [339,340]: square tariffs on the lcm blocks with index < 43 (`EarlyLcmFees`, `Proofs/G28/TightRemaining.lean`). Leaf U2t. | 339 ≤ L ≤ 340 | `certificates/S7_close_to_130` | Open. `H28_upperneg_checker.md` reports partial proof: the row's whole `NegativeRegistration` "is still being verified". The H28 Lean sources are not in this release tree. |
| 11 | `long` | Tight row: front-table samples for the odd Rosser tree at the supplied 180-bit heights (`TightOddLongSamples`, `Proofs/G28/OddBlocks.lean`). | 339 ≤ L ≤ 340 | same | Open. `H28_upperneg_checker.md` reports the 41,232-segment front table used by 83 zero-pair cells as paid. |
| 12 | `three` | Tight row: one front-table sample, `OddFrontSample 3 1 tightOddLayerThree`. | 339 ≤ L ≤ 340 | same | Open in the assembly. |
| 13 | `pairs` | Tight row: positive pair rates of the odd tree (`TightOddPositivePairs`). | 339 ≤ L ≤ 340 | same | Open. |
| 14 | `point` | Tight row: per-prime height jobs on the pointwise blocks with index < 163 (`PointFees`). | 339 ≤ L ≤ 340 | same | Open. `H28_upperneg_checker.md`: P-ABS 119/119 cells proved; P-W 212/286; P-SQ partly compiled. |
| 15 | `dc` | Tight row: constant-frequency spectral fees of the square blocks (`TightSpectralFees true`, `Proofs/G28/TightSpectrum.lean`). | 339 ≤ L ≤ 340 | same | Open in the assembly. `H28_upperneg_checker.md`: 84 constant-frequency prices proved in Lean. |
| 16 | `ac` | Tight row: non-zero-frequency spectral fees (`TightSpectralFees false`). | 339 ≤ L ≤ 340 | same | Open. |
| 17 | `oddAC` | Tight row: non-zero-frequency fees of the odd tree (`TightOddAC`, `Proofs/G28/TightOddSpectrum.lean`). | 339 ≤ L ≤ 340 | same | Open in the assembly. `H28_upperneg_checker.md`: `tightTreeOsc_checked` pays all odd-tree oscillations. |
| 18 | `plans` | Data: an outer plan for each of the 80 upper rows. Four priority rows ([226,228], [339,340], [468,469], [950,∞)) have fixed checked plans in `Proofs/G28/PriorityPlans.lean`; `plans` matters for the other 76. | L ≥ 130 | S8, S7, S5 certificates | Open: no Lean plans for the 76 rows. `R28_redesign.md` proposes replacing the 80-row table instead. |
| 19 | `checked` | The Boolean skeleton check of each non-priority plan evaluates to `true`. | L ≥ 130, 76 rows | same | Open. |
| 20 | `prices` | Per-prime price of every fine cell of every row except [339,340], for every outer method (`CellPrices`, `Proofs/G28/Rows.lean`). | L ≥ 130, 79 rows | same | Open. For [468,469], `H28_upperneg_checker.md` reports 46 absolute square blocks (181/181 cells) and 119 full-support Fourier square blocks (791 cells) proved; no other row started. |
| 21 | `square` | Whole-block signed oscillation of every Selberg-square block, same 79 rows (`SquareOscillations`). | L ≥ 130 | same | Open. |
| 22 | `tree` | Whole-block signed oscillation of every odd-tree block, same 79 rows (`TreeOscillations`). | L ≥ 130 | same | Open. `H28_upperneg_checker.md`: 44 F-ROS blocks of [468,469] pass the checker. |

Sizes, as reported in `docs/task_reports/R28_redesign.md` and `G28_upperneg.md`: the 80 upper rows
comprise about 192,920 cells plus oscillations; the tight row alone has 175 blocks, 2,007 heights and
112 whole-block oscillations. `docs/FORMALIZATION_OBSTACLE.md` discusses why these are expensive to
replay in the kernel.

Finite prefix and the seam. The assembly uses the seam L = 40. A longer finite prefix has been
proved in a separate workspace that is **not** part of this release tree (`LegendreP2.Finite2`, about
446 MB of generated Lean up to L = 66): as reported in `docs/task_reports/F2b_extend_seam.md`,
`seam_range_66` covers every `n < 214643579785917` and has been replayed by an independent kernel;
the same report states that `seam_range_70` (`n < 1586013452313431`) compiles under Lake but had no
completed independent replay. No theorem in this tree instantiates `main_at_seam` with that prefix. If
it were instantiated at the row starting at 66 (index 23), the quantifier `first.val ≤ i.val` in
`wheels` and `squares` would drop rows 16–22.

## 2. Module tree

Counts are `*.lean` files and physical lines in `lean/LegendreP2/` (861 files, 145,746 lines in total).
"Unconditional" means: no `sorry`, and no hypotheses beyond those of the corresponding skeleton
statement. Several statements legitimately take `Dusart56` or interface structures as hypotheses.

| Path | Origin | What it contains | Files | Lines | Unconditional? |
|---|---|---|---:|---:|---|
| `Statement.lean` | — | `LegendreAlmostPrime` | 1 | 15 | definition |
| `Inputs.lean` | F8 | `LegendreP2.Dusart56` and the derived prime-estimate interfaces (definitions) | 1 | 68 | definitions |
| `Skeleton/` | F1 | The original skeleton: definitions of windows, weights, rows, receipts, the row tables (38 + 80 rows), 103 named theorems of which 67 are `sorry` leaves and 36 are assembly steps; `Skeleton.main` | 19 | 2,063 | **No** (67 `sorry`; kept for reference) |
| `Finite/` | F2 | Finite prefix: every `1 ≤ n < 485165196` by prime-chain certificates (`seam_range`), plus earlier cutoffs | 18 | 5,807 | yes |
| `Greaves/` | F3 | Pointwise Greaves-weight detection lemma, Buchstab expansion | 11 | 1,293 | yes |
| `Interval/` | F4 | Rational interval arithmetic for exp, log, π, γ, roots; the `interval_cert` tactic | 14 | 1,044 | yes |
| `Vaaler/` | F5 | Vaaler's trigonometric approximation of the sawtooth | 11 | 991 | yes |
| `Selberg/` | F6 | Selberg Λ² optimal square | 7 | 516 | yes |
| `Rosser/` | F7 | Rosser tags, pointwise sieve bounds | 6 | 630 | yes |
| `Primes/` | F8 | Explicit prime estimates below and above 2278383; consequences of `Dusart56` | 57 | 17,222 | yes; `Dusart56` is an explicit hypothesis where used |
| `Proofs/G01`, `G02` | G01, G02 | Leaves N1–N3; N4, C3b, C3d | 3 + 3 | 147 + 128 | yes |
| `Proofs/G03` | G03 | Leaves A2, I1–I6; `derive : Dusart56 → PrimeEstimates`; `dusart56_iff` | 13 | 1,101 | yes (with `Dusart56` where the skeleton has it) |
| `Proofs/G06`–`G09` | G06–G09 | Leaves W0, W1; W2, W3; P4a, P4b; R1a, R1b | 4 + 6 + 4 + 4 | 273 + 614 + 129 + 131 | yes |
| `Proofs/G10`, `G11` | G10, G11 | Leaf R23; leaves R4, R25, F3 and `lossLayer64_bound` | 17 + 12 | 2,046 + 2,276 | yes |
| `Proofs/G12`–`G16` | G12–G16 | Leaves G1 (G3 is proved in `Assembly/AnalyticSingleton.lean`); G2a, G2b; G4a–c; G5; F2a–c | 3 + 14 + 7 + 11 + 5 | 151 + 1,711 + 701 + 1,083 + 637 | yes |
| `Proofs/G17`–`G20` | G17–G20 | Leaves B1; B2, B3a, B4b; B3b, B4a; B5a, B5b, B6 | 3 + 16 + 6 + 9 | 101 + 1,875 + 784 + 814 | yes |
| `Proofs/G21`, `G22` | G21, G22 | Leaf T2a; leaves T1a, T2b, L8, T1b, U2k | 1 + 7 | 78 + 402 | yes |
| `Proofs/G23` | G23 | Leaves L1, L2 verbatim; L5 (`allTagColumns`) with cell certificates as hypotheses; the tight S9 row | 17 | 1,496 | L1, L2 yes; L5 conditional |
| `Proofs/G24` | G24 | Leaves F1a, F1b, L3, L4, L6 | 40 | 8,851 | yes |
| `Proofs/G25` | G25 | Leaves L7, L9 reduced to explicit column and cell jobs; frozen receipts for 38 rows | 58 | 9,917 | **conditional** |
| `Proofs/G26` | G26 | Leaf T2c (`tail_power`) | 1 | 34 | yes |
| `Proofs/G27` | G27 | Leaf U1c verbatim; U1a, U1b, U1d reduced; tight row [339,340] positive part end to end | 79 | 15,199 | U1c yes; U1a, U1b, U1d **conditional** |
| `Proofs/G28` | G28 | Leaf U2t reduced to plans, cell prices and oscillations; four priority plans checked | 101 | 18,218 | **conditional** |
| `Proofs/H23` | H23 | S9 positive columns (root and marked) for rows with 40 ≤ L ≤ 105: `columns_from_40`, `window_columns_40_105` | 82 | 20,068 | yes |
| `Proofs/H25` | H25 | S9 negative cells: 5,464 of 23,061 cells, row-receipt interface; not imported by the assembly | 90 | 15,566 | partial (individual theorems unconditional or with explicit hypotheses, as reported in `H25_negcells.md`) |
| `Proofs/H27b` | H27b | S5 positive columns: `rootRows`, `markedRows`, and U1a, U1b in skeleton form; not imported by the assembly | 89 | 10,765 | yes |
| `Assembly/` | J1 | `main_modulo`, `main_modulo_dusart`, `main_at_seam`, `main_of_receipts`, `main_of_windows`; the seam at 40; `Remaining`; the two axiom-audit files | 10 | 801 | conditional on `Remaining` (and `Dusart56`) |

Import closure of `LegendreP2.Assembly.Main` (computed from the `import` lines of the release tree):
584 project modules, 113,129 lines. It contains 18 of the 19 `Skeleton` modules (all except
`Skeleton/Main.lean`), because the proofs reuse the skeleton's definitions and its 36 already-proved
statements. It does not contain `Proofs/H25` or `Proofs/H27b`. Every `import LegendreP2.…` in the tree
resolves to a file in the tree. The library root `lean/LegendreP2.lean` imports only
`LegendreP2.Statement`, so a bare `lake build` builds only the statement; the targets must be named
(section 5).

## 3. The 67 skeleton leaves

The skeleton (`lean/LegendreP2/Skeleton/`, indexed in `docs/SKELETON_INDEX.md`) has 67 `sorry` leaves.
For this document each leaf was compared with its delivered theorem by elaborating
`example : type_of% <skeleton leaf> := <delivered theorem>` (raw record: `docs/AXIOMS_main_modulo.txt`,
steps 4 and 5). The 67 delivered theorems are those listed, in index order, in
`lean/LegendreP2/Assembly/AuditLeaves.lean`; each has axioms `[propext, Classical.choice, Quot.sound]`.

**Proved with the skeleton's exact type in the assembly project: 60 leaves.**

| Group | Leaves (index: Lean name) |
|---|---|
| G01 | N1 `expLowerSum_sound`, N2 `expBox_sound`, N3 `checkOp_sound` |
| G02 | N4 `primeBitOK_sound`, C3b `directPrefixData`, C3d `primeBlock_sound` |
| G03 | A2 `seam_bounds`, I1 `finitePrimeChecks`, I2 `endpointTiers`, I3 `productCorrection`, I4 `productEstimates`, I5 `globalPrimeCount`, I6 `halfBoxEstimate` |
| G06 | W1 `greaves_pointwise`, W0 `greaves_nonneg` |
| G07 | W2 `buchstab_diagonal`, W3 `bad_square_bound` |
| G08 | P4a `hybrid_record`, P4b `hybrid_ratio` |
| G09 | R1a `rosser_pointwise`, R1b `first_failure` |
| G10 | R23 `averaged_boundary` |
| G11 | R4 `envelope_tail`, R25 `tag_support`, F3 `smooth_support_count` |
| G12 | G1 `optimal_square` |
| Assembly | G3 `joint_singleton` (`Assembly/AnalyticSingleton.lean`; the G12 delivery lacked the named theorem, as reported in `J1_assembly.md`) |
| G13 | G2a `full_gram`, G2b `restricted_gram` |
| G14 | G4a `lcm_group`, G4b `gcd_separate`, G4c `lcm_box_L2` |
| G15 | G5 `signed_moments` |
| G16 | F2b `lattice_smooth`, F2c `phase_block`, F2a `residue_mass` |
| G17 | B1 `vaalerBound` |
| G18 | B2 `oddPoisson_bound`, B3a `oddStationary_bound`, B4b `oddSingle_bound` |
| G19 | B3b `spacing_bound`, B4a `weightedSingle_bound` |
| G20 | B5a `originalHard_bound`, B5b `hardFourier_bound`, B6 `smoothFourier_bound` |
| G21 | T2a `band_geometry` |
| G22 | T1a `combineOuter`, T2b `freezeAbel`, L8 `block_of_singletons`, T1b `block_of_signed`, U2k `highKnotSound` |
| G23 | L1 `finiteTagDomain`, L2 `continuousTagRatio` |
| G24 | F1a `wheelMask_bound`, F1b `wheelLP_bound`, L3 `wheelCap_sound`, L4 `squareSplit_sound`, L6 `allTagBadCap` |
| G26 | T2c `tail_power` |
| G27 | U1c `s5BadPrices` |

Some of these leaves take other leaves as explicit hypotheses in the skeleton itself (for example
B4a takes B3b); "exact type" means the delivered theorem has the same hypotheses and conclusion as the
skeleton leaf.

**Not proved with the skeleton's type in the assembly project: 7 leaves.** The delivered theorem has
extra explicit hypotheses.

| Leaf | Delivered theorem | How the assembly handles it | `Remaining` fields |
|---|---|---|---|
| L5 `allTagColumns` | `Proofs.G23.allTagColumns` (hypotheses: root and marked cell certificates) | Not used. For the rows the assembly needs (indices 16–30, 40 ≤ L ≤ 105) both columns are proved without hypotheses by `Proofs.H23.columns_from_40`. Rows below index 16 (L < 40) are covered by the finite prefix; L5 for those rows is not proved. | none |
| L7 `hybridLowGrant` | `Proofs.G25.hybridLowGrant` | reduced | `root`, `marked` |
| L9 `lowOuterReceipts` | `Proofs.G25.lowOuterReceipts` | reduced, restricted to rows from index 16 | `wheels`, `squares` |
| U1a `s5RootPrices` | `Proofs.G27.s5RootPrices` | reduced | `s5Roots` |
| U1b `s5MarkedPrices` | `Proofs.G27.s5MarkedPrices` | reduced | `s5Marks` |
| U1d `middlePositiveTable` | `Proofs.G27.middlePositiveTable` | reduced | `roots`, `marks`, `bads` |
| U2t `registerOuterPlan` | `Proofs.G28.registerOuterPlan` | reduced via `Proofs.G28.registerFromTariffs` | `early`, `long`, `three`, `pairs`, `point`, `dc`, `ac`, `oddAC`, `plans`, `checked`, `prices`, `square`, `tree` |

Field count: 2 + 2 + 1 + 1 + 3 + 13 = 22.

**Since the assembly was built:** U1a and U1b are proved with the skeleton's exact type in
`lean/LegendreP2/Proofs/H27b/Stage.lean` (`LegendreP2.Proofs.H27b.s5RootPrices`, `s5MarkedPrices`;
checked today in the H27b working copy, whose H27b sources are byte-identical to the release copy).
Counting those, 62 of the 67 leaves are proved verbatim somewhere in this tree, and 5 (L5, L7, L9, U1d,
U2t) are not. `Proofs/H27b` is not imported by `Assembly`, so `Remaining` still lists `s5Roots` and
`s5Marks`.

`reviews/V10_review_skeleton` is an adversarial review of the 67 leaf statements. As reported there,
60 leaves passed the statement review, 7 were left undecided with respect to the full conclusion, and
no counterexample to a frozen statement was found.

## 4. The five acceptance criteria

The criteria are those of the project (`tasks/COMMON_LEAN.md` in the working tree, summarised here).

| # | Criterion | Today |
|---:|---|---|
| 1 | The statement uses only Mathlib definitions. | **Met.** `LegendreAlmostPrime` uses `ℕ`, powers, order and `ArithmeticFunction.cardFactors` only. `Dusart56` is stated with `Nat.Prime`, `Finset`, `Real.log`, `Real.eulerMascheroniConstant`, `tsum` through four project `def`s quoted in 1.2. |
| 2 | It compiles and passes cross-checking by several kernels. | **Met for `main_modulo`, not for `main`.** `main_modulo` compiles; its closure was accepted by the Lean kernel and by one independent checker (section 6). The target `main` does not exist outside the skeleton. |
| 3 | What is proved is that statement. | **Not met.** What is proved is `Dusart56 → Remaining → LegendreAlmostPrime`. The conclusion is the frozen `LegendreAlmostPrime`; the extra hypothesis `Remaining` is not discharged. |
| 4 | The proof is valid: no `sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `@[extern]`; `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound`. | **Met for `main_modulo` and every audited theorem; not met for the tree as a whole.** `#print axioms` gives exactly the three axioms for `main_modulo`, `main_modulo_dusart` and all 130 audited declarations. The tree contains 67 `sorry`, all in `Skeleton/`, and 18 skeleton modules are imported by the assembly for their definitions, so the build prints `declaration uses 'sorry'` warnings. No `axiom` declaration, `native_decide`, `unsafe`, `implemented_by` or `@[extern]` occurs anywhere (`docs/FORBIDDEN_SCAN.txt`). |
| 5 | It depends only on Mathlib; no literature result as a hypothesis except `Dusart56`. | **Met for dependencies; not met for hypotheses.** `lakefile.toml` requires only Mathlib. `main_modulo` has the additional hypothesis `Remaining`. Its fields are project-internal numerical statements, not literature results, but they are unproved. |

## 5. Building and auditing

Toolchain and dependency are pinned in `lean/lean-toolchain`, `lean/lakefile.toml` and
`lean/lake-manifest.json`. The release tree contains sources only.

```sh
cd lean
lake exe cache get                         # prebuilt Mathlib for the pinned revision (network)
lake build LegendreP2.Assembly.Main        # main_modulo and everything it uses
lake build LegendreP2.Assembly.AuditLeaves LegendreP2.Assembly.Audit   # prints 82 + 48 axiom lists
lake build LegendreP2.Proofs.H27b.Stage    # S5 positive columns (not imported by Assembly)
lake build LegendreP2.Proofs.H25.RowAssembly   # an H25 entry module (not imported by Assembly)
```

Do not run `lake update`; it would move Mathlib off the pinned revision.

To print the axioms of the assembled theorem, put the following in a file and run
`lake env lean <file>` from `lean/`:

```lean
import LegendreP2.Assembly.Main
#check @LegendreP2.Assembly.main_modulo
#print axioms LegendreP2.Assembly.main_modulo
#print axioms LegendreP2.Assembly.main_modulo_dusart
```

Expected output (recorded today in `docs/AXIOMS_main_modulo.txt`):

```
'LegendreP2.Assembly.main_modulo' depends on axioms: [propext, Classical.choice, Quot.sound]
'LegendreP2.Assembly.main_modulo_dusart' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Forbidden-construct scan (result recorded in `docs/FORBIDDEN_SCAN.txt`):

```sh
cd lean
for p in 'sorry' 'native_decide' 'axiom ' 'implemented_by' '@[extern' 'unsafe'; do
  echo "[$p]"; grep -rnF --include='*.lean' -e "$p" . | cut -d: -f1 | sort | uniq -c
done
```

Expected: `sorry` in 15 files under `LegendreP2/Skeleton/` (67 lines) and nowhere else; `axiom ` on two
comment lines; nothing for the other four. The tree uses `decide +kernel` heavily (5,325 lines in 341
files); that is evaluation by the kernel, not `native_decide`, and adds no axiom.

Build time. No from-scratch build of the release tree as a whole has been timed. Recorded figures:

- With all dependencies prebuilt, `lake build LegendreP2.Assembly.Main` took 194.50 s, and the ten
  `Assembly` modules 23–115 s each (as reported in `docs/task_reports/J1_assembly.md`).
- Today, in the working copy with prebuilt outputs, the same command was not a no-op: Lake rebuilt at
  least 14 project modules and finished in 4 min 35 s (9,630 jobs including Mathlib);
  `lake env lean` on the axioms file then took 28 s.
- Individual groups, first successful builds as reported: H23 12 rows 2,114 s plus 565 s shared prefix
  (`H23_cells.md`); H27b root columns 499 s, marked columns 447 s, dispatch modules 311 s
  (`H27b_pos_s5.md`); finite prefix to 485165196 170 s (`F2_finite_prefix.md`).
- The task agents built with `LEAN_NUM_THREADS=1` and one module at a time; several table modules use
  many GiB of memory. Expect a from-scratch build of the 584-module closure to take hours on one core.

Expected warnings: `declaration uses 'sorry'` from the `Skeleton` modules, and a module-format hint
from `Statement.lean` (as reported in `F1_lean_design.md`).

## 6. Independent kernel checks recorded by the task agents

Nothing in this section was re-run for this document; each line cites the report that records it.
The tools named in the reports are: `leanchecker --from-export` (the Lean default kernel replaying an
exported proof closure from an empty environment), `nanoda` (an independent Rust kernel, run with the
three axioms as a hard whitelist) and `con-ron --verified` (a second independent checker). No report
records a run of `lean4checker` under that name.

**The assembled theorem.** As reported in `docs/task_reports/J1_assembly.md`: the dependency closure of
`main_modulo`, `main_modulo_dusart` and `main_of_receipts` was exported (523,128,036 bytes, SHA-256
`975f5d852f5a3c97a7e23801af480b8f2fcd65ba4441f1dcedfe93b35bdbf672`); none of the 67 skeleton
placeholder names occurs in it; all exported axioms are among the three; `con-ron --verified --jobs=1`
accepted 74,925 declarations in 7,035.39 s, exit code 0. No `nanoda` or `leanchecker` run on this closure
is recorded. So the assembled closure has been checked by the Lean kernel (at build) and by one
independent checker.

**Components.**

| Component | Recorded checkers (declarations accepted where stated) | Report |
|---|---|---|
| F2 finite prefix (`seam_range`) | leanchecker; con-ron 7,465; nanoda | `F2_finite_prefix.md` |
| F2b extended prefix (not in this tree) | L = 43, 46: leanchecker and nanoda. Joint closure of the published interface at L = 58, 62, 66: nanoda. `LogBounds`: leanchecker, con-ron, nanoda. L = 70: Lake build only; one wheel table replayed by nanoda, con-ron failed on it with a stack overflow | `F2b_extend_seam.md` |
| F3 Greaves | nanoda (32 theorems) | `F3_greaves_pointwise.md` |
| F4 Interval | nanoda, con-ron (38 theorems) | `F4_interval_arith.md` |
| F5 Vaaler | nanoda 30,403 | `F5_vaaler.md` |
| F6 Selberg | nanoda, leanchecker | `F6_selberg_square.md` |
| F7 Rosser | leanchecker, con-ron 17,411 | `F7_rosser_tags.md` |
| F8 Primes | con-ron 47,495; nanoda 49,408 | `F8_prime_estimates.md` |
| G01 | nanoda; con-ron 15,854 | `G01_numeric.md` |
| G02 | leanchecker; con-ron 1,666 / 3,601 / 5,734 (three closures) | `G02_prefix.md` |
| G03 | con-ron 48,513; nanoda 50,453 | `G03_inputs.md` |
| G06 | nanoda 18,048 | `G06_greaves.md` |
| G07 | con-ron 27,355; leanchecker | `G07_buchstab.md` |
| G08 | con-ron 27,763; nanoda 29,280 | `G08_hybrid.md` |
| G09 | leanchecker; con-ron 17,218 | `G09_rosser.md` |
| G10 | leanchecker; con-ron 36,512 | `G10_tags.md` |
| G11 | nanoda | `G11_rossertable.md` |
| G12, G17, G26 | no independent checker recorded in the group report (their theorems are inside the J1 closure above) | `G12_selberg.md`, `G17_vaaler.md`, `G26_ray.md` |
| G13 | leanchecker; nanoda | `G13_gram.md` |
| G14 | nanoda 44,271 | `G14_biaxial.md` |
| G15 | nanoda 45,007; leanchecker | `G15_moments.md` |
| G16 | nanoda 43,415 | `G16_lattice.md` |
| G18 | leanchecker; nanoda 44,920 | `G18_poisson.md` |
| G19 | nanoda 28,135 and 17,026; con-ron 26,624 and 15,802 (two closures) | `G19_spacing.md` |
| G20 | nanoda 47,503; con-ron 45,525 | `G20_fourier.md` |
| G21 | con-ron 16,276; nanoda 17,498 | `G21_geometry.md` |
| G22 | nanoda 34,626; con-ron 32,874 | `G22_ledger.md` |
| G23 | nanoda 40,315 | `G23_s9pos.md` |
| G24 | con-ron 31,960; leanchecker | `G24_wheel.md` |
| G25 | Lean kernel replay of the export; con-ron 42,066. Two nanoda attempts ended in a stack overflow without a verdict | `G25_s9join.md` |
| G27 | con-ron 44,394 | `G27_upperpos.md` |
| G28 | con-ron 46,007; leanchecker. A full nanoda run was stopped near memory exhaustion | `G28_upperneg.md` |
| H23 | con-ron 44,422 | `H23_cells.md` |
| H25 | con-ron 49,490 | `H25_negcells.md` |
| H27b | con-ron 46,105 | `H27b_pos_s5.md` |

## 7. What was re-run for this document

On 2026-11-30, in the working copy whose Lean sources are byte-identical to `lean/` apart from the
added `Proofs/H25` and `Proofs/H27b`:

1. `lake build LegendreP2.Assembly.Main`: success.
2. `#print axioms` for `main_modulo` and `main_modulo_dusart`: `[propext, Classical.choice, Quot.sound]`.
3. `Assembly/AuditLeaves.lean` and `Assembly/Audit.lean` re-elaborated: 82 + 48 = 130 results, all
   with the same three axioms, no `sorryAx`.
4. The 67-leaf type comparison of section 3 (60 match, 7 do not).
5. In the H27b working copy: `rootRows` and `markedRows` have the types of the fields `s5Roots` and
   `s5Marks`; the two stage theorems have the skeleton types of U1a and U1b; three axioms each.
6. The text scan of `docs/FORBIDDEN_SCAN.txt` on the release tree.

Raw outputs: `docs/AXIOMS_main_modulo.txt`, `docs/FORBIDDEN_SCAN.txt`. The release tree itself (without
build outputs) was not built from scratch, and `Proofs/H25` was not rebuilt.
