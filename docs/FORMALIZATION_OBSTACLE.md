# Why the remaining numerical cells are hard to replay in the Lean kernel

Status date: 2026-11-30. Audience: readers who know Lean 4 / Mathlib and explicit sieve theory.

This note describes one specific obstacle. The Lean 4 development proves the general lemmas of the argument and assembles the main theorem *modulo* a record of numerical-certificate hypotheses. What is missing is the replay, inside the Lean kernel, of the numerical "cells" that the Python/Arb certificates check in seconds. The note explains, using only figures taken from the project's task reports, why that replay is not a matter of compute time alone.

**Source convention.** Every figure is followed by a tag in square brackets naming the report it comes from. The reports are in Chinese; identical copies are shipped in `docs/task_reports/<TASK>.md` (the originals are `tasks/<TASK>/REPORT.md` in the working tree).

| Tag | File | Status of the source |
|---|---|---|
| [J1] | `docs/task_reports/J1_assembly.md` | completed task |
| [G23] | `docs/task_reports/G23_s9pos.md` | completed task |
| [H23], [H23r2] | `docs/task_reports/H23_cells.md`; round-2 addendum `tasks/H23_cells/round2/REPORT.md` and `tasks/H23_cells/FINAL.md` (working tree only) | completed task |
| [G25] | `docs/task_reports/G25_s9join.md` | completed task (reduction to work orders) |
| [H25] | `docs/task_reports/H25_negcells.md` | completed task, result partial by design |
| [H25A] | `docs/task_reports/H25A_rows.md` | **interrupted task; report is partial** |
| [H25B] | `docs/task_reports/H25B_rows.md` | sub-session stopped; the file is a planner's summary of its final reply |
| [G28] | `docs/task_reports/G28_upperneg.md` | completed task (reduction plus partial payment) |
| [H28] | `docs/task_reports/H28_upperneg_checker.md` | **interrupted task; report is partial** ("currently in a partially proved state") |
| [R28] | `docs/task_reports/R28_redesign.md` | planner's summary of a sub-session's final reply; probes not independently reviewed |
| [H27a], [H27b] | `tasks/H27a_pos_s78/REPORT.md` (the shipped copy `docs/task_reports/H27a_pos_s78.md` is an older version), `docs/task_reports/H27b_pos_s5.md` | H27b complete; H27a partial |
| [F2], [F2b] | `docs/task_reports/F2_finite_prefix.md`, `docs/task_reports/F2b_extend_seam.md` | completed |
| [L0] | `docs/task_reports/L0_lean_blueprint.md` | planning document |

Figures marked "(floating point)" were reported as floating-point diagnostics by the source, not as certified bounds. Nothing in this note was re-measured for this note.

---

## 1. Setting

Write `L = log(n²)`. The proof covers `n ≥ 1` by a finite computation for small `n` and, for larger `n`, a weighted-sieve inequality certified on closed slabs ("rows") of `L`: S9 on `[18.75, 130]` (38 rows), S8 on `[130, 339]` (54 rows), S7 on `[339, 468]` (17 rows), S5 on `[468, ∞)` (9 rows).

On each row the certificate compares a **positive column** (lower-bound sieve: a root term and marked-prime terms) with a **negative column** (upper-bound sieves over an outer prime `q`, minus a bad-squares charge). The outer-prime axis is cut into **cells**. Each cell carries a frozen rational **height**: a claimed upper bound, valid for *every* admissible integer `n` in the row and *every* prime `q` in the cell, for the normalised sifted count of the quotient window. The row inequality is then an Abel (partial) summation of the heights against explicit prime-reciprocal estimates, plus, on the higher rows, block-level oscillation fees.

In Python each cell is "checked" by evaluating an analytic bound in Arb ball arithmetic and comparing it with the frozen height. In Lean the same cell is a universally quantified theorem about real integer windows, and the analytic bound itself must be a proved lemma whose hypotheses reduce to a kernel-checkable computation.

## 2. What is already proved in Lean

All statements below are kernel-checked theorems whose axiom footprint is `[propext, Classical.choice, Quot.sound]`, unless a hypothesis is listed explicitly.

- **Assembly.** `LegendreP2.Assembly.main_modulo (h : Dusart56) (rest : Remaining) : LegendreAlmostPrime`. At the time of [J1] `Remaining` had **22 fields**: 4 for S9, 5 for the high positive columns, 13 for the high negative columns. The closure of the three main entry points (74,925 declarations) was accepted by the independent kernel con-ron in 7,035 s [J1]. The single external analytic input is `Dusart56` (Dusart 2018, Thm 5.6) [J1].
- **Finite prefix.** `n < 11790` by prime witnesses and `n < 485,165,196 = ⌈e^20⌉` (L = 40) by two-prime chains [F2]. Extended to `n < 214,643,579,785,917 = ⌈e^33⌉` (**L = 66**) with an independent Nanoda replay of the full closure; default Lean has compiled up to L = 70 (`n < 1,586,013,452,313,431`), for which no independent replay is recorded [F2b].
- **S9 positive columns, 40 ≤ L ≤ 105.** `window_columns_40_105` gives, for every `n` with `40 ≤ log(n²) ≤ 105`, a table row containing the window and both the root-column and the marked-column lower bound at the frozen price; rows 17–31, 2,080 double cells, no hypotheses [H23], [H23r2].
- **S5 positive columns, including the infinite ray.** All 589 items of the nine S5 rows (417 root cells, 118 marked cells, 54 row bounds); the last row covers all `L ≥ 950` via a monotone tail bound; 46,105 declarations accepted by an independent kernel [H27b]. Whether the 22-field `Remaining` record has since been re-stated without the two S5 fields is not recorded in the reports read for this note.
- **S7/S8 positive columns.** 163 of 193 dispatched items compiled and audited (S7 32/32, S8 131/161); 30 items remain, namely root and marked columns of S8 rows M05–M19 [H27a]. These counts are from the newer working-tree version of the H27a report; the release `README.md` status table is more conservative for S7/S8, and we have not checked which of these modules are in the shipped `lean/` tree.
- **S9 negative cells (rows 17–38).** 5,464 of 23,061 original cells proved by index: 4,128 wheel cells and 1,336 square cells. No row is fully paid [H25].
- **Row 37, wheel method.** In the pilot row `[122,125]`, **360 of 1,327** cells are paid, all of them kernel proofs (175 from the [H25] baseline, 185 new: wheel cells 1047–1230 and 1304) [H25B].
- **High negative columns.** The tightest row, S7 `[339,340]`, has its complete plan frozen and its skeleton check `tightPlan.check tightRow = true` verified in the kernel; 1,178 of its 2,007 fine cells had real per-prime prices at [G28]. [H28] (interrupted) reports further payments on this row and on `[468,469]`, but no complete `NegativeRegistration` for either row.

## 3. What remains, by region

| Region | Rows | Cells / items | Proved in Lean | Source |
|---|---:|---|---|---|
| S9 negative, whole table (L9) | 38 | 36,301 cells | — | [G25] |
| S9 negative, rows 17–38 (seam at L = 40) | 22 | 23,061 = 580 short + 8,260 wheel + 14,221 square | 5,464; remaining 4,712 wheel + 12,885 square; 0 complete rows | [J1], [H25] |
| S9 negative, rows 24–38 (seam at L = 66) | 15 | 16,721 (sum of the per-row totals in the [G25] table; our addition) | subset of the above | [G25], [H25] |
| S9 hybrid positive (L7), `[105,130]` | 7 | 14 columns, reduced to two families of lower bounds on 800 closed intervals | external directed-rounding check passes; the two families are still explicit hypotheses in Lean | [H25] |
| Four-row batch 38/34/30/26 | 4 | 4,531 cells | 1,745 (wheel 1,293 / 1,302; square 452 / 3,229); 2,786 open | [H25A] (interrupted) |
| Pilot row 37 `[122,125]` | 1 | 1,327 cells | 360; open: 959 square cells (indices 0–958) and 8 short-window wheel cells | [H25B] |
| High negative (S8+S7+S5), "U2t" | 80 | 187,396 fine cells + 5,524 block oscillations | tightest row partially; all others open | [R28], [G28], [H28] |
| of which `L ≥ 339` | 26 | 51,524 cells, 4,381 oscillations | — | [R28] |
| of which tightest row `[339,340]` | 1 | 175 blocks, 2,007 heights, 112 oscillations | 1,178 cells at [G28]; more per [H28] (interrupted) | [G28], [H28] |
| High positive S7/S8 | 70 dispatched rows | 193 items | 163 | [H27a] |

The **square cells** dominate the open work in the S9 region (12,885 of 17,597 open cells in rows 17–38 [H25]); the **130–339 rows** dominate it in the high region (71,583 of the cells of even a redesigned table [R28]).

## 4. Why these cells resist kernel replay

### 4.1 The margins are far smaller than the loss of any bound that is cheap to formalise

A wheel cell is a finite statement: a maximum of a periodic count over all shifts of a primorial period. It can be discharged by exact computation, and this has been done (Section 2).

A Selberg-square cell is different. Its frozen height was chosen by the Python search to sit just above what the *true* phase estimate of S8/S9 yields. For row 37 [H25B]:

- For cell indices `j ≥ 300` the frozen height is only **0.8 %–2.7 %** above the ideal Selberg value `1/(½ log x + 1.332)` (floating point).
- The whole row's Abel slack is `grant − cost = 0.04021677`, enough to raise the square-cell heights by about **1.6 %** on average.
- A method that bounds the remainder with absolute values loses about **9 %**.

So one cannot pay these cells with the crude remainder bound, and one cannot re-freeze the heights upward to make room: 9 % does not fit into 1.6 %. [H25B] concludes that the real phase estimates of S8/S9, valid uniformly for radii `R ≈ 10^5 – 10^10`, must be formalised. Only cells `j ≈ 0..100`, with 13 %–35 % room, might yield to a crude analytic method; this was not attempted [H25B].

Row-level slack is equally thin elsewhere:

- The tightest S9 row `[46,50]` has `grant − cost = 175457/25000000 ≈ 0.00702` [G23], [G25].
- In the four-row batch, the frozen Abel slack (frozen fee cap minus the Abel fee actually paid) is `0.000247` (row 38), `0.000306` (row 34), `0.000826` (row 30), `0.00258` (row 26). Changing one height also changes the fees of the adjacent height differences [H25A, interrupted]. (This is a different quantity from the `grant − cost` of [H25B]; the two reports do not reconcile them and neither do we.)
- In the same batch, the first open cell of each row fails one concrete coarse check by `0.0220`, `0.0171`, `0.0098`, `0.0016` respectively. The report states that no counterexample to the frozen heights was found and that the minimal height increase is undetermined [H25A, interrupted].
- For the tightest high row `[339,340]`, the frozen Lean plan's negative account is within about `5.26 × 10⁻⁹` of the skeleton cap [G28], and the underlying certificate margin is `6.0 × 10⁻⁵` [R28].
- Even the wheel cells of row 37 were paid with no room: 185 cells needed about 350 leaves and one of them (`j = 1192`, width 399) has ratio `1.0000` [H25B].

### 4.2 The faithful bound is a signed sum over a very large support

The bound that does fit is the signed one: add the Selberg coefficients with equal `lcm(d,e)` *before* taking absolute values. Formalising a single such cell means certifying a support check, the actual integer coefficients and a merged-moment bound for a specific radius. Measured sizes [H25]:

- A one-shot kernel reduction of the fixed-width support at radius 2,000 used about **25 GB** before being aborted. After switching to a common-denominator integer table, scanning only multiples per prime and verifying per support block, one module (`WheelSquare20A`) passed in 155 s under a 6,000 MB limit, and one original cell (`j = 39` of row `[50,54]`) in a further 27 s.
- Row 36, cell `j = 934` needs `R = 1,400`, with **197,477 distinct moduli** outside the kernel. They were split into 223 disjoint buckets by largest prime factor. The coefficient tables for `R = 1,400` and `R = 1,600` pass the kernel (59 s and 73 s). Of the 223 buckets, **8 are verified**; the slice containing the largest bucket (`p = 41`) ran 310 s and was pre-empted. A single-shot support reduction at `R = 1,600` exited after 285 s at the 6,000 MiB cap.
- In the top seven rows, merging signed coefficients brings 103 square cells within budget outside Lean; 25 of them have no receipt yet. No new receipt can be issued until the complete moment bound and the matching support check both pass.
- Tiling at the original radius is out of the question: the longest scan for row 38 would be 140,085,786,601.

These radii (`10³`) are the small ones. The cells of Section 4.1 need `R ≈ 10^5 – 10^10` [H25B], where explicit tables are impossible and the phase estimate must be a theorem with a kernel-checkable side condition. Peak memory in the pilot was 5.4–7.5 GB per module [H25B].

### 4.3 The number of cells cannot be reduced by a uniform analytic bound

[R28] asked whether the high negative columns could be redesigned for formalisation. Its findings:

- A redesign is feasible but saves only about **2.4–2.8×**: 80 → 32 rows, cells plus oscillations 192,920 → 81,833 without coarsening, or about 70,000 with coarsening (the latter partly extrapolated).
- The saving is concentrated in `L ≥ 339` (26 rows, 51,524 cells, 4,381 oscillations → 4–5 rows, about 3,600–8,900 cells, 600–800 oscillations). The 54 rows of 130–339 merge only to 28, and those 28 rows keep 71,583 cells and 725 oscillations, 88 % of the new plan, with 1,800–3,777 cells per row and essentially no coarsening.
- **A single uniform analytic bound per row is impossible.** The net main-term margin is only `0.145` even as `L → ∞`, which is 5.2 % of the positive column, and only 1 %–2 % for `L < 500`. With pure Selberg absolute charging the main term is `−0.223`.
- **Quadrature loss.** Halving the number of cells costs about `0.002–0.003` of margin. That is the size of the margin in the genuinely tight ranges: `0.002–0.005` for `L` in 200–265 and `0.004–0.014` for 130–165. The apparent tightest rows `[339,340]` and `[468,469]` are artefacts of the old method at stage seams.
- Extrapolating the unit costs measured in [H28] (about 3.4 s single-thread compile per cell, about 33 s per odd-tree oscillation): about 228 CPU-hours for the original plan, 88 for redesign R-B, 78 for R-C. These are order-of-magnitude estimates and assume that a working checker exists for every cell type.

So the cell count is forced by the first-order Abel quadrature against a 1 %–5 % net margin, and it is not an artefact of a careless table.

### 4.4 Several cell types have no kernel checker yet

Compute estimates such as the 228 CPU-hours assume checkers that do not all exist. The reports list the following as open, in addition to the large-radius square cells:

- The eight short-window wheel cells of row 37 need a trapezoid layer-integration leaf, not implemented; two older row-37 files no longer build [H25B].
- For the top row, 81 wheel cells need a shared table `LPCounts lpTable38` (178 pairs `(B,K)`, period `61#`, all shifts) to be verified in the kernel; the budget and width checks for the 1,225 intervals are done [H25].
- The seven hybrid positive rows `[105,130]` still lack a "selection" layer: the existing lemma bounds a tag average, while the column statement needs either a tag chosen for every `n` (and every `p`) or a polynomial built from averaged coefficients with its own pointwise bound [G25].
- The 19 finite Fourier–Rosser rows of S8 (227 blocks) need a smooth-window correctness interface; the existing odd-axis theorem pays only the hard window [H28, interrupted].
- S8 `[226,228]` has 493 local-wheel cells; the integer pre-check covers 72, and the other 421 need a stronger wheel cap or the original density table [H28, interrupted].
- On the S5 ray, the Fourier order grows with `L` (`K = ⌊exp(κL)⌋`); linking variable-order harmonic-moment bounds to the actual transform is still to be formalised [H28, interrupted].

### 4.5 Summary of the obstacle

The Python certificates pass because Arb evaluates, per cell, a sharp analytic expression whose correctness is argued on paper. The kernel needs that expression to be a theorem, and for the square cells the only expressions sharp enough (signed lcm-moment or phase estimates) have supports too large to enumerate, while every expression simple enough to prove quickly loses several times the available margin. Because the net margin is a few per cent of the main term at every height, neither coarser cells nor a uniform bound removes the problem.

## 5. Candidate ways forward

The four candidates below are the ones named in the reports. For each we state what the reports say it would cost and what is not known. None has been carried through.

### 5.1 A certificate format for signed lcm-moment sums

*Idea.* Make the signed merge of Section 4.2 a reusable checker: shared coefficient table per radius, moduli bucketed by largest prime factor, one kernel module per four buckets, and a final price module [H25].

*Measured cost.* Coefficient tables 59–73 s; verified slices 34 s and 73 s; 8 of 223 buckets done for `R = 1,400`; the largest bucket unfinished after 310 s; memory cap 6,000 MB per module [H25].

*Unknown.* Whether every bucket passes within the memory cap. How many distinct radii are needed: the [G25] table lists 100–180 distinct radius pairs per row in rows 22–38. Whether the approach extends beyond `R ≈ 10³` at all; [H25B] states that the tight cells need estimates uniform in `R ≈ 10^5 – 10^10`, which a table cannot provide. Outside Lean, only 103 square cells in the top seven rows were shown to reach budget this way [H25].

### 5.2 Second-order Abel quadrature

*Idea.* Replace the first-order Abel step by a second-order one, possibly with height functions varying in `L`, to recover the `0.002–0.003` quadrature loss and so allow far fewer cells in 130–339 [R28, risk 4].

*Cost stated.* A new lemma of 600–1,200 Lean lines [R28].

*Unknown.* Everything else: [R28] says this was **not tried**, and describes it as the only lead for reducing 130–339 by another order of magnitude. No probe data exist. It reduces the number of cells; it does not by itself make a tight square cell provable.

### 5.3 Raising the finite prefix

*Idea.* Every row below the finite cut-off drops out of the sieve part. Moving the seam from L = 40 to L = 66 removes rows 17–23 [H25], [F2b].

*Measured cost.* Up to L = 70: 5.47 h of build time (union) or 6.43 h (sum of tiers), and 1.63 GB of generated Lean source over 2,386 files. The L = 66 closure is 1.62 GB exported; export took 2,072 s and the independent Nanoda check 12,669 s. One L = 70 attempt peaked at 21 GiB before a literal-based workaround [F2b].

*Unknown / limits.* At L = 74 the lcm used by the trial-division tables is estimated at about 3.3 × 10⁹ bits, beyond the natural-literal limit met at L = 70, so the tables would need at least a four-way split and recalibration. At L = 78 the chain nodes exceed 64 bits and the generator must change. These are resource scenarios, not measurements [F2b]. The prefix therefore removes rows near the bottom of S9 only; the tight rows at L = 105–130 and the whole of 130–339 are out of reach by this route.

### 5.4 A re-optimised row table

*Idea.* Re-run the Python optimisation with formalisation cost as the objective [R28]:

- R-A: keep the 80 rows, but charge the S5 square blocks with the S7 signed-LCM method: S5 cells 17,017 → 5,821, oscillations 1,683 → 1,047, no new Lean lemma; row slack against `r.cost` at least 0.0024.
- R-B: a new 32-row table: 80,503 cells, 1,330 oscillations, tightest margin `0.00234` on `[228,234]` (up from `6.0 × 10⁻⁵`); 340–468 covered by three wide S8-type rows (2,319 cells, about 339 oscillations, minimum margin 0.027, replacing 17 rows with 34,507 cells and 2,698 oscillations); the curvature-13/10 weight extended to 165–236.
- R-B′ (38 rows, 96,724 cells, margin 0.00289) and R-C (R-B plus coarsening, about 68,500 cells, margin about 0.002).

*Cost stated.* 150–300 Lean lines for the new table and cover chain; the positive columns of the 28 new rows must be redone; about 88 CPU-hours (R-B) by extrapolation [R28].

*Unknown.* The new combinations (templates moved to other intervals, extended curvature, S7 charging inside S5, S8 template above 339) have **not** had a V5–V7-style review and no Lean was run. If the Lean positive column loses 0.002 more than Python, several new rows in 200–265 do not close. R-A's slack is thin (`0.0024` on `[565,625]`, `0.0027` on `[479,515]`). The R-C cell counts and all CPU-hours are extrapolations [R28]. The redesign concerns `L ≥ 130` only and does not touch the S9 square cells of Section 4.1.

### 5.5 How the candidates relate

5.3 removes the lowest rows only. 5.4 and 5.2 reduce the *count* of high-region cells (by about 2.5× with evidence, by more only speculatively). 5.1, or a formalised uniform phase estimate, addresses the *provability* of an individual tight square cell, which is the binding constraint in S9 rows up to 130 [H25B] and, per [R28], in the "heavy-method" rows of 130–339. The reports do not contain an end-to-end estimate for closing all 22 fields, and we do not offer one.

## 6. Caveats on this note

- [H28] and [H25A] were interrupted; their counts are snapshots and some listed modules had not finished compiling. [H25B] and [R28] are planner-written summaries of sub-session replies.
- All tasks, including the reviews, were carried out by AI systems. The numbers above have not been audited by a human.
- Percentages attributed to [H25B] and several margins attributed to [R28] are floating-point or Arb outputs of the original Python engines, conditional on those engines being correct.
