import LegendreP2.Assembly.Analytic
import LegendreP2.Proofs.G21.Band
import LegendreP2.Proofs.G27.MiddleData
import LegendreP2.Proofs.G27.S5Data

/-! Q1 · K1 row table for L ≥ 339 (tasks/K1_recert_339plus, review V11).

Nine rows replace the old S7 (17 rows) and S5 (9 rows) tables:

* rows 0–5, `[339,372] … [537,565]`, are S8-type rows with the parameters of the
  last S8 row `[325,339]` (τ = 13/25, a = 13/200, b = 19/100, δ = 19/100, ε = 10⁻²⁴,
  curve = 1). `grant` is K1's Lean positive receipt (root + marked − bad, the
  directed 10⁻¹⁴ numerators of `k1_lean_positive.tsv`) rounded **down** to 10⁻⁸;
  `cost` is the upper end of K1's Arb ball (negative main term + oscillation of
  `k1_rows.tsv`) rounded **up** to 10⁻⁸. This is the rounding used for the row
  `[325,339]` in `Skeleton/BandsData.lean` (its grant is ⌊G27 receipt⌋₁₀⁻⁸).
* rows 6–8 are literally the last three rows of `s5Rows` (`[565,625]`,
  `[625,950]`, `[950,∞)`, including their `cost` from the fg = 2400 certificate,
  V11 F5).

This file gives the data, the decidable geometric checks and a version of
`upperGeometry` / `stageWitness` / `chainCovers` for an arbitrary row table. -/

namespace LegendreP2.Final

open LegendreP2.Skeleton LegendreP2.Proofs

/-! ### Data -/

/-- The six new S8-type rows `[339,565]`. -/
def k1S8Rows : List BandRow := [
  ⟨339, some 372, 13/25, 13/200, 19/100, 19/100, 1/10^24, 1, 148432561/50000000, 294723281/100000000⟩,
  ⟨372, some 413, 13/25, 13/200, 19/100, 19/100, 1/10^24, 1, 4638531/1562500, 58891257/20000000⟩,
  ⟨413, some 455, 13/25, 13/200, 19/100, 19/100, 1/10^24, 1, 296874363/100000000, 294608393/100000000⟩,
  ⟨455, some 493, 13/25, 13/200, 19/100, 19/100, 1/10^24, 1, 29688949/10000000, 147408443/50000000⟩,
  ⟨493, some 537, 13/25, 13/200, 19/100, 19/100, 1/10^24, 1, 59378833/20000000, 29475329/10000000⟩,
  ⟨537, some 565, 13/25, 13/200, 19/100, 19/100, 1/10^24, 1, 148455163/50000000, 294767523/100000000⟩]

/-- The three original S5 rows kept by K1 (`s5Rows` indices 6, 7, 8). -/
def k1S5Rows : List BandRow := [G27.s5Row 6, G27.s5Row 7, G27.s5Row 8]

theorem k1S5Rows_eq : k1S5Rows = s5Rows.drop 6 := by decide +kernel

/-- K1's nine rows, `[339,∞)`. -/
def k1Rows : List BandRow := k1S8Rows ++ k1S5Rows

/-- K1's Lean positive receipts for rows 0–5 (`k1_lean_positive.tsv`), in the
format of G27's `middleEntries`: numerators over 10¹⁴, root/marked rounded down,
bad square rounded up, with the selected level offsets. -/
def k1Entries : List G27.MiddleEntry := [
  ⟨339, 372, 1, 1, 1, 272304528807556, 24572094962098, 11501750084⟩,
  ⟨372, 413, 1, 1, 1, 272304444779047, 24573915120097, 12375725999⟩,
  ⟨413, 455, 1, 1, 1, 272309549763608, 24578311729296, 13498041557⟩,
  ⟨455, 493, 1, 1, 1, 272313602293374, 24582006045961, 6117703033⟩,
  ⟨493, 537, 1, 1, 2, 272313144603802, 24582865716822, 1844624021⟩,
  ⟨537, 565, 1, 1, 1, 272322337497543, 24588428003317, 438630927⟩]

/-! ### Decidable checks -/

/-- Shape of a row table: the first row starts at `start`, every finite row ends
where the next one starts, and the last row is a ray. -/
def linkedFrom : ℚ → List BandRow → Bool
  | _, [] => false
  | a, [r] => decide (r.lo = a ∧ r.hi = none)
  | a, r :: s :: rs => decide (r.lo = a ∧ r.hi = some s.lo) && linkedFrom s.lo (s :: rs)

theorem k1Rows_length : k1Rows.length = 9 := by decide +kernel

theorem k1Rows_linked : linkedFrom 339 k1Rows = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
/-- Admissible (including cost < grant), `130 ≤ lo` and `ε = 10⁻²⁴` for all nine rows. -/
theorem k1RowsChecked : k1Rows.all upperRowOK = true := by decide +kernel

set_option maxRecDepth 20000 in
theorem k1Coverage : chainCheck k1Rows 339 none = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- The receipts of `k1Entries` pay the grants of rows 0–5. -/
theorem k1EntryChecks : (k1Entries.zip k1S8Rows).all (fun x => x.1.check x.2) = true ∧
    k1Entries.length = 6 ∧ k1S8Rows.length = 6 := by
  decide +kernel

/-! ### Geometry and covering for an arbitrary row table -/

private def slackBase : BandRow := ⟨130, none, 0, 0, 0, 0, 1/10^24, 0, 0, 0⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem slack130 : slackBase.DegreeOK :=
  Assembly.degreeOK_of_test slackBase 48 (by decide +kernel)

/-- `upperGeometry` for any table passing `upperRowOK`. -/
theorem rowsGeometry {rows : List BandRow} (hok : rows.all upperRowOK = true)
    (r : BandRow) (hr : r ∈ rows) : r.Admissible ∧ r.DegreeOK := by
  have ht := List.all_eq_true.mp hok r hr
  obtain ⟨ha, h130, he⟩ :=
    (of_decide_eq_true ht : r.Admissible ∧ 130 ≤ r.lo ∧ 1/10^24 = r.eps)
  refine ⟨ha, ?_⟩
  have hl : (130 : ℝ) ≤ r.lo := by exact_mod_cast h130
  have hε : (1/10^24 : ℝ) = r.eps := by rw [← he]; norm_num
  change 2 * Real.exp (-(r.lo : ℝ)/2) < (r.eps : ℝ) * r.lo
  have hbase : 2 * Real.exp (-(130 : ℝ)/2) < (1/10^24 : ℝ)*130 := by
    simpa [BandRow.DegreeOK, slackBase] using slack130
  calc
    _ ≤ 2 * Real.exp (-(130 : ℝ)/2) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
    _ < _ := hbase.trans_le (by rw [← hε]; exact mul_le_mul_of_nonneg_left hl (by positivity))

/-- One admissible row with both registrations gives every window it contains. -/
theorem rowBand (h : LegendreInputs.PrimeEstimates) (r : BandRow)
    (ha : r.Admissible) (hd : r.DegreeOK)
    (positive : ∃ p : PositiveReceipt, PositiveRegistration r p)
    (negative : ∃ p : OuterPlan, NegativeRegistration r p)
    (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n)) : Good n := by
  obtain ⟨hk, _, hm⟩ := G21.band_geometry r n hn hc ha hd
  obtain ⟨pos, cp⟩ := positive
  obtain ⟨pc, hp⟩ := upperPositiveReceipts r pos cp
  obtain ⟨neg, cn⟩ := negative
  exact Assembly.bandWitness r n hn hc ha hd ⟨pos.bound r n pc (hp n hn hc) hm.le,
    Assembly.upperNegativeReceipts h r ha neg cn n hn hc hk.base hm.le⟩

/-- `stageWitness` for an arbitrary checked and covering row table. -/
theorem rowsWitness (rows : List BandRow) (start : ℚ) (stop : Option ℚ)
    (hok : rows.all upperRowOK = true) (hcov : chainCheck rows start stop = true)
    (h : LegendreInputs.PrimeEstimates)
    (positive : ∀ r ∈ rows, ∃ p : PositiveReceipt, PositiveRegistration r p)
    (negative : ∀ r ∈ rows, ∃ p : OuterPlan, NegativeRegistration r p)
    (n : ℕ) (hn : 1 ≤ n) (hl : (start : ℝ) ≤ logX n)
    (hu : ∀ t ∈ stop, logX n ≤ (t : ℝ)) : Good n := by
  obtain ⟨r, hr, hc⟩ := chainCovers hcov _ hl hu
  obtain ⟨ha, hd⟩ := rowsGeometry hok r hr
  exact rowBand h r ha hd (positive r hr) (negative r hr) n hn hc

end LegendreP2.Final
