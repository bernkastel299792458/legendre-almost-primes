import LegendreP2.Proofs.G11.GridCertificate
import LegendreP2.Interval.Tactic

/-! R4, R1 audit_rosser_envelope §定点格和整个无穷尾.
Norm certificate for the auxiliary grid of width 1/64. Eight consecutive
cells share the rational upper bound for the exponential at the endpoint
of their block. The denominator in the envelope changes at exactly 3. -/

noncomputable section
open Real LegendreP2.Skeleton
namespace LegendreP2.Proofs.G11

/-- Integer check on one cell, using exp(1/8) < 2833/2500. -/
abbrev compactNormCheck (a j : ℕ) : Prop :=
  let m := j / 8 + 1
  a * 267^30 * max 24 m * 2833^m * 10^15 ≤
    24 * 2^320 * 500^30 * 12391163 * 2500^m

set_option maxRecDepth 4000 in
private theorem compact_exp : exp (1/8 : ℝ) < 2833/2500 := by
  interval_cert 32 12

private theorem compact_H {u M : ℝ} (hu : 2 ≤ u) (hM : 24 ≤ M) (hMu : 8*u ≤ M) :
    24 * exp (-u) / M ≤ rosserH u := by
  have hM0 : 0 < M := by linarith
  have hsmall : 24 * exp (-u) / M ≤ exp (-u) := by
    apply (div_le_iff₀ hM0).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hM) (exp_pos (-u)).le]
  unfold rosserH
  split_ifs with h2 h3
  · simpa only [le_antisymm h2 hu] using hsmall
  · exact hsmall
  · apply (div_le_div_iff₀ hM0 (by linarith : 0 < u)).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hMu) (exp_pos (-u)).le]

private theorem compact_cell_norm (a j : ℕ) (u : ℝ) (hu : 2 ≤ u)
    (hur : u ≤ ((j/8+1 : ℕ) : ℝ)/8) (h : compactNormCheck a j) :
    (267/500 : ℝ)^30 * (a/2^320) ≤ (12391163/10^15) * rosserH u := by
  let m := j/8+1
  let M : ℝ := (max 24 m : ℕ)
  have hM : 24 ≤ M := by dsimp only [M]; exact_mod_cast (le_max_left 24 m)
  have hm : (m : ℝ) ≤ M := by dsimp only [M]; exact_mod_cast (le_max_right 24 m)
  have hM0 : 0 < M := by linarith
  have hu' : u ≤ (m : ℝ) * (1/8) := by simpa only [m, div_eq_mul_inv, one_mul] using hur
  have he : exp u ≤ (2833/2500 : ℝ)^m := by
    calc
      _ ≤ exp ((m : ℝ)*(1/8)) := exp_le_exp.mpr hu'
      _ = (exp (1/8))^m := exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le compact_exp.le _
  have hrat : (a : ℝ) * 267^30 * M * (2833/2500 : ℝ)^m * 10^15 ≤
      24 * 2^320 * 500^30 * 12391163 := by
    rw [div_pow, show (a : ℝ) * 267^30 * M * (2833^m/2500^m) * 10^15 =
      ((a : ℝ) * 267^30 * M * 2833^m * 10^15) / 2500^m by ring,
      div_le_iff₀ (by positivity)]
    change (a : ℝ) * 267^30 * ((max 24 m : ℕ) : ℝ) * 2833^m * 10^15 ≤ _
    exact_mod_cast h
  have hb : (a : ℝ) * 267^30 * M * exp u * 10^15 ≤ 24 * 2^320 * 500^30 * 12391163 := by
    calc
      _ ≤ (a : ℝ) * 267^30 * M * (2833/2500 : ℝ)^m * 10^15 := by gcongr
      _ ≤ _ := hrat
  apply le_trans _ (mul_le_mul_of_nonneg_left (compact_H hu hM (by linarith)) (by norm_num))
  rw [show (267/500 : ℝ)^30 * (a/2^320) = ((a : ℝ)*267^30)/(2^320*500^30) by ring,
    div_le_iff₀ (by positivity), Real.exp_neg]
  rw [show (12391163/10^15 : ℝ) * (24 * (exp u)⁻¹/M) * (2^320*500^30) =
      (24 * 2^320 * 500^30 * 12391163) / (M * exp u * 10^15) by
        simp only [div_eq_mul_inv, mul_inv_rev]; ring]
  apply (le_div_iff₀ (by positivity)).2
  simpa only [mul_assoc] using hb

/-- The compact cell comparisons and their integer checks supply the full
64th-layer hypothesis of R4, including real queries above the last cell. -/
theorem compact_norm64 (K : ℝ) (A : ℕ → ℕ)
    (hrow : ∀ j : ℕ, 128 ≤ j → j < 4224 → compactNormCheck (A j) j)
    (hcell : ∀ j : ℕ, 128 ≤ j → j < 4224 → ∀ u : ℝ,
      gridPoint 64 j ≤ u → u < gridPoint 64 (j+1) →
      lossLayer K 64 u ≤ (267/500 : ℝ)^30 * (A j / 2^320)) :
    ∀ u : ℝ, 2 ≤ u → lossLayer K 64 u ≤ (12391163/10^15) * rosserH u := by
  intro u hu
  by_cases h66 : u < 66
  · have hu0 : 0 ≤ u*64 := by linarith
    let j := ⌊u*64⌋₊
    have hjlo : 128 ≤ j := Nat.le_floor (by push_cast; linarith)
    have hjhi : j < 4224 := (Nat.floor_lt hu0).2 (by push_cast; linarith)
    have hl : (j : ℝ) ≤ u*64 := Nat.floor_le hu0
    have hr := Nat.lt_floor_add_one (u*64)
    change u*64 < (j : ℝ)+1 at hr
    have hlo : gridPoint 64 j ≤ u := (div_le_iff₀ (by norm_num)).2 hl
    have hhi : u < gridPoint 64 (j+1) := (lt_div_iff₀ (by norm_num)).2 (by simpa using hr)
    have hnext : (j : ℝ)+1 ≤ 8*((j/8+1 : ℕ) : ℝ) := by
      exact_mod_cast (show j+1 ≤ 8*(j/8+1) by omega)
    exact (hcell j hjlo hjhi u hlo hhi).trans
      (compact_cell_norm _ _ _ hu (by linarith) (hrow j hjlo hjhi))
  · rw [lossLayer_cutoff K 64 u (by norm_num; linarith)]
    unfold rosserH
    split_ifs <;> positivity

end LegendreP2.Proofs.G11
