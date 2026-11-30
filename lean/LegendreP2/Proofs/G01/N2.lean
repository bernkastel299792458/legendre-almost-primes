import LegendreP2.Proofs.G01.N1

/-! # N2 — the certificate's exponential endpoints (blueprint §2, C1)

As in F4/Interval/Exp, apply the real Taylor remainder on one reduced
argument and raise the bounds to a natural power. Here the certificate
supplies the number of pieces and keeps the factor u^m in its remainder.
-/

namespace LegendreP2.Proofs.G01
open LegendreP2.Skeleton

private theorem exp_unit_upper {u : ℚ} {m : ℕ} (hu : 0 ≤ u) (hu' : u ≤ 1) (hm : 0 < m) :
    Real.exp (u : ℝ) ≤ ((expLowerSum u m + 2 * u^m / (m.factorial : ℚ) : ℚ) : ℝ) := by
  have huR : 0 ≤ (u : ℝ) := by exact_mod_cast hu
  have h₁ : (u : ℝ) ≤ 1 := by exact_mod_cast hu'
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hfac : (0 : ℝ) < m.factorial := by positivity
  simp only [expLowerSum, Rat.cast_add, Rat.cast_sum, Rat.cast_div, Rat.cast_mul,
    Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat]
  apply (Real.exp_bound' huR h₁ hm).trans
  apply add_le_add le_rfl
  rw [← div_div, div_le_iff₀ (by positivity : (0 : ℝ) < m)]
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hfac]
  nlinarith [mul_nonneg (pow_nonneg huR m) (sub_nonneg.mpr hmR)]

theorem expBox_sound (q : ℚ) (k m : ℕ) (h : expOK q k m = true) :
    (expBox q k m).Holds (Real.exp q) := by
  obtain ⟨hk, hm, hq⟩ : 0 < k ∧ 0 < m ∧ |q| ≤ (k : ℚ) := of_decide_eq_true h
  let u := |q| / (k : ℚ)
  let s := expLowerSum u m
  let t := s + 2 * u^m / (m.factorial : ℚ)
  have hkQ : 0 < (k : ℚ) := by exact_mod_cast hk
  have hu : 0 ≤ u := div_nonneg (abs_nonneg _) hkQ.le
  have hu' : u ≤ 1 := (div_le_one hkQ).mpr hq
  have hs : 0 < s := by
    apply Finset.sum_pos' (fun i _ => div_nonneg (pow_nonneg hu i) (by positivity))
    exact ⟨0, Finset.mem_range.mpr hm, by simp⟩
  have hpow : Real.exp (|(q : ℝ)|) = Real.exp (u : ℝ) ^ k := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [u]
    push_cast
    field_simp
  have hlow : ((s^k : ℚ) : ℝ) ≤ Real.exp |(q : ℝ)| := by
    rw [hpow, Rat.cast_pow]
    exact pow_le_pow_left₀ (Rat.cast_nonneg.mpr hs.le) (G01.expLowerSum_sound u m hu) k
  have hhigh : Real.exp |(q : ℝ)| ≤ ((t^k : ℚ) : ℝ) := by
    rw [hpow, Rat.cast_pow]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (exp_unit_upper hu hu' hm) k
  by_cases hsign : 0 ≤ q
  · rw [abs_of_nonneg (Rat.cast_nonneg.mpr hsign)] at hlow hhigh
    simpa only [expBox, ite_eq_left hsign, RatBox.Holds] using And.intro hlow hhigh
  · have hneg : (q : ℝ) < 0 := Rat.cast_lt_zero.mpr (lt_of_not_ge hsign)
    rw [abs_of_neg hneg, Real.exp_neg] at hlow hhigh
    simp only [expBox, ite_eq_right hsign, RatBox.Holds, one_div, Rat.cast_inv]
    constructor
    · simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr (Real.exp_pos _)) hhigh
    · simpa only [inv_inv] using inv_anti₀ (Rat.cast_pos.mpr (pow_pos hs k)) hlow

end LegendreP2.Proofs.G01
