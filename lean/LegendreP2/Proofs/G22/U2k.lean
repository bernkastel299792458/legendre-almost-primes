import LegendreP2.Skeleton.BandsTasks

/-! U2k. Verify the exterior reciprocal-prime endpoints and the logarithmic
increments of S5 ASSEMBLY §4 and the corresponding S7/S8 ledgers. -/

namespace LegendreP2.Proofs.G22

open LegendreP2.Skeleton

private theorem checkedEndpoint (h : LegendreInputs.PrimeEstimates) (r : BandRow)
    (hr : r.Admissible) (n : ℕ) (hc : r.Contains (logX n)) (e err : ℚ)
    (ck : highEndpointCheck r e err = true) : knotOK (r.cut n e) err := by
  let t : ℚ := r.lo * r.tau * e
  change decide (0 < e ∧ 7 ≤ t ∧
    (if 23 ≤ t then 21 / 100 else if 11 ≤ t then 1 else 5 / 2) ≤ err * t ^ 3) = true at ck
  obtain ⟨he, ht, hprice⟩ := of_decide_eq_true ck
  have hcut : r.cut n e = Real.exp ((r.tau : ℝ) * logX n * e) := by
    change Real.exp _ ^ (e : ℝ) = _
    rw [← Real.exp_mul]
  have hlog : (t : ℝ) ≤ Real.log (r.cut n e) := by
    rw [hcut, Real.log_exp]
    have htau : (0 : ℝ) ≤ r.tau := Rat.cast_nonneg.mpr hr.2.1.le
    have he' : (0 : ℝ) ≤ e := Rat.cast_nonneg.mpr he.le
    simpa [t, mul_comm (r.lo : ℝ)] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc.1 htau) he'
  have hpos : (0 : ℝ) < t := Rat.cast_pos.mpr (by linarith)
  have applyTier (k c : ℚ) (hk : k ≤ t) (hcn : 0 ≤ c) (hp : c ≤ err * t ^ 3)
      (tier : LegendreInputs.endpointBudget (k : ℝ) c) : knotOK (r.cut n e) err := by
    have hk' := (Rat.cast_le.mpr hk : (k : ℝ) ≤ t).trans hlog
    have hx : Real.exp (k : ℝ) ≤ r.cut n e := by
      rw [hcut, Real.exp_le_exp]
      simpa only [hcut, Real.log_exp] using hk'
    have hcub : (t : ℝ) ^ 3 ≤ Real.log (r.cut n e) ^ 3 := pow_le_pow_left₀ hpos.le hlog _
    have hbudget : (c : ℝ) / (t : ℝ) ^ 3 ≤ err := by
      apply (div_le_iff₀ (pow_pos hpos _)).mpr
      exact_mod_cast hp
    have hpaid := (tier _ hx).trans ((div_le_div_of_nonneg_left
      (Rat.cast_nonneg.mpr hcn) (pow_pos hpos _) hcub).trans hbudget)
    simpa only [knotOK, LegendreInputs.center, sub_add_eq_sub_sub] using hpaid
  by_cases h23 : 23 ≤ t
  · apply applyTier 23 (21/100) h23 (by norm_num) (by simpa [h23] using hprice)
    simpa using h.h23
  by_cases h11 : 11 ≤ t
  · apply applyTier 11 1 h11 (by norm_num) (by simpa [h23, h11] using hprice)
    simpa using h.h11
  apply applyTier 7 (5/2) ht (by norm_num) (by simpa [h23, h11] using hprice)
  simpa using h.h7

private theorem checkedLog (s : AbelStep) (terms : ℕ) (hlo : 0 < s.lo) (hhi : s.lo < s.hi)
    (hnonneg : 0 ≤ s.logUpper) (htest : s.hi ≤ s.lo * expLowerSum s.logUpper terms) :
    Real.log ((s.hi : ℝ) / s.lo) ≤ s.logUpper := by
  have hexp : (expLowerSum s.logUpper terms : ℝ) ≤ Real.exp (s.logUpper : ℝ) := by
    simpa [expLowerSum] using Real.sum_le_exp_of_nonneg (Rat.cast_nonneg.mpr hnonneg) terms
  have hlo' : (0 : ℝ) < s.lo := Rat.cast_pos.mpr hlo
  have hhi' : (0 : ℝ) < s.hi := Rat.cast_pos.mpr (hlo.trans hhi)
  apply (Real.log_le_iff_le_exp (div_pos hhi' hlo')).mpr
  apply (div_le_iff₀ hlo').mpr
  rw [mul_comm]
  exact (show (s.hi : ℝ) ≤ (s.lo : ℝ) * (expLowerSum s.logUpper terms : ℝ) by
    exact_mod_cast htest).trans (mul_le_mul_of_nonneg_left hexp hlo'.le)

theorem highKnotSound (h : LegendreInputs.PrimeEstimates) (r : BandRow) (hr : r.Admissible)
    (p : OuterPlan) (ck : p.knotCheck r = true) : KnotJob r p := by
  intro n _ hc
  simp only [OuterPlan.knotCheck, Bool.and_eq_true, List.all_eq_true] at ck
  obtain ⟨last, allSteps⟩ := ck
  refine ⟨?_, checkedEndpoint h r hr n hc r.U p.lastError last⟩
  intro s hs
  have step := allSteps s hs
  simp only [highStepCheck, Bool.and_eq_true, decide_eq_true_eq] at step
  exact ⟨checkedEndpoint h r hr n hc s.lo s.errLo step.1,
    checkedLog s p.logOrder step.2.1 step.2.2.1 step.2.2.2.1 step.2.2.2.2⟩

end LegendreP2.Proofs.G22
