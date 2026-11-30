import LegendreP2.Primes.FiniteGridStart

/-! The two finite A ranges from the actual checked grids. Their sole
analytic parameter is the enclosing interval for the Meissel--Mertens constant. -/
namespace LegendreP2.Primes

theorem finite_endpoint_grids_of_covers
    (seven : Covers point1000 point59874 (5/2)) (eleven : Covers point59874 point2278383 1)
    (hm₁ : (261496:ℝ)/1000000 ≤ mertensConstant)
    (hm₂ : mertensConstant ≤ (261626:ℝ)/1000000) :
    finiteEndpoint 7 (5/2) ∧ finiteEndpoint 11 1 := by
  have hm₁' : (gridMLo : ℝ) ≤ mertensConstant := by
    norm_num [gridMLo] at hm₁ ⊢
    exact hm₁
  have hm₂' : mertensConstant ≤ (gridMHi : ℝ) := by
    norm_num [gridMHi] at hm₂ ⊢
    exact hm₂
  obtain ⟨s₂,h₁⟩ := seven state1000
  obtain ⟨_,h₂⟩ := eleven s₂
  have he₁ : (1000:ℝ) ≤ Real.exp 7 := by
    apply (Real.log_le_iff_le_exp (by norm_num)).mp
    have he := state1000.logs.2.1
    norm_num [point1000, GridPoint.lHi] at he
    linarith
  have he₂ : (59874:ℝ) ≤ Real.exp 11 := by
    apply (Real.log_le_iff_le_exp (by norm_num)).mp
    have he := s₂.logs.2.1
    norm_num [point59874, GridPoint.lHi] at he
    linarith
  change (∀ x, Real.exp 7 ≤ x → x < 2278383 → _) ∧
    (∀ x, Real.exp 11 ≤ x → x < 2278383 → _)
  constructor
  · intro x hx ht
    by_cases hle : x ≤ 59874
    · have h := h₁ x (he₁.trans hx) hle hm₁' hm₂'
      norm_num at h ⊢
      exact h
    · have h := h₂ x (le_of_not_ge hle) ht.le hm₁' hm₂'
      have hu : 0 < Real.log x := Real.log_pos (by linarith [he₁.trans hx])
      exact h.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  · intro x hx ht
    exact_mod_cast h₂ x (he₂.trans hx) ht.le hm₁' hm₂'

end LegendreP2.Primes
