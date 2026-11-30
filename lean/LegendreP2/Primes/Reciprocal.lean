import LegendreP2.Primes.GridMertens
import LegendreP2.Primes.FiniteBudgets
import LegendreP2.Primes.SmallEndpoints

/-! F8 / P3. All single- and double-ended reciprocal estimates from the verified finite grids and Dusart 5.6. -/
namespace LegendreP2.Primes

theorem endpoint_budgets (h : Dusart56) :
    endpointBudget 7 (5/2) ∧ endpointBudget 11 1 ∧ endpointBudget 23 (21/100) := by
  obtain ⟨h₁,h₂⟩ := mertens_grid_bounds h
  obtain ⟨f₁,f₂⟩ := finite_endpoint_grids h₁ h₂
  exact ⟨endpoint7 h f₁, endpoint11 h f₂, endpoint23 h⟩

theorem cell_budgets (h : Dusart56) : cellBudget 7 5 ∧ cellBudget 11 2 ∧ cellBudget 23 (42/100) := by
  obtain ⟨h₁,h₂⟩ := mertens_grid_bounds h
  obtain ⟨f₁,f₂⟩ := finite_endpoint_grids h₁ h₂
  exact ⟨cell7 h f₁, cell11 h f₂, cell23 h⟩

/-- The first finite grid begins at 1000, slightly before exp 7. -/
theorem cell_from_1000 (h : Dusart56) : cellBudget (Real.log 1000) 5 := by
  have he : endpointBudget (Real.log 1000) (5/2) := by
    intro x hx
    rw [Real.exp_log (by norm_num)] at hx
    by_cases ha : Real.exp 7 ≤ x
    · exact (endpoint_budgets h).1 x ha
    have e := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 7
    rw [← Real.exp_nat_mul] at e
    norm_num at e
    have h₁₁ : Real.exp 7 ≤ 59874 := by linarith
    obtain ⟨hm₁,hm₂⟩ := mertens_grid_bounds h
    have hcell := (coversSeven state1000).2 x hx (by change x ≤ 59874; linarith)
    simp only [Rat.cast_div, Rat.cast_ofNat] at hcell
    apply hcell
    · norm_num [gridMLo] at hm₁ ⊢ <;> exact hm₁
    · norm_num [gridMHi] at hm₂ ⊢ <;> exact hm₂
  convert cell_of_endpoint (Real.log_pos (by norm_num)) (by norm_num) he using 1 <;> norm_num

theorem anchored_error (h : Dusart56) (x : ℝ) :
    |Hleft x - Real.log (Real.log x) - mertensConstant| ≤
      |(Hleft x - Hleft 60001) - (Real.log (Real.log x) - Real.log (Real.log 60001))| +
      1/(11 : ℝ)^3 := by
  obtain ⟨hm₁,hm₂⟩ := mertens_grid_bounds h
  have ha := anchor60001 h (finite_endpoint_grids hm₁ hm₂).2
  calc
    _ = |((Hleft x - Hleft 60001) - (Real.log (Real.log x) - Real.log (Real.log 60001))) +
          (Hleft 60001 - Real.log (Real.log 60001) - mertensConstant)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add le_rfl ha)

theorem suffix_from_prime (h : Dusart56) {p : ℕ} (hp : p.Prime) {x : ℝ} (hx : (p : ℝ) ≤ x) :
    |Hleft x - Real.log (Real.log x) - mertensConstant| ≤ smallEndpointSuffix p :=
  smallEndpointSuffix_bound (endpoint_budgets h).2.1 hp hx

end LegendreP2.Primes
