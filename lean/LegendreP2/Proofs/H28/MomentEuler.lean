import LegendreP2.Proofs.H28.EulerHead
import LegendreP2.Proofs.G15.Euler
import LegendreP2.Interval.Tactic

/-! S7 coefficient moments. Exact small-prime Euler product through 1999
and a square-root tail starting immediately after prime 11. -/
namespace LegendreP2.Proofs.H28
open G15 Finset
noncomputable section

theorem eulerLinear (T : Finset ℕ) (pr : ∀ p ∈ T, p.Prime ∧ 11 < p) :
    (∏ p ∈ T, (1 + 2/((p:ℝ)-1)/p)) ≤ 10491/10000 := by
  let f := fun p : ℕ => 1 + 2/((p:ℝ)*(p-1))
  have changeF (p : ℕ) : 1+2/((p:ℝ)-1)/p = f p := by
    dsimp [f]; rw [div_div, mul_comm ((p:ℝ)-1)]
  simp_rw [changeF]
  rw [← prod_filter_mul_prod_filter_not T (fun p => p < 2000) f]
  have head := EulerPrefix.headBound T pr
  have tail := zeroth_moment_euler_one (T.filter (fun p => ¬p < 2000)) 1999 (by decide)
    (fun p hp => by have h := (mem_filter.mp hp).2; omega)
  have E : Real.exp (2/1999) ≤ 100101/100000 := le_of_lt (by interval_cert 18 8)
  apply (mul_le_mul head (tail.trans E) _ (by norm_num)).trans (by norm_num)
  apply prod_nonneg
  intro p hp
  have h : (1:ℝ) < p := by exact_mod_cast (pr p (mem_filter.mp hp).1).1.one_lt
  have := sub_pos.mpr h
  positivity

theorem eulerRoot (T : Finset ℕ) (pr : ∀ p ∈ T, p.Prime ∧ 11 < p) :
    (∏ p ∈ T, (1 + 2/((p:ℝ)-1)/Real.sqrt p)) ≤ 417/100 := by
  let z := fun p : ℕ => ((p:ℝ)+1)/(p*(p-1))/Real.sqrt p
  have zp (p : ℕ) (hp : p ∈ T) : 0 ≤ z p := by
    have h : (1:ℝ) < p := by exact_mod_cast (pr p hp).1.one_lt
    have := sub_pos.mpr h; dsimp [z]; positivity
  have localB (p : ℕ) (hp : p ∈ T) : 1+2/((p:ℝ)-1)/Real.sqrt p ≤ (1+z p)^2 := by
    have h : (1:ℝ) < p := by exact_mod_cast (pr p hp).1.one_lt
    have m : 1/((p:ℝ)-1) ≤ (p+1)/(p*(p-1)) := by
      apply (div_le_div_iff₀ (by linarith) (mul_pos (by linarith) (by linarith))).2
      nlinarith
    have two : 2/((p:ℝ)-1)/Real.sqrt p = 2*(1/((p:ℝ)-1)/Real.sqrt p) := by ring
    rw [two]
    have d : 1/((p:ℝ)-1)/Real.sqrt p ≤ z p := div_le_div_of_nonneg_right m (Real.sqrt_nonneg _)
    nlinarith only [d,sq_nonneg (z p)]
  have tail := first_moment_euler_tail T 11 (1/2) (by decide) (by norm_num) (fun p hp => (pr p hp).2)
  simp only [← Real.sqrt_eq_rpow] at tail
  change (∏ p ∈ T, (1+z p)) ≤ _ at tail
  calc
    _ ≤ ∏ p ∈ T, (1+z p)^2 := by
      apply prod_le_prod₀ _ localB
      intro p hp
      have h : (1:ℝ) < p := by exact_mod_cast (pr p hp).1.one_lt
      have := sub_pos.mpr h; positivity
    _ = (∏ p ∈ T, (1+z p))^2 := prod_pow ..
    _ ≤ _ := by
      apply (pow_le_pow_left₀ (prod_nonneg fun p hp => by have := zp p hp; positivity) tail 2).trans
      simp only [Nat.cast_ofNat]
      rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 11), ← Real.sqrt_eq_rpow, ← Real.exp_nat_mul]
      apply le_trans _ (le_of_lt (by interval_cert 24 12 : Real.exp (1426/1000) < 417/100))
      apply Real.exp_le_exp.mpr
      have h : (3316/1000:ℝ) ≤ Real.sqrt 11 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
      calc
        _ = (52/11)*(1/Real.sqrt 11) := by push_cast; ring
        _ ≤ (52/11)*(1/(3316/1000)) :=
          mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num) h) (by norm_num)
        _ ≤ _ := by norm_num

#print axioms eulerLinear
#print axioms eulerRoot
end
end LegendreP2.Proofs.H28
