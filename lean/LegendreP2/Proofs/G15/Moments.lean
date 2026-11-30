import LegendreP2.Proofs.G15.Expansion
import LegendreP2.Proofs.G15.Local
import LegendreP2.Proofs.G15.Products

/-! G5, S7 JOINT_PROOF §I (1) and S8 SMOOTH_PROOF, first lcm moment.
After collecting each signed fiber, sum its absolute coefficients over the
divisors of the two indices' lcm and evaluate this sum prime by prime. -/

noncomputable section
open Finset LegendreP2.Skeleton
namespace LegendreP2.Proofs.G15

private theorem fiber_moment_le (T : Finset ℕ) (u v j : ℕ) (hu : Squarefree u)
    (hv : Squarefree v) :
    (∑ m ∈ T, (m : ℝ)^j * |localFiber u v m|) /
        ((u.totient : ℝ) * v.totient) ≤
      classWeight j u * classWeight j v *
        ∏ p ∈ (Nat.gcd u v).primeFactors, sharedDiscount j p := by
  rw [← local_moment u v j hu hv]
  apply div_le_div_of_nonneg_right _ (by positivity)
  let weight (m : ℕ) := (m : ℝ)^j * |∏ p ∈ m.primeFactors, localMark u v p|
  calc
    _ = ∑ m ∈ T.filter (· ∣ Nat.lcm u v), weight m := by
      rw [sum_filter]
      refine sum_congr rfl fun m _ => ?_
      rw [local_fiber u v m hu hv]
      by_cases h : m ∣ Nat.lcm u v <;> simp [h, weight, localMark]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro m hm
        exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hm).2, Nat.lcm_ne_zero hu.ne_zero hv.ne_zero⟩
      · intro m _ _
        exact mul_nonneg (by positivity) (abs_nonneg _)

set_option linter.unusedVariables false in
theorem signed_moments (S : Finset ℕ) (hS : divClosed S) (j : ℕ) (hj : j ≤ 1) :
    (gram S)^2 * (∑ m ∈ lcmSupport S, (m:ℝ)^j * |lcmCoeff S (selbergCoeff S) m|) ≤
      ∑ u ∈ S, ∑ v ∈ S, classWeight j u * classWeight j v *
        ∏ p ∈ (Nat.gcd u v).primeFactors, sharedDiscount j p := by
  apply (moment_expansion_le S hS j).trans
  exact sum_le_sum fun u hu => sum_le_sum fun v hv =>
    fiber_moment_le _ u v j (hS.2.1 u hu).2 (hS.2.1 v hv).2

end LegendreP2.Proofs.G15
