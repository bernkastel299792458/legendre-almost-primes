import LegendreP2.Proofs.G14.LcmGroup
import LegendreP2.Proofs.G14.GcdSeparate
import LegendreP2.Proofs.G14.BoxCoefficient
import LegendreP2.Proofs.G14.Poly
import LegendreP2.Proofs.G14.Rankin

/-! G4c, S5 AUDIT_LCM_S5, “矩的对象” and “Euler 积的方向”.
Apply the two independent moment estimates to the same right-closed dyadic box. -/
noncomputable section
open Finset LegendreP2.Skeleton
namespace LegendreP2.Proofs.G14

theorem lcm_box_L2 (S : Finset ℕ) (hS : divClosed S) (R w : ℝ) (j : ℕ)
    (hR : 1 < R) (hsize : ∀ i ∈ S, (i:ℝ) < R) (hw : 0 ≤ w)
    (hamp : ∀ i ∈ S, R/2^(j+1) < (i:ℝ) → |selbergCoeff S i| ≤ w) :
    let X := R^2 / 2^j
    let y := 2*Real.log R
    let s := 1+8/y
    let poly := ∑ k ∈ Finset.range 9, (Nat.choose 8 k : ℝ)*y^k / k.factorial
    let rankin := Real.exp 8*(1+y/8)^8 * ∏ p ∈ (Finset.range 98).filter Nat.Prime,
      (1+8*(p:ℝ)^(-s)) * (1-(p:ℝ)^(-s))^8
    (∑ m ∈ (lcmSupport S).filter (fun m : ℕ => X/2 < (m:ℝ) ∧ (m:ℝ) ≤ X),
      (lcmCoeff S (selbergCoeff S) m)^2) ≤ X*w^4*min poly rankin := by
  let X := R^2 / 2^j
  let y := 2*Real.log R
  let T := (lcmSupport S).filter (fun m : ℕ => X/2 < (m:ℝ) ∧ (m:ℝ) ≤ X)
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hy : 0 < y := mul_pos (by norm_num) (Real.log_pos hR)
  have hxy : X ≤ Real.exp y := by
    have hR' : 0 < R := by linarith
    have he : Real.exp y = R^2 := by
      dsimp [y]
      rw [two_mul, Real.exp_add, Real.exp_log hR', pow_two]
    rw [he]
    exact div_le_self (sq_nonneg R) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  have hT (m : ℕ) (hm : m ∈ T) : 0 < m ∧ Squarefree m ∧ (m:ℝ) ≤ X := by
    obtain ⟨hmem, _, hmX⟩ := mem_filter.mp hm
    have hsf := lcmSupport_squarefree hS hmem
    exact ⟨Nat.pos_of_ne_zero hsf.ne_zero, hsf, hmX⟩
  have hp := poly_moment_bound T X y hX hy.le hxy hT
  have hr := rankin_moment T X y hX hy hxy hT
  dsimp only at hr ⊢
  calc
    _ ≤ ∑ m ∈ T, w^4 * (9:ℝ)^m.primeFactors.card :=
      sum_le_sum fun m hm => box_coefficient_sq S hS R w j m hR hsize hw hamp (mem_filter.mp hm).2.1
    _ = w^4 * ∑ m ∈ T, (9:ℝ)^m.primeFactors.card := (mul_sum ..).symm
    _ ≤ w^4 * min _ _ := mul_le_mul_of_nonneg_left (le_min hp hr) (by positivity)
    _ = _ := by rw [← mul_min_of_nonneg _ _ hX]; ring

-- Verify all three signatures against the skeleton without using its proofs.
example : (type_of% LegendreP2.Proofs.G14.lcm_group) =
    (type_of% LegendreP2.Skeleton.lcm_group) := rfl

example : (type_of% LegendreP2.Proofs.G14.gcd_separate) =
    (type_of% LegendreP2.Skeleton.gcd_separate) := rfl

example : (type_of% LegendreP2.Proofs.G14.lcm_box_L2) =
    (type_of% LegendreP2.Skeleton.lcm_box_L2) := rfl

#print axioms LegendreP2.Proofs.G14.lcm_group
#print axioms LegendreP2.Proofs.G14.gcd_separate
#print axioms LegendreP2.Proofs.G14.lcm_box_L2

end LegendreP2.Proofs.G14
