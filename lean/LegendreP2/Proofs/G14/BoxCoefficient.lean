import LegendreP2.Proofs.G14.LcmFiber

/-! G4c, S5 AUDIT_LCM_S5. In a right-closed dyadic box each factor
of an lcm representation lies in the range of the given amplitude bound. -/
noncomputable section
open Finset LegendreP2.Skeleton
namespace LegendreP2.Proofs.G14

private lemma axis_lower {R a b : ℝ} {j : ℕ} (hR : 0 < R) (ha : 0 ≤ a)
    (hb : b ≤ R) (h : R^2 / 2^j / 2 < a*b) : R/2^(j+1) < a := by
  have h' : R^2 / 2^j / 2 < a*R := h.trans_le (mul_le_mul_of_nonneg_left hb ha)
  rw [div_div, div_lt_iff₀ (by positivity)] at h'
  apply (div_lt_iff₀ (by positivity)).2
  apply (mul_lt_mul_iff_right₀ hR).1
  simpa only [pow_two, pow_succ (2:ℝ) j, mul_assoc, mul_left_comm, mul_comm] using h'

lemma box_coefficient_sq (S : Finset ℕ) (hS : divClosed S) (R w : ℝ) (j m : ℕ)
    (hR : 1 < R) (hsize : ∀ i ∈ S, (i:ℝ) < R) (hw : 0 ≤ w)
    (hamp : ∀ i ∈ S, R/2^(j+1) < (i:ℝ) → |selbergCoeff S i| ≤ w)
    (hm : R^2 / 2^j / 2 < (m:ℝ)) :
    (lcmCoeff S (selbergCoeff S) m)^2 ≤ w^4 * (9:ℝ)^m.primeFactors.card := by
  let c := selbergCoeff S
  have hz (z : ℕ × ℕ) (hz : z ∈ lcmFiber S m) : |c z.1 * c z.2| ≤ w^2 := by
    obtain ⟨hzS, hl⟩ := mem_filter.mp hz
    obtain ⟨ha, hb⟩ := mem_product.mp hzS
    change Nat.lcm z.1 z.2 = m at hl
    have hd : m ≤ z.1*z.2 := hl ▸ Nat.lcm_le_mul (hS.2.1 _ ha).1 (hS.2.1 _ hb).1
    have hbox : R^2 / 2^j / 2 < (z.1:ℝ)*z.2 := hm.trans_le (by exact_mod_cast hd)
    have hR' : 0 < R := by linarith
    have h₁ := hamp _ ha (axis_lower hR' (Nat.cast_nonneg _) (hsize _ hb).le hbox)
    rw [mul_comm (z.1:ℝ)] at hbox
    have h₂ := hamp _ hb (axis_lower hR' (Nat.cast_nonneg _) (hsize _ ha).le hbox)
    rw [abs_mul, pow_two]
    exact mul_le_mul h₁ h₂ (abs_nonneg _) hw
  have hc : ((lcmFiber S m).card : ℝ) ≤ (3:ℝ)^m.primeFactors.card := by
    exact_mod_cast card_lcmFiber_le S hS m
  have hcoef : |lcmCoeff S c m| ≤ w^2 * (3:ℝ)^m.primeFactors.card := calc
    _ ≤ ∑ z ∈ lcmFiber S m, |c z.1 * c z.2| := by
      rw [lcmCoeff_eq_sum_fiber]
      exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ _z ∈ lcmFiber S m, w^2 := sum_le_sum hz
    _ = w^2 * ((lcmFiber S m).card : ℝ) := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (sq_nonneg w)
  calc
    _ = |lcmCoeff S c m|^2 := (sq_abs _).symm
    _ ≤ (w^2 * (3:ℝ)^m.primeFactors.card)^2 :=
      pow_le_pow_left₀ (abs_nonneg _) hcoef 2
    _ = _ := by
      rw [mul_pow, ← pow_mul w, ← pow_mul (3:ℝ), Nat.mul_comm m.primeFactors.card 2,
        pow_mul (3:ℝ) 2]
      norm_num

end LegendreP2.Proofs.G14
