import LegendreP2.Proofs.G18.B2Finite
import LegendreP2.Proofs.G18.B2Modes
import LegendreP2.Proofs.G18.PoissonCosts

/-! B2, S2/PRIME.md P1. The two frequencies of each Vaaler pair are
priced together. A main integral is extracted at positive interior frequencies. -/
namespace LegendreP2.Proofs.G18
open LegendreP2.Skeleton MeasureTheory Set
noncomputable section

theorem poissonModeCost {a b A B : ℝ} {f d dd : ℝ → ℝ}
    (hab : a ≤ b) (hA : |A| ≤ 1/2)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (d t) t)
    (hd : ∀ t ∈ Icc a b, HasDerivAt d (dd t) t)
    (hdd : ContinuousOn dd (Icc a b)) (hneg : ∀ t ∈ Icc a b, dd t ≤ 0)
    (hda : d a = B) (hdb : d b = A) (hl : ∀ t ∈ Icc a b, A ≤ d t ∧ d t ≤ B)
    (j : ℕ) :
    let m := (j:ℝ)+1
    let i := ∫ x in a..b, fourierE (f x-m*x)
    Real.pi * ‖(poissonMode a b f d m - poissonMode a b f d (-m))/(m:ℂ) -
      (if m < B+1/2 then i else 0)‖ ≤ poissonEndpointCost A m + poissonEndpointCost B m +
      (if m < B+1/2 then 1/m else poissonEndpointCost (-A) m + poissonEndpointCost (-B) m) := by
  let m := (j:ℝ)+1
  let i := ∫ x in a..b, fourierE (f x-m*x)
  let r := if m<B+1/2 then i else 0
  let F := poissonMode a b f d
  have hm : 0 < m := by dsimp [m]; positivity
  have hm1 : 1 ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hmc : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have low : Real.pi*‖F (-m)‖/m ≤ poissonEndpointCost A m + poissonEndpointCost B m := by
    have h := poissonExteriorMode (k := -m) hab hf hd hdd hneg (fun t ht => by
      linarith [(hl t ht).1, (abs_le.mp hA).1])
    rw [hda,hdb] at h
    calc
      _ ≤ (|B/(B- -m)|+|A/(A- -m)|)/m := div_le_div_of_nonneg_right h hm.le
      _ = _ := by
        simp only [abs_div, sub_neg_eq_add, poissonEndpointCost]
        rw [add_comm B m, add_comm A m]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
  have high : Real.pi*‖F m-(m:ℂ)*r‖/m ≤ (if m<B+1/2 then 1/m
      else poissonEndpointCost (-A) m + poissonEndpointCost (-B) m) := by
    by_cases he : m<B+1/2
    · have hdc : ContinuousOn d (Icc a b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
      have hfc : ContinuousOn f (Icc a b) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
      have hc : Continuous fourierE := by unfold fourierE; fun_prop
      have hw : ContinuousOn (fun t => fourierE (f t-m*t)) (Icc a b) :=
        hc.comp_continuousOn (hfc.sub (continuousOn_const.mul continuousOn_id))
      have hid : F m-(m:ℂ)*i = ∫ x in a..b, ((d x-m:ℝ):ℂ)*fourierE (f x-m*x) := by
        dsimp only [F, poissonMode, i]
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
          (f := fun x => (d x : ℂ)*fourierE (f x-m*x))
          (g := fun x => (m : ℂ)*fourierE (f x-m*x))
          (((Complex.continuous_ofReal.comp_continuousOn hdc).mul hw).intervalIntegrable_of_Icc hab)
          ((continuousOn_const.mul hw).intervalIntegrable_of_Icc hab)]
        exact intervalIntegral.integral_congr (fun x _ => by push_cast; ring)
      simp only [r, if_pos he, hid]
      exact div_le_div_of_nonneg_right (poissonInteriorMode hab hf hdc) hm.le
    · have h := poissonExteriorMode (k := m) hab hf hd hdd hneg (fun t ht => by
        linarith [(hl t ht).2])
      rw [hda,hdb] at h
      simp only [r, if_neg he, mul_zero, sub_zero]
      calc
        _ ≤ (|B/(B-m)|+|A/(A-m)|)/m := div_le_div_of_nonneg_right h hm.le
        _ = _ := by
          simp only [abs_div, poissonEndpointCost, abs_neg, ← sub_eq_add_neg]
          rw [abs_sub_comm B m, abs_sub_comm A m]
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring
  change Real.pi*‖(F m-F (-m))/(m:ℂ)-r‖ ≤ _
  have hid : (F m-F (-m))/(m:ℂ)-r = ((F m-(m:ℂ)*r)-F (-m))/(m:ℂ) := by
    field_simp
    <;> ring
  rw [hid, norm_div, Complex.norm_real, Real.norm_of_nonneg hm.le]
  calc
    _ ≤ Real.pi*((‖F m-(m:ℂ)*r‖+‖F (-m)‖)/m) := by
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (norm_sub_le _ _) hm.le) Real.pi_pos.le
    _ = Real.pi*‖F (-m)‖/m + Real.pi*‖F m-(m:ℂ)*r‖/m := by ring
    _ ≤ _ := add_le_add low high

end
end LegendreP2.Proofs.G18
