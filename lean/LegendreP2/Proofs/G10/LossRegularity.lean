import LegendreP2.Skeleton.SieveRosser
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! R23, R1 `audit_hybrid` §2. Shape of every finite Rosser majorant on
its admissible half-line. The closed cutoff at 3 matters when K exceeds 1. -/

noncomputable section
open Set MeasureTheory
open LegendreP2.Skeleton

namespace LegendreP2.Proofs.G10

/-- The domain needed at an internal node of the indicated parity. -/
def lossFloor (j : ℕ) : ℝ := if Odd j then 1 else 2

/-- The terminal layer vanishes at 3. Each further step moves the end of
the support to the right by at most one unit. -/
theorem lossLayer_vanish (K : ℝ) (j : ℕ) :
    ∀ s : ℝ, (j : ℝ) + 2 ≤ s → lossLayer K j s = 0 := by
  induction j with
  | zero => intro s _; rfl
  | succ j ih =>
    cases j with
    | zero =>
      intro s hs
      norm_num at hs
      simp [lossLayer, not_lt.mpr hs]
    | succ j =>
      intro s hs
      simp only [Nat.cast_succ] at hs
      have h₃ : ¬ s < 3 := by have := Nat.cast_nonneg (α := ℝ) j; linarith
      have hv (t : ℝ) (ht : s ≤ t) : lossLayer K (j+1) (t-1) = 0 := by
        apply ih
        push_cast
        linarith
      have hi : (∫ t in Ici s, lossLayer K (j+1) (t-1)) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun t ht => hv t ht
      simp [lossLayer, h₃, rosserStep, hv s le_rfl, hi]

private theorem shifted_integrable {b : ℝ → ℝ} {a L s : ℝ}
    (ha : AntitoneOn b (Ici a)) (hL : ∀ x, L ≤ x → b x = 0)
    (hs : a ≤ s-1) : IntegrableOn (fun x => b (x-1)) (Ici s) := by
  have hseg : AntitoneOn (fun x : ℝ => b (x-1)) (Icc s (L+1)) := by
    intro x hx y hy hxy
    exact ha (hs.trans (sub_le_sub_right hx.1 1)) (hs.trans (sub_le_sub_right hy.1 1))
      (sub_le_sub_right hxy 1)
  have htail : IntegrableOn (fun x => b (x-1)) (Ici (L+1)) := by
    refine integrableOn_zero.congr_fun (fun x hx => ?_) measurableSet_Ici
    exact (hL _ (by have h := mem_Ici.mp hx; linarith)).symm
  exact (integrableOn_union.mpr ⟨hseg.integrableOn_isCompact isCompact_Icc, htail⟩).mono_set
    Ici_subset_Icc_union_Ici

private def Regular (f : ℝ → ℝ) (a : ℝ) : Prop :=
  (∀ x, a ≤ x → 0 ≤ f x) ∧ AntitoneOn f (Ici a)

private theorem step_regular {K a L : ℝ} {b : ℝ → ℝ} (hK : 1 ≤ K) (ha : 0 < a)
    (hb : Regular b (a-1)) (hL : ∀ x, L ≤ x → b x = 0) :
    Regular (rosserStep K b) a := by
  have hK₀ : 0 ≤ K := by linarith
  have hn {s : ℝ} (hs : a ≤ s) :
      0 ≤ ∫ t in Ici s, b (t-1) := setIntegral_nonneg measurableSet_Ici
        (fun _ ht => hb.1 _ (sub_le_sub_right (hs.trans ht) 1))
  constructor
  · intro s hs
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hK) (hb.1 _ (sub_le_sub_right hs 1)))
      (mul_nonneg (div_nonneg hK₀ (ha.le.trans hs)) (hn hs))
  · intro x hx y hy hxy
    change a ≤ x at hx
    change a ≤ y at hy
    have hi : (∫ t in Ici y, b (t-1)) ≤ ∫ t in Ici x, b (t-1) := by
      apply setIntegral_mono_set (shifted_integrable hb.2 hL (sub_le_sub_right hx 1))
      · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with t ht
        exact hb.1 _ (sub_le_sub_right (hx.trans ht) 1)
      · exact (Ici_subset_Ici.mpr hxy).eventuallySubset
    apply add_le_add (mul_le_mul_of_nonneg_left
      (hb.2 (sub_le_sub_right hx 1) (sub_le_sub_right hy 1) (sub_le_sub_right hxy 1))
      (sub_nonneg.mpr hK))
    exact mul_le_mul (div_le_div_of_nonneg_left hK₀ (ha.trans_le hx) hxy)
      hi (hn hy) (div_nonneg hK₀ (ha.le.trans hx))

private theorem short_regular {K : ℝ} {R : ℝ → ℝ} (hK : 1 ≤ K) (hR : Regular R 3) :
    Regular (fun s => if s < 3 then 3*K/s * R 3 else R s) 1 := by
  have hK₀ : 0 ≤ 3*K := by linarith
  have h₃ : 0 ≤ R 3 := hR.1 _ le_rfl
  constructor
  · intro x hx
    dsimp only
    split_ifs with h
    · exact mul_nonneg (div_nonneg hK₀ (by linarith)) h₃
    · exact hR.1 _ (le_of_not_gt h)
  · intro x hx y hy hxy
    change 1 ≤ x at hx
    change 1 ≤ y at hy
    by_cases hx₃ : x < 3
    · by_cases hy₃ : y < 3
      · simp only [if_pos hx₃, if_pos hy₃]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hK₀ (by linarith) hxy) h₃
      · simp only [if_pos hx₃, if_neg hy₃]
        have hfac : 1 ≤ 3*K/x := (le_div_iff₀ (by linarith)).mpr (by linarith)
        exact (hR.2 (le_refl (3:ℝ)) (le_of_not_gt hy₃) (le_of_not_gt hy₃)).trans
          (le_mul_of_one_le_left h₃ hfac)
    · have hy₃ := (le_of_not_gt hx₃).trans hxy
      simpa only [if_neg hx₃, if_neg (not_lt.mpr hy₃)] using
        hR.2 (le_of_not_gt hx₃) hy₃ hxy

private theorem first_regular {K : ℝ} (hK : 1 ≤ K) :
    Regular (lossLayer K 1) 1 := by
  have hK₀ : 0 ≤ 3*K := by linarith
  have hn (s : ℝ) (hs : 1 ≤ s) (h : s < 3) : 0 ≤ 3*K/s-1 := by
    apply sub_nonneg.mpr
    exact (le_div_iff₀ (by linarith)).mpr (by linarith)
  constructor
  · intro s hs
    by_cases h : s < 3 <;> simp [lossLayer, h, hn, hs]
  · intro x hx y hy hxy
    change 1 ≤ x at hx
    by_cases h : y < 3
    · simp only [lossLayer, if_pos h, if_pos (lt_of_le_of_lt hxy h)]
      exact sub_le_sub_right (div_le_div_of_nonneg_left hK₀ (by linarith) hxy) 1
    · by_cases hx' : x < 3 <;> simp [lossLayer, h, hx', hn, hx]

/-- On the parity-specific domain every majorant is nonnegative and decreasing. -/
theorem lossLayer_regular (K : ℝ) (hK : 1 ≤ K) (j : ℕ) :
    (∀ x : ℝ, lossFloor j ≤ x → 0 ≤ lossLayer K j x) ∧
    AntitoneOn (lossLayer K j) (Ici (lossFloor j)) := by
  change Regular (lossLayer K j) (lossFloor j)
  induction j with
  | zero => exact ⟨fun _ _ => le_rfl, fun _ _ _ _ _ => le_rfl⟩
  | succ j ih =>
    cases j with
    | zero => simpa [lossFloor] using first_regular hK
    | succ j =>
      by_cases hj : Odd (j+2)
      · have hp : ¬ Odd (j+1) := by
          rw [Nat.odd_iff] at hj ⊢
          omega
        have hb : Regular (lossLayer K (j+1)) (3-1) := by
          norm_num
          simpa [lossFloor, hp] using ih
        have hR := step_regular (a := 3) hK (by norm_num) hb (lossLayer_vanish K (j+1))
        change Regular (lossLayer K (j+2)) (lossFloor (j+2))
        simpa only [lossLayer, lossFloor, hj, ite_true, true_and] using short_regular hK hR
      · have hp : Odd (j+1) := by
          rw [Nat.odd_iff] at hj ⊢
          omega
        have hb : Regular (lossLayer K (j+1)) (2-1) := by
          norm_num
          simpa [lossFloor, hp] using ih
        have hR := step_regular (a := 2) hK (by norm_num) hb (lossLayer_vanish K (j+1))
        change Regular (lossLayer K (j+2)) (lossFloor (j+2))
        simpa only [lossLayer, lossFloor, hj, false_and, if_false] using hR

/-- Integrability hypothesis of the cumulative comparison at every admissible step. -/
theorem lossLayer_shift_integrable (K : ℝ) (hK : 1 ≤ K) (j : ℕ) (s : ℝ)
    (hs : lossFloor j ≤ s-1) :
    IntegrableOn (fun y => lossLayer K j (y-1)) (Ici s) :=
  shifted_integrable (lossLayer_regular K hK j).2 (lossLayer_vanish K j) hs

end LegendreP2.Proofs.G10
