import LegendreP2.Proofs.G10.FirstLayer
import LegendreP2.Proofs.G10.Recurrence
import LegendreP2.Proofs.G10.LayerIntegral
import LegendreP2.Proofs.G10.Subcut
import LegendreP2.Proofs.G10.LossRegularity

/-! R23, R1 §2 and V2 §2. Estimate the exact child at cutoff p before
summing the Euler-weighted law of the largest tag. -/
noncomputable section
open Finset MeasureTheory LegendreP2.Skeleton
open Set
namespace LegendreP2.Proofs.G10

private theorem unit_integral_le {g h : ℝ → ℝ} (hm : Measurable h)
    (hn : ∀ v, 0 ≤ h v) (M : ℝ) (hM : ∀ v, h v ≤ M)
    (hle : ∀ v ∈ Ioo (0:ℝ) 1, g v ≤ h v) :
    (∫ v in (0:ℝ)..1, g v) ≤ ∫ v in (0:ℝ)..1, h v := by
  simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hi : IntegrableOn h (Ioo (0:ℝ) 1) := Integrable.of_bound hm.aestronglyMeasurable M
    (ae_of_all _ (fun v => by simpa [Real.norm_eq_abs, abs_of_nonneg (hn v)] using hM v))
  by_cases hg : IntegrableOn g (Ioo (0:ℝ) 1)
  · apply setIntegral_mono_on hg hi measurableSet_Ioo hle
  · rw [integral_undef hg]
    exact integral_nonneg hn

theorem recursive_step (side : TreeSide) (j : ℕ) (c B z d K b : ℝ)
    (hc : 0 < c) (hB : 3 ≤ B) (hz : 3 ≤ z) (hK : 1 ≤ K)
    (hg : B < z → c = Real.log B * oddEuler B)
    (hr : PositiveRatio (modelPotential c B z) K (tagTop c B z))
    (hd : 0 < d) (hb : 0 < b) (ht : b ≤ tagTop c B z)
    (hfloor : lossFloor (j+1) ≤ d/b-1)
    (hgate : ∀ t : ℝ, 0 < t → t < tagTop c B z → ((tested side 1 → 3*t < d) ↔ t < b))
    (hchild : ∀ p ∈ oddPrimes z, ∀ d' : ℝ, lossFloor (j+1) ≤ d'/tagTop c B p →
      averagedLayer (otherSide side) c B p (Real.exp d') (j+1) ≤
        oddEuler p * lossLayer K (j+1) (d'/tagTop c B p)) :
    averagedLayer side c B z (Real.exp d) (j+2) ≤
      modelPotential c B z b * rosserStep K (lossLayer K (j+1)) (d/b) := by
  classical
  let r := d/b
  let L := lossLayer K (j+1)
  let f := fun y : ℝ => L (max r y - 1)
  obtain ⟨hpos, hmono⟩ := lossLayer_regular K hK (j+1)
  have hdom (y : ℝ) : lossFloor (j+1) ≤ max r y - 1 :=
    hfloor.trans (sub_le_sub_right (le_max_left r y) 1)
  have hm : Antitone f := fun x y h => hmono (hdom x) (hdom y)
    (sub_le_sub_right (max_le_max_left r h) 1)
  have hn (y : ℝ) : 0 ≤ f y := hpos _ (hdom y)
  have hmax (y : ℝ) : f y ≤ L (r-1) :=
    hmono hfloor (hdom y) (sub_le_sub_right (le_max_left r y) 1)
  have hw := (hr b b hb le_rfl ht).1
  have hcmp (p : ℕ) (hp : p ∈ oddPrimes z) :
      (∫ v in (0:ℝ)..1, if tested side 1 → 3 * drawTag c B p v < d then
        averagedLayer (otherSide side) c B p (Real.exp (d-drawTag c B p v)) (j+1)/p else 0) ≤
      ∫ v in (0:ℝ)..1, if labelValue c B p v ∈ Ioo 0 b then
        (oddEuler p/p)*f (d/labelValue c B p v) else 0 := by
    let a := labelValue c B p
    have ha : Measurable a := labelValue_measurable .. 
    have hp₀ : 0 < (p:ℝ) := by exact_mod_cast ((mem_oddPrimes_iff _ _).mp hp).2.1.pos
    have hp₃ : (3:ℝ) ≤ p := by
      exact_mod_cast (show 3 ≤ p from ((mem_oddPrimes_iff _ _).mp hp).2.2)
    have hw₀ := (div_pos (euler_positive p) hp₀).le
    apply unit_integral_le (M := (oddEuler p / p) * L (r-1))
    · exact Measurable.ite (ha measurableSet_Ioo)
        (measurable_const.mul (hm.measurable.comp (measurable_const.div ha))) measurable_const
    · intro v
      split_ifs <;> first | exact mul_nonneg hw₀ (hn _) | exact le_rfl
    · intro v
      split_ifs
      · exact mul_le_mul_of_nonneg_left (hmax _) hw₀
      · exact mul_nonneg hw₀ (hpos _ hfloor)
    · intro v hv
      obtain ⟨hlo, _, hhi⟩ := labelValue_bounds hc hB hg hp ⟨hv.1, hv.2.le⟩
      have hv₀ : 0 < tagTop c B p := tagTop_pos c B p hc hp₃
      have ha₀ : 0 < a v := hv₀.trans_le hlo
      have htest := hgate (a v) ha₀ (hhi hv.2)
      change (if tested side 1 → 3*a v < d then _ else 0) ≤
        (if a v ∈ Ioo 0 b then _ else 0)
      by_cases h : a v < b
      · rw [if_pos (htest.mpr h), if_pos (show a v ∈ Ioo 0 b from ⟨ha₀, h⟩)]
        have harg : r ≤ d/a v := div_le_div_of_nonneg_left hd.le ha₀ h.le
        have hbudget : 0 ≤ d - a v := by
          have h₁ : 1 ≤ lossFloor (j+1) := by unfold lossFloor; split <;> norm_num
          have h₂ : 1 ≤ d/a v := by dsimp [r] at harg; linarith
          have := (le_div_iff₀ ha₀).mp h₂
          linarith
        have hshift : d/a v-1 ≤ (d-a v)/tagTop c B p := calc
          _ = (d-a v)/a v := by rw [sub_div, div_self ha₀.ne']
          _ ≤ _ := div_le_div_of_nonneg_left hbudget hv₀ hlo
        have hlow := hfloor.trans (sub_le_sub_right harg 1)
        have hupper := (hchild p hp _ (hlow.trans hshift)).trans
          (mul_le_mul_of_nonneg_left (hmono hlow (hlow.trans hshift) hshift) (euler_positive p).le)
        calc
          _ ≤ (oddEuler p * L (d/a v-1))/p := div_le_div_of_nonneg_right hupper hp₀.le
          _ = (oddEuler p/p) * f (d/a v) := by simp only [f, max_eq_right harg]; ring
      · rw [if_neg (fun h' => h (htest.mp h')), if_neg (fun h' => h h'.2)]
  have hs := (Finset.sum_le_sum hcmp)
  rw [← averagedLayer_recurrence, layerIntegral_eq c B z d b f hd hb hw
    (fun _ _ _ _ h => hm h) (fun y _ => hn y)] at hs
  apply hs.trans
  apply mul_le_mul_of_nonneg_left _ hw.le
  have he : (∫ y in Ici r, f y ∂invertedMeasure c B z d b) =
      ∫ y in Ici r, L (y-1) ∂invertedMeasure c B z d b := by
    apply setIntegral_congr_fun measurableSet_Ici
    exact fun y hy => congrArg (fun x => L (x-1)) (max_eq_right hy)
  rw [he]
  exact rosserStep_of_cumulative _ K r L hK (div_pos hd hb)
    (invertedMeasure_cumulative c B z K d b hc hB hg hd hb ht hr)
    (fun _ hx _ hy h => hmono (hfloor.trans hx) (hfloor.trans hy) h)
    (fun x hx => hpos _ (hfloor.trans hx))
    (lossLayer_shift_integrable K hK (j+1) r hfloor)

end LegendreP2.Proofs.G10
