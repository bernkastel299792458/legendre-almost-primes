import LegendreP2.Proofs.G10.TerminalMeasure

/-! R23, R1 `audit_hybrid` §2. Integration of the largest remaining label
against its Euler-weighted law and inversion on the strict parent interval. -/

noncomputable section
open Set Finset MeasureTheory LegendreP2.Skeleton
open scoped ENNReal
namespace LegendreP2.Proofs.G10

theorem terminalMeasure_integral (c B z : ℝ) (g : ℝ → ℝ) (hg : Measurable g)
    (M : ℝ) (hM : ∀ t, ‖g t‖ ≤ M) :
    (∫ t, g t ∂terminalMeasure c B z) =
      ∑ p ∈ oddPrimes z, (oddEuler p/p) * ∫ v in (0:ℝ)..1, g (labelValue c B p v) := by
  have hi (p : ℕ) : Integrable g ((oddEuler p / p).toNNReal • labelLaw c B p) :=
    Integrable.of_bound hg.aestronglyMeasurable M (ae_of_all _ hM)
  rw [terminalMeasure, integral_finsetSum_measure (fun p _ => hi p)]
  apply sum_congr rfl
  intro p _
  have hw : 0 ≤ oddEuler p / p := div_nonneg (euler_positive p).le (Nat.cast_nonneg p)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_smul_nnreal_measure, labelLaw,
    integral_map_of_stronglyMeasurable (labelValue_measurable c B p) hg.stronglyMeasurable]
  simp only [NNReal.smul_def, Real.coe_toNNReal _ hw, smul_eq_mul]

/-- The finite sum with the strict parent-coordinate cutoff is exactly the
normalized integral on the inverted ray. Monotonicity and positivity are
needed only on that ray. -/
theorem layerIntegral_eq (c B z d b : ℝ) (f : ℝ → ℝ) (hd : 0 < d) (hb : 0 < b)
    (hW : 0 < (if z ≤ B then fun t => min 1 (c/t) else tagPotential c B) b)
    (hf : AntitoneOn f (Set.Ici (d/b))) (hn : ∀ y ∈ Set.Ici (d/b), 0 ≤ f y) :
    (∑ p ∈ oddPrimes z, ∫ v in (0:ℝ)..1,
      if labelValue c B p v ∈ Set.Ioo 0 b then
        (oddEuler p/p)*f (d/labelValue c B p v) else 0) =
      (if z ≤ B then fun t => min 1 (c/t) else tagPotential c B) b *
        ∫ y in Set.Ici (d/b), f y ∂invertedMeasure c B z d b := by
  let s := d/b
  let W := (if z ≤ B then fun t => min 1 (c/t) else tagPotential c B) b
  let g (y : ℝ) := f (max s y)
  have hm : Antitone g := fun x y h =>
    hf (show s ≤ max s x from le_max_left s x)
      (show s ≤ max s y from le_max_left s y) (max_le_max_left s h)
  have hg (y : ℝ) (hy : s ≤ y) : g y = f y := by simp [g, max_eq_right hy]
  have hy {t : ℝ} (ht : t ∈ Set.Ioo 0 b) : s ≤ d/t :=
    div_le_div_of_nonneg_left hd.le ht.1 ht.2.le
  let inv := fun t : ℝ => d/t
  have hmeas : Measurable inv := by dsimp [inv]; fun_prop
  let G := (Set.Ioo 0 b).indicator (fun t => g (inv t))
  have hG : Measurable G := (hm.measurable.comp hmeas).indicator measurableSet_Ioo
  have hbound (t : ℝ) : ‖G t‖ ≤ f s := by
    by_cases ht : t ∈ Set.Ioo 0 b
    · have hst := hy ht
      simpa only [G, Set.indicator_of_mem ht, inv, hg _ hst, Real.norm_eq_abs,
        abs_of_nonneg (hn _ hst)] using hf (le_refl s) hst hst
    · simpa only [G, Set.indicator_of_notMem ht, norm_zero] using hn s (le_refl s)
  have hreach : Set.Ioo 0 b ⊆ inv ⁻¹' Set.Ici s := fun _ ht => hy ht
  calc
    _ = ∫ t, G t ∂terminalMeasure c B z := by
      rw [terminalMeasure_integral c B z G hG (f s) hbound]
      apply sum_congr rfl
      intro p _
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        ← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ (fun v => by
        by_cases ht : labelValue c B p v ∈ Set.Ioo 0 b
        · simp only [if_pos ht, G, Set.indicator_of_mem ht, inv, hg _ (hy ht)]
        · simp only [if_neg ht, G, Set.indicator_of_notMem ht, mul_zero])
    _ = W * ∫ y in Set.Ici s, g y ∂invertedMeasure c B z d b := by
      have hc : W*(1/W) = 1 := by field_simp [show W ≠ 0 from hW.ne']
      change (∫ t, (Set.Ioo 0 b).indicator (fun t => g (inv t)) t ∂terminalMeasure c B z) =
        W * ∫ y in Set.Ici s, g y ∂(ENNReal.ofReal (1/W) •
          ((terminalMeasure c B z).restrict (Set.Ioo 0 b)).map inv)
      rw [integral_indicator measurableSet_Ioo, Measure.restrict_smul, integral_smul_measure,
        smul_eq_mul, ENNReal.toReal_ofReal (one_div_nonneg.mpr hW.le),
        ← mul_assoc, hc, one_mul, setIntegral_map measurableSet_Ici
        hm.measurable.aestronglyMeasurable hmeas.aemeasurable,
        Measure.restrict_restrict (hmeas measurableSet_Ici), Set.inter_eq_right.mpr hreach]
    _ = _ := by
      congr 1
      apply setIntegral_congr_fun measurableSet_Ici
      intro y hy'
      exact hg y hy'

end LegendreP2.Proofs.G10
