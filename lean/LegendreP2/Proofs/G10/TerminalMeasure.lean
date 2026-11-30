import LegendreP2.Proofs.G10.TerminalHybrid
import LegendreP2.Proofs.G10.Operator
import LegendreP2.Proofs.G10.Depends

/-! R23, R1 §2. The finite Euler-weighted label measure, its mass on
half-open intervals, and the cumulative bound after inversion. -/
noncomputable section
open Set Finset MeasureTheory LegendreP2.Skeleton
open scoped ENNReal
namespace LegendreP2.Proofs.G10

abbrev labelValue := drawTag

theorem labelValue_measurable (c B : ℝ) (p : ℕ) : Measurable (labelValue c B p) :=
  drawTag_measurable c B p

def labelLaw (c B : ℝ) (p : ℕ) : Measure ℝ :=
  (volume.restrict (Ioc (0:ℝ) 1)).map (labelValue c B p)

instance (c B : ℝ) (p : ℕ) : IsFiniteMeasure (labelLaw c B p) :=
  Measure.isFiniteMeasure_map _ _

def terminalMeasure (c B z : ℝ) : Measure ℝ :=
  ∑ p ∈ oddPrimes z, (oddEuler p / p).toNNReal • labelLaw c B p

instance (c B z : ℝ) : IsFiniteMeasure (terminalMeasure c B z) := by
  unfold terminalMeasure
  infer_instance

private theorem terminalAt_eq (c B a : ℝ) (p : ℕ) :
    terminalAt c B a p = (labelLaw c B p).real (Ici a) * (oddEuler p / p) := by
  have he : terminalAt c B a p = ∫ v in (0:ℝ)..1,
      if a ≤ labelValue c B p v then oddEuler p / p else 0 := by
    by_cases h : (p:ℝ) < B <;> simp [terminalAt, labelValue, drawTag, h]
  rw [he, intervalIntegral.integral_of_le zero_le_one]
  let A := (labelValue c B p) ⁻¹' Ici a
  have hA : MeasurableSet A := (labelValue_measurable ..) measurableSet_Ici
  change (∫ v, A.indicator (fun _ => oddEuler p / p) v ∂volume.restrict (Ioc 0 1)) = _
  rw [integral_indicator_const _ hA, smul_eq_mul]
  congr 1
  simp only [labelLaw, measureReal_def, Measure.map_apply (labelValue_measurable ..) measurableSet_Ici, A]

theorem terminalMeasure_tail (c B z a : ℝ) :
    (terminalMeasure c B z).real (Ici a) = ∑ p ∈ oddPrimes z, terminalAt c B a p := by
  rw [measureReal_def, terminalMeasure, Measure.finsetSum_apply, ENNReal.toReal_sum]
  · apply sum_congr rfl
    intro p _
    rw [terminalAt_eq]
    have hp : 0 ≤ oddEuler p / p := div_nonneg (euler_positive p).le (Nat.cast_nonneg p)
    simp [Measure.smul_apply, ENNReal.toReal_mul, measureReal_def, hp, mul_comm]
  · intro p _
    exact measure_ne_top _ _

theorem terminalMeasure_interval (c B z a b : ℝ) (hc : 0 < c) (hB : 3 ≤ B)
    (hglue : B < z → c = Real.log B * oddEuler B)
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ tagTop c B z) :
    (terminalMeasure c B z).real (Ico a b) =
      (if z ≤ B then fun t => min 1 (c/t) else tagPotential c B) a -
      (if z ≤ B then fun t => min 1 (c/t) else tagPotential c B) b := by
  rw [← Ici_sdiff_Ici, measureReal_sdiff (Set.Ici_subset_Ici.mpr hab) measurableSet_Ici,
    terminalMeasure_tail, terminalMeasure_tail, ← sum_sub_distrib]
  exact terminal_interval c B z a b hc hB hglue ha hab hb

/-- Distribution of the inverted first tag y=d/t, cut strictly at b and
normalized by the potential at b. -/
def invertedMeasure (c B z d b : ℝ) : Measure ℝ :=
  let W := if z ≤ B then fun t => min 1 (c/t) else tagPotential c B
  ENNReal.ofReal (1 / W b) •
    ((terminalMeasure c B z).restrict (Ioo 0 b)).map (fun t : ℝ => d/t)

theorem invertedMeasure_cumulative (c B z K d b : ℝ) (hc : 0 < c) (hB : 3 ≤ B)
    (hglue : B < z → c = Real.log B * oddEuler B) (hd : 0 < d)
    (hb : 0 < b) (htop : b ≤ tagTop c B z)
    (hratio : PositiveRatio (if z ≤ B then fun t => min 1 (c/t) else tagPotential c B) K
      (tagTop c B z)) (T : ℝ) (hT : d/b ≤ T) :
    invertedMeasure c B z d b (Icc (d/b) T) ≤ ENNReal.ofReal (K*T/(d/b)-1) := by
  have hT₀ := (div_pos hd hb).trans_le hT
  have hab : d/T ≤ b := (div_le_iff₀ hT₀).mpr (by
    simpa [mul_comm] using (div_le_iff₀ hb).mp hT)
  have he : ((fun t : ℝ => d/t) ⁻¹' Icc (d/b) T) ∩ Ioo 0 b = Ico (d/T) b := by
    ext t
    change (d/b ≤ d/t ∧ d/t ≤ T) ∧ 0 < t ∧ t < b ↔ d/T ≤ t ∧ t < b
    constructor
    · rintro ⟨⟨_, h⟩, ht, hb'⟩
      exact ⟨(div_le_iff₀ hT₀).mpr (by simpa [mul_comm] using (div_le_iff₀ ht).mp h), hb'⟩
    · rintro ⟨ha, ht⟩
      have ht' := (div_pos hd hT₀).trans_le ha
      exact ⟨⟨div_le_div_of_nonneg_left hd.le ht' ht.le, (div_le_iff₀ ht').mpr
        (by simpa [mul_comm] using (div_le_iff₀ hT₀).mp ha)⟩, ht', ht⟩
  have hm : Measurable (fun t : ℝ => d/t) := by fun_prop
  rw [invertedMeasure, Measure.smul_apply, Measure.map_apply hm measurableSet_Icc,
    Measure.restrict_apply (hm measurableSet_Icc), he, ← ofReal_measureReal (measure_ne_top _ _),
    terminalMeasure_interval _ _ _ _ _ hc hB hglue (div_pos hd hT₀) hab htop]
  change ENNReal.ofReal _ * ENNReal.ofReal _ ≤ _
  rw [← ENNReal.ofReal_mul (one_div_nonneg.mpr (hratio b b hb le_rfl htop).1.le)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [one_div, div_eq_inv_mul, mul_one] using positiveRatio_cumulative hratio hb htop hd hT

end LegendreP2.Proofs.G10
