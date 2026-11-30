import LegendreP2.Skeleton.SieveRosser

/-! S7 EXTENSION_PROOF §IV. Linearity and uniform bounds for the actual
finite iterated tag integral used by the odd-tree price and its oscillation. -/
noncomputable section
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton MeasureTheory Finset

def BoundedTagFn (f : (ℕ → ℝ) → ℝ) : Prop :=
  Measurable f ∧ ∃ b : ℝ, ∀ t, ‖f t‖ ≤ b

theorem average_bounded (c B : ℝ) {F : (ℕ → ℝ) → ℝ} (hF : BoundedTagFn F)
    (ps : List ℕ) : BoundedTagFn (averageTags c B F ps) := by
  induction ps with
  | nil => exact hF
  | cons p ps ih =>
    obtain ⟨hm, b, hb⟩ := ih
    by_cases h : (p : ℝ) < B
    · simp only [averageTags, ite_eq_left h]
      constructor
      · simp only [intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1)]
        apply StronglyMeasurable.measurable
        apply StronglyMeasurable.integral_prod_right'
          (ν := volume.restrict (Set.Ioc (0 : ℝ) 1))
          (f := fun a : (ℕ → ℝ) × ℝ => averageTags c B F ps
            (Function.update a.1 p ((c / oddEuler p) / (1-a.2/p))))
        apply Measurable.stronglyMeasurable
        apply hm.comp
        exact (measurable_update' (X := fun _ : ℕ => ℝ) (a := p)).comp
          (measurable_fst.prodMk (show Measurable (fun a : (ℕ → ℝ) × ℝ =>
            (c / oddEuler p) / (1-a.2/p)) by fun_prop))
      · refine ⟨b, fun t => ?_⟩
        simpa using (intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (0:ℝ)) (b := 1) (C := b) fun v _ =>
            hb (Function.update t p ((c / oddEuler p) / (1-v/p))))
    · simp only [averageTags, ite_eq_right h]
      exact ⟨hm.comp (measurable_update_left (X := fun _ : ℕ => ℝ) (a := p) (x := Real.log p)),
        b, fun _ => hb _⟩

private theorem avg_norm (c B M : ℝ) (F : (ℕ → ℝ) → ℝ) (hF : ∀ t, ‖F t‖ ≤ M)
    (ps : List ℕ) (t : ℕ → ℝ) : ‖averageTags c B F ps t‖ ≤ M := by
  induction ps generalizing t with
  | nil => exact hF t
  | cons p ps ih =>
    by_cases h : (p : ℝ) < B
    · simp only [averageTags, if_pos h]
      simpa using (intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0:ℝ)) (b := 1) (C := M) fun v _ =>
          ih (Function.update t p ((c / oddEuler p) / (1-v/p))))
    · simpa only [averageTags, if_neg h] using ih (Function.update t p (Real.log p))

/-- A linear combination of measurable bounded coefficients can be
averaged one coefficient at a time. The multipliers may have either sign. -/
theorem tagMean_linear {ι : Type*} (I : Finset ι) (c B z : ℝ)
    (F : ι → (ℕ → ℝ) → ℝ) (v : ι → ℝ) (hF : ∀ i ∈ I, BoundedTagFn (F i)) :
    tagMean c B z (fun t => ∑ i ∈ I, F i t * v i) =
      ∑ i ∈ I, tagMean c B z (F i) * v i := by
  have aux (ps : List ℕ) (t : ℕ → ℝ) :
      averageTags c B (fun x => ∑ i ∈ I, F i x * v i) ps t =
        ∑ i ∈ I, averageTags c B (F i) ps t * v i := by
    induction ps generalizing t with
    | nil => rfl
    | cons p ps ih =>
      by_cases h : (p:ℝ) < B
      · simp only [averageTags, if_pos h, ih]
        rw [intervalIntegral.integral_finsetSum]
        · simp only [intervalIntegral.integral_mul_const]
        · intro i hi
          apply IntervalIntegrable.mul_const
          obtain ⟨hm, M, hb⟩ := average_bounded c B (hF i hi) ps
          apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0:ℝ) ≤ 1)).2
          apply Integrable.of_bound _ M (Filter.Eventually.of_forall fun _ => hb _)
          apply Measurable.aestronglyMeasurable
          apply hm.comp
          apply (measurable_update t (a := p)).comp
          fun_prop
      · simp only [averageTags, if_neg h, ih]
  exact aux _ _

def oddMeanCoeff (c B z Y : ℝ) (S : Finset ℕ) : ℝ :=
  tagMean c B z (fun t => subsetCoeff .upper t Y S)

private theorem coeff_bound (Y : ℝ) (S : Finset ℕ) (t : ℕ → ℝ) :
    ‖subsetCoeff .upper t Y S‖ ≤ 1 := by
  unfold subsetCoeff
  split <;> simp

theorem oddMeanCoeff_abs_le (c B z Y : ℝ) (S : Finset ℕ) : |oddMeanCoeff c B z Y S| ≤ 1 :=
  avg_norm c B 1 _ (coeff_bound Y S) _ _

theorem tagMean_oddExpansion (c B z Y : ℝ) (v : Finset ℕ → ℝ) :
    tagMean c B z (fun t => ∑ S ∈ (oddPrimes z).powerset, subsetCoeff .upper t Y S * v S) =
      ∑ S ∈ (oddPrimes z).powerset, oddMeanCoeff c B z Y S * v S := by
  apply tagMean_linear
  intro S _
  refine ⟨?_, 1, coeff_bound Y S⟩
  have hk : MeasurableSet {t | kept .upper t Y S} := by
    unfold kept
    simp only [Set.setOf_forall]
    apply MeasurableSet.iInter
    intro p
    apply MeasurableSet.iInter
    intro hp
    apply MeasurableSet.iInter
    intro ht
    apply measurableSet_lt _ measurable_const
    fun_prop
  exact Measurable.ite hk measurable_const measurable_const

end LegendreP2.Proofs.G28
end

