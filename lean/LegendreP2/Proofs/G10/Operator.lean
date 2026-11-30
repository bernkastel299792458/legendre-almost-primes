import LegendreP2.Skeleton.SieveRosser

/-! R23, R1 `audit_hybrid` §2 and V2 §4. Comparison of a first-coordinate
measure after the change of variable `y = d/t` with the Rosser atom and
constant density. Closed cumulative intervals include failure at equality. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal
open LegendreP2.Skeleton

namespace LegendreP2.Proofs.G10

private theorem measure_lower_le {μ ν : Measure ℝ}
    (h : ∀ t, μ (Iic t) ≤ ν (Iic t)) {A : Set ℝ} (hA : IsLowerSet A) :
    μ A ≤ ν A := by
  classical
  by_cases hmax : ∃ a, IsGreatest A a
  · obtain ⟨a, ha, hb⟩ := hmax
    have he : A = Iic a := Set.ext fun x => ⟨fun hx => hb hx, fun hx => hA hx ha⟩
    simpa [he] using h a
  · let Q := {q : ℚ // (q : ℝ) ∈ A}
    have hu : (⋃ q : Q, Iic (q.1 : ℝ)) = A := by
      ext x
      rw [mem_iUnion]
      constructor
      · rintro ⟨q, hq⟩
        exact hA hq q.property
      · intro hx
        have hy : ∃ y ∈ A, x < y := by
          by_contra! hn
          exact hmax ⟨x, hx, hn⟩
        obtain ⟨y, hy, hxy⟩ := hy
        obtain ⟨q, hxq, hqy⟩ := exists_rat_btwn hxy
        exact ⟨⟨q, hA hqy.le hy⟩, hxq.le⟩
    have hd : Directed (· ⊆ ·) (fun q : Q => Iic (q.1 : ℝ)) := by
      intro i j
      rcases le_total i.1 j.1 with hij | hji
      · exact ⟨j, Iic_subset_Iic.mpr (by exact_mod_cast hij), Subset.rfl⟩
      · exact ⟨i, Subset.rfl, Iic_subset_Iic.mpr (by exact_mod_cast hji)⟩
    rw [← hu, hd.measure_iUnion, hd.measure_iUnion]
    exact iSup_mono fun q => h (q.1 : ℝ)

private theorem integral_antitone_le {μ ν : Measure ℝ}
    (h : ∀ t, μ (Iic t) ≤ ν (Iic t)) {f : ℝ → ℝ}
    (hf : Antitone f) (hn : ∀ x, 0 ≤ f x) (hi : Integrable f ν) :
    (∫ x, f x ∂μ) ≤ ∫ x, f x ∂ν := by
  have hlin : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂ν := by
    rw [lintegral_eq_lintegral_meas_lt μ (ae_of_all _ hn) hf.measurable.aemeasurable,
        lintegral_eq_lintegral_meas_lt ν (ae_of_all _ hn) hf.measurable.aemeasurable]
    exact lintegral_mono fun t => measure_lower_le h (fun _ _ hxy hy => hy.trans_le (hf hxy))
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hf.measurable.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hf.measurable.aestronglyMeasurable]
  exact ENNReal.toReal_mono hi.lintegral_lt_top.ne hlin

/-- A cumulative bound on each closed prefix pays one atom at `s` and
Lebesgue density `K/s` on the remaining ray. The integrand need only be
decreasing and nonnegative on the range reached by the preceding layer. -/
theorem rosserStep_of_cumulative (μ : Measure ℝ) (K s : ℝ) (b : ℝ → ℝ)
    (hK : 1 ≤ K) (hs : 0 < s)
    (hcum : ∀ T, s ≤ T → μ (Icc s T) ≤ ENNReal.ofReal (K * T / s - 1))
    (hb : AntitoneOn b (Ici (s - 1))) (hn : ∀ x ∈ Ici (s - 1), 0 ≤ b x)
    (hi : IntegrableOn (fun y => b (y-1)) (Ici s)) :
    (∫ y in Ici s, b (y-1) ∂μ) ≤ rosserStep K b s := by
  let f := fun y : ℝ => b (max s y - 1)
  have hf : Antitone f := fun i j hij =>
    hb (sub_le_sub_right (le_max_left s i) (1 : ℝ)) (sub_le_sub_right (le_max_left s j) (1 : ℝ))
      (sub_le_sub_right (max_le_max_left _ hij) 1)
  have hnn : ∀ x, 0 ≤ f x := fun x => hn _ (sub_le_sub_right (le_max_left s x) (1 : ℝ))
  have he (ξ : Measure ℝ) : f =ᵐ[ξ.restrict (Ici s)] fun y => b (y-1) := by
    filter_upwards [ae_restrict_mem (μ := ξ) measurableSet_Ici] with x hx
    exact congrArg (fun v => b (v-1)) (max_eq_right hx)
  let a := ENNReal.ofReal (K - 1)
  let k := ENNReal.ofReal (K / s)
  let ν := a • Measure.dirac s + k • volume.restrict (Ici s)
  have ha : Integrable f (a • Measure.dirac s) :=
    (integrable_dirac (by simp)).smul_measure (by simp [a])
  have hk : Integrable f (k • volume.restrict (Ici s)) :=
    (hi.congr (he volume).symm).smul_measure (by simp [k])
  have hc (T : ℝ) : μ.restrict (Ici s) (Iic T) ≤ ν (Iic T) := by
    rw [Measure.restrict_apply measurableSet_Iic, inter_comm, Ici_inter_Iic]
    by_cases hT : s ≤ T
    · apply (hcum T hT).trans
      simp [ν, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply', measurableSet_Iic,
        Set.indicator_of_mem (show s ∈ Iic T from hT), Measure.restrict_apply, inter_comm,
        Ici_inter_Iic, Real.volume_Icc, a, k, ← ENNReal.ofReal_mul (by positivity : 0 ≤ K / s)]
      field_simp
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hK)
        (div_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hT)) hs.le)]
      apply ENNReal.ofReal_le_ofReal
      apply le_of_eq
      field_simp <;> ring
    · simp [Icc_eq_empty_of_lt (lt_of_not_ge hT)]
  have h := integral_antitone_le hc hf hnn (ha.add_measure hk)
  rw [integral_congr_ae (he μ), integral_add_measure ha hk, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_congr_ae (he volume)] at h
  simpa [rosserStep, f, ν, a, k, ENNReal.toReal_ofReal (sub_nonneg.mpr hK),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ K / s)] using h

/-- When the Stieltjes interval mass is `W (d/T) - W v`, the two-endpoint
ratio gives the cumulative estimate for the comparison above. -/
theorem positiveRatio_cumulative {W : ℝ → ℝ} {K top v d T : ℝ}
    (h : PositiveRatio W K top) (hv : 0 < v) (htop : v ≤ top)
    (hd : 0 < d) (hT : d/v ≤ T) :
    (W (d/T) - W v) / W v ≤ K * T / (d/v) - 1 := by
  have hT' : 0 < T := (div_pos hd hv).trans_le hT
  have hcut : d / T ≤ v := (div_le_iff₀ hT').mpr (by
    simpa [mul_comm] using (div_le_iff₀ hv).mp hT)
  obtain ⟨hw, hr⟩ := h (d/T) v (div_pos hd hT') hcut htop
  rw [sub_div, div_self hw.ne']
  apply sub_le_sub_right
  apply (div_le_iff₀ hw).mpr
  convert hr using 1 <;> field_simp <;> ring

/-- The half-open interval for singleton failure is empty also at `s = 3`.
In the other branch its normalized mass is bounded by the first loss layer. -/
theorem firstLayer_of_positiveRatio {W : ℝ → ℝ} {K top v d : ℝ}
    (h : PositiveRatio W K top) (hv : 0 < v) (htop : v ≤ top)
    (hd : 0 < d) :
    (if d/3 < v then W (d/3) - W v else 0) / W v ≤ lossLayer K 1 (d/v) := by
  have he : d / 3 < v ↔ d / v < 3 := by
    rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 3), div_lt_iff₀ hv, mul_comm v]
  by_cases hcut : d / 3 < v
  · simp only [if_pos hcut, lossLayer, if_pos (he.mp hcut)]
    simpa [mul_comm K (3:ℝ)] using
      (positiveRatio_cumulative h hv htop hd (he.mp hcut).le)
  · simp [hcut, lossLayer, show ¬ d / v < 3 from fun e => hcut (he.mpr e)]

/-- Cutting the largest coordinate off at `d/3` in a short odd layer changes
the normalization from `W (d/3)` to `W v`. -/
theorem shortOdd_normalization {W : ℝ → ℝ} {K top v d A : ℝ}
    (h : PositiveRatio W K top) (hv : 0 < v) (htop : v ≤ top)
    (hd : 0 < d) (hs : d / v ≤ 3) (hA : 0 ≤ A) :
    W (d/3) / W v * A ≤ 3*K/(d/v) * A := by
  apply mul_le_mul_of_nonneg_right _ hA
  have h' := positiveRatio_cumulative h hv htop hd hs
  have hw := (h v v hv le_rfl htop).1
  rw [sub_div, div_self hw.ne', mul_comm K] at h'
  linarith

end LegendreP2.Proofs.G10
