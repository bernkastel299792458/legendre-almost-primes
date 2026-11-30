import LegendreP2.Vaaler.Main
import LegendreP2.Skeleton.Oscillation

/-! Finite Fourier approximation for the Euler remainder in B2,
S2/PRIME.md P1 (P). Vaaler's pointwise theorem and the bounded geometric
sum off the integer lattice justify passage to the limit in the integral. -/

namespace LegendreP2.Proofs.G18
open LegendreP2 LegendreP2.Skeleton MeasureTheory Set Filter
open scoped Topology BigOperators Interval
noncomputable section

private lemma char_norm (x : ℝ) : ‖Vaaler.character x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma geom_bound (n : ℕ) (x : ℝ) : ‖Vaaler.geom n x‖ ≤ n := by
  unfold Vaaler.geom
  refine (norm_sum_le _ _).trans ?_
  simp [char_norm]

private lemma geom_bound_off_integer {x : ℝ} (hx : x ∉ range ((↑) : ℤ → ℝ)) (n : ℕ) :
    ‖Vaaler.geom n x‖ ≤ 2 / ‖Vaaler.character x - 1‖ := by
  have hx' : Vaaler.character x ≠ 1 := by
    intro he
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp he
    apply hx
    refine ⟨m, ?_⟩
    have him := congrArg Complex.im hm
    simp [Complex.mul_im] at him
    nlinarith [Real.pi_pos]
  have hc (j : ℕ) : Vaaler.character ((j : ℝ) * x) = Vaaler.character x ^ j := by
    induction j with
    | zero => simp
    | succ j ih => simp [Nat.cast_succ, add_mul, Vaaler.character_add, ih, pow_succ]
  simp only [Vaaler.geom, hc, geom_sum_eq hx', norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  have h := norm_sub_le (Vaaler.character x ^ n) (1 : ℂ)
  norm_num [norm_pow, char_norm] at h
  exact h

private theorem approx_error (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    ‖Vaaler.poly n x - (saw x : ℂ)‖ ≤ (‖Vaaler.geom (n+1) x‖ / (n+1 : ℝ))^2 / 2 := by
  rw [norm_sub_rev]
  refine (Vaaler.pointwise_bound n hn x).trans_eq ?_
  rw [Vaaler.fejer_eq_norm_sq, Complex.ofReal_re]
  field_simp

/-- Off the jump set the finite trigonometric polynomials converge to the
centered fractional part, even though they vanish at each integer. -/
theorem poissonPoly_tendsto {x : ℝ} (hx : x ∉ range ((↑) : ℤ → ℝ)) :
    Tendsto (fun n : ℕ => Vaaler.poly n x) atTop (𝓝 (saw x : ℂ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let C := 2 / ‖Vaaler.character x - 1‖
  have hC : Tendsto (fun n : ℕ => C / (n+1 : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
  apply squeeze_zero' (.of_forall (fun n => norm_nonneg _)) _ (by
    simpa using (hC.pow 2).div_const 2)
  filter_upwards [eventually_ge_atTop 1] with n hn
  apply (approx_error n hn x).trans
  gcongr
  exact geom_bound_off_integer hx (n+1)

private lemma poly_norm_le_one (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    ‖Vaaler.poly n x‖ ≤ 1 := by
  have hg : ‖Vaaler.geom (n+1) x‖ / (n+1 : ℝ) ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    exact_mod_cast geom_bound (n+1) x
  have hz : 0 ≤ ‖Vaaler.geom (n+1) x‖ / (n+1 : ℝ) := by positivity
  have hs : ‖(saw x : ℂ)‖ ≤ 1/2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> unfold saw <;> linarith [Int.fract_nonneg x, Int.fract_lt_one x]
  have he := approx_error n hn x
  linarith [norm_sub_norm_le (Vaaler.poly n x) (saw x : ℂ),
    pow_le_pow_left₀ hz hg 2]

/-- Integrating the finite Fourier polynomials against a continuous interval
weight recovers the Euler remainder. The countable jump set is null. -/
theorem poissonPoly_integral_tendsto {a b : ℝ} {g : ℝ → ℂ}
    (hg : ContinuousOn g (uIcc a b)) :
    Tendsto (fun n : ℕ => ∫ x in a..b, Vaaler.poly n x * g x) atTop
      (𝓝 (∫ x in a..b, (saw x : ℂ) * g x)) := by
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖)
  · apply Eventually.of_forall
    intro n
    have hp : Continuous (Vaaler.poly n) := by unfold Vaaler.poly Vaaler.character; fun_prop
    exact ((hp.continuousOn.mul hg).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [eventually_ge_atTop 1] with n hn
    apply Eventually.of_forall
    intro x _
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (poly_norm_le_one n hn x)
  · exact hg.norm.intervalIntegrable
  · filter_upwards [(countable_range ((↑) : ℤ → ℝ)).ae_notMem volume] with x hx
    intro _
    exact (poissonPoly_tendsto hx).mul_const _

/-- The multiplier of each fixed positive frequency tends to one. -/
theorem poissonWeight_tendsto (m : ℝ) (hm : 0 < m) :
    Tendsto (fun n : ℕ => Vaaler.weight (m/(n+1 : ℝ))) atTop (𝓝 1) := by
  let s := fun n : ℕ => m / (n+1 : ℝ)
  have hs : Tendsto s atTop (𝓝 0) := by
    simpa [s, div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul m
  have hθ : Tendsto (fun n => Real.pi * s n) atTop (𝓝 0) := by simpa using hs.const_mul Real.pi
  have hθ' : Tendsto (fun n => Real.pi * s n) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hθ, Eventually.of_forall (fun n =>
      (mul_pos Real.pi_pos (div_pos hm (by positivity : 0 < (n:ℝ)+1))).ne')⟩
  have hsc := Real.tendsto_sin_div_nhdsNE_zero.comp hθ'
  have hcos := (Real.continuous_cos.tendsto 0).comp hθ
  have h := hs.add (((tendsto_const_nhds (x := (1 : ℝ))).sub hs).mul
    (hcos.div hsc (by norm_num)))
  change Tendsto (fun n => Vaaler.weight (s n)) atTop (𝓝 1)
  convert h using 1
  · ext n
    unfold Vaaler.weight
    rw [Real.cot_eq_cos_div_sin]
    change _ = s n+(1-s n)*(Real.cos (Real.pi*s n) /
      (Real.sin (Real.pi*s n)/(Real.pi*s n)))
    rw [div_div_eq_mul_div]
    ring
  · simp

end
end LegendreP2.Proofs.G18
