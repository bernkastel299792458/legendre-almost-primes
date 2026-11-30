import LegendreP2.Skeleton.Oscillation

/-! The right-closed Euler summation identity and its reciprocal-phase specialization
in the proof of S2, PRIME.md P1 (P), corresponding to B2. -/

namespace LegendreP2.Proofs.G18
open LegendreP2.Skeleton MeasureTheory
open scoped BigOperators
noncomputable section

/-- The centered Euler summation formula, with the jump assigned to the right endpoint. -/
theorem centeredEuler {a b : ℝ} {f f' : ℝ → ℂ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hc : ContinuousOn f' (Set.Icc a b)) :
    (∑ j ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, f (j : ℝ)) -
        (∫ t in a..b, f t) =
      (saw a : ℂ) * f a - (saw b : ℂ) * f b +
        ∫ t in a..b, (saw t : ℂ) * f' t := by
  let C (t : ℝ) : ℂ := ∑ j ∈ Finset.Icc 0 ⌊t⌋₊, (1 : ℂ)
  let W (t : ℝ) : ℂ := (t : ℂ) + 1/2
  have hCW (t : ℝ) (ht : 0 ≤ t) : W t - C t = (saw t : ℂ) := by
    simp [W, C, saw, Int.fract, ← Int.natCast_floor_eq_floor ht]
    ring
  have hsum : (∑ j ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, f (j : ℝ)) =
      ∑ j ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f (j : ℝ) := by
    rw [← Int.natCast_floor_eq_floor ha, ← Int.natCast_floor_eq_floor (ha.trans hab)]
    symm
    apply Finset.sum_bij' (fun (j : ℕ) _ => (j : ℤ)) (fun (j : ℤ) _ => j.toNat)
    all_goals simp only [Finset.mem_Ioc] at *
    all_goals intros
    all_goals first | omega | simp_all
  have hder : Set.EqOn (deriv f) f' (Set.Icc a b) := fun t ht => (hd t ht).deriv
  have hfi : IntegrableOn f' (Set.Icc a b) := hc.integrableOn_Icc
  have hfn := hfi.congr_fun hder.symm measurableSet_Icc
  have hAbel := sum_mul_eq_sub_sub_integral_mul (fun _ => (1 : ℂ)) ha hab
    (fun t ht => (hd t ht).differentiableAt) hfn
  simp only [mul_one] at hAbel
  rw [← intervalIntegral.integral_of_le hab] at hAbel
  change _ = f b * C b - f a * C a - (∫ t in a..b, deriv f t * C t) at hAbel
  have hIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hrewrite : (∫ t in a..b, deriv f t * C t) = ∫ t in a..b, f' t * C t :=
    intervalIntegral.integral_congr fun t ht => by rw [hder (hIcc ▸ ht)]
  rw [hrewrite] at hAbel
  have hW (t : ℝ) : HasDerivAt W 1 t := by
    simpa [W] using (hasDerivAt_id t).ofReal_comp.add_const ((1 : ℂ)/2)
  have hby := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t ht => hd t (hIcc ▸ ht)) (fun t _ => hW t)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hfi) intervalIntegrable_const
  simp only [mul_one] at hby
  have hiC : IntervalIntegrable (fun t => f' t * C t) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (integrableOn_mul_sum_Icc (fun _ => (1 : ℂ)) ha hfi)
  have hiW : IntervalIntegrable (fun t => f' t * W t) volume a b :=
    (hc.mul (by fun_prop)).intervalIntegrable_of_Icc hab
  have hi : (∫ t in a..b, (saw t : ℂ) * f' t) =
      (∫ t in a..b, f' t * W t) - (∫ t in a..b, f' t * C t) := by
    rw [← intervalIntegral.integral_sub hiW hiC]
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [← hCW t (ha.trans ((hIcc ▸ ht : t ∈ Set.Icc a b).1))]
    ring
  rw [hsum, hAbel, hby, hi, ← hCW a ha, ← hCW b (ha.trans hab)]
  ring

/-- The centered integer frequency of the first derivative at the right endpoint. -/
def centerFrequency (U G : ℝ) : ℤ := ⌊2*G/U^2 + 1/2⌋

/-- The integrand after modulation by an integer frequency. -/
def modulatedReciprocal (G : ℝ) (m : ℤ) (t : ℝ) : ℂ :=
  fourierE (-G/(2*t+1) - m*t)

theorem phaseDerivative {G t : ℝ} (m : ℤ) (ht : 2*t+1 ≠ 0) :
    HasDerivAt (modulatedReciprocal G m)
      (modulatedReciprocal G m t * ((2*Real.pi*(2*G/(2*t+1)^2 - m) : ℝ) * Complex.I)) t := by
  have hd : HasDerivAt (fun x : ℝ => -G/(2*x+1) - m*x)
      (2*G/(2*t+1)^2 - m) t := by
    convert ((hasDerivAt_const t (-G)).div
      (((hasDerivAt_id t).const_mul 2).add_const 1) ht).sub
      ((hasDerivAt_id t).const_mul (m : ℝ)) using 1
    · rfl
    · simp
      ring
  exact (((hd.const_mul (2*Real.pi)).ofReal_comp).mul_const Complex.I).cexp

theorem phaseSmooth {G a b : ℝ} (m : ℤ) (ha : 0 ≤ a) :
    ContinuousOn (deriv (modulatedReciprocal G m)) (Set.Icc a b) := by
  have hn : ∀ t ∈ Set.Icc a b, 2*t+1 ≠ 0 := fun t ht => by linarith [ht.1]
  apply ContinuousOn.congr _ (fun t ht => (phaseDerivative m (hn t ht)).deriv)
  have hden : ContinuousOn (fun t : ℝ => 2*t+1) (Set.Icc a b) := by fun_prop
  have hs : ContinuousOn (fun t : ℝ => 2*G/(2*t+1)^2 - m) (Set.Icc a b) :=
    (continuousOn_const.div (hden.pow 2) (fun t ht => pow_ne_zero _ (hn t ht))).sub continuousOn_const
  have hF : ContinuousOn (modulatedReciprocal G m) (Set.Icc a b) :=
    fun t ht => (phaseDerivative (G := G) m (hn t ht)).continuousAt.continuousWithinAt
  exact hF.mul
      ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hs)).mul continuousOn_const)

private theorem modulated_integer (G : ℝ) (m j : ℤ) :
    modulatedReciprocal G m j = fourierE (-G/(2*(j:ℝ)+1)) := by
  unfold modulatedReciprocal fourierE
  push_cast
  rw [show (2:ℂ)*Real.pi*(-(G:ℂ)/(2*j+1) - m*j)*Complex.I =
      2*Real.pi*(-(G:ℂ)/(2*j+1))*Complex.I -
      ((m*j : ℤ) : ℂ)*(2*Real.pi*Complex.I) by push_cast; ring,
    Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]

private theorem norm_saw (t : ℝ) : ‖(saw t : ℂ)‖ ≤ 1/2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> unfold saw <;> linarith [Int.fract_nonneg t, Int.fract_lt_one t]

private theorem endpointBound (G : ℝ) (m : ℤ) (a b : ℝ) :
    ‖(saw a : ℂ) * modulatedReciprocal G m a - (saw b : ℂ) * modulatedReciprocal G m b‖ ≤ 1 := by
  apply (norm_sub_le _ _).trans
  simp only [norm_mul, modulatedReciprocal, fourierE, Complex.norm_exp_ofReal_mul_I, mul_one]
  linarith [norm_saw a, norm_saw b]

/-- The remaining Fourier estimate concerns the centered sawtooth against the derivative
of the modulated phase. The endpoint terms of Euler summation have already been paid. -/
def centeredFourierTail : Prop := ∀ U G : ℝ, 2 ≤ U → 0 < G → U/8 < G →
  let a := (U/2-1)/2
  let b := (U-1)/2
  let α := 2*G/U^2
  let β := 8*G/U^2
  let m := centerFrequency U G
  ‖(∫ t in a..b, (saw t : ℂ) * deriv (modulatedReciprocal G m) t) -
    ∑ k ∈ (freqBand α β).erase m, oddIntegral G a b k‖ ≤ 3 + 3/Real.pi * Real.log (β-α+2)

private theorem mem_band {α β : ℝ} {k : ℤ} :
    k ∈ freqBand α β ↔ α-1/2 < (k : ℝ) ∧ (k : ℝ) < β+1/2 := by
  simp only [freqBand, Finset.mem_Icc, ← Int.floor_lt, ← Int.lt_ceil]
  omega

private theorem center_mem {U G : ℝ} (hU : 2 ≤ U) (hG : 0 < G) :
    centerFrequency U G ∈ freqBand (2*G/U^2) (8*G/U^2) := by
  have hpos : 0 < U^2 := by positivity
  apply mem_band.mpr
  unfold centerFrequency
  constructor
  · linarith [Int.lt_floor_add_one (2*G/U^2+1/2)]
  · have : 2*G/U^2 < 8*G/U^2 := (div_lt_div_iff_of_pos_right hpos).mpr (by linarith)
    linarith [Int.floor_le (2*G/U^2+1/2)]

private theorem reciprocalEuler {a b : ℝ} (G : ℝ) (m : ℤ) (ha : 0 ≤ a) (hab : a ≤ b) :
    (∑ j ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, fourierE (-G/(2*(j:ℝ)+1))) - oddIntegral G a b m =
      (saw a : ℂ) * modulatedReciprocal G m a - (saw b : ℂ) * modulatedReciprocal G m b +
      ∫ t in a..b, (saw t : ℂ) * deriv (modulatedReciprocal G m) t := by
  have hd (t : ℝ) (ht : t ∈ Set.Icc a b) :=
    (phaseDerivative (G := G) m (show 2*t+1 ≠ 0 by linarith [ht.1])).differentiableAt.hasDerivAt
  rw [show oddIntegral G a b m = ∫ t in a..b, modulatedReciprocal G m t by rfl]
  simpa only [modulated_integer] using centeredEuler ha hab hd (phaseSmooth m ha)

/-- Below the scale U/8 the frequency band is exactly {0}. Euler summation
and the pointwise slope bound give the stronger error bound 2. -/
theorem oddPoisson_small {U G : ℝ} (hU : 2 ≤ U) (hG : 0 < G) (hsmall : G ≤ U/8) :
    let a := (U/2-1)/2
    let b := (U-1)/2
    ‖(∑ j ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, fourierE (-G/(2*(j:ℝ)+1))) -
      ∑ k ∈ freqBand (2*G/U^2) (8*G/U^2), oddIntegral G a b k‖ ≤ 2 := by
  dsimp only
  let a := (U/2-1)/2
  let b := (U-1)/2
  have hu : 0 < U := by linarith
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hab : a ≤ b := by dsimp [a,b]; linarith
  have hβ : 8*G/U^2 ≤ 1/2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hu)).mpr
    nlinarith [mul_nonneg hu.le (sub_nonneg.mpr hU)]
  have hα : 2*G/U^2 < 8*G/U^2 :=
    (div_lt_div_iff_of_pos_right (sq_pos_of_pos hu)).2 (by linarith)
  have hα₀ : 0 < 2*G/U^2 := by positivity
  have hf : freqBand (2*G/U^2) (8*G/U^2) = {0} := by
    ext k
    rw [mem_band, Finset.mem_singleton]
    constructor
    · intro ⟨hl, hr⟩
      have h1 : (-1:ℤ) < k := by exact_mod_cast (show (-1:ℝ) < k by linarith)
      have h2 : k < (1:ℤ) := by exact_mod_cast (show (k:ℝ) < 1 by linarith)
      omega
    · rintro rfl
      push_cast
      constructor <;> linarith
  rw [hf, Finset.sum_singleton, reciprocalEuler G 0 ha hab]
  apply (norm_add_le _ _).trans
  have hpoint (t) (ht : t ∈ Set.uIoc a b) :
      ‖(saw t : ℂ) * deriv (modulatedReciprocal G 0) t‖ ≤ Real.pi*(1/U) := by
    rw [Set.uIoc_of_le hab] at ht
    have hden : U/2 ≤ 2*t+1 := by dsimp [a] at ht; linarith [ht.1]
    have hd₀ : 0 < 2*t+1 := by linarith
    have hsl : 2*G/(2*t+1)^2 ≤ 1/U := by
      apply (div_le_div_iff₀ (sq_pos_of_pos hd₀) hu).2
      nlinarith [mul_le_mul_of_nonneg_right hsmall hu.le,
        pow_le_pow_left₀ (by positivity : 0 ≤ U/2) hden 2]
    have hsl₀ : 0 ≤ 2*G/(2*t+1)^2 := by positivity
    rw [(phaseDerivative (G := G) 0 hd₀.ne').deriv]
    simp only [norm_mul, modulatedReciprocal, fourierE, Complex.norm_exp_ofReal_mul_I,
      Int.cast_zero, sub_zero, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, one_mul,
      mul_one, abs_of_nonneg hsl₀, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hsaw : |saw t| ≤ 1/2 := by simpa only [Complex.norm_real, Real.norm_eq_abs] using norm_saw t
    calc
      _ ≤ (1/2)*(2*Real.pi*(2*G/(2*t+1)^2)) :=
        mul_le_mul_of_nonneg_right hsaw (by positivity)
      _ = Real.pi*(2*G/(2*t+1)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsl Real.pi_pos.le
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  have hlen : |b-a| = U/4 := by rw [abs_of_nonneg (sub_nonneg.mpr hab)]; dsimp [a,b]; ring
  rw [hlen, show Real.pi * (1/U) * (U/4) = Real.pi/4 by field_simp] at hint
  linarith [endpointBound G 0 a b, Real.pi_lt_four]

/-- B2 with the remaining centered Fourier tail estimate explicit. -/
theorem oddPoisson_of_centered_tail (htail : centeredFourierTail) : oddPoisson := by
  intro U G hU hG
  let a := (U/2-1)/2
  let b := (U-1)/2
  let α := 2*G/U^2
  let β := 8*G/U^2
  let m := centerFrequency U G
  have hab : a ≤ b := by dsimp [a,b]; linarith
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hαβ : α ≤ β := div_le_div_of_nonneg_right (by linarith) (sq_nonneg U)
  by_cases hsmall : G ≤ U/8
  · apply (oddPoisson_small hU hG hsmall).trans
    have hlog := Real.log_nonneg (show 1 ≤ β-α+2 by linarith)
    change 2 ≤ 4 + 3/Real.pi * Real.log (β-α+2)
    linarith [mul_nonneg (by positivity : 0 ≤ 3/Real.pi) hlog]
  have hm : m ∈ freqBand α β := center_mem hU hG
  change ‖_ - ∑ k ∈ freqBand α β, oddIntegral G a b k‖ ≤ _
  rw [← Finset.sum_erase_add _ _ hm]
  rw [show ∀ x y z : ℂ, x-(y+z) = (x-z)-y by intros; abel,
    reciprocalEuler G m ha hab, add_sub_assoc]
  apply (norm_add_le _ _).trans
  have ht := htail U G hU hG (not_le.mp hsmall)
  change ‖_ - ∑ k ∈ (freqBand α β).erase m, oddIntegral G a b k‖ ≤
    3 + 3/Real.pi * Real.log (β-α+2) at ht
  change _ ≤ 4 + 3/Real.pi * Real.log (β-α+2)
  linarith only [endpointBound G m a b, ht]

#print axioms oddPoisson_small
#print axioms oddPoisson_of_centered_tail

end
end LegendreP2.Proofs.G18

