import LegendreP2.Proofs.G18.B2
import LegendreP2.Proofs.G18.B2Band
import LegendreP2.Proofs.G18.B2ModeCost
import LegendreP2.Proofs.G18.B2Limit

/-! B2, S2/PRIME.md (P). Specialize the Fourier tail bound to the modulated
reciprocal phase, and recover the original right-closed odd Poisson estimate. -/
namespace LegendreP2.Proofs.G18
open LegendreP2.Skeleton MeasureTheory Set
open scoped BigOperators
noncomputable section

theorem centeredFourierTail_proof : centeredFourierTail := by
  intro U G hU hG _
  let a := (U/2-1)/2
  let b := (U-1)/2
  let α := 2*G/U^2
  let β := 8*G/U^2
  let m := centerFrequency U G
  let A : ℝ := α-m
  let B : ℝ := β-m
  let f (t : ℝ) := -G/(2*t+1) - (m:ℝ)*t
  let d (t : ℝ) := 2*G/(2*t+1)^2 - (m:ℝ)
  let dd (t : ℝ) := -(8*G)/(2*t+1)^3
  have hu : 0 < U := by linarith
  have hab : a ≤ b := by dsimp [a,b]; linarith
  have ha : 2*a+1 = U/2 := by dsimp [a]; ring
  have hb : 2*b+1 = U := by dsimp [b]; ring
  have hbox (t : ℝ) (ht : t ∈ Icc a b) : U/2 ≤ 2*t+1 ∧ 2*t+1 ≤ U := by
    constructor <;> linarith [ht.1, ht.2]
  have hz (t : ℝ) (ht : t ∈ Icc a b) : 0 < 2*t+1 := by linarith [(hbox t ht).1]
  have hf (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt f (d t) t := by
    have hlin := ((hasDerivAt_id t).const_mul (2 : ℝ)).add_const 1
    have h := ((hasDerivAt_const t (-G)).div hlin (hz t ht).ne').sub
      ((hasDerivAt_id t).const_mul (m:ℝ))
    convert h using 1 <;> try rfl
    dsimp [d]
    field_simp
    ring
  have hd (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt d (dd t) t := by
    have hlin := ((hasDerivAt_id t).const_mul (2 : ℝ)).add_const 1
    have h := ((hasDerivAt_const t (2*G)).div (hlin.pow 2)
      (pow_ne_zero 2 (hz t ht).ne')).sub_const (m:ℝ)
    convert h using 1 <;> try rfl
    dsimp [dd]
    field_simp
    ring
  have hdd : ContinuousOn dd (Icc a b) :=
    continuousOn_const.div (by fun_prop) (fun t ht => pow_ne_zero _ (hz t ht).ne')
  have hneg (t : ℝ) (ht : t ∈ Icc a b) : dd t ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg (hz t ht).le _)
  have hda : d a = B := by dsimp [d,B,β]; rw [ha]; field_simp; ring
  have hdb : d b = A := by dsimp [d,A,α]; rw [hb]
  have hl (t : ℝ) (ht : t ∈ Icc a b) : A ≤ d t ∧ d t ≤ B := by
    rw [← hdb, ← hda]
    dsimp only [d]
    simp only [sub_le_sub_iff_right, ha,hb]
    have hb' := hbox t ht
    constructor
    · exact div_le_div_of_nonneg_left (by positivity) (pow_pos (hz t ht) 2)
        (pow_le_pow_left₀ (hz t ht).le hb'.2 2)
    · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) hb'.1 2)
  have hAL : -(1/2:ℝ) ≤ A := by
    dsimp [A,m,centerFrequency,α]
    linarith [Int.floor_le (2*G/U^2+1/2)]
  have hAH : A < 1/2 := by
    dsimp [A,m,centerFrequency,α]
    linarith [Int.lt_floor_add_one (2*G/U^2+1/2)]
  have hA : |A| ≤ 1/2 := abs_le.mpr ⟨hAL,hAH.le⟩
  have hAB : A ≤ B := (hl a (left_mem_Icc.mpr hab)).1.trans_eq hda
  have hmode := poissonModeCost hab hA hf hd hdd hneg hda hdb hl
  have hfC : ContinuousOn f (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hdC : ContinuousOn d (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have htail := poissonTail_generic hfC hdC hA hAB hmode
  have hfreq (j : ℕ) : oddIntegral G a b (m+(j:ℤ)+1) =
      ∫ x in a..b, fourierE (f x-(j+1:ℝ)*x) := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [f]
    congr 1
    push_cast
    ring
  have hsum := poissonBand_sum (α := α) (β := β) m hAL hAH (oddIntegral G a b)
  simp_rw [hfreq] at hsum
  change ‖(∫ t in a..b, (saw t : ℂ) * deriv (modulatedReciprocal G m) t) -
    ∑ k ∈ (freqBand α β).erase m, oddIntegral G a b k‖ ≤ 3+3/Real.pi*Real.log (β-α+2)
  rw [hsum, ← show B-A=β-α by dsimp [A,B]; ring]
  have he : (∫ t in a..b, (saw t : ℂ)*deriv (modulatedReciprocal G m) t) =
      ∫ t in a..b, (saw t : ℂ)*poissonWaveDeriv f d t := by
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [(phaseDerivative (G := G) m (hz t (uIcc_of_le hab ▸ ht)).ne').deriv]
    dsimp [poissonWaveDeriv,modulatedReciprocal,f,d]
    push_cast
    ring
  rw [he]
  exact htail

/-- Right-closed reciprocal-phase Poisson summation over the strict frequency band. -/
theorem oddPoisson_bound : oddPoisson := oddPoisson_of_centered_tail centeredFourierTail_proof

#print axioms oddPoisson_bound
end
end LegendreP2.Proofs.G18
