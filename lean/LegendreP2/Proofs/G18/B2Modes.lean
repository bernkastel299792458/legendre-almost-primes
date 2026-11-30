import LegendreP2.Skeleton.Oscillation

/-! B2, S2/PRIME.md (P). Integration by parts estimates for the individual
Fourier modes in the Euler summation remainder. -/
namespace LegendreP2.Proofs.G18
open LegendreP2.Skeleton MeasureTheory Set
noncomputable section

private def tauI : ℂ := ((2*Real.pi : ℝ) : ℂ) * Complex.I

private theorem wave_deriv {f : ℝ → ℝ} {d x : ℝ} (h : HasDerivAt f d x) :
    HasDerivAt (fun t => fourierE (f t)) (tauI * (d : ℂ) * fourierE (f x)) x := by
  have h' := (((h.const_mul (2*Real.pi)).ofReal_comp).mul_const Complex.I).cexp
  convert h' using 1 <;> try rfl
  unfold fourierE tauI
  push_cast
  ring

private theorem norm_tauI : ‖tauI‖ = 2*Real.pi := by
  simp [tauI, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]

/-- The total variation of a smooth monotone real weight is its endpoint
difference, even when the weight changes sign. -/
private theorem endpoint_variation {a b : ℝ} (hab : a ≤ b)
    {q dq : ℝ → ℝ} {F dF : ℝ → ℂ}
    (hq : ∀ t ∈ Icc a b, HasDerivAt q (dq t) t)
    (hcq : ContinuousOn dq (Icc a b))
    (hsign : (∀ t ∈ Icc a b, 0 ≤ dq t) ∨ (∀ t ∈ Icc a b, dq t ≤ 0))
    (hF : ∀ t ∈ Icc a b, HasDerivAt F (dF t) t)
    (hcF : ContinuousOn dF (Icc a b)) (hnF : ∀ t, ‖F t‖ = 1) :
    ‖∫ t in a..b, (q t : ℂ) * dF t‖ ≤ 2*(|q a|+|q b|) := by
  have hby := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun x => (q x : ℂ)) (u' := fun x => (dq x : ℂ)) (v := F) (v' := dF)
    (fun x hx => (hq x (uIcc_of_le hab ▸ hx)).ofReal_comp)
    (fun x hx => hF x (uIcc_of_le hab ▸ hx))
    ((Complex.continuous_ofReal.comp_continuousOn hcq).intervalIntegrable_of_Icc hab)
    (hcF.intervalIntegrable_of_Icc hab)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hq x (uIcc_of_le hab ▸ hx)) (hcq.intervalIntegrable_of_Icc hab)
  have hrem : ‖∫ t in a..b, (dq t : ℂ)*F t‖ ≤ |q b-q a| := by
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, hnF, mul_one]
    rcases hsign with h | h
    · calc
        _ = ∫ t in a..b, dq t := intervalIntegral.integral_congr
          (fun t ht => abs_of_nonneg (h t (uIcc_of_le hab ▸ ht)))
        _ = q b-q a := hFTC
        _ ≤ _ := le_abs_self _
    · calc
        _ = ∫ t in a..b, -(dq t) := intervalIntegral.integral_congr
          (fun t ht => abs_of_nonpos (h t (uIcc_of_le hab ▸ ht)))
        _ = -(q b-q a) := by rw [intervalIntegral.integral_neg, hFTC]
        _ ≤ _ := neg_le_abs _
  rw [hby]
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ (‖(q b : ℂ)*F b‖+‖(q a : ℂ)*F a‖) + |q b-q a| :=
      add_le_add (norm_sub_le _ _) hrem
    _ ≤ _ := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, hnF, mul_one]
      linarith [abs_sub (q b) (q a)]

/-- For an exterior Fourier frequency k, the weight d/(d-k) has a derivative
of constant sign. The bound uses both endpoint values of the shifted slope d. -/
theorem poissonExteriorMode {a b k : ℝ} {f d dd : ℝ → ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (d t) t)
    (hd : ∀ t ∈ Icc a b, HasDerivAt d (dd t) t) (hdd : ContinuousOn dd (Icc a b))
    (hneg : ∀ t ∈ Icc a b, dd t ≤ 0) (hout : ∀ t ∈ Icc a b, d t-k ≠ 0) :
    Real.pi * ‖∫ t in a..b, (d t : ℂ)*fourierE (f t-k*t)‖ ≤
      |d a/(d a-k)| + |d b/(d b-k)| := by
  let q := fun t => d t/(d t-k)
  let dq := fun t => -(k*dd t)/(d t-k)^2
  let F := fun t => fourierE (f t-k*t)
  let dF := fun t => tauI*((d t-k : ℝ) : ℂ)*F t
  have hq (t) (ht : t ∈ Icc a b) : HasDerivAt q (dq t) t := by
    convert (hd t ht).div ((hd t ht).sub_const k) (hout _ ht) using 1
    unfold dq
    ring
  have hdc : ContinuousOn d (Icc a b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hcq : ContinuousOn dq (Icc a b) :=
    (continuousOn_const.mul hdd).neg.div ((hdc.sub continuousOn_const).pow 2)
      (fun t ht => pow_ne_zero _ (hout t ht))
  have hsign : (∀ t ∈ Icc a b, 0 ≤ dq t) ∨ (∀ t ∈ Icc a b, dq t ≤ 0) := by
    rcases le_total 0 k with h | h
    · left
      intro t ht
      exact div_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos h (hneg t ht))) (sq_nonneg _)
    · right
      intro t ht
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg_of_nonpos_of_nonpos h (hneg t ht))) (sq_nonneg _)
  have hF (t) (ht : t ∈ Icc a b) : HasDerivAt F (dF t) t := by
    apply wave_deriv
    convert (hf t ht).sub ((hasDerivAt_id t).const_mul k) using 1 <;> first | rfl | simp
  have hcF : ContinuousOn F (Icc a b) := fun t ht => (hF t ht).continuousAt.continuousWithinAt
  have hdF : ContinuousOn dF (Icc a b) :=
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      (hdc.sub continuousOn_const))).mul hcF
  have hv := endpoint_variation hab hq hcq hsign hF hdF (fun t => Complex.norm_exp_ofReal_mul_I _)
  have he : (∫ t in a..b, (q t : ℂ)*dF t) =
      tauI * ∫ t in a..b, (d t : ℂ)*F t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    have hn : ((d t-k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hout t (uIcc_of_le hab ▸ ht)
    dsimp [q,dF]
    push_cast at hn ⊢
    field_simp
  rw [he, norm_mul, norm_tauI] at hv
  dsimp only [q,F] at hv
  linarith

/-- At an interior nonzero mode the residual weighted integral after
subtracting k times the unweighted integral is an endpoint difference. -/
theorem poissonInteriorMode {a b k : ℝ} {f d : ℝ → ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (d t) t) (hd : ContinuousOn d (Icc a b)) :
    Real.pi * ‖∫ t in a..b, ((d t-k : ℝ) : ℂ)*fourierE (f t-k*t)‖ ≤ 1 := by
  let F := fun t => fourierE (f t-k*t)
  let D := fun t => ((d t-k : ℝ) : ℂ)*F t
  have hF (t) (ht : t ∈ Icc a b) : HasDerivAt F (tauI*D t) t := by
    rw [show tauI*D t = tauI*((d t-k : ℝ) : ℂ)*F t by dsimp [D]; ring]
    apply wave_deriv
    convert (hf t ht).sub ((hasDerivAt_id t).const_mul k) using 1 <;> first | rfl | simp
  have hcF : ContinuousOn F (Icc a b) := fun t ht => (hF t ht).continuousAt.continuousWithinAt
  have hcD : ContinuousOn D (Icc a b) :=
    (Complex.continuous_ofReal.comp_continuousOn (hd.sub continuousOn_const)).mul hcF
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hF x (uIcc_of_le hab ▸ hx))
    ((continuousOn_const.mul hcD).intervalIntegrable_of_Icc hab)
  rw [intervalIntegral.integral_const_mul] at he
  have h := norm_sub_le (F b) (F a)
  rw [← he, norm_mul, norm_tauI] at h
  have hn (x : ℝ) : ‖F x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  rw [hn, hn] at h
  change Real.pi * ‖∫ t in a..b, D t‖ ≤ 1
  linarith

end
end LegendreP2.Proofs.G18
