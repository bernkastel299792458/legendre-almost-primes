import LegendreP2.Skeleton.Oscillation

/-! B3a, S2/PRIME.md P1. First and second derivative bounds for the odd-axis
reciprocal phase, with frequencies measured in cycles. -/
namespace LegendreP2.Proofs.G18
open LegendreP2.Skeleton MeasureTheory Set
noncomputable section

private def angular : ℂ := ((2 * Real.pi : ℝ) : ℂ) * Complex.I

private lemma norm_angular : ‖angular‖ = 2 * Real.pi := by
  simp [angular, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]

private lemma norm_wave (t : ℝ) : ‖fourierE t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma deriv_wave {f : ℝ → ℝ} {d x : ℝ} (hf : HasDerivAt f d x) :
    HasDerivAt (fun t => fourierE (f t)) (angular * (d : ℂ) * fourierE (f x)) x := by
  have h := (((hf.const_mul (2 * Real.pi)).ofReal_comp).mul_const Complex.I).cexp
  convert h using 1 <;> try rfl
  unfold angular fourierE
  push_cast
  ring

/-- Integration by parts. The variation of the reciprocal slope is exactly
its endpoint difference on each interval of constant sign. -/
private lemma first_derivative {a b s : ℝ} {f d dd : ℝ → ℝ}
    (hab : a ≤ b) (hs : 0 < s)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (d x) x)
    (hd : ∀ x ∈ Icc a b, HasDerivAt d (dd x) x)
    (hdd : ContinuousOn dd (Icc a b)) (hneg : ∀ x ∈ Icc a b, dd x ≤ 0)
    (hsign : (∀ x ∈ Icc a b, s ≤ d x) ∨ (∀ x ∈ Icc a b, d x ≤ -s)) :
    ‖∫ t in a..b, fourierE (f t)‖ ≤ 1 / (Real.pi * s) := by
  let q := fun x => (d x)⁻¹
  let dq := fun x => -(dd x) / (d x)^2
  let F := fun x => fourierE (f x)
  let dF := fun x => angular * (d x : ℂ) * F x
  have hdz (x) (hx : x ∈ Icc a b) : d x ≠ 0 := by
    rcases hsign with h | h
    · exact (hs.trans_le (h x hx)).ne'
    · exact (lt_of_le_of_lt (h x hx) (by linarith)).ne
  have hq (x) (hx : x ∈ Icc a b) : HasDerivAt q (dq x) x :=
    (hd x hx).inv (hdz x hx)
  have hF (x) (hx : x ∈ Icc a b) : HasDerivAt F (dF x) x := deriv_wave (hf x hx)
  have hdc : ContinuousOn d (Icc a b) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hdqc : ContinuousOn dq (Icc a b) :=
    hdd.neg.div (hdc.pow 2) (fun x hx => pow_ne_zero _ (hdz x hx))
  have hFc : ContinuousOn F (Icc a b) := fun x hx => (hF x hx).continuousAt.continuousWithinAt
  have hdFc : ContinuousOn dF (Icc a b) :=
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hdc)).mul hFc
  have hIb := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun x => (q x : ℂ)) (u' := fun x => (dq x : ℂ)) (v := F) (v' := dF)
    (fun x hx => (hq x (uIcc_of_le hab ▸ hx)).ofReal_comp)
    (fun x hx => hF x (uIcc_of_le hab ▸ hx))
    ((Complex.continuous_ofReal.comp_continuousOn hdqc).intervalIntegrable_of_Icc hab)
    (hdFc.intervalIntegrable_of_Icc hab)
  have hmain : (∫ t in a..b, (q t : ℂ) * dF t) = angular * ∫ t in a..b, F t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    have hn : (d t : ℂ) ≠ 0 := by exact_mod_cast hdz t (uIcc_of_le hab ▸ ht)
    dsimp [q, dF]
    push_cast
    field_simp
  rw [hmain] at hIb
  have hrem : ‖∫ t in a..b, (dq t : ℂ) * F t‖ ≤ q b - q a := by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hq x (uIcc_of_le hab ▸ hx)) (hdqc.intervalIntegrable_of_Icc hab)
    rw [← hFTC]
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans_eq ?_
    apply intervalIntegral.integral_congr
    intro t ht
    have hn : 0 ≤ dq t := div_nonneg (neg_nonneg.mpr (hneg _ (uIcc_of_le hab ▸ ht))) (sq_nonneg _)
    simp [F, norm_wave, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
  have hbound := calc
    ‖angular * ∫ t in a..b, F t‖ = _ := congrArg norm hIb
    _ ≤ ‖(q b : ℂ) * F b - (q a : ℂ) * F a‖ + ‖∫ t in a..b, (dq t : ℂ) * F t‖ := norm_sub_le _ _
    _ ≤ (‖(q b : ℂ) * F b‖ + ‖(q a : ℂ) * F a‖) + (q b - q a) :=
      add_le_add (norm_sub_le _ _) hrem
  simp only [norm_mul, norm_angular, Complex.norm_real, Real.norm_eq_abs, F, norm_wave, mul_one] at hbound
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab
  have hcap : |q b| + |q a| + (q b - q a) ≤ 2 / s := by
    rcases hsign with h | h
    · have hqa : 0 ≤ q a := inv_nonneg.mpr (hs.le.trans (h a ha))
      have hqb : 0 ≤ q b := inv_nonneg.mpr (hs.le.trans (h b hb))
      rw [abs_of_nonneg hqa, abs_of_nonneg hqb]
      have ht : q b ≤ s⁻¹ := inv_anti₀ hs (h b hb)
      linarith [show 2 / s = 2 * s⁻¹ by ring]
    · have hqa : q a ≤ 0 := inv_nonpos.mpr (by linarith [h a ha])
      have hqb : q b ≤ 0 := inv_nonpos.mpr (by linarith [h b hb])
      rw [abs_of_nonpos hqa, abs_of_nonpos hqb]
      have ht := inv_anti₀ hs (show s ≤ -(d a) by linarith [h a ha])
      rw [inv_neg] at ht
      change -(q a) ≤ s⁻¹ at ht
      linarith [show 2 / s = 2 * s⁻¹ by ring]
  have hfinal := (le_div_iff₀ hs).mp (hbound.trans hcap)
  apply (le_div_iff₀ (mul_pos Real.pi_pos hs)).2
  linarith only [hfinal]

/-- Split at a derivative level, using the nearest endpoint when that level
falls outside the range. The alternatives also cover a singleton interval. -/
private lemma cut_level {a b : ℝ} (hab : a ≤ b) {d : ℝ → ℝ}
    (hc : ContinuousOn d (Icc a b)) (s : ℝ) :
    ∃ x ∈ Icc a b, (x = a ∨ s ≤ d x) ∧ (x = b ∨ d x ≤ s) := by
  by_cases h₁ : d a ≤ s
  · exact ⟨a, left_mem_Icc.mpr hab, Or.inl rfl, Or.inr h₁⟩
  by_cases h₂ : s ≤ d b
  · exact ⟨b, right_mem_Icc.mpr hab, Or.inr h₂, Or.inl rfl⟩
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc' hab hc
    (show s ∈ Icc (d b) (d a) from ⟨(not_le.mp h₂).le, (not_le.mp h₁).le⟩)
  exact ⟨x, hx, Or.inr he.ge, Or.inr he.le⟩

private lemma second_derivative {a b lam : ℝ} {f d dd : ℝ → ℝ}
    (hab : a ≤ b) (hl : 0 < lam)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (d x) x)
    (hd : ∀ x ∈ Icc a b, HasDerivAt d (dd x) x)
    (hdd : ContinuousOn dd (Icc a b)) (hneg : ∀ x ∈ Icc a b, dd x ≤ -lam) :
    ‖∫ t in a..b, fourierE (f t)‖ ≤ 4 / Real.sqrt (Real.pi * lam) := by
  let s := Real.sqrt lam / Real.sqrt Real.pi
  have hs : 0 < s := div_pos (Real.sqrt_pos.mpr hl) (Real.sqrt_pos.mpr Real.pi_pos)
  have hdc : ContinuousOn d (Icc a b) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hdiff (x) (hx : x ∈ Icc a b) (y) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
      d y - d x ≤ -lam * (y - x) := by
    apply (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le hdc _ _ x hx y hy hxy
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t (interior_subset ht)).deriv]
      exact hneg t (interior_subset ht)
  have hmono (x) (hx : x ∈ Icc a b) (y) (hy : y ∈ Icc a b) (hxy : x ≤ y) : d y ≤ d x := by
    linarith [hdiff x hx y hy hxy, mul_nonneg hl.le (sub_nonneg.mpr hxy)]
  have outer (l r : ℝ) (h : l ≤ r) (hsub : Icc l r ⊆ Icc a b)
      (hsgn : (∀ t ∈ Icc l r, s ≤ d t) ∨ (∀ t ∈ Icc l r, d t ≤ -s)) :
      ‖∫ t in l..r, fourierE (f t)‖ ≤ 1 / (Real.pi * s) :=
    first_derivative h hs (fun t ht => hf t (hsub ht)) (fun t ht => hd t (hsub ht))
      (hdd.mono hsub) (fun t ht => (hneg t (hsub ht)).trans (by linarith)) hsgn
  obtain ⟨x, hx, hxAbove, hxBelow⟩ := cut_level hab hdc s
  have hxb : Icc x b ⊆ Icc a b := Icc_subset_Icc hx.1 le_rfl
  obtain ⟨y, hy, hyAbove, hyBelow⟩ := cut_level hx.2 (hdc.mono hxb) (-s)
  have hya := hxb hy
  have hax : Icc a x ⊆ Icc a b := Icc_subset_Icc le_rfl hx.2
  have hyb : Icc y b ⊆ Icc a b := Icc_subset_Icc hya.1 le_rfl
  have hleft : ‖∫ t in a..x, fourierE (f t)‖ ≤ 1 / (Real.pi * s) := by
    rcases hxAbove with he | h
    · rw [he, intervalIntegral.integral_same, norm_zero]
      positivity
    · exact outer _ _ hx.1 hax (Or.inl (fun t ht => h.trans (hmono t (hax ht) x hx ht.2)))
  have hright : ‖∫ t in y..b, fourierE (f t)‖ ≤ 1 / (Real.pi * s) := by
    rcases hyBelow with he | h
    · rw [he, intervalIntegral.integral_same, norm_zero]
      positivity
    · exact outer _ _ hy.2 hyb (Or.inr (fun t ht => (hmono y hya t (hyb ht) ht.1).trans h))
  have hlen : y - x ≤ 2 * s / lam := by
    apply (le_div_iff₀ hl).2
    rcases eq_or_lt_of_le hy.1 with he | hlt
    · rw [he, sub_self, zero_mul]
      positivity
    have h₁ : d x ≤ s := hxBelow.resolve_left (ne_of_lt (hlt.trans_le hy.2))
    have h₂ : -s ≤ d y := hyAbove.resolve_left hlt.ne'
    linarith [hdiff x hx y hya hy.1]
  have hmiddle : ‖∫ t in x..y, fourierE (f t)‖ ≤ 2 * s / lam := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := x) (b := y) (fun t _ => (norm_wave (f t)).le)
    simpa only [one_mul, abs_of_nonneg (sub_nonneg.mpr hy.1)] using h.trans (by
      simpa [abs_of_nonneg (sub_nonneg.mpr hy.1)] using hlen : 1 * |y-x| ≤ 2*s/lam)
  have hFc : ContinuousOn (fun t => fourierE (f t)) (Icc a b) :=
    fun t ht => (deriv_wave (hf t ht)).continuousAt.continuousWithinAt
  have hint (u v : ℝ) (huv : u ≤ v) (hu : a ≤ u) (hv : v ≤ b) :
      IntervalIntegrable (fun t => fourierE (f t)) volume u v :=
    (hFc.mono (Icc_subset_Icc hu hv)).intervalIntegrable_of_Icc huv
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint a y hya.1 le_rfl hya.2) (hint y b hy.2 hya.1 le_rfl)]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint a x hx.1 le_rfl hx.2) (hint x y hy.1 hx.1 hy.2)]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans
    ((add_le_add (add_le_add hleft hmiddle) hright).trans ?_))
  dsimp [s]
  rw [Real.sqrt_mul Real.pi_pos.le]
  have hp := Real.sq_sqrt Real.pi_pos.le
  have hl' := Real.sq_sqrt hl.le
  have hp' := Real.sqrt_pos.mpr Real.pi_pos
  have hl'' := Real.sqrt_pos.mpr hl
  field_simp
  nlinarith

private def phase (G k t : ℝ) := -G / (2*t+1) - k*t
private def slope (G k t : ℝ) := 2*G / (2*t+1)^2 - k
private def curvature (G t : ℝ) := -(8*G) / (2*t+1)^3

private lemma phase_deriv (G k t : ℝ) (ht : 0 < 2*t+1) :
    HasDerivAt (phase G k) (slope G k t) t := by
  have hlin := ((hasDerivAt_id t).const_mul (2 : ℝ)).add_const 1
  have h := ((hasDerivAt_const t (-G)).div hlin ht.ne').sub ((hasDerivAt_id t).const_mul k)
  convert h using 1 <;> try rfl
  dsimp [slope]
  field_simp
  ring

private lemma slope_deriv (G k t : ℝ) (ht : 0 < 2*t+1) :
    HasDerivAt (slope G k) (curvature G t) t := by
  have hlin := ((hasDerivAt_id t).const_mul (2 : ℝ)).add_const 1
  have h := (((hasDerivAt_const t (2*G)).div (hlin.pow 2) (pow_ne_zero 2 ht.ne')).sub_const k)
  convert h using 1 <;> try rfl
  dsimp [curvature]
  field_simp
  ring

/-- B3a, the zero-frequency and uniform estimates of S2/PRIME.md, P1. -/
theorem oddStationary_bound : oddStationary := by
  intro U G hU hG
  let a := (U/2-1)/2
  let b := (U-1)/2
  have hU₀ : 0 < U := by linarith
  have hab : a ≤ b := by dsimp [a,b]; linarith
  have hz {t : ℝ} (ht : t ∈ Icc a b) : 0 < 2*t+1 := by
    have := ht.1
    dsimp [a] at this
    linarith
  have htop {t : ℝ} (ht : t ∈ Icc a b) : 2*t+1 ≤ U := by
    have := ht.2
    dsimp [b] at this
    linarith
  have hc : ContinuousOn (curvature G) (Icc a b) := by
    unfold curvature
    exact continuousOn_const.div (by fun_prop) (fun t ht => pow_ne_zero _ (hz ht).ne')
  constructor
  · have hs : 0 < 2*G/U^2 := by positivity
    have h := first_derivative (f := phase G 0) (d := slope G 0) hab hs
      (fun t ht => phase_deriv _ _ _ (hz ht)) (fun t ht => slope_deriv _ _ _ (hz ht))
      hc (fun t ht => div_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg (hz ht).le _))
      (Or.inl (fun t ht => by
        simp only [slope, sub_zero]
        exact div_le_div_of_nonneg_left (by positivity) (pow_pos (hz ht) _)
          (pow_le_pow_left₀ (hz ht).le (htop ht) 2)))
    simp only [oddIntegral, Int.cast_zero]
    change ‖∫ t in a..b, fourierE (phase G 0 t)‖ ≤ _
    refine h.trans_eq ?_
    field_simp
  · intro k
    have hl : 0 < 8*G/U^3 := by positivity
    apply second_derivative (f := phase G (k : ℝ)) (d := slope G (k : ℝ)) hab hl
      (fun t ht => phase_deriv _ _ _ (hz ht)) (fun t ht => slope_deriv _ _ _ (hz ht)) hc
    intro t ht
    unfold curvature
    rw [neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos (hz ht) _)
      (pow_le_pow_left₀ (hz ht).le (htop ht) 3)

#print axioms oddStationary_bound

end
end LegendreP2.Proofs.G18
