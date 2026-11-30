import LegendreP2.Skeleton.SieveRosser

/-! One-step norm estimates for R4 (R1, audit_rosser_envelope, §一个统一的收缩界).
Beyond `y = 5`, the integrand is at most three quarters of its exponential
majorant. Keeping this saving suffices for both branches at the factor 0.99. -/

noncomputable section
open MeasureTheory Set Real LegendreP2.Skeleton
namespace LegendreP2.Proofs.G11

private theorem Hpos (u : ℝ) : 0 < rosserH u := by
  unfold rosserH
  split_ifs with h h <;> first | positivity | exact div_pos (by positivity) (by linarith)

private theorem Hexp (u : ℝ) : rosserH u ≤ exp (-u) := by
  unfold rosserH
  split_ifs with h h
  · exact exp_le_exp.mpr (by linarith)
  · rfl
  · apply (div_le_iff₀ (by linarith : 0 < u)).2
    nlinarith [mul_nonneg (by linarith : 0 ≤ u-3) (exp_pos (-u)).le]

private abbrev E (y : ℝ) := exp 1 * exp (-y)

private theorem shifted_exp (y : ℝ) : exp (-(y-1)) = E y := by
  unfold E
  rw [← exp_add]; congr 1; ring

private theorem Eint (a : ℝ) : IntegrableOn E (Ioi a) :=
  (integrableOn_exp_neg_Ioi a).const_mul _

private theorem Evalue (a : ℝ) : ∫ y in Ioi a, E y = exp (1-a) := by
  unfold E
  rw [integral_const_mul, integral_exp_neg_Ioi, ← exp_add, sub_eq_add_neg]

private abbrev Htail (a : ℝ) := ∫ y in Ioi a, rosserH (y-1)

private theorem Hmeas : Measurable (fun y : ℝ => rosserH (y-1)) := by
  unfold rosserH
  apply Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) measurable_const
  apply Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) <;> fun_prop

private theorem Hint (a : ℝ) : IntegrableOn (fun y : ℝ => rosserH (y-1)) (Ioi a) := by
  apply (Eint a).mono' Hmeas.aestronglyMeasurable
  filter_upwards with y
  simpa [Real.norm_eq_abs, abs_of_pos (Hpos _), ← shifted_exp] using Hexp (y-1)

private theorem tail_le_exp (a : ℝ) : Htail a ≤ exp (1-a) := by
  rw [← Evalue]
  apply setIntegral_mono_on (Hint a) (Eint a) measurableSet_Ioi
  intro y _
  rw [← shifted_exp]
  exact Hexp _

private theorem tail_three : Htail 3 ≤ (39/40 : ℝ) * exp (-2) := by
  have h5 : Htail 5 ≤ (3/4 : ℝ) * exp (-4) := by
    have h := setIntegral_mono_on (Hint 5) ((Eint 5).const_mul (3/4 : ℝ)) measurableSet_Ioi
      (fun y (hy : y ∈ Ioi (5:ℝ)) => show rosserH (y-1) ≤ 3/4 * E y by
        change 5 < y at hy
        rw [← shifted_exp, rosserH, if_neg (by linarith), if_neg (by linarith)]
        apply (div_le_iff₀ (by linarith : 0 < y-1)).2
        nlinarith [mul_nonneg (by linarith : 0 ≤ y-5) (exp_pos (-(y-1))).le])
    change Htail 5 ≤ ∫ y in Ioi (5:ℝ), (3/4:ℝ) * E y at h
    rw [integral_const_mul, Evalue, show (1:ℝ)-5 = -4 by norm_num] at h
    exact h
  have h35 : (∫ y in (3:ℝ)..5, rosserH (y-1)) ≤ ∫ y in (3:ℝ)..5, E y := by
    rw [intervalIntegral.integral_of_le (by norm_num : (3:ℝ) ≤ 5),
        intervalIntegral.integral_of_le (by norm_num : (3:ℝ) ≤ 5)]
    apply setIntegral_mono_on ((Hint 3).mono_set Ioc_subset_Ioi_self)
      ((Eint 3).mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
    exact fun y _ => (Hexp _).trans_eq (shifted_exp y)
  have hh := intervalIntegral.integral_interval_add_Ioi (Hint 3) (Hint 5)
  have he := intervalIntegral.integral_interval_add_Ioi (Eint 3) (Eint 5)
  simp only [Evalue] at he
  norm_num1 at he
  have e2 : exp (2:ℝ) ≤ 10 := by
    rw [show (2:ℝ) = 1 + 1 by norm_num, exp_add]
    nlinarith [mul_self_le_mul_self (exp_pos 1).le exp_one_lt_three.le]
  have d := mul_le_mul_of_nonneg_right e2 (exp_pos (-4)).le
  rw [← exp_add, show (2:ℝ) + -4 = -2 by norm_num] at d
  change _ + Htail 5 = Htail 3 at hh
  linarith

private theorem tail_small (s : ℝ) (hs : s ≤ 3) :
    Htail s ≤ (4-s) * exp (-2) - exp (-2)/40 := by
  have h := intervalIntegral.integral_interval_add_Ioi (Hint s) (Hint 3)
  change _ + Htail 3 = Htail s at h
  have eq : (∫ y in s..3, rosserH (y-1)) = (3-s)*exp (-2) := by
    calc
      _ = ∫ _ in s..(3:ℝ), exp (-2) := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [uIcc_of_le hs] at hy
        simp [rosserH, show y-1 ≤ 2 by linarith [hy.2]]
      _ = _ := by simp
  rw [eq] at h
  linarith [tail_three]

/-- On [2,3] the constant part of the integral fits under s times the envelope. -/
private theorem middle_lower (s : ℝ) (hs : 2 ≤ s) :
    (4-s)*exp (-2) ≤ s * exp (-s) := by
  have mono : Monotone (fun x : ℝ => x * exp (2-x) + x) := by
    apply monotone_of_hasDerivAt_nonneg (f' := fun x => exp (2-x) + x*(exp (2-x)*(-1)) + 1)
    · intro x
      convert (((hasDerivAt_id x).mul <| ((hasDerivAt_const x (2:ℝ)).sub
        (hasDerivAt_id x)).exp).add (hasDerivAt_id x)) using 1 <;> simp <;> try ring <;> rfl
    · intro x
      change 0 ≤ exp (2-x) + x*(exp (2-x)*(-1)) + 1
      have h := mul_le_mul_of_nonneg_right (add_one_le_exp (x-2)) (exp_pos (2-x)).le
      rw [← exp_add, show x-2+(2-x)=0 by ring, exp_zero] at h
      linarith
  have h := mul_le_mul_of_nonneg_right (mono hs) (exp_pos (-2)).le
  simp only [sub_self, exp_zero, mul_one, add_mul, mul_assoc, ← exp_add,
    show 2-s + -2 = -s by ring] at h
  linarith

private theorem middle_upper (s : ℝ) (hs : 2 ≤ s) :
    s * exp (-s) ≤ 2 * exp (-2) := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (s-2)) (exp_pos (-s)).le
  rw [← exp_add, show s-2 + -s = -2 by ring] at h
  nlinarith [mul_nonneg (by linarith : 0 ≤ s-2) (exp_pos (-s)).le]

private theorem Hmid (s : ℝ) (hs : 2 ≤ s) (ht : s ≤ 3) : rosserH s = exp (-s) := by
  rcases eq_or_lt_of_le hs with rfl | h
  · simp [rosserH]
  · simp [rosserH, not_le.mpr h, ht]

private theorem Hlarge (s : ℝ) (hs : 3 ≤ s) : rosserH s = 3 * exp (-s) / s := by
  rcases eq_or_lt_of_le hs with rfl | h
  · norm_num [rosserH]
  · simp [rosserH, not_le.mpr h, show ¬ s ≤ 2 by linarith]

private theorem tail_ratio (s : ℝ) (hs : 2 ≤ s) : Htail s ≤ (79/80:ℝ) * (s * rosserH s) := by
  by_cases ht : s ≤ 3
  · rw [Hmid s hs ht]
    linarith [tail_small s ht, middle_lower s hs, middle_upper s hs]
  · rw [Hlarge s (by linarith), mul_div_cancel₀ _ (by linarith : s ≠ 0)]
    have he := mul_le_mul_of_nonneg_right exp_one_lt_d9.le (exp_pos (-s)).le
    rw [← exp_add, ← sub_eq_add_neg] at he
    linarith [tail_le_exp s, exp_pos (-s)]

private theorem shifted_ratio (s : ℝ) (hs : 2 ≤ s) : rosserH (s-1) ≤ 4 * rosserH s := by
  have he := mul_le_mul_of_nonneg_right exp_one_lt_three.le (exp_pos (-s)).le
  have hshift : exp (-(s-1)) = exp 1 * exp (-s) := shifted_exp s
  by_cases h3 : s ≤ 3
  · rw [Hmid s hs h3]
    linarith [Hexp (s-1), hshift, exp_pos (-s)]
  · rw [Hlarge s (by linarith)]
    by_cases h4 : s ≤ 4
    · rw [← mul_div_assoc, le_div_iff₀ (by linarith : 0 < s)]
      calc
        rosserH (s-1) * s ≤ (3 * exp (-s)) * 4 := mul_le_mul
          ((Hexp _).trans (hshift.trans_le he)) h4 (by linarith) (by positivity)
        _ = _ := by ring
    · rw [Hlarge (s-1) (by linarith), hshift, ← mul_div_assoc,
          div_le_div_iff₀ (by linarith : 0 < s-1) (by linarith : 0 < s)]
      have h := mul_le_mul_of_nonneg_right he (by linarith : 0 ≤ s)
      nlinarith [mul_nonneg (by linarith : 0 ≤ s-4) (exp_pos (-s)).le]

private theorem short_floor (s : ℝ) (hs : 1 ≤ s) (ht : s < 3) :
    exp (-2) ≤ s * rosserH s := by
  by_cases h : s ≤ 2
  · simp only [rosserH, if_pos h]
    nlinarith [mul_nonneg (by linarith : 0 ≤ s-1) (exp_pos (-2)).le]
  · rw [Hmid s (by linarith) ht.le]
    nlinarith [middle_lower s (by linarith), mul_nonneg (by linarith : 0 ≤ 3-s) (exp_pos (-2)).le]

private theorem step_bound (K A s : ℝ) (b : ℝ → ℝ) (hK : 1 ≤ K) (hs : 0 < s)
    (hb : ∀ u : ℝ, s-1 ≤ u → 0 ≤ b u ∧ b u ≤ A * rosserH u) :
    rosserStep K b s ≤ (K-1) * (A * rosserH (s-1)) + K/s * (A * Htail s) := by
  unfold rosserStep
  rw [integral_Ici_eq_integral_Ioi]
  apply add_le_add (mul_le_mul_of_nonneg_left (hb _ le_rfl).2 (by linarith))
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (by linarith) hs.le)
  rw [← integral_const_mul]
  apply setIntegral_mono_of_nonneg _ _ ((Hint s).const_mul A)
  · exact fun y (hy : s < y) => (hb _ (by linarith)).1
  · exact fun y (hy : s < y) => (hb _ (by linarith)).2

theorem step_contract (K A s : ℝ) (b : ℝ → ℝ) (hK : 1 ≤ K ∧ K ≤ 1.00027)
    (hA : 0 ≤ A) (hs : 2 ≤ s)
    (hb : ∀ u : ℝ, s - 1 ≤ u → 0 ≤ b u ∧ b u ≤ A * rosserH u) :
    rosserStep K b s ≤ (A * (0.99:ℝ)) * rosserH s := by
  have h₁ := mul_le_mul_of_nonneg_left (shifted_ratio s hs)
    (mul_nonneg (sub_nonneg.mpr hK.1) hA)
  have h₂ := mul_le_mul_of_nonneg_left (tail_ratio s hs)
    (mul_nonneg (div_nonneg (by linarith [hK.1] : 0 ≤ K) (by linarith : 0 ≤ s)) hA)
  have h₃ : K/s*s = K := div_mul_cancel₀ _ (by linarith)
  have h₄ := mul_le_mul_of_nonneg_right hK.2 (mul_nonneg hA (Hpos s).le)
  have h₅ := step_bound K A s b hK.1 (by linarith) hb
  linear_combination (norm := ring_nf) h₅ + h₁ + h₂ + (79/80)*A*rosserH s*h₃ +
    (4+79/80)*h₄
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hA (Hpos s).le) (by norm_num)

theorem short_contract (K A s : ℝ) (b : ℝ → ℝ) (hK : 1 ≤ K ∧ K ≤ 1.00027)
    (hA : 0 ≤ A) (hs : 1 ≤ s) (hs' : s < 3)
    (hb : ∀ u : ℝ, 2 ≤ u → 0 ≤ b u ∧ b u ≤ A * rosserH u) :
    3*K/s * rosserStep K b 3 ≤ (A * (0.99:ℝ)) * rosserH s := by
  have h := step_bound K A 3 b hK.1 (by norm_num) (by norm_num; exact hb)
  norm_num [rosserH] at h
  have htail := mul_le_mul_of_nonneg_left tail_three
    (mul_nonneg (by linarith [hK.1] : 0 ≤ K/3) hA)
  have hfloor := short_floor s hs hs'
  have hsf := mul_le_mul_of_nonneg_left hfloor (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.99) hA)
  have hK0 : 0 ≤ K := by linarith [hK.1]
  have hKK := mul_self_le_mul_self hK0 hK.2
  have hc : 3*K*(K-1) + K*K*(39/40) ≤ (0.99:ℝ) := by
    nlinarith [hK.1, hKK]
  have hc' := mul_le_mul_of_nonneg_right hc (mul_nonneg hA (exp_pos (-2)).le)
  have hh := mul_le_mul_of_nonneg_left (add_le_add h (le_refl (0:ℝ))) (by linarith : 0 ≤ 3*K)
  have ht := mul_le_mul_of_nonneg_left htail (by linarith : 0 ≤ 3*K)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < s)]
  linarith only [hh, ht, hc', hsf]

end LegendreP2.Proofs.G11
