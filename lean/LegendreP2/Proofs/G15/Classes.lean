import LegendreP2.Proofs.G15.Period

/-! S7 JOINT_PROOF §I and S8 SMOOTH_PROOF.  Each of the sixteen
wheel classes consists of the integers `d*k` with `k` coprime to 210.
This gives sharp common bounds for all the class prefixes from one period
of the coprime count. -/

noncomputable section
open Finset LegendreP2.Skeleton
namespace LegendreP2.Proofs.G15

theorem wheelValue_dilate (j d n : ℕ) (hd : d ∣ 210) :
    wheelValue j d n = if d ∣ n ∧ (n/d).Coprime 210 then classWeight j d else 0 := by
  have cond : (n.gcd 210 = d ∧ ¬4 ∣ n ∧ ¬9 ∣ n ∧ ¬25 ∣ n ∧ ¬49 ∣ n) ↔
      d ∣ n ∧ (n/d).Coprime 210 := by
    constructor
    · rintro ⟨hg, h4, h9, h25, h49⟩
      have hdv : d ∣ n := hg ▸ Nat.gcd_dvd_left n 210
      have forbid (p : ℕ) (hp : p ∣ 210) (hsq : ¬p*p ∣ n) : ¬p ∣ n/d := by
        intro h
        have hpn : p ∣ n := h.trans (Nat.div_dvd_of_dvd hdv)
        have hpd : p ∣ d := hg ▸ Nat.dvd_gcd hpn hp
        have hs := Nat.mul_dvd_mul hpd h
        rw [Nat.mul_div_cancel' hdv] at hs
        exact hsq hs
      refine ⟨hdv, Nat.Coprime.symm ?_⟩
      change (2 * (3 * (5 * 7)) : ℕ).Coprime (n/d)
      simp only [Nat.coprime_mul_iff_left]
      exact ⟨Nat.prime_two.coprime_iff_not_dvd.mpr (forbid 2 (by decide) h4),
        Nat.prime_three.coprime_iff_not_dvd.mpr (forbid 3 (by decide) h9),
        (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr (forbid 5 (by decide) h25),
        (show Nat.Prime 7 by decide).coprime_iff_not_dvd.mpr (forbid 7 (by decide) h49)⟩
    · rintro ⟨hdv, hc⟩
      have hg : n.gcd 210 = d := by
        simpa only [Nat.div_mul_cancel hdv] using Nat.gcd_mul_of_coprime_of_dvd hc hd
      have forbid (q : ℕ) (hq : q ∣ 210^2) (hbad : ¬q ∣ 210) : ¬q ∣ n := by
        intro h
        have hcop := Nat.Coprime.of_dvd_left hq (hc.symm.pow_left 2)
        have hprod : q ∣ d*(n/d) := by rwa [Nat.mul_div_cancel' hdv]
        exact hbad ((hcop.dvd_of_dvd_mul_right hprod).trans hd)
      exact ⟨hg, forbid 4 (by decide) (by decide), forbid 9 (by decide) (by decide),
        forbid 25 (by decide) (by decide), forbid 49 (by decide) (by decide)⟩
  simp only [wheelValue, cond]

/-- Count the positive integers in class `d` through the inclusive endpoint. -/
theorem wheel_prefix_count (j d n : ℕ) (hd : d ∣ 210) :
    positivePrefix (wheelValue j d) n = classWeight j d * (coprimePrefix (n/d) : ℝ) := by
  induction n with
  | zero => simp [positivePrefix, coprimePrefix]
  | succ n ih =>
    unfold positivePrefix at ih ⊢
    rw [sum_range_succ, ih, wheelValue_dilate j d _ hd]
    by_cases h : d ∣ n+1
    · rw [Nat.succ_div_of_dvd h, coprimePrefix]
      by_cases hc : (n/d + 1).Coprime 210 <;> simp [h, hc, mul_add]
    · rw [Nat.succ_div_of_not_dvd h]
      simp [h]

private theorem count_le_self (n : ℕ) : coprimePrefix n ≤ n := by
  induction n with
  | zero => simp [coprimePrefix]
  | succ n ih =>
    rw [coprimePrefix]
    split <;> omega

private theorem weight_nonneg (j d : ℕ) : 0 ≤ classWeight j d := by
  apply prod_nonneg
  intro p hp
  have h : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  exact div_nonneg (by positivity) (by linarith)

/-- The maximum prefix mean is attained at `n = d`; the affine intercept
is attained at `n = 199*d`. The same formulas apply to all sixteen classes. -/
theorem wheel_prefix_explicit (j d n : ℕ) (hd : d ∣ 210) :
    positivePrefix (wheelValue j d) n ≤ classWeight j d *
      min ((n : ℝ)/d) ((8*((n : ℝ)/d)+53)/35) := by
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by decide)
  have hq : ((n/d : ℕ) : ℝ) ≤ (n : ℝ)/d := by
    apply (le_div_iff₀ (by exact_mod_cast hdpos : 0 < (d : ℝ))).mpr
    exact_mod_cast Nat.div_mul_le_self n d
  rw [wheel_prefix_count j d n hd]
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg j d)
  apply le_min ((by exact_mod_cast count_le_self (n/d) :
    (coprimePrefix (n/d) : ℝ) ≤ (n/d : ℕ)).trans hq)
  have hb : 35 * (coprimePrefix (n/d) : ℝ) ≤ 8 * ((n/d : ℕ) : ℝ) + 53 := by
    exact_mod_cast (coprimePrefix_band (n/d)).1
  linarith

private theorem count_multiple (k : ℕ) : coprimePrefix (k*210) = k*48 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.succ_mul, Nat.succ_mul, coprimePrefix_period, ih]

set_option maxRecDepth 8000 in
/-- Full-period density, and witnesses for the two sharp bounds. -/
theorem wheel_class_values (j d : ℕ) (hd : d ∣ 210) :
    periodMean (wheelValue j d) (210^2) = classWeight j d * 8 / (35*d) ∧
    positivePrefix (wheelValue j d) d = classWeight j d ∧
    positivePrefix (wheelValue j d) (199*d) = classWeight j d * 47 := by
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by decide)
  have hdr : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have hq : 210^2 / d = (210/d)*210 := by
    rw [pow_two, Nat.mul_div_assoc _ hd, Nat.mul_comm]
  refine ⟨?_, ?_, ?_⟩
  · rw [periodMean, wheel_prefix_count j d _ hd, hq, count_multiple, Nat.cast_mul,
      Nat.cast_div hd hdr]
    push_cast
    field_simp
    <;> ring
  · rw [wheel_prefix_count j d d hd, Nat.div_self hdpos, show coprimePrefix 1 = 1 by decide]
    simp
  · rw [wheel_prefix_count j d _ hd, Nat.mul_div_cancel _ hdpos, show coprimePrefix 199 = 47 by decide]
    <;> norm_num

end LegendreP2.Proofs.G15
