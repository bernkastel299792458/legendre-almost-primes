import LegendreP2.Primes.Endpoints

/-! F8 / P1. A finite Abel argument for both endpoint conventions of the
prime half-box. The majorant telescopes at the actual primes of the box. -/
namespace LegendreP2.Primes

private theorem log_chord {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * (Real.log y - Real.log x) ≤ y - x := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  have := mul_le_mul_of_nonneg_left h hx.le
  field_simp at this ⊢
  linarith

private theorem closed_mass (h : Dusart56) {t b l : ℝ} (hl : 23 ≤ l)
    (ht : Real.exp l ≤ t) (hb : t ≤ b) (S : Finset ℕ)
    (hS : ∀ p ∈ S, t ≤ (p : ℝ) ∧ (p : ℝ) ≤ b ∧ p.Prime) :
    ∑ p ∈ S, (p : ℝ)⁻¹ ≤ (Real.log b - Real.log t)/l + (42/100)/l^3 := by
  classical
  have ht23 := (Real.exp_le_exp.mpr hl).trans ht
  have ht0 := (Real.exp_pos _).trans_le ht
  have hb0 := ht0.trans_le hb
  have hlt := (Real.le_log_iff_exp_le ht0).mpr ht
  have hlog := Real.log_le_log ht0 hb
  have hl0 : 0 < l := by linarith
  have hlt0 := hl0.trans_le hlt
  have hlb0 := hlt0.trans_le hlog
  let B := primesLE ⌊b⌋₊
  let A := primesLT t
  have hab : A ⊆ B := by
    intro p hp
    obtain ⟨hp', hp''⟩ := (mem_primesLT_real ht0.le).mp hp
    exact (mem_primesLE_real hb0.le).mpr ⟨hp'.le.trans hb, hp''⟩
  have hs : S ⊆ B \ A := by
    intro p hp
    obtain ⟨h₁,h₂,h₃⟩ := hS p hp
    exact Finset.mem_sdiff.mpr ⟨(mem_primesLE_real hb0.le).mpr ⟨h₂,h₃⟩,
      fun ha => h₁.not_gt ((mem_primesLT_real ht0.le).mp ha).1⟩
  have sumle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p : ℝ)⁻¹)
    hs (fun _ _ _ => by positivity)
  rw [Finset.sum_sdiff_eq_sub hab] at sumle
  change ∑ p ∈ S, (p : ℝ)⁻¹ ≤ primeH b - Hleft t at sumle
  have he := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) Real.exp_one_gt_two.le 23
  rw [← Real.exp_nat_mul] at he
  norm_num at he
  have hB := abs_le.mp (h b (by linarith : 2278383 ≤ b))
  have hA := abs_le.mp (endpoint23 h t ht23)
  have eB : (1/5 : ℝ)/(Real.log b)^3 ≤ (21/100)/l^3 := by
    apply div_le_div₀ (by norm_num) (by norm_num) (by positivity)
    gcongr
    exact hlt.trans hlog
  have eA : (21/100 : ℝ)/(Real.log t)^3 ≤ (21/100)/l^3 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr)
  have htangent := log_chord hlt0 hlb0
  have hdiff : Real.log (Real.log b) - Real.log (Real.log t) ≤
      (Real.log b - Real.log t)/l := by
    calc
      _ ≤ (Real.log b - Real.log t) / Real.log t :=
        (le_div_iff₀ hlt0).mpr (by linarith only [htangent])
      _ ≤ _ := div_le_div_of_nonneg_left (sub_nonneg.mpr hlog) hl0 hlt
  linarith [show (42/100 : ℝ)/l^3 = 2*((21/100)/l^3) by ring]

private theorem residual (h : Dusart56) {b l : ℝ} (hl : 23 ≤ l) (S : Finset ℕ)
    {a : ℝ} (ha : Real.exp l ≤ a) (hab : a ≤ b)
    (hS : ∀ p ∈ S, a ≤ (p : ℝ) ∧ (p : ℝ) ≤ b ∧ p.Prime) :
    (S.card : ℝ) - a * (∑ p ∈ S, (p : ℝ)⁻¹) ≤
    ((b-a) - a*(Real.log b - Real.log a))/l + (b-a)*((42/100)/l^3) := by
  classical
  induction S using Finset.strongInductionOn generalizing a with
  | _ S ih =>
    have ha0 := (Real.exp_pos _).trans_le ha
    have hb0 := ha0.trans_le hab
    have hl0 : 0 < l := by linarith
    rcases S.eq_empty_or_nonempty with h0 | hn
    · subst S
      simp only [Finset.card_empty, Nat.cast_zero, Finset.sum_empty, mul_zero, sub_zero]
      exact add_nonneg (div_nonneg (sub_nonneg.mpr (log_chord ha0 hb0)) hl0.le)
        (mul_nonneg (sub_nonneg.mpr hab) (by positivity))
    let p := S.min' hn
    have hp : p ∈ S := S.min'_mem _
    obtain ⟨hap,hpb,hpr⟩ := hS p hp
    have hp0 : 0 < (p : ℝ) := ha0.trans_le hap
    have hmin (q : ℕ) (hq : q ∈ S) : (p : ℝ) ≤ q := by exact_mod_cast S.min'_le q hq
    have hI := ih (S.erase p) (Finset.erase_ssubset hp) (ha.trans hap) hpb
      (fun q hq => ⟨hmin q (Finset.mem_of_mem_erase hq), (hS q (Finset.mem_of_mem_erase hq)).2⟩)
    have hmass := closed_mass h hl (ha.trans hap) hpb S
      (fun q hq => ⟨hmin q hq, (hS q hq).2⟩)
    have hj := mul_le_mul_of_nonneg_left hmass (sub_nonneg.mpr hap)
    have hsum := Finset.sum_erase_add S (fun q : ℕ => (q : ℝ)⁻¹) hp
    have hcard : ((S.erase p).card : ℝ) + 1 = S.card := by
      exact_mod_cast Finset.card_erase_add_one hp
    have hcancel : (p : ℝ) * (p : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hp0.ne'
    have step := log_chord ha0 hp0
    calc
      _ = (((S.erase p).card : ℝ) - (p : ℝ) * ∑ q ∈ S.erase p, (q : ℝ)⁻¹) +
          ((p : ℝ)-a) * ∑ q ∈ S, (q : ℝ)⁻¹ := by
            rw [← hcard, ← hsum]
            nlinarith only [hcancel]
      _ ≤ _ := add_le_add hI hj
      _ ≤ _ := by
        have hh := div_le_div_of_nonneg_right step hl0.le
        simp only [div_eq_mul_inv] at hh ⊢
        linarith only [hh]

/-- Uniform for every subset of the closed half-box, in particular for both
half-open conventions. The two endpoints may themselves be prime. -/
theorem halfBox (h : Dusart56) {U l : ℝ} (hl : 23 < l) (hU : Real.exp l ≤ U/2)
    (S : Finset ℕ) (hS : ∀ p ∈ S, U/2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ U ∧ p.Prime) :
    (S.card : ℝ) ≤ U * (1/(2*l) + (42/100)/l^3) := by
  have ha := (Real.exp_pos _).trans_le hU
  have hab : U/2 ≤ U := by linarith
  have h₁ := residual h hl.le S hU hab hS
  have h₂ := mul_le_mul_of_nonneg_left (closed_mass h hl.le hU hab S hS) ha.le
  calc
    _ ≤ ((U-U/2) - U/2*(Real.log U - Real.log (U/2)))/l + (U-U/2)*((42/100)/l^3) +
        U/2*((Real.log U-Real.log (U/2))/l+(42/100)/l^3) := by linarith only [h₁,h₂]
    _ = _ := by ring

end LegendreP2.Primes
