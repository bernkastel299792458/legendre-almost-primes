import LegendreP2.Skeleton.Inputs

/-! I6, S2/PRIME.md and L0b/INPUTS.md §2A.
Use the strict reciprocal sum at both endpoints of [U/2,U).  The finite
Abel induction follows F8/Primes/HalfBox with the 23-tier as its sole input. -/
namespace LegendreP2.Proofs.G03
open LegendreInputs

private theorem mem_lt {p : ℕ} {x : ℝ} :
    p ∈ primesLT x ↔ (p : ℝ) < x ∧ p.Prime := by
  rw [primesLT, Nat.mem_primesBelow, Nat.lt_ceil]

private theorem lt_subset {a b : ℝ} (hab : a ≤ b) : primesLT a ⊆ primesLT b := by
  intro p hp
  exact mem_lt.mpr ⟨(mem_lt.mp hp).1.trans_le hab, (mem_lt.mp hp).2⟩

private theorem log_chord {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * (Real.log y - Real.log x) ≤ y - x := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  have := mul_le_mul_of_nonneg_left h hx.le
  field_simp at this ⊢
  linarith

private theorem interval_mass (h : endpointBudget 23 (21/100)) {t b l : ℝ}
    (hl : 23 ≤ l) (ht : Real.exp l ≤ t) (hb : t ≤ b) (S : Finset ℕ)
    (hS : ∀ p ∈ S, t ≤ (p : ℝ) ∧ (p : ℝ) < b ∧ p.Prime) :
    ∑ p ∈ S, (p : ℝ)⁻¹ ≤ (Real.log b - Real.log t)/l + (42/100)/l^3 := by
  classical
  have ht23 := (Real.exp_le_exp.mpr hl).trans ht
  have ht0 := (Real.exp_pos _).trans_le ht
  have hlt := (Real.le_log_iff_exp_le ht0).mpr ht
  have hlog := Real.log_le_log ht0 hb
  have hl0 : 0 < l := by linarith
  have hlt0 := hl0.trans_le hlt
  have hlb0 := hlt0.trans_le hlog
  have hs : S ⊆ primesLT b \ primesLT t := by
    intro p hp
    obtain ⟨h₁, h₂, h₃⟩ := hS p hp
    exact Finset.mem_sdiff.mpr ⟨mem_lt.mpr ⟨h₂, h₃⟩, fun ha => h₁.not_gt (mem_lt.mp ha).1⟩
  have sumle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p : ℝ)⁻¹)
    hs (fun _ _ _ => by positivity)
  rw [Finset.sum_sdiff_eq_sub (lt_subset hb)] at sumle
  change ∑ p ∈ S, (p : ℝ)⁻¹ ≤ Hleft b - Hleft t at sumle
  have eB := (abs_le.mp (h b (ht23.trans hb))).2
  have eA := (abs_le.mp (h t ht23)).1
  unfold center at eB eA
  have err (z : ℝ) (hz : l ≤ Real.log z) :
      (21/100 : ℝ)/(Real.log z)^3 ≤ (21/100)/l^3 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr)
  have htangent := log_chord hlt0 hlb0
  have hdiff : Real.log (Real.log b) - Real.log (Real.log t) ≤
      (Real.log b - Real.log t)/l := by
    calc
      _ ≤ (Real.log b - Real.log t) / Real.log t :=
        (le_div_iff₀ hlt0).mpr (by linarith only [htangent])
      _ ≤ _ := div_le_div_of_nonneg_left (sub_nonneg.mpr hlog) hl0 hlt
  linarith [err b (hlt.trans hlog), err t hlt,
    show (42/100 : ℝ)/l^3 = 2*((21/100)/l^3) by ring]

private theorem residual (h : endpointBudget 23 (21/100)) {b l : ℝ}
    (hl : 23 ≤ l) (S : Finset ℕ) {a : ℝ} (ha : Real.exp l ≤ a) (hab : a ≤ b)
    (hS : ∀ p ∈ S, a ≤ (p : ℝ) ∧ (p : ℝ) < b ∧ p.Prime) :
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
    obtain ⟨hap, hpb, hpr⟩ := hS p hp
    have hp0 : 0 < (p : ℝ) := ha0.trans_le hap
    have hmin (q : ℕ) (hq : q ∈ S) : (p : ℝ) ≤ q := by exact_mod_cast S.min'_le q hq
    have hI := ih (S.erase p) (Finset.erase_ssubset hp) (ha.trans hap) hpb.le
      (fun q hq => ⟨hmin q (Finset.mem_of_mem_erase hq), (hS q (Finset.mem_of_mem_erase hq)).2⟩)
    have hmass := interval_mass h hl (ha.trans hap) hpb.le S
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

theorem halfBoxEstimate (h : endpointBudget 23 (21/100)) : halfBoxBound := by
  classical
  intro U l hl hlog hpos
  have ha : 0 < U/2 := by positivity
  have hU := (Real.le_log_iff_exp_le ha).mp hlog
  have hab : U/2 ≤ U := by linarith
  let S := primesLT U \ primesLT (U/2)
  have hS (p : ℕ) (hp : p ∈ S) : U/2 ≤ (p : ℝ) ∧ (p : ℝ) < U ∧ p.Prime := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hp
    have hh := mem_lt.mp h₁
    exact ⟨le_of_not_gt (fun hx => h₂ (mem_lt.mpr ⟨hx, hh.2⟩)), hh⟩
  have h₁ := residual h hl S hU hab hS
  have h₂ := mul_le_mul_of_nonneg_left (interval_mass h hl hU hab S hS) ha.le
  have hcard : (S.card : ℝ) = ((primesLT U).card : ℝ) - (primesLT (U/2)).card := by
    dsimp only [S]
    rw [Finset.card_sdiff_of_subset (lt_subset hab),
      Nat.cast_sub (Finset.card_le_card (lt_subset hab))]
  rw [← hcard]
  calc
    _ ≤ ((U-U/2) - U/2*(Real.log U - Real.log (U/2)))/l + (U-U/2)*((42/100)/l^3) +
        U/2*((Real.log U-Real.log (U/2))/l+(42/100)/l^3) := by linarith only [h₁,h₂]
    _ = _ := by ring

end LegendreP2.Proofs.G03
