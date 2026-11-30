import LegendreP2.Proofs.G19.Reciprocal
import LegendreP2.Proofs.G19.Strips

/-! B3b, S2/TYPE_II.md §1, Lemma 1. Sum up to the penultimate point using
the separated increments, then restore the right endpoint with cost one. -/
namespace LegendreP2.Proofs.G19
noncomputable section
open LegendreP2.Skeleton

theorem spacing_bound : Spacing := by
  intro U R G hU hR hG
  let p := ⌊U⌋₊ + 1
  let q := ⌊R⌋₊
  let z (n : ℕ) := fourierE (-G/n)
  let a := G/R^2
  let b := G/U^2
  let l := 2*G/R^3
  have hR₀ : 0 < R := by linarith
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hl : 0 < l := by dsimp [l]; positivity
  have hz (n : ℕ) : ‖z n‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hqR : (q : ℝ) ≤ R := Nat.floor_le hR₀.le
  change ‖∑ n ∈ fullAxis U R, z n‖ ≤ spacingPrice U R G
  by_cases hlarge : 1/10 ≤ Real.sqrt l
  · calc
      _ ≤ ∑ n ∈ fullAxis U R, ‖z n‖ := norm_sum_le _ _
      _ = ((fullAxis U R).card : ℝ) := by simp [hz]
      _ ≤ (q : ℝ) := by
        unfold fullAxis
        rw [Nat.card_Ioc]
        exact_mod_cast Nat.sub_le ⌊R⌋₊ ⌊U⌋₊
      _ ≤ R := hqR
      _ ≤ _ := spacing_large hU hR hG hlarge
  have haxis : fullAxis U R = Finset.Ico p (q+1) := by
    ext n
    simp only [fullAxis, Finset.mem_Ioc, Finset.mem_Ico, p, q]
    omega
  rw [haxis]
  by_cases hpq : p ≤ q
  swap
  · rw [Finset.Ico_eq_empty_of_le (by omega : q+1 ≤ p), Finset.sum_empty, norm_zero]
    unfold spacingPrice
    exact add_nonneg (add_nonneg (by norm_num) (le_min (by positivity) (by positivity)))
      (by positivity)
  have hends {n : ℕ} (hn : n ∈ Finset.Ico p q) : U < n ∧ (n : ℝ)+1 ≤ R := by
    obtain ⟨hn₁, hn₂⟩ := Finset.mem_Ico.mp hn
    constructor
    · exact (Nat.floor_lt hU.le).mp hn₁
    · have hnq : n+1 ≤ q := hn₂
      exact (show (n : ℝ)+1 ≤ q by exact_mod_cast hnq).trans hqR
  have hstep (n : ℕ) (hn : n ∈ Finset.Ico p q) :
      z (n+1) = z n * fourierE (increment G n) := by
    have hn₀ := hU.trans (hends hn).1
    dsimp [z]
    rw [← phase_add]
    congr 1
    push_cast
    unfold increment
    field_simp
    <;> ring
  have hsep (i : ℕ) (hi : i ∈ Finset.Ico p q) (j : ℕ) (hj : j ∈ Finset.Ico p q)
      (hij : i < j) : l*((j : ℝ)-i) ≤ increment G i - increment G j :=
    increment_separated hG (hU.trans (hends hi).1) hij (hends hj).2
  have hm : AntitoneOn (increment G) ((Finset.Ico p q : Finset ℕ) : Set ℕ) := by
    intro i hi j hj hij
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hij' : (i : ℝ) ≤ j := by exact_mod_cast hlt.le
      linarith [hsep i hi j hj hlt, mul_nonneg hl.le (sub_nonneg.mpr hij')]
  obtain ⟨hδ, hδ', hprice⟩ := spacing_small_constants (a := a) hl hb.le (lt_of_not_ge hlarge)
  have hsum := separatedBands_bound p q z (increment G) a b l _ ha hb.le hl hδ hδ' hz
    (fun n hn => increment_bounds hU hG (hends hn).1 (hends hn).2) hsep
    (phase_half_strips _ _ _ hz hstep hm)
  rw [Finset.sum_Ico_succ_top hpq]
  exact (norm_add_le _ _).trans ((add_le_add hsum (hz q).le).trans hprice)

end
end LegendreP2.Proofs.G19
