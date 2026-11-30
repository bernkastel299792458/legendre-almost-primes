import LegendreP2.Skeleton.Inputs

/-! S2 PRIME §2 and S7 FOURIER_PROOF §4. The Fourier shells are open
on the left and closed on the right. Shift the whole box a sufficiently
small positive distance, keeping the lower logarithmic threshold fixed. -/
namespace LegendreP2.Proofs.G27
open Finset

private theorem primeLT_mem {z : ℝ} {p : ℕ} :
    p ∈ LegendreInputs.primesLT z ↔ p.Prime ∧ (p:ℝ) < z := by
  simp only [LegendreInputs.primesLT,Nat.mem_primesBelow,Nat.lt_ceil,and_comm]

private theorem left_count {U : ℝ} (hu : 0 < U) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ U/2 ≤ (p:ℝ) ∧ (p:ℝ) < U) :
    (P.card:ℝ) ≤ ((LegendreInputs.primesLT U).card:ℝ) -
      (LegendreInputs.primesLT (U/2)).card := by
  have hs : LegendreInputs.primesLT (U/2) ⊆ LegendreInputs.primesLT U := by
    intro p h
    exact primeLT_mem.mpr ⟨(primeLT_mem.mp h).1,(primeLT_mem.mp h).2.trans (by linarith)⟩
  have hsub : P ⊆ LegendreInputs.primesLT U \ LegendreInputs.primesLT (U/2) := by
    intro p h
    obtain ⟨hpr,hl,hr⟩ := hp p h
    exact mem_sdiff.mpr ⟨primeLT_mem.mpr ⟨hpr,hr⟩,
      fun h' => (not_lt_of_ge hl) (primeLT_mem.mp h').2⟩
  have hcard := card_le_card hsub
  rw [card_sdiff_of_subset hs] at hcard
  have hsum : P.card + (LegendreInputs.primesLT (U/2)).card ≤
    (LegendreInputs.primesLT U).card := by have := card_le_card hs; omega
  apply (le_sub_iff_add_le).mpr
  exact_mod_cast hsum

theorem halfBoxClosed (half : LegendreInputs.halfBoxBound) {U b : ℝ}
    (hu : 0 < U) (hb : 23 ≤ b) (hlog : b ≤ Real.log (U/2))
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ U/2 < (p:ℝ) ∧ (p:ℝ) ≤ U) :
    (P.card:ℝ) ≤ U * (1/(2*b) + (42/100)/b^3) := by
  let c : ℝ := 1/(2*b) + (42/100)/b^3
  have hb0 : 0 < b := by linarith
  have hC : 0 < c := by dsimp [c]; positivity
  by_cases hne : P.Nonempty
  · by_contra! h
    change U*c < (P.card:ℝ) at h
    let m := P.min' hne
    have hm := (hp m (P.min'_mem hne)).2.1
    let e := min (2*(m:ℝ)-U) (((P.card:ℝ)-U*c)/(2*c))
    have he : 0 < e := lt_min (by linarith only [hm]) (div_pos (sub_pos.mpr h) (by linarith))
    have Upos : 0 < U+e := add_pos hu he
    have hm' : U+e ≤ 2*m := by have h0 := min_le_left (2*(m:ℝ)-U) (((P.card:ℝ)-U*c)/(2*c)); linarith only [h0]
    have hp' (p : ℕ) (hP : p ∈ P) :
        p.Prime ∧ (U+e)/2 ≤ (p:ℝ) ∧ (p:ℝ) < U+e := by
      have hmin : (m:ℝ) ≤ p := by exact_mod_cast P.min'_le p hP
      obtain ⟨hpr,_,hr⟩ := hp p hP
      exact ⟨hpr, by linarith, by linarith⟩
    have bound := (left_count Upos P hp').trans
      (half (U+e) b hb (hlog.trans (Real.log_le_log (by linarith) (by linarith))) Upos)
    change (P.card:ℝ) ≤ (U+e)*c at bound
    have h2 := (le_div_iff₀ (by linarith : 0 < 2*c)).mp (show e ≤ _ from min_le_right ..)
    linarith only [h,h2,bound]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simpa only [card_empty,Nat.cast_zero] using mul_nonneg hu.le hC.le

end LegendreP2.Proofs.G27
