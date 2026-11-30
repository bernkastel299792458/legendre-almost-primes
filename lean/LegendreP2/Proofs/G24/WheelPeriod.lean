import LegendreP2.Proofs.G24.WheelCap
import Mathlib.Data.Nat.Totient

/-! S9 PROOF §6, finite wheel prices. Freeze a quotient width by
monotonicity and reduce its count to whole periods and one remainder. -/

namespace LegendreP2.Proofs.G24
open LegendreP2.Skeleton Finset

theorem wheelCap_mono (M : ℕ) : Monotone (wheelCap M) := by
  intro A B hab
  apply Finset.sup_le
  intro j hj
  apply le_sup_of_le (f := fun s => ((range B).filter fun i => (i+s).Coprime M).card) hj
  exact card_le_card (filter_subset_filter _ (range_mono hab))

private theorem card_shifted (M s B : ℕ) :
    ((range B).filter fun i => (i+s).Coprime M).card =
      ((Ico s (s+B)).filter M.Coprime).card := by
  apply card_nbij' (· + s) (· - s)
  · intro i hi
    obtain ⟨hi, hc⟩ := mem_filter.mp hi
    have := mem_range.mp hi
    change i + s ∈ _
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hc.symm⟩
  · intro i hi
    obtain ⟨hi, hc⟩ := mem_filter.mp hi
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hi
    change i - s ∈ _
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), by rwa [Nat.sub_add_cancel hlo,
      Nat.coprime_comm]⟩
  · intro i _
    exact Nat.add_sub_cancel _ _
  · intro i hi
    exact Nat.sub_add_cancel (mem_Ico.mp (mem_filter.mp hi).1).1

private theorem card_periods (M s R q : ℕ) :
    ((Ico s (s+R+M*q)).filter M.Coprime).card ≤
      ((Ico s (s+R)).filter M.Coprime).card + q * M.totient := by
  induction q with
  | zero => simp
  | succ q ih =>
    let e := s + R + M*q
    have he : s ≤ e := by dsimp [e]; omega
    rw [Nat.mul_succ, ← Nat.add_assoc]
    change ((Ico s (e+M)).filter M.Coprime).card ≤ _
    rw [← Ico_union_Ico_eq_Ico he (Nat.le_add_right e M), filter_union]
    refine (card_union_le _ _).trans ?_
    rw [Nat.filter_coprime_Ico_eq_totient, Nat.succ_mul]
    simpa only [e, Nat.add_assoc] using Nat.add_le_add_right ih M.totient

theorem wheelCap_period_bound (M B : ℕ) (hM : 0 < M) :
    wheelCap M B ≤ (B / M) * M.totient + wheelCap M (B % M) := by
  apply Finset.sup_le
  intro s _
  rw [card_shifted]
  have h := card_periods M s (B % M) (B / M)
  rw [Nat.add_assoc, Nat.mod_add_div, ← card_shifted M s (B % M)] at h
  calc
    _ ≤ _ := h
    _ ≤ (B / M) * M.totient + wheelCap M (B % M) := by
      rw [Nat.add_comm ((B/M) * M.totient)]
      apply Nat.add_le_add_right
      exact LegendreP2.Proofs.G24.wheelCap_sound M (B%M) s hM

end LegendreP2.Proofs.G24
