import LegendreP2.Proofs.G24.WheelPeriod

/-! S9 audit9_square.py, wheel. A two-period cumulative count lets each
phase test use two integer lookups. Checking its one-step recurrence and
the inequalities for a width certifies the corresponding wheel cap. -/

namespace LegendreP2.Proofs.G24
open LegendreP2.Skeleton Finset

def WheelPrefixOK (M : ℕ) (C : ℕ → ℕ) : Prop :=
  ∀ i : Fin (2 * M), C (i.val + 1) = C i + if i.val.Coprime M then 1 else 0

def WheelPrefixRow (M r bound : ℕ) (C : ℕ → ℕ) : Prop :=
  ∀ s : Fin M, C (s.val + r) ≤ C s + bound

theorem wheelPrefix_count (M : ℕ) (C : ℕ → ℕ) (hC : WheelPrefixOK M C)
    (s r : ℕ) (h : s + r ≤ 2 * M) :
    C (s+r) = C s + ((range r).filter fun i => (i+s).Coprime M).card := by
  rw [← Nat.count_eq_card_filter_range]
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep := hC ⟨s+r, by omega⟩
    change C (s+r+1) = C (s+r) + (if (s+r).Coprime M then 1 else 0) at hstep
    rw [Nat.add_succ, hstep, ih (by omega), Nat.count_succ]
    simp only [Nat.add_assoc, Nat.add_comm s r]

theorem wheelCap_le_prefix_row (M r bound : ℕ) (C : ℕ → ℕ)
    (hr : r ≤ M) (hC : WheelPrefixOK M C) (hRow : WheelPrefixRow M r bound C) :
    wheelCap M r ≤ bound := by
  apply Finset.sup_le
  intro j hj
  have hj' := mem_range.mp hj
  have ht := wheelPrefix_count M C hC j r (by omega)
  have hh := hRow ⟨j, hj'⟩
  change C (j + r) ≤ C j + bound at hh
  change ((range r).filter fun i => (i+j).Coprime M).card ≤ bound
  omega

theorem wheelCap_le_prefix (M B : ℕ) (C H : ℕ → ℕ) (hM : 0 < M)
    (hC : WheelPrefixOK M C) (hTable : ∀ r : Fin M, WheelPrefixRow M r (H r) C) :
    wheelCap M B ≤ B / M * M.totient + H (B % M) := by
  apply (wheelCap_period_bound M B hM).trans
  apply Nat.add_le_add_left
  have hr := Nat.mod_lt B hM
  exact wheelCap_le_prefix_row M (B % M) _ C hr.le hC (hTable ⟨_, hr⟩)

end LegendreP2.Proofs.G24
