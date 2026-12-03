import LegendreP2.Proofs.H28.TotientData

namespace LegendreP2.Proofs.H28
open Finset

def totientRange (f : ℕ → TotientRow) (s a : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => totientRange f s a k && decide (totientRowOK f s (a+k))

theorem totientRange_sound (f : ℕ → TotientRow) (s a k : ℕ)
    (ok : totientRange f s a k=true) (i : ℕ) (lt : i<k) :
    totientRowOK f s (a+i) := by
  induction k with
  | zero => omega
  | succ k ih =>
    obtain ⟨h,h'⟩ := Bool.and_eq_true_iff.mp ok
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with hlt|rfl
    · exact ih h hlt
    · exact of_decide_eq_true h'

def totientSegment (f : ℕ → TotientRow) (t a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => totientSegment f t a k +
      (if (f (a+k)).present=true ∧ t.Coprime (a+k) then (f (a+k)).weight else 0)

theorem totientPrefix_append (f : ℕ → TotientRow) (t a k : ℕ) :
    totientPrefixCap f t (a+k) = totientPrefixCap f t a + totientSegment f t a k := by
  induction k with
  | zero => simp [totientSegment]
  | succ k ih =>
    simp only [Nat.add_succ,totientSegment]
    unfold totientPrefixCap at ih ⊢
    simp only [sum_filter] at ih ⊢
    rw [sum_range_succ,ih,Nat.add_assoc]

theorem totientPrefix_step (f : ℕ → TotientRow) (t a k u v : ℕ)
    (prev : totientPrefixCap f t a ≤ u) (localSum : totientSegment f t a k ≤ v) :
    totientPrefixCap f t (a+k) ≤ u+v := by
  rw [totientPrefix_append]
  exact Nat.add_le_add prev localSum

end LegendreP2.Proofs.H28
