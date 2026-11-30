import LegendreP2.Skeleton.Numeric

/-! Blueprint C2 (L0b): soundness of either bit in a primality certificate. -/

namespace LegendreP2.Proofs.G02
open LegendreP2.Skeleton

theorem primeBitOK_sound (n d : ℕ) (b : Bool) (h : primeBitOK n b d = true) :
    n.Prime ↔ b = true := by
  cases b with
  | true => simpa [primeBitOK] using h
  | false =>
    simp only [primeBitOK, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
    simp only [Bool.false_eq_true, iff_false]
    intro hp
    rcases h with hlt | ⟨hd, hdn, hdvd⟩
    · exact (Nat.not_lt_of_ge hp.two_le) hlt
    · rcases hp.eq_one_or_self_of_dvd d hdvd with h | h <;> omega

end LegendreP2.Proofs.G02
