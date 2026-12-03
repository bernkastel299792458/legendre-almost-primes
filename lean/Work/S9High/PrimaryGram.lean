import S9High.GlobalAbel
import LegendreP2.Proofs.K3.GramK3

namespace LegendreP2.Proofs.S8PrimaryGram
open LegendreP2.Skeleton LegendreP2.Interval

/-- Cutting only divisors beyond the support radius incurs zero loss. -/
def check (R P : ℕ) (lower upper cut floor : ℚ) : Bool :=
  decide ((P=R ∧ floor ≤ lower + K3.GramK3.bonus3 R) ∨
    (7 ≤ cut ∧ cut ≤ upper ∧ (expPoint 16 cut).hi ≤ (P:ℚ) ∧
      floor ≤ lower + K3.GramK3.bonus3 R - S9AbelGram.loss P cut upper))

theorem sound (pe : LegendreInputs.PrimeEstimates) {R P : ℕ} {lower upper cut floor : ℚ}
    (cp : 1<P) (cr : P≤R) (lo : (lower:ℝ) ≤ Real.log R) (hi : Real.log R ≤ (upper:ℝ))
    (ok : check R P lower upper cut floor=true) :
    (floor:ℝ) ≤ gram (gramSupport (R:ℝ) P) := by
  have base : ((lower+K3.GramK3.bonus3 R:ℚ):ℝ) ≤ gram (gramSupport (R:ℝ) R) := by
    rw [Rat.cast_add]
    exact (add_le_add lo le_rfl).trans (K3.GramK3.gramBound3 R (cp.le.trans cr))
  rcases of_decide_eq_true ok with ⟨rfl,limit⟩ | ⟨a,ab,left,limit⟩
  · exact (Rat.cast_le.mpr limit).trans base
  · exact (Rat.cast_le.mpr limit).trans (S9AbelGram.globalCertified pe R P cut upper _ cp cr a ab left hi base)

#print axioms sound
end LegendreP2.Proofs.S8PrimaryGram
