import Row24AB00
import Row24AB01
import Row24AB02
import Row24AB03
import Row24AB04
import Row24AB05

/-! S7. Row 24: all A-class cells (206). -/
namespace LegendreP2.Proofs.S7.Row24A
open LegendreP2.Proofs.H25

def slots : List ℕ := LegendreP2.Proofs.S7.Row24AB00.slots ++ LegendreP2.Proofs.S7.Row24AB01.slots ++ LegendreP2.Proofs.S7.Row24AB02.slots ++ LegendreP2.Proofs.S7.Row24AB03.slots ++ LegendreP2.Proofs.S7.Row24AB04.slots ++ LegendreP2.Proofs.S7.Row24AB05.slots

theorem paid (j : ℕ) (hj : j ∈ slots) : PaidIndex 23 j := by
  unfold slots at hj
  simp only [List.mem_append, or_assoc] at hj
  rcases hj with h | h | h | h | h | h
  exacts [LegendreP2.Proofs.S7.Row24AB00.paid j h, LegendreP2.Proofs.S7.Row24AB01.paid j h, LegendreP2.Proofs.S7.Row24AB02.paid j h, LegendreP2.Proofs.S7.Row24AB03.paid j h, LegendreP2.Proofs.S7.Row24AB04.paid j h, LegendreP2.Proofs.S7.Row24AB05.paid j h]

end LegendreP2.Proofs.S7.Row24A
