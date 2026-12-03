import Row27AB00
import Row27AB01
import Row27AB02
import Row27AB03
import Row27AB04
import Row27AB05
import Row27AB06
import Row27AB07

/-! S7. Row 27: all A-class cells (304). -/
namespace LegendreP2.Proofs.S7.Row27A
open LegendreP2.Proofs.H25

def slots : List ℕ := LegendreP2.Proofs.S7.Row27AB00.slots ++ LegendreP2.Proofs.S7.Row27AB01.slots ++ LegendreP2.Proofs.S7.Row27AB02.slots ++ LegendreP2.Proofs.S7.Row27AB03.slots ++ LegendreP2.Proofs.S7.Row27AB04.slots ++ LegendreP2.Proofs.S7.Row27AB05.slots ++ LegendreP2.Proofs.S7.Row27AB06.slots ++ LegendreP2.Proofs.S7.Row27AB07.slots

theorem paid (j : ℕ) (hj : j ∈ slots) : PaidIndex 26 j := by
  unfold slots at hj
  simp only [List.mem_append, or_assoc] at hj
  rcases hj with h | h | h | h | h | h | h | h
  exacts [LegendreP2.Proofs.S7.Row27AB00.paid j h, LegendreP2.Proofs.S7.Row27AB01.paid j h, LegendreP2.Proofs.S7.Row27AB02.paid j h, LegendreP2.Proofs.S7.Row27AB03.paid j h, LegendreP2.Proofs.S7.Row27AB04.paid j h, LegendreP2.Proofs.S7.Row27AB05.paid j h, LegendreP2.Proofs.S7.Row27AB06.paid j h, LegendreP2.Proofs.S7.Row27AB07.paid j h]

end LegendreP2.Proofs.S7.Row27A
