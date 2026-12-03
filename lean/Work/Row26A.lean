import Row26AB00
import Row26AB01
import Row26AB02
import Row26AB03
import Row26AB04
import Row26AB05
import Row26AB06
import Row26AB07

/-! S7. Row 26: all A-class cells (284). -/
namespace LegendreP2.Proofs.S7.Row26A
open LegendreP2.Proofs.H25

def slots : List ℕ := LegendreP2.Proofs.S7.Row26AB00.slots ++ LegendreP2.Proofs.S7.Row26AB01.slots ++ LegendreP2.Proofs.S7.Row26AB02.slots ++ LegendreP2.Proofs.S7.Row26AB03.slots ++ LegendreP2.Proofs.S7.Row26AB04.slots ++ LegendreP2.Proofs.S7.Row26AB05.slots ++ LegendreP2.Proofs.S7.Row26AB06.slots ++ LegendreP2.Proofs.S7.Row26AB07.slots

theorem paid (j : ℕ) (hj : j ∈ slots) : PaidIndex 25 j := by
  unfold slots at hj
  simp only [List.mem_append, or_assoc] at hj
  rcases hj with h | h | h | h | h | h | h | h
  exacts [LegendreP2.Proofs.S7.Row26AB00.paid j h, LegendreP2.Proofs.S7.Row26AB01.paid j h, LegendreP2.Proofs.S7.Row26AB02.paid j h, LegendreP2.Proofs.S7.Row26AB03.paid j h, LegendreP2.Proofs.S7.Row26AB04.paid j h, LegendreP2.Proofs.S7.Row26AB05.paid j h, LegendreP2.Proofs.S7.Row26AB06.paid j h, LegendreP2.Proofs.S7.Row26AB07.paid j h]

end LegendreP2.Proofs.S7.Row26A
