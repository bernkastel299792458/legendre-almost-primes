import Row29AB00
import Row29AB01
import Row29AB02
import Row29AB03
import Row29AB04
import Row29AB05
import Row29AB06
import Row29AB07
import Row29AB08
import Row29AB09

/-! S7. Row 29: all A-class cells (363). -/
namespace LegendreP2.Proofs.S7.Row29A
open LegendreP2.Proofs.H25

def slots : List ℕ := LegendreP2.Proofs.S7.Row29AB00.slots ++ LegendreP2.Proofs.S7.Row29AB01.slots ++ LegendreP2.Proofs.S7.Row29AB02.slots ++ LegendreP2.Proofs.S7.Row29AB03.slots ++ LegendreP2.Proofs.S7.Row29AB04.slots ++ LegendreP2.Proofs.S7.Row29AB05.slots ++ LegendreP2.Proofs.S7.Row29AB06.slots ++ LegendreP2.Proofs.S7.Row29AB07.slots ++ LegendreP2.Proofs.S7.Row29AB08.slots ++ LegendreP2.Proofs.S7.Row29AB09.slots

theorem paid (j : ℕ) (hj : j ∈ slots) : PaidIndex 28 j := by
  unfold slots at hj
  simp only [List.mem_append, or_assoc] at hj
  rcases hj with h | h | h | h | h | h | h | h | h | h
  exacts [LegendreP2.Proofs.S7.Row29AB00.paid j h, LegendreP2.Proofs.S7.Row29AB01.paid j h, LegendreP2.Proofs.S7.Row29AB02.paid j h, LegendreP2.Proofs.S7.Row29AB03.paid j h, LegendreP2.Proofs.S7.Row29AB04.paid j h, LegendreP2.Proofs.S7.Row29AB05.paid j h, LegendreP2.Proofs.S7.Row29AB06.paid j h, LegendreP2.Proofs.S7.Row29AB07.paid j h, LegendreP2.Proofs.S7.Row29AB08.paid j h, LegendreP2.Proofs.S7.Row29AB09.paid j h]

end LegendreP2.Proofs.S7.Row29A
