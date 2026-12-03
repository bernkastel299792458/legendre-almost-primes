import Row28AB00
import Row28AB01
import Row28AB02
import Row28AB03
import Row28AB04
import Row28AB05
import Row28AB06
import Row28AB07
import Row28AB08

/-! S7. Row 28: all A-class cells (339). -/
namespace LegendreP2.Proofs.S7.Row28A
open LegendreP2.Proofs.H25

def slots : List ℕ := LegendreP2.Proofs.S7.Row28AB00.slots ++ LegendreP2.Proofs.S7.Row28AB01.slots ++ LegendreP2.Proofs.S7.Row28AB02.slots ++ LegendreP2.Proofs.S7.Row28AB03.slots ++ LegendreP2.Proofs.S7.Row28AB04.slots ++ LegendreP2.Proofs.S7.Row28AB05.slots ++ LegendreP2.Proofs.S7.Row28AB06.slots ++ LegendreP2.Proofs.S7.Row28AB07.slots ++ LegendreP2.Proofs.S7.Row28AB08.slots

theorem paid (j : ℕ) (hj : j ∈ slots) : PaidIndex 27 j := by
  unfold slots at hj
  simp only [List.mem_append, or_assoc] at hj
  rcases hj with h | h | h | h | h | h | h | h | h
  exacts [LegendreP2.Proofs.S7.Row28AB00.paid j h, LegendreP2.Proofs.S7.Row28AB01.paid j h, LegendreP2.Proofs.S7.Row28AB02.paid j h, LegendreP2.Proofs.S7.Row28AB03.paid j h, LegendreP2.Proofs.S7.Row28AB04.paid j h, LegendreP2.Proofs.S7.Row28AB05.paid j h, LegendreP2.Proofs.S7.Row28AB06.paid j h, LegendreP2.Proofs.S7.Row28AB07.paid j h, LegendreP2.Proofs.S7.Row28AB08.paid j h]

end LegendreP2.Proofs.S7.Row28A
