import Row31AB00
import Row31AB01
import Row31AB02
import Row31AB03
import Row31AB04
import Row31AB05
import Row31AB06
import Row31AB07
import Row31AB08
import Row31AB09
import Row31AB10

/-! S7. Row 31: all A-class cells (416). -/
namespace LegendreP2.Proofs.S7.Row31A
open LegendreP2.Proofs.H25

def slots : List ℕ := LegendreP2.Proofs.S7.Row31AB00.slots ++ LegendreP2.Proofs.S7.Row31AB01.slots ++ LegendreP2.Proofs.S7.Row31AB02.slots ++ LegendreP2.Proofs.S7.Row31AB03.slots ++ LegendreP2.Proofs.S7.Row31AB04.slots ++ LegendreP2.Proofs.S7.Row31AB05.slots ++ LegendreP2.Proofs.S7.Row31AB06.slots ++ LegendreP2.Proofs.S7.Row31AB07.slots ++ LegendreP2.Proofs.S7.Row31AB08.slots ++ LegendreP2.Proofs.S7.Row31AB09.slots ++ LegendreP2.Proofs.S7.Row31AB10.slots

theorem paid (j : ℕ) (hj : j ∈ slots) : PaidIndex 30 j := by
  unfold slots at hj
  simp only [List.mem_append, or_assoc] at hj
  rcases hj with h | h | h | h | h | h | h | h | h | h | h
  exacts [LegendreP2.Proofs.S7.Row31AB00.paid j h, LegendreP2.Proofs.S7.Row31AB01.paid j h, LegendreP2.Proofs.S7.Row31AB02.paid j h, LegendreP2.Proofs.S7.Row31AB03.paid j h, LegendreP2.Proofs.S7.Row31AB04.paid j h, LegendreP2.Proofs.S7.Row31AB05.paid j h, LegendreP2.Proofs.S7.Row31AB06.paid j h, LegendreP2.Proofs.S7.Row31AB07.paid j h, LegendreP2.Proofs.S7.Row31AB08.paid j h, LegendreP2.Proofs.S7.Row31AB09.paid j h, LegendreP2.Proofs.S7.Row31AB10.paid j h]

end LegendreP2.Proofs.S7.Row31A
