import Row38AB00
import Row38AB01
import Row38AB02
import Row38AB03
import Row38AB04
import Row38AB05
import Row38AB06
import Row38AB07
import Row38AB08
import Row38AB09
import Row38AB10
import Row38AB11
import Row38AB12
import Row38AB13
import Row38AB14
import Row38AB15
import Row38AB16

/-! S7. Row 38: all A-class cells (650). -/
namespace LegendreP2.Proofs.S7.Row38A
open LegendreP2.Proofs.H25

def slots : List ℕ := LegendreP2.Proofs.S7.Row38AB00.slots ++ LegendreP2.Proofs.S7.Row38AB01.slots ++ LegendreP2.Proofs.S7.Row38AB02.slots ++ LegendreP2.Proofs.S7.Row38AB03.slots ++ LegendreP2.Proofs.S7.Row38AB04.slots ++ LegendreP2.Proofs.S7.Row38AB05.slots ++ LegendreP2.Proofs.S7.Row38AB06.slots ++ LegendreP2.Proofs.S7.Row38AB07.slots ++ LegendreP2.Proofs.S7.Row38AB08.slots ++ LegendreP2.Proofs.S7.Row38AB09.slots ++ LegendreP2.Proofs.S7.Row38AB10.slots ++ LegendreP2.Proofs.S7.Row38AB11.slots ++ LegendreP2.Proofs.S7.Row38AB12.slots ++ LegendreP2.Proofs.S7.Row38AB13.slots ++ LegendreP2.Proofs.S7.Row38AB14.slots ++ LegendreP2.Proofs.S7.Row38AB15.slots ++ LegendreP2.Proofs.S7.Row38AB16.slots

theorem paid (j : ℕ) (hj : j ∈ slots) : PaidIndex 37 j := by
  unfold slots at hj
  simp only [List.mem_append, or_assoc] at hj
  rcases hj with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  exacts [LegendreP2.Proofs.S7.Row38AB00.paid j h, LegendreP2.Proofs.S7.Row38AB01.paid j h, LegendreP2.Proofs.S7.Row38AB02.paid j h, LegendreP2.Proofs.S7.Row38AB03.paid j h, LegendreP2.Proofs.S7.Row38AB04.paid j h, LegendreP2.Proofs.S7.Row38AB05.paid j h, LegendreP2.Proofs.S7.Row38AB06.paid j h, LegendreP2.Proofs.S7.Row38AB07.paid j h, LegendreP2.Proofs.S7.Row38AB08.paid j h, LegendreP2.Proofs.S7.Row38AB09.paid j h, LegendreP2.Proofs.S7.Row38AB10.paid j h, LegendreP2.Proofs.S7.Row38AB11.paid j h, LegendreP2.Proofs.S7.Row38AB12.paid j h, LegendreP2.Proofs.S7.Row38AB13.paid j h, LegendreP2.Proofs.S7.Row38AB14.paid j h, LegendreP2.Proofs.S7.Row38AB15.paid j h, LegendreP2.Proofs.S7.Row38AB16.paid j h]

end LegendreP2.Proofs.S7.Row38A
