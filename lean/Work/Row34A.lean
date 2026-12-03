import Row34AB00
import Row34AB01
import Row34AB02
import Row34AB03
import Row34AB04
import Row34AB05
import Row34AB06
import Row34AB07
import Row34AB08
import Row34AB09
import Row34AB10
import Row34AB11
import Row34AB12
import Row34AB13
import Row34AB14
import Row34AB15

/-! S7. Row 34: all A-class cells (613). -/
namespace LegendreP2.Proofs.S7.Row34A
open LegendreP2.Proofs.H25

def slots : List ℕ := LegendreP2.Proofs.S7.Row34AB00.slots ++ LegendreP2.Proofs.S7.Row34AB01.slots ++ LegendreP2.Proofs.S7.Row34AB02.slots ++ LegendreP2.Proofs.S7.Row34AB03.slots ++ LegendreP2.Proofs.S7.Row34AB04.slots ++ LegendreP2.Proofs.S7.Row34AB05.slots ++ LegendreP2.Proofs.S7.Row34AB06.slots ++ LegendreP2.Proofs.S7.Row34AB07.slots ++ LegendreP2.Proofs.S7.Row34AB08.slots ++ LegendreP2.Proofs.S7.Row34AB09.slots ++ LegendreP2.Proofs.S7.Row34AB10.slots ++ LegendreP2.Proofs.S7.Row34AB11.slots ++ LegendreP2.Proofs.S7.Row34AB12.slots ++ LegendreP2.Proofs.S7.Row34AB13.slots ++ LegendreP2.Proofs.S7.Row34AB14.slots ++ LegendreP2.Proofs.S7.Row34AB15.slots

theorem paid (j : ℕ) (hj : j ∈ slots) : PaidIndex 33 j := by
  unfold slots at hj
  simp only [List.mem_append, or_assoc] at hj
  rcases hj with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  exacts [LegendreP2.Proofs.S7.Row34AB00.paid j h, LegendreP2.Proofs.S7.Row34AB01.paid j h, LegendreP2.Proofs.S7.Row34AB02.paid j h, LegendreP2.Proofs.S7.Row34AB03.paid j h, LegendreP2.Proofs.S7.Row34AB04.paid j h, LegendreP2.Proofs.S7.Row34AB05.paid j h, LegendreP2.Proofs.S7.Row34AB06.paid j h, LegendreP2.Proofs.S7.Row34AB07.paid j h, LegendreP2.Proofs.S7.Row34AB08.paid j h, LegendreP2.Proofs.S7.Row34AB09.paid j h, LegendreP2.Proofs.S7.Row34AB10.paid j h, LegendreP2.Proofs.S7.Row34AB11.paid j h, LegendreP2.Proofs.S7.Row34AB12.paid j h, LegendreP2.Proofs.S7.Row34AB13.paid j h, LegendreP2.Proofs.S7.Row34AB14.paid j h, LegendreP2.Proofs.S7.Row34AB15.paid j h]

end LegendreP2.Proofs.S7.Row34A
