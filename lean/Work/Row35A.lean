import Row35AB00
import Row35AB01
import Row35AB02
import Row35AB03
import Row35AB04
import Row35AB05
import Row35AB06
import Row35AB07
import Row35AB08
import Row35AB09
import Row35AB10
import Row35AB11
import Row35AB12
import Row35AB13
import Row35AB14
import Row35AB15

/-! S7. Row 35: all A-class cells (636). -/
namespace LegendreP2.Proofs.S7.Row35A
open LegendreP2.Proofs.H25

def slots : List ℕ := LegendreP2.Proofs.S7.Row35AB00.slots ++ LegendreP2.Proofs.S7.Row35AB01.slots ++ LegendreP2.Proofs.S7.Row35AB02.slots ++ LegendreP2.Proofs.S7.Row35AB03.slots ++ LegendreP2.Proofs.S7.Row35AB04.slots ++ LegendreP2.Proofs.S7.Row35AB05.slots ++ LegendreP2.Proofs.S7.Row35AB06.slots ++ LegendreP2.Proofs.S7.Row35AB07.slots ++ LegendreP2.Proofs.S7.Row35AB08.slots ++ LegendreP2.Proofs.S7.Row35AB09.slots ++ LegendreP2.Proofs.S7.Row35AB10.slots ++ LegendreP2.Proofs.S7.Row35AB11.slots ++ LegendreP2.Proofs.S7.Row35AB12.slots ++ LegendreP2.Proofs.S7.Row35AB13.slots ++ LegendreP2.Proofs.S7.Row35AB14.slots ++ LegendreP2.Proofs.S7.Row35AB15.slots

theorem paid (j : ℕ) (hj : j ∈ slots) : PaidIndex 34 j := by
  unfold slots at hj
  simp only [List.mem_append, or_assoc] at hj
  rcases hj with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  exacts [LegendreP2.Proofs.S7.Row35AB00.paid j h, LegendreP2.Proofs.S7.Row35AB01.paid j h, LegendreP2.Proofs.S7.Row35AB02.paid j h, LegendreP2.Proofs.S7.Row35AB03.paid j h, LegendreP2.Proofs.S7.Row35AB04.paid j h, LegendreP2.Proofs.S7.Row35AB05.paid j h, LegendreP2.Proofs.S7.Row35AB06.paid j h, LegendreP2.Proofs.S7.Row35AB07.paid j h, LegendreP2.Proofs.S7.Row35AB08.paid j h, LegendreP2.Proofs.S7.Row35AB09.paid j h, LegendreP2.Proofs.S7.Row35AB10.paid j h, LegendreP2.Proofs.S7.Row35AB11.paid j h, LegendreP2.Proofs.S7.Row35AB12.paid j h, LegendreP2.Proofs.S7.Row35AB13.paid j h, LegendreP2.Proofs.S7.Row35AB14.paid j h, LegendreP2.Proofs.S7.Row35AB15.paid j h]

end LegendreP2.Proofs.S7.Row35A
