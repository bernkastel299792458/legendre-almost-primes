import Row33AB00
import Row33AB01
import Row33AB02
import Row33AB03
import Row33AB04
import Row33AB05
import Row33AB06
import Row33AB07
import Row33AB08
import Row33AB09
import Row33AB10
import Row33AB11
import Row33AB12
import Row33AB13
import Row33AB14
import Row33AB15

/-! S7. Row 33: all A-class cells (610). -/
namespace LegendreP2.Proofs.S7.Row33A
open LegendreP2.Proofs.H25

def slots : List ℕ := LegendreP2.Proofs.S7.Row33AB00.slots ++ LegendreP2.Proofs.S7.Row33AB01.slots ++ LegendreP2.Proofs.S7.Row33AB02.slots ++ LegendreP2.Proofs.S7.Row33AB03.slots ++ LegendreP2.Proofs.S7.Row33AB04.slots ++ LegendreP2.Proofs.S7.Row33AB05.slots ++ LegendreP2.Proofs.S7.Row33AB06.slots ++ LegendreP2.Proofs.S7.Row33AB07.slots ++ LegendreP2.Proofs.S7.Row33AB08.slots ++ LegendreP2.Proofs.S7.Row33AB09.slots ++ LegendreP2.Proofs.S7.Row33AB10.slots ++ LegendreP2.Proofs.S7.Row33AB11.slots ++ LegendreP2.Proofs.S7.Row33AB12.slots ++ LegendreP2.Proofs.S7.Row33AB13.slots ++ LegendreP2.Proofs.S7.Row33AB14.slots ++ LegendreP2.Proofs.S7.Row33AB15.slots

theorem paid (j : ℕ) (hj : j ∈ slots) : PaidIndex 32 j := by
  unfold slots at hj
  simp only [List.mem_append, or_assoc] at hj
  rcases hj with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  exacts [LegendreP2.Proofs.S7.Row33AB00.paid j h, LegendreP2.Proofs.S7.Row33AB01.paid j h, LegendreP2.Proofs.S7.Row33AB02.paid j h, LegendreP2.Proofs.S7.Row33AB03.paid j h, LegendreP2.Proofs.S7.Row33AB04.paid j h, LegendreP2.Proofs.S7.Row33AB05.paid j h, LegendreP2.Proofs.S7.Row33AB06.paid j h, LegendreP2.Proofs.S7.Row33AB07.paid j h, LegendreP2.Proofs.S7.Row33AB08.paid j h, LegendreP2.Proofs.S7.Row33AB09.paid j h, LegendreP2.Proofs.S7.Row33AB10.paid j h, LegendreP2.Proofs.S7.Row33AB11.paid j h, LegendreP2.Proofs.S7.Row33AB12.paid j h, LegendreP2.Proofs.S7.Row33AB13.paid j h, LegendreP2.Proofs.S7.Row33AB14.paid j h, LegendreP2.Proofs.S7.Row33AB15.paid j h]

end LegendreP2.Proofs.S7.Row33A
