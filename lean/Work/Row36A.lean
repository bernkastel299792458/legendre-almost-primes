import Row36AB00
import Row36AB01
import Row36AB02
import Row36AB03
import Row36AB04
import Row36AB05
import Row36AB06
import Row36AB07
import Row36AB08
import Row36AB09
import Row36AB10
import Row36AB11
import Row36AB12
import Row36AB13
import Row36AB14
import Row36AB15
import Row36AB16

/-! S7. Row 36: all A-class cells (644). -/
namespace LegendreP2.Proofs.S7.Row36A
open LegendreP2.Proofs.H25

def slots : List ℕ := LegendreP2.Proofs.S7.Row36AB00.slots ++ LegendreP2.Proofs.S7.Row36AB01.slots ++ LegendreP2.Proofs.S7.Row36AB02.slots ++ LegendreP2.Proofs.S7.Row36AB03.slots ++ LegendreP2.Proofs.S7.Row36AB04.slots ++ LegendreP2.Proofs.S7.Row36AB05.slots ++ LegendreP2.Proofs.S7.Row36AB06.slots ++ LegendreP2.Proofs.S7.Row36AB07.slots ++ LegendreP2.Proofs.S7.Row36AB08.slots ++ LegendreP2.Proofs.S7.Row36AB09.slots ++ LegendreP2.Proofs.S7.Row36AB10.slots ++ LegendreP2.Proofs.S7.Row36AB11.slots ++ LegendreP2.Proofs.S7.Row36AB12.slots ++ LegendreP2.Proofs.S7.Row36AB13.slots ++ LegendreP2.Proofs.S7.Row36AB14.slots ++ LegendreP2.Proofs.S7.Row36AB15.slots ++ LegendreP2.Proofs.S7.Row36AB16.slots

theorem paid (j : ℕ) (hj : j ∈ slots) : PaidIndex 35 j := by
  unfold slots at hj
  simp only [List.mem_append, or_assoc] at hj
  rcases hj with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  exacts [LegendreP2.Proofs.S7.Row36AB00.paid j h, LegendreP2.Proofs.S7.Row36AB01.paid j h, LegendreP2.Proofs.S7.Row36AB02.paid j h, LegendreP2.Proofs.S7.Row36AB03.paid j h, LegendreP2.Proofs.S7.Row36AB04.paid j h, LegendreP2.Proofs.S7.Row36AB05.paid j h, LegendreP2.Proofs.S7.Row36AB06.paid j h, LegendreP2.Proofs.S7.Row36AB07.paid j h, LegendreP2.Proofs.S7.Row36AB08.paid j h, LegendreP2.Proofs.S7.Row36AB09.paid j h, LegendreP2.Proofs.S7.Row36AB10.paid j h, LegendreP2.Proofs.S7.Row36AB11.paid j h, LegendreP2.Proofs.S7.Row36AB12.paid j h, LegendreP2.Proofs.S7.Row36AB13.paid j h, LegendreP2.Proofs.S7.Row36AB14.paid j h, LegendreP2.Proofs.S7.Row36AB15.paid j h, LegendreP2.Proofs.S7.Row36AB16.paid j h]

end LegendreP2.Proofs.S7.Row36A
