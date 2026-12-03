import Row32AB00
import Row32AB01
import Row32AB02
import Row32AB03
import Row32AB04
import Row32AB05
import Row32AB06
import Row32AB07
import Row32AB08
import Row32AB09
import Row32AB10
import Row32AB11
import Row32AB12
import Row32AB13
import Row32AB14

/-! S7. Row 32: all A-class cells (588). -/
namespace LegendreP2.Proofs.S7.Row32A
open LegendreP2.Proofs.H25

def slots : List ℕ := LegendreP2.Proofs.S7.Row32AB00.slots ++ LegendreP2.Proofs.S7.Row32AB01.slots ++ LegendreP2.Proofs.S7.Row32AB02.slots ++ LegendreP2.Proofs.S7.Row32AB03.slots ++ LegendreP2.Proofs.S7.Row32AB04.slots ++ LegendreP2.Proofs.S7.Row32AB05.slots ++ LegendreP2.Proofs.S7.Row32AB06.slots ++ LegendreP2.Proofs.S7.Row32AB07.slots ++ LegendreP2.Proofs.S7.Row32AB08.slots ++ LegendreP2.Proofs.S7.Row32AB09.slots ++ LegendreP2.Proofs.S7.Row32AB10.slots ++ LegendreP2.Proofs.S7.Row32AB11.slots ++ LegendreP2.Proofs.S7.Row32AB12.slots ++ LegendreP2.Proofs.S7.Row32AB13.slots ++ LegendreP2.Proofs.S7.Row32AB14.slots

theorem paid (j : ℕ) (hj : j ∈ slots) : PaidIndex 31 j := by
  unfold slots at hj
  simp only [List.mem_append, or_assoc] at hj
  rcases hj with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  exacts [LegendreP2.Proofs.S7.Row32AB00.paid j h, LegendreP2.Proofs.S7.Row32AB01.paid j h, LegendreP2.Proofs.S7.Row32AB02.paid j h, LegendreP2.Proofs.S7.Row32AB03.paid j h, LegendreP2.Proofs.S7.Row32AB04.paid j h, LegendreP2.Proofs.S7.Row32AB05.paid j h, LegendreP2.Proofs.S7.Row32AB06.paid j h, LegendreP2.Proofs.S7.Row32AB07.paid j h, LegendreP2.Proofs.S7.Row32AB08.paid j h, LegendreP2.Proofs.S7.Row32AB09.paid j h, LegendreP2.Proofs.S7.Row32AB10.paid j h, LegendreP2.Proofs.S7.Row32AB11.paid j h, LegendreP2.Proofs.S7.Row32AB12.paid j h, LegendreP2.Proofs.S7.Row32AB13.paid j h, LegendreP2.Proofs.S7.Row32AB14.paid j h]

end LegendreP2.Proofs.S7.Row32A
