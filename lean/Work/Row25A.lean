import Row25AB00
import Row25AB01
import Row25AB02
import Row25AB03
import Row25AB04
import Row25AB05
import Row25AB06

/-! S7. Row 25: all A-class cells (246). -/
namespace LegendreP2.Proofs.S7.Row25A
open LegendreP2.Proofs.H25

def slots : List ℕ := LegendreP2.Proofs.S7.Row25AB00.slots ++ LegendreP2.Proofs.S7.Row25AB01.slots ++ LegendreP2.Proofs.S7.Row25AB02.slots ++ LegendreP2.Proofs.S7.Row25AB03.slots ++ LegendreP2.Proofs.S7.Row25AB04.slots ++ LegendreP2.Proofs.S7.Row25AB05.slots ++ LegendreP2.Proofs.S7.Row25AB06.slots

theorem paid (j : ℕ) (hj : j ∈ slots) : PaidIndex 24 j := by
  unfold slots at hj
  simp only [List.mem_append, or_assoc] at hj
  rcases hj with h | h | h | h | h | h | h
  exacts [LegendreP2.Proofs.S7.Row25AB00.paid j h, LegendreP2.Proofs.S7.Row25AB01.paid j h, LegendreP2.Proofs.S7.Row25AB02.paid j h, LegendreP2.Proofs.S7.Row25AB03.paid j h, LegendreP2.Proofs.S7.Row25AB04.paid j h, LegendreP2.Proofs.S7.Row25AB05.paid j h, LegendreP2.Proofs.S7.Row25AB06.paid j h]

end LegendreP2.Proofs.S7.Row25A
