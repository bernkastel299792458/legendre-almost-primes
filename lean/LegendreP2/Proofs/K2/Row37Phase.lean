import LegendreP2.Proofs.K2.Row37PhaseB00
import LegendreP2.Proofs.K2.Row37PhaseB01
import LegendreP2.Proofs.K2.Row37PhaseB02
import LegendreP2.Proofs.K2.Row37PhaseB03
import LegendreP2.Proofs.K2.Row37PhaseB04
import LegendreP2.Proofs.K2.Row37PhaseB05
import LegendreP2.Proofs.K2.Row37PhaseB06

/-! S9 §5, L9. Row 37: union of the phase-tariff square batches (386 frozen cells). -/
namespace LegendreP2.Proofs.K2.Row37Phase
open LegendreP2.Proofs.H25

def slots : List ℕ := Row37PhaseB00.slots ++ Row37PhaseB01.slots ++ Row37PhaseB02.slots ++ Row37PhaseB03.slots ++ Row37PhaseB04.slots ++ Row37PhaseB05.slots ++ Row37PhaseB06.slots

theorem paid (j : ℕ) (hj : j ∈ slots) : PaidIndex 36 j := by
  unfold slots at hj
  simp only [List.mem_append] at hj
  rcases hj with (((((h | h) | h) | h) | h) | h) | h
  exacts [Row37PhaseB00.paid j h, Row37PhaseB01.paid j h, Row37PhaseB02.paid j h, Row37PhaseB03.paid j h, Row37PhaseB04.paid j h, Row37PhaseB05.paid j h, Row37PhaseB06.paid j h]

theorem count : slots.length = 386 := by decide +kernel

#print axioms paid
end LegendreP2.Proofs.K2.Row37Phase
