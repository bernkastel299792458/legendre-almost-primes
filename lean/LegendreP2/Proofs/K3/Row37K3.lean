import LegendreP2.Proofs.K3.Row37K3B00
import LegendreP2.Proofs.K3.Row37K3B01
import LegendreP2.Proofs.K3.Row37K3B02
import LegendreP2.Proofs.K3.Row37K3B03
import LegendreP2.Proofs.K2.Row37Phase

/-! K3.  Row 37: union of the K3 batches (152 frozen cells) and K2's Row37Phase slots. -/
namespace LegendreP2.Proofs.K3.Row37K3
open LegendreP2.Proofs.H25

def slots : List ℕ := Row37K3B00.slots ++ Row37K3B01.slots ++ Row37K3B02.slots ++ Row37K3B03.slots

theorem paid (j : ℕ) (hj : j ∈ slots) : PaidIndex 36 j := by
  unfold slots at hj
  simp only [List.mem_append] at hj
  rcases hj with ((h | h) | h) | h
  exacts [Row37K3B00.paid j h, Row37K3B01.paid j h, Row37K3B02.paid j h, Row37K3B03.paid j h]

def allSlots : List ℕ := LegendreP2.Proofs.K2.Row37Phase.slots ++ slots

theorem paid_all (j : ℕ) (hj : j ∈ allSlots) : PaidIndex 36 j := by
  unfold allSlots at hj
  rcases List.mem_append.mp hj with h | h
  · exact LegendreP2.Proofs.K2.Row37Phase.paid j h
  · exact paid j h

theorem count : slots.length = 152 := by decide +kernel

theorem count_all : allSlots.length = 538 := by decide +kernel

theorem nodup_all : allSlots.Nodup := by decide +kernel

#print axioms paid_all
end LegendreP2.Proofs.K3.Row37K3
