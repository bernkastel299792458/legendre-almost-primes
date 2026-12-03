import LegendreP2.Proofs.K4.Row37K4B00
import LegendreP2.Proofs.K4.Row37K4B01
import LegendreP2.Proofs.K4.Row37K4B02
import LegendreP2.Proofs.K3.Row37K3

/-! K4.  Row 37: union of the K4 batches (115 frozen cells) and K3's Row37K3.allSlots (K2+K3). -/
namespace LegendreP2.Proofs.K4.Row37K4
open LegendreP2.Proofs.H25

def slots : List ℕ := Row37K4B00.slots ++ Row37K4B01.slots ++ Row37K4B02.slots

theorem paid (j : ℕ) (hj : j ∈ slots) : PaidIndex 36 j := by
  unfold slots at hj
  simp only [List.mem_append] at hj
  rcases hj with (h | h) | h
  exacts [Row37K4B00.paid j h, Row37K4B01.paid j h, Row37K4B02.paid j h]

def allSlots : List ℕ := LegendreP2.Proofs.K3.Row37K3.allSlots ++ slots

theorem paid_all (j : ℕ) (hj : j ∈ allSlots) : PaidIndex 36 j := by
  unfold allSlots at hj
  rcases List.mem_append.mp hj with h | h
  · exact LegendreP2.Proofs.K3.Row37K3.paid_all j h
  · exact paid j h

theorem count : slots.length = 115 := by decide +kernel

theorem count_all : allSlots.length = 653 := by decide +kernel

theorem slots_sorted : LegendreP2.Proofs.K3.PrimeCheck.sortedFrom 0 slots = true := by decide +kernel

/-- j differs from every entry of l (Nat.beq, cheap in the kernel). -/
def notIn (l : List ℕ) (j : ℕ) : Bool := l.all fun x => !Nat.beq x j

theorem disj_check : slots.all (notIn LegendreP2.Proofs.K3.Row37K3.allSlots) = true := by decide +kernel

/-- Nodup without the quadratic decide: K3 nodup, K4 slots strictly increasing, disjointness by Nat.beq. -/
theorem nodup_all : allSlots.Nodup := by
  unfold allSlots
  refine List.nodup_append.mpr ⟨LegendreP2.Proofs.K3.Row37K3.nodup_all, ?_, ?_⟩
  · exact (LegendreP2.Proofs.K3.PrimeCheck.sortedFrom_spec 0 slots slots_sorted).2.imp Nat.ne_of_lt
  · intro a ha b hb hab
    subst hab
    have h2 := List.all_eq_true.mp (List.all_eq_true.mp disj_check a hb) a ha
    simp at h2

#print axioms paid_all
end LegendreP2.Proofs.K4.Row37K4
