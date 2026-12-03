import Row30A
import RevisedRow30

set_option maxRecDepth 150000
set_option maxHeartbeats 0
set_option Elab.async false
namespace S9A.Row30
open LegendreP2.Skeleton LegendreP2.Proofs.G25

/-- Each reduced A-slot's proven bound equals its budget in the complete revised row. -/
theorem revisedHeights :
    entries.all (fun v => decide (RevisedRow30.heights[v.1]! = v.2)) = true := by
  decide +kernel

def slots : List ℕ := entries.map Prod.fst

theorem paidRevised (j : ℕ) (hj : j ∈ slots) :
    Repriced.WindowPrice 29 RevisedRow30.heights j := by
  obtain ⟨⟨k,h⟩,hm,heq⟩ := List.mem_map.mp hj
  change k = j at heq
  subst k
  have hh : RevisedRow30.heights[j]! = h :=
    of_decide_eq_true (List.all_eq_true.mp revisedHeights (j,h) hm)
  intro n hn hL
  change singletonPaid (frozenRow 29).band n (ReadOnlyReview.atHeight 29 j RevisedRow30.heights[j]!)
  rw [hh]
  exact paid j h hm n hn hL

#print axioms paidRevised
end S9A.Row30

