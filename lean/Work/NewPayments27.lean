import RevisedRow27
import NewK4Row27
open LegendreP2.Skeleton LegendreP2.Proofs.G25
namespace RevisedRow27.Hard
set_option maxRecDepth 150000
set_option maxHeartbeats 0

def slots : List ℕ := [0]

theorem at0 : Repriced.WindowPrice 26 RevisedRow27.heights 0 := by
  intro n hn hc
  apply Repriced.monoPrice 26 0 (150440342785266354167/50000000000000000000) _ (by decide +kernel) n hn hc
  exact ReadOnlyReview.Row27.paidCell0 n hn hc

theorem paid (j : ℕ) (hj : j ∈ slots) : Repriced.WindowPrice 26 RevisedRow27.heights j := by
  simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl
  · exact at0

#print axioms paid
end RevisedRow27.Hard
