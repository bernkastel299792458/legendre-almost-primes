import PairRow30
import PairRow30Extra
import RevisedRow30
namespace S9Pairs.Row30
open LegendreP2.Skeleton LegendreP2.Proofs.H25 LegendreP2.Proofs.G25
set_option maxRecDepth 150000
set_option maxHeartbeats 0
set_option Elab.async false
def slots : List ℕ := [270, 271, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 288]
theorem paid (j : ℕ) (hj : j ∈ slots) : PaidIndex 29 j := by
  simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [paid270, paid271, paid274, paid275, paid276, paid277, paid278, paid279, paid280, paid281, paid282, paid283, paid284, paid288]
theorem paidRevised (j : ℕ) (hj : j ∈ slots) : Repriced.WindowPrice 29 RevisedRow30.heights j := by
  apply Repriced.oldPrice _ _ _ _ _ (paid j hj)
  · simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
#print axioms paid
#print axioms paidRevised
end S9Pairs.Row30
