import RevisedRow28
import NewK4Row28
open LegendreP2.Skeleton LegendreP2.Proofs.G25
namespace RevisedRow28.Hard
set_option maxRecDepth 150000
set_option maxHeartbeats 0

def slots : List ℕ := [0, 1, 3]

theorem at0 : Repriced.WindowPrice 27 RevisedRow28.heights 0 := by
  intro n hn hc
  apply Repriced.monoPrice 27 0 (156526452858457713523/50000000000000000000) _ (by decide +kernel) n hn hc
  exact ReadOnlyReview.Row28.paidCell0 n hn hc

theorem at1 : Repriced.WindowPrice 27 RevisedRow28.heights 1 := by
  intro n hn hc
  apply Repriced.monoPrice 27 1 (77871551747014153641/25000000000000000000) _ (by decide +kernel) n hn hc
  exact ReadOnlyReview.Row28.paidCell1 n hn hc

theorem at3 : Repriced.WindowPrice 27 RevisedRow28.heights 3 := by
  intro n hn hc
  apply Repriced.monoPrice 27 3 (61727606082470490889/20000000000000000000) _ (by decide +kernel) n hn hc
  exact ReadOnlyReview.Row28.paidCell3 n hn hc

theorem paid (j : ℕ) (hj : j ∈ slots) : Repriced.WindowPrice 27 RevisedRow28.heights j := by
  simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl
  · exact at0
  · exact at1
  · exact at3

#print axioms paid
end RevisedRow28.Hard
