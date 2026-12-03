import RevisedRow29
import NewK4Row29
open LegendreP2.Skeleton LegendreP2.Proofs.G25
namespace RevisedRow29.Hard
set_option maxRecDepth 150000
set_option maxHeartbeats 0

def slots : List ℕ := [0, 1, 2, 3, 8, 9, 10, 11, 16, 17, 24]

theorem at0 : Repriced.WindowPrice 28 RevisedRow29.heights 0 := by
  intro n hn hc
  apply Repriced.monoPrice 28 0 (6678645754465677139/2000000000000000000) _ (by decide +kernel) n hn hc
  exact ReadOnlyReview.Row29.paidCell0 n hn hc

theorem at1 : Repriced.WindowPrice 28 RevisedRow29.heights 1 := by
  intro n hn hc
  apply Repriced.monoPrice 28 1 (33234203135907983247/10000000000000000000) _ (by decide +kernel) n hn hc
  exact ReadOnlyReview.Row29.paidCell1 n hn hc

theorem at2 : Repriced.WindowPrice 28 RevisedRow29.heights 2 := by
  intro n hn hc
  apply Repriced.monoPrice 28 2 (330658761656464692743/100000000000000000000) _ (by decide +kernel) n hn hc
  exact ReadOnlyReview.Row29.paidCell2 n hn hc

theorem at3 : Repriced.WindowPrice 28 RevisedRow29.heights 3 := by
  intro n hn hc
  apply Repriced.monoPrice 28 3 (329193303328659246413/100000000000000000000) _ (by decide +kernel) n hn hc
  exact ReadOnlyReview.Row29.paidCell3 n hn hc

theorem at8 : Repriced.WindowPrice 28 RevisedRow29.heights 8 := by
  intro n hn hc
  apply Repriced.monoPrice 28 8 (80497191789300551669/25000000000000000000) _ (by decide +kernel) n hn hc
  exact ReadOnlyReview.Row29.paidCell8 n hn hc

theorem at9 : Repriced.WindowPrice 28 RevisedRow29.heights 9 := by
  intro n hn hc
  apply Repriced.monoPrice 28 9 (3212359807363029581/1000000000000000000) _ (by decide +kernel) n hn hc
  exact ReadOnlyReview.Row29.paidCell9 n hn hc

theorem at10 : Repriced.WindowPrice 28 RevisedRow29.heights 10 := by
  intro n hn hc
  apply Repriced.monoPrice 28 10 (319735659662350634061/100000000000000000000) _ (by decide +kernel) n hn hc
  exact ReadOnlyReview.Row29.paidCell10 n hn hc

theorem at11 : Repriced.WindowPrice 28 RevisedRow29.heights 11 := by
  intro n hn hc
  apply Repriced.monoPrice 28 11 (63649282989090076759/20000000000000000000) _ (by decide +kernel) n hn hc
  exact ReadOnlyReview.Row29.paidCell11 n hn hc

theorem at16 : Repriced.WindowPrice 28 RevisedRow29.heights 16 := by
  intro n hn hc
  apply Repriced.monoPrice 28 16 (310957574577805044147/100000000000000000000) _ (by decide +kernel) n hn hc
  exact ReadOnlyReview.Row29.paidCell16 n hn hc

theorem at17 : Repriced.WindowPrice 28 RevisedRow29.heights 17 := by
  intro n hn hc
  apply Repriced.monoPrice 28 17 (309529487516859741957/100000000000000000000) _ (by decide +kernel) n hn hc
  exact ReadOnlyReview.Row29.paidCell17 n hn hc

theorem at24 : Repriced.WindowPrice 28 RevisedRow29.heights 24 := by
  intro n hn hc
  apply Repriced.monoPrice 28 24 (4693125571239151473/1562500000000000000) _ (by decide +kernel) n hn hc
  exact ReadOnlyReview.Row29.paidCell24 n hn hc

theorem paid (j : ℕ) (hj : j ∈ slots) : Repriced.WindowPrice 28 RevisedRow29.heights j := by
  simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact at0
  · exact at1
  · exact at2
  · exact at3
  · exact at8
  · exact at9
  · exact at10
  · exact at11
  · exact at16
  · exact at17
  · exact at24

#print axioms paid
end RevisedRow29.Hard
