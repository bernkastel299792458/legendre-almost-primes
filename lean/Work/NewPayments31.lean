import RevisedRow31
import NewK4Row31
open LegendreP2.Skeleton LegendreP2.Proofs.G25
namespace RevisedRow31.Hard
set_option maxRecDepth 150000
set_option maxHeartbeats 0

def slots : List ℕ := [0, 1, 2, 3, 4, 8, 9, 10, 11]

theorem at0 : Repriced.WindowPrice 30 RevisedRow31.heights 0 := by
  intro n hn hc
  apply Repriced.monoPrice 30 0 (337504353935356110613/100000000000000000000) _ (by decide +kernel) n hn hc
  exact ReadOnlyReview.Row31.paidCell0 n hn hc

theorem at1 : Repriced.WindowPrice 30 RevisedRow31.heights 1 := by
  intro n hn hc
  apply Repriced.monoPrice 30 1 (67155529817600704629/20000000000000000000) _ (by decide +kernel) n hn hc
  exact ReadOnlyReview.Row31.paidCell1 n hn hc

theorem at2 : Repriced.WindowPrice 30 RevisedRow31.heights 2 := by
  intro n hn hc
  apply Repriced.monoPrice 30 2 (83567680905080424397/25000000000000000000) _ (by decide +kernel) n hn hc
  exact ReadOnlyReview.Row31.paidCell2 n hn hc

theorem at3 : Repriced.WindowPrice 30 RevisedRow31.heights 3 := by
  intro n hn hc
  apply Repriced.monoPrice 30 3 (332569399965845879219/100000000000000000000) _ (by decide +kernel) n hn hc
  exact ReadOnlyReview.Row31.paidCell3 n hn hc

theorem at4 : Repriced.WindowPrice 30 RevisedRow31.heights 4 := by
  intro n hn hc
  apply Repriced.monoPrice 30 4 (165542257596610259023/50000000000000000000) _ (by decide +kernel) n hn hc
  exact ReadOnlyReview.Row31.paidCell4 n hn hc

theorem at8 : Repriced.WindowPrice 30 RevisedRow31.heights 8 := by
  intro n hn hc
  apply Repriced.monoPrice 30 8 (162760344959360934771/50000000000000000000) _ (by decide +kernel) n hn hc
  exact ReadOnlyReview.Row31.paidCell8 n hn hc

theorem at9 : Repriced.WindowPrice 30 RevisedRow31.heights 9 := by
  intro n hn hc
  apply Repriced.monoPrice 30 9 (324849817707232295111/100000000000000000000) _ (by decide +kernel) n hn hc
  exact ReadOnlyReview.Row31.paidCell9 n hn hc

theorem at10 : Repriced.WindowPrice 30 RevisedRow31.heights 10 := by
  intro n hn hc
  apply Repriced.monoPrice 30 10 (323319152827963804283/100000000000000000000) _ (by decide +kernel) n hn hc
  exact ReadOnlyReview.Row31.paidCell10 n hn hc

theorem at11 : Repriced.WindowPrice 30 RevisedRow31.heights 11 := by
  intro n hn hc
  apply Repriced.monoPrice 30 11 (12871025657651614879/4000000000000000000) _ (by decide +kernel) n hn hc
  exact ReadOnlyReview.Row31.paidCell11 n hn hc

theorem paid (j : ℕ) (hj : j ∈ slots) : Repriced.WindowPrice 30 RevisedRow31.heights j := by
  simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact at0
  · exact at1
  · exact at2
  · exact at3
  · exact at4
  · exact at8
  · exact at9
  · exact at10
  · exact at11

#print axioms paid
end RevisedRow31.Hard
