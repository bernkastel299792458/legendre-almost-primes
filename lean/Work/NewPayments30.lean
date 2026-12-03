import RevisedRow30
import NewK4Row30
open LegendreP2.Skeleton LegendreP2.Proofs.G25
namespace RevisedRow30.Hard
set_option maxRecDepth 150000
set_option maxHeartbeats 0

def slots : List ℕ := [0, 1, 2, 3, 4, 8, 9, 10, 11, 16, 17, 18, 24, 25]

theorem at0 : Repriced.WindowPrice 29 RevisedRow30.heights 0 := by
  intro n hn hc
  apply Repriced.monoPrice 29 0 (335803028462311345233/100000000000000000000) _ (by decide +kernel) n hn hc
  exact ReadOnlyReview.Row30.paidCell0 n hn hc

theorem at1 : Repriced.WindowPrice 29 RevisedRow30.heights 1 := by
  intro n hn hc
  apply Repriced.monoPrice 29 1 (6686622597274659437/2000000000000000000) _ (by decide +kernel) n hn hc
  exact ReadOnlyReview.Row30.paidCell1 n hn hc

theorem at2 : Repriced.WindowPrice 29 RevisedRow30.heights 2 := by
  intro n hn hc
  apply Repriced.monoPrice 29 2 (33273435114947642537/10000000000000000000) _ (by decide +kernel) n hn hc
  exact ReadOnlyReview.Row30.paidCell2 n hn hc

theorem at3 : Repriced.WindowPrice 29 RevisedRow30.heights 3 := by
  intro n hn hc
  apply Repriced.monoPrice 29 3 (66229722362340849437/20000000000000000000) _ (by decide +kernel) n hn hc
  exact ReadOnlyReview.Row30.paidCell3 n hn hc

theorem at4 : Repriced.WindowPrice 29 RevisedRow30.heights 4 := by
  intro n hn hc
  apply Repriced.monoPrice 29 4 (5149612419017896579/1562500000000000000) _ (by decide +kernel) n hn hc
  exact ReadOnlyReview.Row30.paidCell4 n hn hc

theorem at8 : Repriced.WindowPrice 29 RevisedRow30.heights 8 := by
  intro n hn hc
  apply Repriced.monoPrice 29 8 (324156659711889647249/100000000000000000000) _ (by decide +kernel) n hn hc
  exact ReadOnlyReview.Row30.paidCell8 n hn hc

theorem at9 : Repriced.WindowPrice 29 RevisedRow30.heights 9 := by
  intro n hn hc
  apply Repriced.monoPrice 29 9 (12935756944592849619/4000000000000000000) _ (by decide +kernel) n hn hc
  exact ReadOnlyReview.Row30.paidCell9 n hn hc

theorem at10 : Repriced.WindowPrice 29 RevisedRow30.heights 10 := by
  intro n hn hc
  apply Repriced.monoPrice 29 10 (20109316444026936399/6250000000000000000) _ (by decide +kernel) n hn hc
  exact ReadOnlyReview.Row30.paidCell10 n hn hc

theorem at11 : Repriced.WindowPrice 29 RevisedRow30.heights 11 := by
  intro n hn hc
  apply Repriced.monoPrice 29 11 (320369792894935251297/100000000000000000000) _ (by decide +kernel) n hn hc
  exact ReadOnlyReview.Row30.paidCell11 n hn hc

theorem at16 : Repriced.WindowPrice 29 RevisedRow30.heights 16 := by
  intro n hn hc
  apply Repriced.monoPrice 29 16 (78248476964102603757/25000000000000000000) _ (by decide +kernel) n hn hc
  exact ReadOnlyReview.Row30.paidCell16 n hn hc

theorem at17 : Repriced.WindowPrice 29 RevisedRow30.heights 17 := by
  intro n hn hc
  apply Repriced.monoPrice 29 17 (311462728362286161851/100000000000000000000) _ (by decide +kernel) n hn hc
  exact ReadOnlyReview.Row30.paidCell17 n hn hc

theorem at18 : Repriced.WindowPrice 29 RevisedRow30.heights 18 := by
  intro n hn hc
  apply Repriced.monoPrice 29 18 (38764449022801886863/12500000000000000000) _ (by decide +kernel) n hn hc
  exact ReadOnlyReview.Row30.paidCell18 n hn hc

theorem at24 : Repriced.WindowPrice 29 RevisedRow30.heights 24 := by
  intro n hn hc
  apply Repriced.monoPrice 29 24 (1209156846210838203/400000000000000000) _ (by decide +kernel) n hn hc
  exact ReadOnlyReview.Row30.paidCell24 n hn hc

theorem at25 : Repriced.WindowPrice 29 RevisedRow30.heights 25 := by
  intro n hn hc
  apply Repriced.monoPrice 29 25 (150858002785911776679/50000000000000000000) _ (by decide +kernel) n hn hc
  exact ReadOnlyReview.Row30.paidCell25 n hn hc

theorem paid (j : ℕ) (hj : j ∈ slots) : Repriced.WindowPrice 29 RevisedRow30.heights j := by
  simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact at0
  · exact at1
  · exact at2
  · exact at3
  · exact at4
  · exact at8
  · exact at9
  · exact at10
  · exact at11
  · exact at16
  · exact at17
  · exact at18
  · exact at24
  · exact at25

#print axioms paid
end RevisedRow30.Hard
