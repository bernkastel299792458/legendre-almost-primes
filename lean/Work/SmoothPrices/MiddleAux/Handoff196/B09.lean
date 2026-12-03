import Wheel.OrderedTail
import Wheel.Shared.P73U2
import Wheel.Shared.P109U2
import Wheel.Shared.P97U2
import Wheel.Shared.P67U2
import Window194
import SmoothPrices.MiddleAux.Handoff196.B01
import RowWheel
import Wheel.DirectGrid

-- SmoothPrices.MiddleAux.R196.Tails
section
namespace ClosedCusp.Aux196WheelTails
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
open Window194Plan196To197
theorem admiss : row.Admissible := by decide +kernel
theorem degree : row.DegreeOK := Window194.degree 196 197 (by decide +kernel)
private def ordered1021 : List ℕ := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021]
private def primeSegment1021_0 : List ℕ := [23, 29, 31, 37, 41, 43, 47, 53]
private theorem primeSegment1021_0_checked : primeSegment1021_0.all (fun q=>decide (q.Prime ∧ 19<q ∧ q≤1021))=true := by decide +kernel
private def primeSegment1021_1 : List ℕ := [59, 61, 67, 71, 73, 79, 83, 89]
private theorem primeSegment1021_1_checked : primeSegment1021_1.all (fun q=>decide (q.Prime ∧ 19<q ∧ q≤1021))=true := by decide +kernel
private def primeSegment1021_2 : List ℕ := [97, 101, 103, 107, 109, 113, 127, 131]
private theorem primeSegment1021_2_checked : primeSegment1021_2.all (fun q=>decide (q.Prime ∧ 19<q ∧ q≤1021))=true := by decide +kernel
private def primeSegment1021_3 : List ℕ := [137, 139, 149, 151, 157, 163, 167, 173]
private theorem primeSegment1021_3_checked : primeSegment1021_3.all (fun q=>decide (q.Prime ∧ 19<q ∧ q≤1021))=true := by decide +kernel
private def primeSegment1021_4 : List ℕ := [179, 181, 191, 193, 197, 199, 211, 223]
private theorem primeSegment1021_4_checked : primeSegment1021_4.all (fun q=>decide (q.Prime ∧ 19<q ∧ q≤1021))=true := by decide +kernel
private def primeSegment1021_5 : List ℕ := [227, 229, 233, 239, 241, 251, 257, 263]
private theorem primeSegment1021_5_checked : primeSegment1021_5.all (fun q=>decide (q.Prime ∧ 19<q ∧ q≤1021))=true := by decide +kernel
private def primeSegment1021_6 : List ℕ := [269, 271, 277, 281, 283, 293, 307, 311]
private theorem primeSegment1021_6_checked : primeSegment1021_6.all (fun q=>decide (q.Prime ∧ 19<q ∧ q≤1021))=true := by decide +kernel
private def primeSegment1021_7 : List ℕ := [313, 317, 331, 337, 347, 349, 353, 359]
private theorem primeSegment1021_7_checked : primeSegment1021_7.all (fun q=>decide (q.Prime ∧ 19<q ∧ q≤1021))=true := by decide +kernel
private def primeSegment1021_8 : List ℕ := [367, 373, 379, 383, 389, 397, 401, 409]
private theorem primeSegment1021_8_checked : primeSegment1021_8.all (fun q=>decide (q.Prime ∧ 19<q ∧ q≤1021))=true := by decide +kernel
private def primeSegment1021_9 : List ℕ := [419, 421, 431, 433, 439, 443, 449, 457]
private theorem primeSegment1021_9_checked : primeSegment1021_9.all (fun q=>decide (q.Prime ∧ 19<q ∧ q≤1021))=true := by decide +kernel
private def primeSegment1021_10 : List ℕ := [461, 463, 467, 479, 487, 491, 499, 503]
private theorem primeSegment1021_10_checked : primeSegment1021_10.all (fun q=>decide (q.Prime ∧ 19<q ∧ q≤1021))=true := by decide +kernel
private def primeSegment1021_11 : List ℕ := [509, 521, 523, 541, 547, 557, 563, 569]
private theorem primeSegment1021_11_checked : primeSegment1021_11.all (fun q=>decide (q.Prime ∧ 19<q ∧ q≤1021))=true := by decide +kernel
private def primeSegment1021_12 : List ℕ := [571, 577, 587, 593, 599, 601, 607, 613]
private theorem primeSegment1021_12_checked : primeSegment1021_12.all (fun q=>decide (q.Prime ∧ 19<q ∧ q≤1021))=true := by decide +kernel
private def primeSegment1021_13 : List ℕ := [617, 619, 631, 641, 643, 647, 653, 659]
private theorem primeSegment1021_13_checked : primeSegment1021_13.all (fun q=>decide (q.Prime ∧ 19<q ∧ q≤1021))=true := by decide +kernel
private def primeSegment1021_14 : List ℕ := [661, 673, 677, 683, 691, 701, 709, 719]
private theorem primeSegment1021_14_checked : primeSegment1021_14.all (fun q=>decide (q.Prime ∧ 19<q ∧ q≤1021))=true := by decide +kernel
private def primeSegment1021_15 : List ℕ := [727, 733, 739, 743, 751, 757, 761, 769]
private theorem primeSegment1021_15_checked : primeSegment1021_15.all (fun q=>decide (q.Prime ∧ 19<q ∧ q≤1021))=true := by decide +kernel
private def primeSegment1021_16 : List ℕ := [773, 787, 797, 809, 811, 821, 823, 827]
private theorem primeSegment1021_16_checked : primeSegment1021_16.all (fun q=>decide (q.Prime ∧ 19<q ∧ q≤1021))=true := by decide +kernel
private def primeSegment1021_17 : List ℕ := [829, 839, 853, 857, 859, 863, 877, 881]
private theorem primeSegment1021_17_checked : primeSegment1021_17.all (fun q=>decide (q.Prime ∧ 19<q ∧ q≤1021))=true := by decide +kernel
private def primeSegment1021_18 : List ℕ := [883, 887, 907, 911, 919, 929, 937, 941]
private theorem primeSegment1021_18_checked : primeSegment1021_18.all (fun q=>decide (q.Prime ∧ 19<q ∧ q≤1021))=true := by decide +kernel
private def primeSegment1021_19 : List ℕ := [947, 953, 967, 971, 977, 983, 991, 997]
private theorem primeSegment1021_19_checked : primeSegment1021_19.all (fun q=>decide (q.Prime ∧ 19<q ∧ q≤1021))=true := by decide +kernel
private def primeSegment1021_20 : List ℕ := [1009, 1013, 1019, 1021]
private theorem primeSegment1021_20_checked : primeSegment1021_20.all (fun q=>decide (q.Prime ∧ 19<q ∧ q≤1021))=true := by decide +kernel
private theorem ordered1021_segments : ordered1021 = primeSegment1021_0 ++ primeSegment1021_1 ++ primeSegment1021_2 ++ primeSegment1021_3 ++ primeSegment1021_4 ++ primeSegment1021_5 ++ primeSegment1021_6 ++ primeSegment1021_7 ++ primeSegment1021_8 ++ primeSegment1021_9 ++ primeSegment1021_10 ++ primeSegment1021_11 ++ primeSegment1021_12 ++ primeSegment1021_13 ++ primeSegment1021_14 ++ primeSegment1021_15 ++ primeSegment1021_16 ++ primeSegment1021_17 ++ primeSegment1021_18 ++ primeSegment1021_19 ++ primeSegment1021_20 := rfl
private theorem ok1021 : ordered1021.all (fun q=>decide (q.Prime ∧ 19<q ∧ q≤1021))=true := by
  rw [ordered1021_segments]
  simp only [List.all_append, primeSegment1021_0_checked, primeSegment1021_1_checked, primeSegment1021_2_checked, primeSegment1021_3_checked, primeSegment1021_4_checked, primeSegment1021_5_checked, primeSegment1021_6_checked, primeSegment1021_7_checked, primeSegment1021_8_checked, primeSegment1021_9_checked, primeSegment1021_10_checked, primeSegment1021_11_checked, primeSegment1021_12_checked, primeSegment1021_13_checked, primeSegment1021_14_checked, primeSegment1021_15_checked, primeSegment1021_16_checked, primeSegment1021_17_checked, primeSegment1021_18_checked, primeSegment1021_19_checked, primeSegment1021_20_checked, Bool.true_and]
private theorem member1021 (q : ℕ) (h : q∈ordered1021) : q.Prime ∧ 19<q ∧ q≤1021 :=
  of_decide_eq_true (List.all_eq_true.mp ok1021 q h)
def p1021 : PrimeTail :=
  OrderedTail.build ordered1021 1021 (by decide) (fun q h=>(member1021 q h).1)
    (List.isChain_iff_pairwise.mp (by decide +kernel)) (fun q h=>(member1021 q h).2.1) (fun q h=>(member1021 q h).2.2)
end ClosedCusp.Aux196WheelTails
end
