import Wheel.OrderedTail
import Wheel.Shared.P73U2
import Wheel.Shared.P109U2
import Wheel.Shared.P97U2
import Wheel.Shared.P67U2
import Window194
import SmoothPrices.MiddleAux.Handoff197.B01
import RowWheel
import Wheel.DirectGrid

-- SmoothPrices.MiddleAux.R197.Tails
section
namespace ClosedCusp.Aux197WheelTails
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
open Window194Plan197To198
theorem admiss : row.Admissible := by decide +kernel
theorem degree : row.DegreeOK := Window194.degree 197 198 (by decide +kernel)
private def ordered1051 : List ℕ := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051]
private def primeSegment1051_0 : List ℕ := [23, 29, 31, 37, 41, 43, 47, 53]
private theorem primeSegment1051_0_checked : primeSegment1051_0.all (fun q=>decide (q.Prime ∧ 19<q ∧ q≤1051))=true := by decide +kernel
private def primeSegment1051_1 : List ℕ := [59, 61, 67, 71, 73, 79, 83, 89]
private theorem primeSegment1051_1_checked : primeSegment1051_1.all (fun q=>decide (q.Prime ∧ 19<q ∧ q≤1051))=true := by decide +kernel
private def primeSegment1051_2 : List ℕ := [97, 101, 103, 107, 109, 113, 127, 131]
private theorem primeSegment1051_2_checked : primeSegment1051_2.all (fun q=>decide (q.Prime ∧ 19<q ∧ q≤1051))=true := by decide +kernel
private def primeSegment1051_3 : List ℕ := [137, 139, 149, 151, 157, 163, 167, 173]
private theorem primeSegment1051_3_checked : primeSegment1051_3.all (fun q=>decide (q.Prime ∧ 19<q ∧ q≤1051))=true := by decide +kernel
private def primeSegment1051_4 : List ℕ := [179, 181, 191, 193, 197, 199, 211, 223]
private theorem primeSegment1051_4_checked : primeSegment1051_4.all (fun q=>decide (q.Prime ∧ 19<q ∧ q≤1051))=true := by decide +kernel
private def primeSegment1051_5 : List ℕ := [227, 229, 233, 239, 241, 251, 257, 263]
private theorem primeSegment1051_5_checked : primeSegment1051_5.all (fun q=>decide (q.Prime ∧ 19<q ∧ q≤1051))=true := by decide +kernel
private def primeSegment1051_6 : List ℕ := [269, 271, 277, 281, 283, 293, 307, 311]
private theorem primeSegment1051_6_checked : primeSegment1051_6.all (fun q=>decide (q.Prime ∧ 19<q ∧ q≤1051))=true := by decide +kernel
private def primeSegment1051_7 : List ℕ := [313, 317, 331, 337, 347, 349, 353, 359]
private theorem primeSegment1051_7_checked : primeSegment1051_7.all (fun q=>decide (q.Prime ∧ 19<q ∧ q≤1051))=true := by decide +kernel
private def primeSegment1051_8 : List ℕ := [367, 373, 379, 383, 389, 397, 401, 409]
private theorem primeSegment1051_8_checked : primeSegment1051_8.all (fun q=>decide (q.Prime ∧ 19<q ∧ q≤1051))=true := by decide +kernel
private def primeSegment1051_9 : List ℕ := [419, 421, 431, 433, 439, 443, 449, 457]
private theorem primeSegment1051_9_checked : primeSegment1051_9.all (fun q=>decide (q.Prime ∧ 19<q ∧ q≤1051))=true := by decide +kernel
private def primeSegment1051_10 : List ℕ := [461, 463, 467, 479, 487, 491, 499, 503]
private theorem primeSegment1051_10_checked : primeSegment1051_10.all (fun q=>decide (q.Prime ∧ 19<q ∧ q≤1051))=true := by decide +kernel
private def primeSegment1051_11 : List ℕ := [509, 521, 523, 541, 547, 557, 563, 569]
private theorem primeSegment1051_11_checked : primeSegment1051_11.all (fun q=>decide (q.Prime ∧ 19<q ∧ q≤1051))=true := by decide +kernel
private def primeSegment1051_12 : List ℕ := [571, 577, 587, 593, 599, 601, 607, 613]
private theorem primeSegment1051_12_checked : primeSegment1051_12.all (fun q=>decide (q.Prime ∧ 19<q ∧ q≤1051))=true := by decide +kernel
private def primeSegment1051_13 : List ℕ := [617, 619, 631, 641, 643, 647, 653, 659]
private theorem primeSegment1051_13_checked : primeSegment1051_13.all (fun q=>decide (q.Prime ∧ 19<q ∧ q≤1051))=true := by decide +kernel
private def primeSegment1051_14 : List ℕ := [661, 673, 677, 683, 691, 701, 709, 719]
private theorem primeSegment1051_14_checked : primeSegment1051_14.all (fun q=>decide (q.Prime ∧ 19<q ∧ q≤1051))=true := by decide +kernel
private def primeSegment1051_15 : List ℕ := [727, 733, 739, 743, 751, 757, 761, 769]
private theorem primeSegment1051_15_checked : primeSegment1051_15.all (fun q=>decide (q.Prime ∧ 19<q ∧ q≤1051))=true := by decide +kernel
private def primeSegment1051_16 : List ℕ := [773, 787, 797, 809, 811, 821, 823, 827]
private theorem primeSegment1051_16_checked : primeSegment1051_16.all (fun q=>decide (q.Prime ∧ 19<q ∧ q≤1051))=true := by decide +kernel
private def primeSegment1051_17 : List ℕ := [829, 839, 853, 857, 859, 863, 877, 881]
private theorem primeSegment1051_17_checked : primeSegment1051_17.all (fun q=>decide (q.Prime ∧ 19<q ∧ q≤1051))=true := by decide +kernel
private def primeSegment1051_18 : List ℕ := [883, 887, 907, 911, 919, 929, 937, 941]
private theorem primeSegment1051_18_checked : primeSegment1051_18.all (fun q=>decide (q.Prime ∧ 19<q ∧ q≤1051))=true := by decide +kernel
private def primeSegment1051_19 : List ℕ := [947, 953, 967, 971, 977, 983, 991, 997]
private theorem primeSegment1051_19_checked : primeSegment1051_19.all (fun q=>decide (q.Prime ∧ 19<q ∧ q≤1051))=true := by decide +kernel
private def primeSegment1051_20 : List ℕ := [1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049]
private theorem primeSegment1051_20_checked : primeSegment1051_20.all (fun q=>decide (q.Prime ∧ 19<q ∧ q≤1051))=true := by decide +kernel
private def primeSegment1051_21 : List ℕ := [1051]
private theorem primeSegment1051_21_checked : primeSegment1051_21.all (fun q=>decide (q.Prime ∧ 19<q ∧ q≤1051))=true := by decide +kernel
private theorem ordered1051_segments : ordered1051 = primeSegment1051_0 ++ primeSegment1051_1 ++ primeSegment1051_2 ++ primeSegment1051_3 ++ primeSegment1051_4 ++ primeSegment1051_5 ++ primeSegment1051_6 ++ primeSegment1051_7 ++ primeSegment1051_8 ++ primeSegment1051_9 ++ primeSegment1051_10 ++ primeSegment1051_11 ++ primeSegment1051_12 ++ primeSegment1051_13 ++ primeSegment1051_14 ++ primeSegment1051_15 ++ primeSegment1051_16 ++ primeSegment1051_17 ++ primeSegment1051_18 ++ primeSegment1051_19 ++ primeSegment1051_20 ++ primeSegment1051_21 := rfl
private theorem ok1051 : ordered1051.all (fun q=>decide (q.Prime ∧ 19<q ∧ q≤1051))=true := by
  rw [ordered1051_segments]
  simp only [List.all_append, primeSegment1051_0_checked, primeSegment1051_1_checked, primeSegment1051_2_checked, primeSegment1051_3_checked, primeSegment1051_4_checked, primeSegment1051_5_checked, primeSegment1051_6_checked, primeSegment1051_7_checked, primeSegment1051_8_checked, primeSegment1051_9_checked, primeSegment1051_10_checked, primeSegment1051_11_checked, primeSegment1051_12_checked, primeSegment1051_13_checked, primeSegment1051_14_checked, primeSegment1051_15_checked, primeSegment1051_16_checked, primeSegment1051_17_checked, primeSegment1051_18_checked, primeSegment1051_19_checked, primeSegment1051_20_checked, primeSegment1051_21_checked, Bool.true_and]
private theorem member1051 (q : ℕ) (h : q∈ordered1051) : q.Prime ∧ 19<q ∧ q≤1051 :=
  of_decide_eq_true (List.all_eq_true.mp ok1051 q h)
def p1051 : PrimeTail :=
  OrderedTail.build ordered1051 1051 (by decide) (fun q h=>(member1051 q h).1)
    (List.isChain_iff_pairwise.mp (by decide +kernel)) (fun q h=>(member1051 q h).2.1) (fun q h=>(member1051 q h).2.2)
end ClosedCusp.Aux197WheelTails
end
