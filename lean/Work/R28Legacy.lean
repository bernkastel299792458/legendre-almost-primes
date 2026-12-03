import R28Budget
import PairExtended
import Wheel27
namespace ClearedRow28
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open Row28Sharper (heights)
set_option maxRecDepth 150000
set_option maxHeartbeats 0
set_option Elab.async false
def q1slots : List ℕ := [599,600,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,619,620,621,622,623,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,639,640,641,642,643,644,645,646,647,648,649,650,651,652,653,654,655,656,657,658,659,660,661,662,663,664,665,666,667,668,669,670,671,672,673,674,675,676,677,678,679,680,681,682,683,685,848,849,850,851,852,853,854,855,856,857,858,859,860,861,862,863,864,865,866,867,868,869,870,871,872,873,874,875,876,877,878,879,880,881,882,883,884,885,886,887,888,889,890,891,892,893,894,895,896,897,898,899,900,901,902,903,904,905,906,907,908,909,910,911,912,913,914,915,916,917,921,922,923,924,925,926,929,930,931,932,933,934,935,936,937,938,939,940,941,942,943,944,945,946,947,948,949,950,951]
theorem q1eq : q1slots.toFinset = Final.s9PaidIndices 27 := by decide +kernel
theorem q1paid (j : ℕ) (h : j ∈ q1slots) : H25.PaidIndex 27 j :=
  Final.s9Paid 27 j (by rw [←q1eq]; exact List.mem_toFinset.mpr h)
def weak (j : ℕ) : Bool := decide (j < (packedRow 27).codes.length ∧
  (rowStep 27 ((packedRow 27).codes[j]!)).height ≤ heights[j]!)
theorem liftOld (j : ℕ) (paid : H25.PaidIndex 27 j) (ok : weak j = true) :
    Repriced.WindowPrice 27 heights j := by
  obtain ⟨bound,hh⟩ := of_decide_eq_true ok
  exact Repriced.oldPrice _ _ _ bound hh paid
#print axioms q1paid
end ClearedRow28
