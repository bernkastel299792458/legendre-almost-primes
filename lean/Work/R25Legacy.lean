import Row25Sharper
import Linear25
import Wheel24
namespace ClearedRow25
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open Row25Sharper (heights)
set_option maxRecDepth 150000
set_option maxHeartbeats 0
set_option Elab.async false
def q1slots : List ℕ := [515,516,517,519,520,521,522,523,524,525,526,527,528,529,530,531,532,533,534,535,536,537,538,539,540,541,542,543,544,545,546,547,548,549,550,551,552,553,554,555,556,557,558,559,560,561,562,563,564,565,566,567,568,569,570,571,572,573,574,575,576,577,578,579,580,581,582,583,584,585,586,587,588,589,590,591,592,593,594,595,596,597,598,599,600,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,812,813,814,815,816,817,818,819,820,821,822,823,824,825,826,827,828,829,830,831,832,833,834,835,836,837,838,839,840,841,842,843,844,845,846,847,848,849,850,851,852,853,854,855,856,857,858,859,860,861,862,863,864,865,866,867,868,869,870,871,872,873,874,875,876,877,878,879,880,881,882,883,884,885,886,887,888,889,890,891,892,893,900,901,902,903,904,905,909,910,911,912,913,914,915,916,917,918,919,920,921,922,923,924,925,926,927,928,929,930,931,932,933,934,935,936]
theorem q1eq : q1slots.toFinset = Final.s9PaidIndices 24 := by decide +kernel
theorem q1paid (j : ℕ) (h : j ∈ q1slots) : H25.PaidIndex 24 j :=
  Final.s9Paid 24 j (by rw [←q1eq]; exact List.mem_toFinset.mpr h)
def weak (j : ℕ) : Bool := decide (j < (packedRow 24).codes.length ∧
  (rowStep 24 ((packedRow 24).codes[j]!)).height ≤ heights[j]!)
theorem liftOld (j : ℕ) (paid : H25.PaidIndex 24 j) (ok : weak j = true) :
    Repriced.WindowPrice 24 heights j := by
  obtain ⟨bound,hh⟩ := of_decide_eq_true ok
  exact Repriced.oldPrice _ _ _ bound hh paid
#print axioms q1paid
end ClearedRow25
