import S9High.FrozenTable
namespace S9FrozenTable.Row29
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
set_option maxRecDepth 160000
set_option maxHeartbeats 0
set_option Elab.async false
def original : List ℕ := [636,637,638,639,640,641,642,643,644,645,646,647,648,649,650,651,652,653,654,655,656,657,658,659,660,661,662,663,664,665,666,667,668,669,670,671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,688,689,690,691,692,693,694,695,696,697,698,699,700,701,702,703,704,705,706,707,708,709,710,711,712,713,714,715,716,717,867,868,869,870,871,872,873,874,875,876,877,878,879,880,881,882,883,884,885,886,887,888,889,890,891,892,893,894,895,896,897,898,899,900,901,902,903,904,905,906,907,908,909,910,911,912,913,914,915,916,917,918,919,920,921,922,923,924,925,926,927,928,929,930,931,932,933,934,938,939,940,941,942,945,946,947,948,949,950,951,952,953,954,955,956,957,958,959,960,961,962,963,964]
theorem original_indices : original.toFinset = Final.s9PaidIndices 28 := by decide +kernel
theorem originalPaid (j : ℕ) (h : j ∈ original) : H25.PaidIndex 28 j :=
  Final.s9Paid 28 j (by rw [←original_indices]; exact List.mem_toFinset.mpr h)
#print axioms originalPaid
end S9FrozenTable.Row29
