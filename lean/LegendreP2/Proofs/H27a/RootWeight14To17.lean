import LegendreP2.Proofs.H27a.RootWeightData

/-! S8 SMOOTH_PROOF, prime masses in half-log buckets 14 through 17. -/
namespace LegendreP2.Proofs.H27a
open LegendreP2.Proofs.G27
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

theorem bucket14 (pe : LegendreInputs.PrimeEstimates) : BucketBound 14 (bucketPrice 14) :=
  finiteBucket (a:=1097) (b:=1809) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem bucket15 (pe : LegendreInputs.PrimeEstimates) : BucketBound 15 (bucketPrice 15) :=
  finiteBucket (a:=1809) (b:=2981) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem bucket16 (pe : LegendreInputs.PrimeEstimates) : BucketBound 16 (bucketPrice 16) :=
  finiteBucket (a:=2981) (b:=4915) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem bucket17 (pe : LegendreInputs.PrimeEstimates) : BucketBound 17 (bucketPrice 17) :=
  finiteBucket (a:=4915) (b:=8104) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
end LegendreP2.Proofs.H27a
