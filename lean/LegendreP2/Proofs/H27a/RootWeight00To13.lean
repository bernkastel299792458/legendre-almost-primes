import LegendreP2.Proofs.H27a.RootWeightData

/-! S8 SMOOTH_PROOF, prime masses in half-log buckets 0 through 13. -/
namespace LegendreP2.Proofs.H27a
open LegendreP2.Proofs.G27
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

theorem bucket00 (pe : LegendreInputs.PrimeEstimates) : BucketBound 0 (bucketPrice 0) :=
  finiteBucket (a:=3) (b:=2) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem bucket01 (pe : LegendreInputs.PrimeEstimates) : BucketBound 1 (bucketPrice 1) :=
  finiteBucket (a:=3) (b:=3) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem bucket02 (pe : LegendreInputs.PrimeEstimates) : BucketBound 2 (bucketPrice 2) :=
  finiteBucket (a:=3) (b:=5) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem bucket03 (pe : LegendreInputs.PrimeEstimates) : BucketBound 3 (bucketPrice 3) :=
  finiteBucket (a:=5) (b:=8) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem bucket04 (pe : LegendreInputs.PrimeEstimates) : BucketBound 4 (bucketPrice 4) :=
  finiteBucket (a:=8) (b:=13) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem bucket05 (pe : LegendreInputs.PrimeEstimates) : BucketBound 5 (bucketPrice 5) :=
  finiteBucket (a:=13) (b:=21) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem bucket06 (pe : LegendreInputs.PrimeEstimates) : BucketBound 6 (bucketPrice 6) :=
  finiteBucket (a:=21) (b:=34) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem bucket07 (pe : LegendreInputs.PrimeEstimates) : BucketBound 7 (bucketPrice 7) :=
  finiteBucket (a:=34) (b:=55) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem bucket08 (pe : LegendreInputs.PrimeEstimates) : BucketBound 8 (bucketPrice 8) :=
  finiteBucket (a:=55) (b:=91) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem bucket09 (pe : LegendreInputs.PrimeEstimates) : BucketBound 9 (bucketPrice 9) :=
  finiteBucket (a:=91) (b:=149) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem bucket10 (pe : LegendreInputs.PrimeEstimates) : BucketBound 10 (bucketPrice 10) :=
  finiteBucket (a:=149) (b:=245) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem bucket11 (pe : LegendreInputs.PrimeEstimates) : BucketBound 11 (bucketPrice 11) :=
  finiteBucket (a:=245) (b:=404) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem bucket12 (pe : LegendreInputs.PrimeEstimates) : BucketBound 12 (bucketPrice 12) :=
  finiteBucket (a:=404) (b:=666) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem bucket13 (pe : LegendreInputs.PrimeEstimates) : BucketBound 13 (bucketPrice 13) :=
  finiteBucket (a:=666) (b:=1097) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
end LegendreP2.Proofs.H27a
