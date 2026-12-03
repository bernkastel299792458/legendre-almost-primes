import LegendreP2.Proofs.H27a.RootWeightData

/-! S8 SMOOTH_PROOF, prime masses in half-log buckets 18 through 19. -/
namespace LegendreP2.Proofs.H27a
open LegendreP2.Proofs.G27
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

theorem bucket18 (pe : LegendreInputs.PrimeEstimates) : BucketBound 18 (bucketPrice 18) :=
  finiteBucket (a:=8103) (b:=13360) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem bucket19 (pe : LegendreInputs.PrimeEstimates) : BucketBound 19 (bucketPrice 19) :=
  finiteBucket (a:=13360) (b:=22027) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
end LegendreP2.Proofs.H27a
