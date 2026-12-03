import LegendreP2.Proofs.H27a.RootFeeData20
import LegendreP2.Proofs.H27a.RootWeightData

/-! S8 SMOOTH_PROOF, prime masses in half-log buckets 20 through 20. -/
namespace LegendreP2.Proofs.H27a
open LegendreP2.Proofs.G27
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000


theorem bucket20 (pe : LegendreInputs.PrimeEstimates) : BucketBound 20 (bucketPrice 20) :=
  finiteBucket (a:=22027) (b:=36316) (by decide) (by decide +kernel)
    (by decide) (by decide +kernel) (by
      have h := (Nat.cast_le (α:=ℚ)).mpr RootFeeData20.fee20
      exact (div_le_div_of_nonneg_right h (by norm_num : (0:ℚ) ≤ 10^10)).trans (by decide +kernel))
end LegendreP2.Proofs.H27a
