import LegendreP2.Proofs.H27a.RootFeeData21
import LegendreP2.Proofs.H27a.RootWeightData

/-! S8 SMOOTH_PROOF, prime masses in half-log buckets 21 through 21. -/
namespace LegendreP2.Proofs.H27a
open LegendreP2.Proofs.G27
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000


theorem bucket21 (pe : LegendreInputs.PrimeEstimates) : BucketBound 21 (bucketPrice 21) :=
  finiteBucket (a:=36315) (b:=59875) (by decide) (by decide +kernel)
    (by decide) (by decide +kernel) (by
      have h := (Nat.cast_le (α:=ℚ)).mpr RootFeeData21.fee21
      exact (div_le_div_of_nonneg_right h (by norm_num : (0:ℚ) ≤ 10^10)).trans (by decide +kernel))
end LegendreP2.Proofs.H27a
