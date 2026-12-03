import SmoothPrices.S8Mid184B32
namespace ClosedCusp.Mid184Complete
open LegendreP2.Skeleton
set_option maxRecDepth 320000
set_option maxHeartbeats 0
set_option Elab.async false
theorem good (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1 ≤ n) (on : NativeFunding15.old.Contains (logX n)) : Good n := by
  have lower : 184 ≤ logX n := by exact_mod_cast on.1
  have upper : logX n ≤ 187 := by exact_mod_cast on.2 187 (by decide +kernel)
  apply Mid184FullyPaid.good pe n hn
  exact ⟨by exact_mod_cast lower, by simpa [LegendreP2.Proofs.H25.restrictWindow] using upper⟩
end ClosedCusp.Mid184Complete
#print axioms ClosedCusp.Mid184Complete.good
