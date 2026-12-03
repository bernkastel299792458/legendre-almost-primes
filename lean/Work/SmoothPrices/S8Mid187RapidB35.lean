import SmoothPrices.S8Mid187RapidB34
namespace ClosedCusp.Mid187Complete
open LegendreP2.Skeleton
set_option maxRecDepth 320000
set_option maxHeartbeats 0
set_option Elab.async false
theorem good (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1 ≤ n) (on : NativeFunding16.old.Contains (logX n)) : Good n := by
  have lower : 187 ≤ logX n := by exact_mod_cast on.1
  have upper : logX n ≤ 190 := by exact_mod_cast on.2 190 (by decide +kernel)
  apply Mid187FullyPaid.good pe n hn
  exact ⟨by exact_mod_cast lower, by simpa [LegendreP2.Proofs.H25.restrictWindow] using upper⟩
end ClosedCusp.Mid187Complete
#print axioms ClosedCusp.Mid187Complete.good
