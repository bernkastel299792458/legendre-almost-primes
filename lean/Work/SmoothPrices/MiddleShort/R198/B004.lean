import SmoothPrices.MiddleShort.R198.B003
section
namespace ClosedCusp.Mid198ShortLocalRow20Complete
open LegendreP2.Skeleton
set_option maxRecDepth 320000
set_option maxHeartbeats 0
set_option Elab.async false
theorem good (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1 ≤ n) (on : Curve198Strong.old.Contains (logX n)) : Good n := by
  have lower : 198 ≤ logX n := by exact_mod_cast on.1
  have upper : logX n ≤ 199 := by exact_mod_cast on.2 199 (by decide +kernel)
  apply Mid198ShortLocalRow20Curve13Over10At198To199FullyPaid.good pe n hn
  exact ⟨by exact_mod_cast lower, by simpa [LegendreP2.Proofs.H25.restrictWindow] using upper⟩
end ClosedCusp.Mid198ShortLocalRow20Complete
end
#print axioms ClosedCusp.Mid198ShortLocalRow20Complete.good
