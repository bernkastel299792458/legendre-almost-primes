import S9Closed
import S8.S8RawGeometry
import GrantRows
import HardComplete

namespace ConsecutiveSquares.OriginalScheme
open LegendreP2 LegendreP2.Skeleton ClosedCusp

/-- The certified finite prefix and S9 use exactly the supplied estimates. -/
theorem lowerBand (pe : LegendreInputs.PrimeEstimates) (ids : List (Fin 54)) (top : ℚ)
    (chain : chainCheck (ids.map S8RowBasis.rowAt) 130 (some top)=true)
    (paid : ∀ i∈ids, LegendreInputs.PrimeEstimates → GrantRows.RowGoal (S8RowBasis.rowAt i))
    (n : ℕ) (hn : 1≤n) (h : logX n≤(top:ℝ)) : Good n := by
  by_cases early : logX n≤130
  · exact finite_and_s9 pe n hn early
  obtain ⟨r,hr,on⟩ := chainCovers chain (logX n) (by exact_mod_cast (le_of_not_ge early))
    (by intro t ht;cases ht;exact h)
  obtain ⟨i,listed,rfl⟩ := List.mem_map.mp hr
  exact GrantRows.good pe _ (S8RowBasis.mem i) (paid i listed pe) n hn on

theorem ray (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1≤n)
    (h : 565≤logX n) : Good n := K1Next.Wide.HardComplete.good pe n hn h

#print axioms lowerBand
#print axioms ray
end ConsecutiveSquares.OriginalScheme
