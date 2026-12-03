import SquareHeights226
import S8AfterRect226

namespace ClosedCusp
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G28

structure S8AfterFullHeight226 : Prop where
  otherRows : LegendreInputs.PrimeEstimates → ∀ r ∈ s8Rows, r ≠ Block16.row →
    ∃ p : OuterPlan, NegativeRegistration r p
  height226 : LegendreInputs.PrimeEstimates → ∀ j ∈ plan226.jobs, j ∉ SquareHeights.covered →
    ∀ s ∈ j.block.steps, (j,s) ∉ Height226.pricedRect → PrimeHeightJob Block16.row j s

theorem S8AfterFullHeight226.toS8Neg (rest : S8AfterFullHeight226) : S8Neg := by
  apply S8AfterRect226.toS8Neg
  refine ⟨rest.otherRows, ?_⟩
  intro pe j hj s hs openCell
  by_cases square : j ∈ SquareHeights.covered
  · exact SquareHeights.actual j square s hs
  · exact rest.height226 pe j hj square s hs openCell

theorem full_square_jobs (pe : LegendreInputs.PrimeEstimates) (j : BlockJob) (hj : j∈plan226.jobs)
    (covered : j ∈ SquareHeights.covered) :
    (∀ s ∈ j.block.steps, PrimeHeightJob Block16.row j s) ∧ OscillationJob Block16.row j :=
  ⟨SquareHeights.actual j covered, oscillation226 pe j hj⟩

#print axioms full_square_jobs
#print axioms S8AfterFullHeight226.toS8Neg
end ClosedCusp
