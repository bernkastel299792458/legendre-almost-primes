import HeightRect226
import S8AfterSquares226

namespace ClosedCusp
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G28

structure S8AfterRect226 : Prop where
  otherRows : LegendreInputs.PrimeEstimates → ∀ r ∈ s8Rows, r ≠ Block16.row →
    ∃ p : OuterPlan, NegativeRegistration r p
  height226 : LegendreInputs.PrimeEstimates → ∀ j ∈ plan226.jobs, ∀ s ∈ j.block.steps,
    (j,s) ∉ Height226.pricedRect → PrimeHeightJob Block16.row j s

theorem S8AfterRect226.toS8Neg (rest : S8AfterRect226) : S8Neg := by
  apply S8AfterSquares226.toS8Neg
  refine ⟨rest.otherRows, ?_⟩
  intro pe j hj s hs
  by_cases paid : (j,s) ∈ Height226.pricedRect
  · exact Height226.all_rect_paid j s paid
  · exact rest.height226 pe j hj s hs paid

#print axioms S8AfterRect226.toS8Neg
end ClosedCusp
