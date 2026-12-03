import WheelReceipts226

namespace ClosedCusp.WheelCells
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G28
set_option maxRecDepth 100000

structure Remaining : Prop where
  otherRows : LegendreInputs.PrimeEstimates → ∀ r ∈ s8Rows, r ≠ Block16.row → ∃ p : OuterPlan, NegativeRegistration r p
  pointHeights : LegendreInputs.PrimeEstimates → ∀ j ∈ plan226.jobs, j.model = .pointwise → ∀ s ∈ j.block.steps,
    (j,s) ∉ Height226.pricedRect → (j,s) ∉ receipts → PrimeHeightJob Block16.row j s

theorem Remaining.toS8Neg (rest : Remaining) : S8Neg := by
  apply UnitShare.Remaining.toS8Neg
  refine ⟨rest.otherRows, ?_⟩
  intro pe j hj point s hs rect
  by_cases member : (j,s) ∈ receipts
  · exact paid j s member
  · exact rest.pointHeights pe j hj point s hs rect member

theorem wheel_count : receipts.length = 157 := rfl
#print axioms Remaining.toS8Neg
end ClosedCusp.WheelCells
