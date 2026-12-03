import LowProgress

namespace ClosedCusp.LowS8
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G28

structure Remaining : Prop where
  otherRows : LegendreInputs.PrimeEstimates → ∀ r ∈ s8Rows, r ≠ Block16.row →
    r ≠ Low130.row → r ≠ Low135.row → r ≠ Low140.row → r ≠ Low145.row →
    ∃ p : OuterPlan, NegativeRegistration r p
  low130 : LegendreInputs.PrimeEstimates → ∀ i < 2142, ¬ Already i → PrimeHeightJob Low130.row Low130.job (Low130.step i)
  low135 : LegendreInputs.PrimeEstimates → ∀ i < 2149, PrimeHeightJob Low135.row Low135.job (Low135.step i)
  low140 : LegendreInputs.PrimeEstimates → ∀ i < 2155, PrimeHeightJob Low140.row Low140.job (Low140.step i)
  low145 : LegendreInputs.PrimeEstimates → ∀ i < 2200, PrimeHeightJob Low145.row Low145.job (Low145.step i)
  pointHeights : LegendreInputs.PrimeEstimates → ∀ j ∈ plan226.jobs, j.model = .pointwise → ∀ s ∈ j.block.steps,
    (j,s) ∉ Height226.pricedRect → (j,s) ∉ WheelCells.receipts → (j,s) ∉ Reprice.changed →
    (j,s) ∉ OriginalRich.cells → PrimeHeightJob Block16.row j s

theorem Remaining.toOriginalRich (h : Remaining) : OriginalRich.Remaining :=
  ⟨LowS8.otherRows h.otherRows h.low130 h.low135 h.low140 h.low145,h.pointHeights⟩

theorem Remaining.toS8Neg (h : Remaining) : S8Neg := h.toOriginalRich.toS8Neg

#print axioms Remaining.toOriginalRich
#print axioms Remaining.toS8Neg
end ClosedCusp.LowS8
