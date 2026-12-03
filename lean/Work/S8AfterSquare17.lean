import Neighbor17
import S8AfterSquare16

namespace ClosedCusp
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G28

/-- Remaining S8 negative registrations after both adjacent certified square jobs. -/
structure S8AfterSquare17 : Prop where
  otherRows : LegendreInputs.PrimeEstimates → ∀ r ∈ s8Rows, r ≠ Block16.row →
    ∃ p : OuterPlan, NegativeRegistration r p
  height226 : LegendreInputs.PrimeEstimates → ∀ j ∈ plan226.jobs, ∀ s ∈ j.block.steps,
    PrimeHeightJob Block16.row j s
  oscillation226 : LegendreInputs.PrimeEstimates → ∀ j ∈ plan226.jobs, j ≠ job226_16 →
    j ≠ job226_17 → j.model ≠ .pointwise → OscillationJob Block16.row j

theorem S8AfterSquare17.toAfter16 (rest : S8AfterSquare17) : S8AfterSquare16 := by
  refine ⟨rest.otherRows,rest.height226,?_⟩
  intro pe j inPlan away16 nonpoint
  by_cases same : j=job226_17
  · subst j
    exact Block17.frozen_square_17 pe
  · exact rest.oscillation226 pe j inPlan away16 same nonpoint

theorem S8AfterSquare17.toS8Neg (rest : S8AfterSquare17) : S8Neg :=
  rest.toAfter16.toS8Neg

theorem square17_at_index (pe : LegendreInputs.PrimeEstimates) :
    OscillationJob Block16.row plan226.jobs[17] := by
  rw [Block17.registered.1]
  exact Block17.frozen_square_17 pe

#print axioms S8AfterSquare17.toS8Neg
#print axioms square17_at_index
end ClosedCusp
