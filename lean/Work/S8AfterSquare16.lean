import Block16Bridge
import LegendreP2.Final.Main

namespace ClosedCusp
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G28

/-- Each field names an obligation still needed by the original S8 negative
interface after the certified oscillation of job226_16 has been removed. -/
structure S8AfterSquare16 : Prop where
  otherRows : LegendreInputs.PrimeEstimates → ∀ r ∈ s8Rows, r ≠ Block16.row →
    ∃ p : OuterPlan, NegativeRegistration r p
  height226 : LegendreInputs.PrimeEstimates → ∀ j ∈ plan226.jobs, ∀ s ∈ j.block.steps,
    PrimeHeightJob Block16.row j s
  oscillation226 : LegendreInputs.PrimeEstimates → ∀ j ∈ plan226.jobs, j ≠ job226_16 →
    j.model ≠ .pointwise → OscillationJob Block16.row j

theorem S8AfterSquare16.registration (rest : S8AfterSquare16) (pe : LegendreInputs.PrimeEstimates) :
    NegativeRegistration Block16.row plan226 := by
  refine ⟨plan226_check,rest.height226 pe,?_⟩
  intro j hj nonpoint
  by_cases same : j=job226_16
  · subst j
    exact Block16.frozen_square_16 pe
  · exact rest.oscillation226 pe j hj same nonpoint

theorem S8AfterSquare16.toS8Neg (rest : S8AfterSquare16) : S8Neg := by
  refine ⟨?_⟩
  intro pe r hr
  by_cases eq : r=Block16.row
  · subst r;exact ⟨plan226,rest.registration pe⟩
  · exact rest.otherRows pe r hr eq

theorem square16_at_index (pe : LegendreInputs.PrimeEstimates) :
    OscillationJob Block16.row plan226.jobs[16] := by
  rw [Block16.registered.1]
  exact Block16.frozen_square_16 pe

#print axioms S8AfterSquare16.toS8Neg
#print axioms square16_at_index
end ClosedCusp
