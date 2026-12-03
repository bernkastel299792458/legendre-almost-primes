import S8AfterSquare17
import Neighbor18
import Neighbor19

namespace ClosedCusp
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G28

def covered226 : List BlockJob := [job226_16,job226_17,job226_18,job226_19]

structure S8AfterSquare19 : Prop where
  otherRows : LegendreInputs.PrimeEstimates → ∀ r ∈ s8Rows, r ≠ Block16.row →
    ∃ p : OuterPlan, NegativeRegistration r p
  height226 : LegendreInputs.PrimeEstimates → ∀ j ∈ plan226.jobs, ∀ s ∈ j.block.steps,
    PrimeHeightJob Block16.row j s
  oscillation226 : LegendreInputs.PrimeEstimates → ∀ j ∈ plan226.jobs, j ∉ covered226 →
    j.model ≠ .pointwise → OscillationJob Block16.row j

theorem S8AfterSquare19.toAfter17 (rest : S8AfterSquare19) : S8AfterSquare17 := by
  refine ⟨rest.otherRows,rest.height226,?_⟩
  intro pe j inPlan away16 away17 nonpoint
  by_cases eq18 : j=job226_18
  · subst j;exact Block18.frozen_square_18 pe
  by_cases eq19 : j=job226_19
  · subst j;exact Block19.frozen_square_19 pe
  exact rest.oscillation226 pe j inPlan (by simp [covered226,away16,away17,eq18,eq19]) nonpoint

theorem S8AfterSquare19.toS8Neg (rest : S8AfterSquare19) : S8Neg :=
  rest.toAfter17.toS8Neg

theorem covered226_paid (pe : LegendreInputs.PrimeEstimates) (j : BlockJob) (hj : j∈covered226) :
    OscillationJob Block16.row j := by
  simp only [covered226,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl
  · exact Block16.frozen_square_16 pe
  · exact Block17.frozen_square_17 pe
  · exact Block18.frozen_square_18 pe
  · exact Block19.frozen_square_19 pe

#print axioms S8AfterSquare19.toS8Neg
#print axioms covered226_paid
end ClosedCusp
