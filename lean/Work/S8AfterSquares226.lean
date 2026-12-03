import S8AfterSquare19
import Row226Modes
import Neighbor20
import Neighbor21
import Neighbor22
import Neighbor23
import Neighbor24
import Neighbor25
import Neighbor26
import Neighbor27
import Neighbor28
import Neighbor29
import Neighbor30
import Neighbor31
import Neighbor32

namespace ClosedCusp
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G28

theorem all_square_paid (pe : LegendreInputs.PrimeEstimates) (j : BlockJob) (hj : j∈allSquares226) :
    OscillationJob Block16.row j := by
  simp only [allSquares226,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Block16.frozen_square_16 pe
  · exact Block17.frozen_square_17 pe
  · exact Block18.frozen_square_18 pe
  · exact Block19.frozen_square_19 pe
  · exact Block20.frozen_square_20 pe
  · exact Block21.frozen_square_21 pe
  · exact Block22.frozen_square_22 pe
  · exact Block23.frozen_square_23 pe
  · exact Block24.frozen_square_24 pe
  · exact Block25.frozen_square_25 pe
  · exact Block26.frozen_square_26 pe
  · exact Block27.frozen_square_27 pe
  · exact Block28.frozen_square_28 pe
  · exact Block29.frozen_square_29 pe
  · exact Block30.frozen_square_30 pe
  · exact Block31.frozen_square_31 pe
  · exact Block32.frozen_square_32 pe

theorem oscillation226 (pe : LegendreInputs.PrimeEstimates) (j : BlockJob) (hj : j ∈ plan226.jobs) :
    OscillationJob Block16.row j := by
  by_cases point : j.model = .pointwise
  · have checked := plan226_check
    simp only [OuterPlan.check,Bool.and_eq_true] at checked
    have measured := List.all_eq_true.mp checked.1.2 j hj
    simp only [Bool.and_eq_true,decide_eq_true_eq] at measured
    intro n hn hc
    rw [point]
    exact pointwiseOsc _ _ _ (G21.band_geometry Block16.row n hn hc (by decide +kernel) Block16.row_degree).2.2.le measured.2
  · exact all_square_paid pe j (all_nonpointwise j hj point)

structure S8AfterSquares226 : Prop where
  otherRows : LegendreInputs.PrimeEstimates → ∀ r ∈ s8Rows, r ≠ Block16.row →
    ∃ p : OuterPlan, NegativeRegistration r p
  height226 : LegendreInputs.PrimeEstimates → ∀ j ∈ plan226.jobs, ∀ s ∈ j.block.steps,
    PrimeHeightJob Block16.row j s

theorem S8AfterSquares226.registration (rest : S8AfterSquares226) (pe : LegendreInputs.PrimeEstimates) :
    NegativeRegistration Block16.row plan226 := by
  refine ⟨plan226_check,rest.height226 pe,?_⟩
  intro j hj nonpoint
  exact all_square_paid pe j (all_nonpointwise j hj nonpoint)

theorem S8AfterSquares226.toS8Neg (rest : S8AfterSquares226) : S8Neg := by
  refine ⟨?_⟩
  intro pe r hr
  by_cases eq : r=Block16.row
  · subst r;exact ⟨plan226,rest.registration pe⟩
  · exact rest.otherRows pe r hr eq

#print axioms square_iff_in_list
#print axioms all_square_paid
#print axioms oscillation226
#print axioms S8AfterSquares226.toS8Neg
end ClosedCusp
