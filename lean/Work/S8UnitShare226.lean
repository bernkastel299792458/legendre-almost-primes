import UnitShareHeights
import UnitShareOsc
import S8AfterFullHeight226
namespace ClosedCusp.UnitShare
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G28
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem every_square (pe : LegendreInputs.PrimeEstimates) (j : BlockJob) (hsq : j ∈ allSquares226) :
    (∀ s ∈ j.block.steps, PrimeHeightJob Block16.row (full j) s) ∧ OscillationJob Block16.row (full j) := by
  simp only [allSquares226,List.mem_cons,List.not_mem_nil,or_false] at hsq
  rcases hsq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨SquareHeights.block16,Block16.frozen_square_16 pe⟩
  · exact ⟨SquareHeights.block17,Block17.frozen_square_17 pe⟩
  · exact ⟨SquareHeights.block18,Block18.frozen_square_18 pe⟩
  · exact ⟨SquareHeights.block19,Block19.frozen_square_19 pe⟩
  · exact ⟨SquareHeights.block20,Block20.frozen_square_20 pe⟩
  · exact ⟨SquareHeights.block21,Block21.frozen_square_21 pe⟩
  · exact ⟨SquareHeights.block22,Block22.frozen_square_22 pe⟩
  · exact ⟨SquareHeights.block23,Block23.frozen_square_23 pe⟩
  · exact ⟨SquareHeights.block24,Block24.frozen_square_24 pe⟩
  · exact ⟨SquareHeights.block25,Block25.frozen_square_25 pe⟩
  · exact ⟨SquareHeights.block26,Block26.frozen_square_26 pe⟩
  · exact ⟨SquareHeights.block27,Block27.frozen_square_27 pe⟩
  · exact ⟨SquareHeights.block28,Block28.frozen_square_28 pe⟩
  · exact ⟨UnitHeight.block29,Block29.full_share pe⟩
  · exact ⟨SquareHeights.block30,Block30.frozen_square_30 pe⟩
  · exact ⟨UnitHeight.block31,Block31.full_share pe⟩
  · exact ⟨UnitHeight.block32,Block32.full_share pe⟩
theorem square_count : (allSquares226.map (fun j => j.block.steps.length)).sum = 558 := rfl
structure Remaining : Prop where
  otherRows : LegendreInputs.PrimeEstimates → ∀ r ∈ s8Rows, r ≠ Block16.row → ∃ p : OuterPlan, NegativeRegistration r p
  pointHeights : LegendreInputs.PrimeEstimates → ∀ j ∈ plan226.jobs, j.model = .pointwise → ∀ s ∈ j.block.steps,
    (j,s) ∉ Height226.pricedRect → PrimeHeightJob Block16.row j s
theorem Remaining.register (rest : Remaining) (pe : LegendreInputs.PrimeEstimates) : NegativeRegistration Block16.row plan := by
  refine ⟨checked, ?_, ?_⟩
  · intro j hj s hcell
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hj
    by_cases point : b.model = .pointwise
    · rw [point_fixed b point] at hcell ⊢
      by_cases old : (b,s) ∈ Height226.pricedRect
      · exact Height226.all_rect_paid b s old
      · exact rest.pointHeights pe b hb point s hcell old
    · exact (every_square pe b (all_nonpointwise b hb point)).1 s hcell
  · intro j hj hnonpoint
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hj
    by_cases point : b.model = .pointwise
    · exact False.elim (hnonpoint (by rw [point_fixed b point]; exact point))
    · exact (every_square pe b (all_nonpointwise b hb point)).2
theorem Remaining.toS8Neg (rest : Remaining) : S8Neg := by
  refine ⟨?_⟩
  intro pe r hr
  by_cases eq : r=Block16.row
  · subst r;exact ⟨plan,rest.register pe⟩
  · exact rest.otherRows pe r hr eq
#print axioms every_square
#print axioms Remaining.register
#print axioms Remaining.toS8Neg
end ClosedCusp.UnitShare
