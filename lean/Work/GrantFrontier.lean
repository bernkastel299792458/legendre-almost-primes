import MixedRemaining
import GrantTail145
namespace ClosedCusp.GrantFrontier
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28
open Reprice
set_option maxRecDepth 150000
set_option maxHeartbeats 0
structure Remaining : Prop where
  otherRows : LegendreInputs.PrimeEstimates → ∀ r ∈ GrantRows.coveringRows, r ≠ Block16.row →
    r ≠ Low130.row → r ≠ Low135.row → r ≠ Low140.row → r ≠ Low145.row →
    GrantRows.RowGoal r
  low130 : LegendreInputs.PrimeEstimates → ∀ i < 2142, ¬ LowS8.Already i → PrimeHeightJob Low130.row Low130.job (Low130.step i)
  low135 : LegendreInputs.PrimeEstimates → ∀ i < 2149, PrimeHeightJob Low135.row Low135.job (Low135.step i)
  low140 : LegendreInputs.PrimeEstimates → ∀ i < 2155, PrimeHeightJob Low140.row Low140.job (Low140.step i)
  low145 : LegendreInputs.PrimeEstimates → ∀ i < 2160, PrimeHeightJob Low145.row Low145.job (Low145.step i)
  pointHeights : LegendreInputs.PrimeEstimates → ∀ j ∈ plan226.jobs, j.model = .pointwise → ∀ s ∈ j.block.steps,
    (j,s) ∉ Height226.pricedRect → (j,s) ∉ WheelCells.receipts → (j,s) ∉ Reprice.changed →
    (j,s) ∉ OriginalRich.cells → (j,s) ∉ MixedRows.cells → PrimeHeightJob Block16.row j s


theorem row226 (remaining : LegendreInputs.PrimeEstimates → ∀ j ∈ plan226.jobs, j.model = .pointwise → ∀ s ∈ j.block.steps,
    (j,s) ∉ Height226.pricedRect → (j,s) ∉ WheelCells.receipts → (j,s) ∉ Reprice.changed →
    (j,s) ∉ OriginalRich.cells → (j,s) ∉ MixedRows.cells → PrimeHeightJob Block16.row j s) (pe : LegendreInputs.PrimeEstimates) : NegativeRegistration Block16.row Reprice.plan := by
  refine ⟨checked,?_,?_⟩
  · intro j hj s hs
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hj
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hs
    have transfer (h : PrimeHeightJob Block16.row (UnitShare.full b) (bump e)) : PrimeHeightJob Block16.row (adjust b) (bump e) := by
      intro n hn hc;rw [same_model];exact h n hn hc
    apply transfer
    by_cases point : b.model=.pointwise
    · rw [UnitShare.point_fixed b point]
      by_cases a : (b,e)∈changed
      · exact changed_pay b e a
      · apply increase
        by_cases r : (b,e)∈Height226.pricedRect
        · exact Height226.all_rect_paid b e r
        · by_cases w : (b,e)∈WheelCells.receipts
          · exact WheelCells.paid b e w
          · by_cases known : (b,e)∈OriginalRich.cells
            · exact OriginalRich.paid pe b e known
            · by_cases mixed : (b,e)∈MixedRows.cells
              · exact MixedRows.paid pe b e mixed
              · exact remaining pe b hb point e he r w a known mixed
    · exact increase _ _ ((UnitShare.every_square pe b (all_nonpointwise b hb point)).1 e he)
  · intro j hj hnonpoint
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hj
    by_cases pt : b.model=.pointwise
    · exact False.elim (hnonpoint (by rw [same_model,UnitShare.point_fixed b pt]; exact pt))
    · exact Reserve.square_oscillation pe b (all_nonpointwise b hb pt)

theorem row145 (rest : ∀ i < 2160, PrimeHeightJob Low145.row Low145.job (Low145.step i)) : GrantRows.RowGoal Low145.row := by
  apply GrantTail145.register
  intro s hs
  change s∈Low145.steps.take 2160 at hs
  obtain ⟨i,hi,rfl⟩ := List.mem_take_iff_getElem.mp hs
  have range : i<2160 := (Nat.lt_min.mp hi).1
  have len : i<Low145.steps.length := (Nat.lt_min.mp hi).2
  have v := rest i range
  change PrimeHeightJob Low145.row Low145.job Low145.steps[i]
  simpa only [Low145.step,List.getElem?_eq_getElem len,Option.getD_some] using v

theorem Remaining.covered (h : Remaining) (pe : LegendreInputs.PrimeEstimates)
    (n : ℕ) (hn : 1≤n) (lo : 130≤logX n) (hi : logX n≤339) : Good n := by
  apply GrantRows.covered53 pe _ n hn lo hi
  intro r mem
  obtain ⟨ha,_⟩ := rowsGeometry (upperRowsChecked .s8) r (List.mem_of_mem_eraseIdx mem)
  by_cases e226 : r=Block16.row
  · subst r
    exact GrantRows.original ha (row226 h.pointHeights pe)
  by_cases e130 : r=Low130.row
  · subst r
    exact GrantRows.original ha (LowS8.row130 pe (h.low130 pe))
  by_cases e135 : r=Low135.row
  · subst r
    exact GrantRows.original ha (LowS8.row135 (h.low135 pe))
  by_cases e140 : r=Low140.row
  · subst r
    exact GrantRows.original ha (LowS8.row140 (h.low140 pe))
  by_cases e145 : r=Low145.row
  · subst r
    exact row145 (h.low145 pe)
  exact h.otherRows pe r mem e226 e130 e135 e140 e145

#print axioms row226
#print axioms row145
#print axioms Remaining.covered
end ClosedCusp.GrantFrontier
