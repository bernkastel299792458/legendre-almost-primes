import RepriceCheck
import S8AfterWheel226
import WheelNewPart0
import WheelNewPart1
import WheelNewPart2
import WheelNewPart3
namespace ClosedCusp.Reprice
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G28
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def changed : List (BlockJob × AbelStep) := [(job226_60,n60_7), (job226_60,n60_8), (job226_60,n60_9), (job226_60,n60_10), (job226_60,n60_11), (job226_60,n60_12), (job226_60,n60_13), (job226_60,n60_14), (job226_60,n60_15), (job226_60,n60_16), (job226_60,n60_17), (job226_61,n61_0), (job226_61,n61_1), (job226_61,n61_2), (job226_61,n61_3), (job226_61,n61_4), (job226_61,n61_5), (job226_61,n61_6), (job226_61,n61_7), (job226_61,n61_8), (job226_61,n61_9), (job226_61,n61_10), (job226_61,n61_11), (job226_61,n61_12), (job226_61,n61_13), (job226_61,n61_14), (job226_61,n61_15), (job226_61,n61_16), (job226_61,n61_17), (job226_62,n62_0), (job226_62,n62_1), (job226_62,n62_2), (job226_62,n62_3), (job226_62,n62_4), (job226_62,n62_5), (job226_62,n62_18), (job226_63,n63_7), (job226_63,n63_8), (job226_63,n63_13), (job226_63,n63_15), (job226_63,n63_17), (job226_64,n64_0), (job226_64,n64_1), (job226_64,n64_2), (job226_64,n64_3), (job226_64,n64_4), (job226_65,n65_0), (job226_65,n65_1), (job226_65,n65_2), (job226_72,n72_3), (job226_72,n72_4), (job226_72,n72_5), (job226_73,n73_0), (job226_73,n73_1), (job226_73,n73_2), (job226_73,n73_3), (job226_73,n73_4), (job226_73,n73_5), (job226_73,n73_6), (job226_73,n73_7), (job226_91,n91_4), (job226_92,n92_0), (job226_92,n92_1), (job226_92,n92_2), (job226_92,n92_3), (job226_92,n92_4), (job226_92,n92_5), (job226_93,n93_0), (job226_93,n93_1), (job226_93,n93_2), (job226_100,n100_2), (job226_100,n100_3), (job226_101,n101_4), (job226_102,n102_0), (job226_102,n102_1), (job226_103,n103_2), (job226_103,n103_3), (job226_103,n103_4), (job226_105,n105_0), (job226_105,n105_3), (job226_105,n105_4), (job226_105,n105_5), (job226_106,n106_0), (job226_106,n106_1), (job226_106,n106_2), (job226_107,n107_4), (job226_108,n108_0)]
theorem changed_pay (j : BlockJob) (s : AbelStep) (h : (j,s) ∈ changed) : PrimeHeightJob Block16.row j (bump s) := by
  simp only [changed,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact n60_7paid
  · exact n60_8paid
  · exact n60_9paid
  · exact n60_10paid
  · exact n60_11paid
  · exact n60_12paid
  · exact n60_13paid
  · exact n60_14paid
  · exact n60_15paid
  · exact n60_16paid
  · exact n60_17paid
  · exact n61_0paid
  · exact n61_1paid
  · exact n61_2paid
  · exact n61_3paid
  · exact n61_4paid
  · exact n61_5paid
  · exact n61_6paid
  · exact n61_7paid
  · exact n61_8paid
  · exact n61_9paid
  · exact n61_10paid
  · exact n61_11paid
  · exact n61_12paid
  · exact n61_13paid
  · exact n61_14paid
  · exact n61_15paid
  · exact n61_16paid
  · exact n61_17paid
  · exact n62_0paid
  · exact n62_1paid
  · exact n62_2paid
  · exact n62_3paid
  · exact n62_4paid
  · exact n62_5paid
  · exact n62_18paid
  · exact n63_7paid
  · exact n63_8paid
  · exact n63_13paid
  · exact n63_15paid
  · exact n63_17paid
  · exact n64_0paid
  · exact n64_1paid
  · exact n64_2paid
  · exact n64_3paid
  · exact n64_4paid
  · exact n65_0paid
  · exact n65_1paid
  · exact n65_2paid
  · exact n72_3paid
  · exact n72_4paid
  · exact n72_5paid
  · exact n73_0paid
  · exact n73_1paid
  · exact n73_2paid
  · exact n73_3paid
  · exact n73_4paid
  · exact n73_5paid
  · exact n73_6paid
  · exact n73_7paid
  · exact n91_4paid
  · exact n92_0paid
  · exact n92_1paid
  · exact n92_2paid
  · exact n92_3paid
  · exact n92_4paid
  · exact n92_5paid
  · exact n93_0paid
  · exact n93_1paid
  · exact n93_2paid
  · exact n100_2paid
  · exact n100_3paid
  · exact n101_4paid
  · exact n102_0paid
  · exact n102_1paid
  · exact n103_2paid
  · exact n103_3paid
  · exact n103_4paid
  · exact n105_0paid
  · exact n105_3paid
  · exact n105_4paid
  · exact n105_5paid
  · exact n106_0paid
  · exact n106_1paid
  · exact n106_2paid
  · exact n107_4paid
  · exact n108_0paid
structure Remaining : Prop where
  otherRows : LegendreInputs.PrimeEstimates → ∀ r ∈ s8Rows, r ≠ Block16.row → ∃ p : OuterPlan, NegativeRegistration r p
  pointHeights : LegendreInputs.PrimeEstimates → ∀ j ∈ plan226.jobs, j.model = .pointwise → ∀ s ∈ j.block.steps,
    (j,s) ∉ Height226.pricedRect → (j,s) ∉ WheelCells.receipts → (j,s) ∉ changed → PrimeHeightJob Block16.row j s
theorem Remaining.register (rest : Remaining) (pe : LegendreInputs.PrimeEstimates) : NegativeRegistration Block16.row plan := by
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
          · exact rest.pointHeights pe b hb point e he r w a
    · exact increase _ _ ((UnitShare.every_square pe b (all_nonpointwise b hb point)).1 e he)
  · intro j hj hnonpoint
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hj
    by_cases pt : b.model=.pointwise
    · exact False.elim (hnonpoint (by rw [same_model,UnitShare.point_fixed b pt]; exact pt))
    · exact Reserve.square_oscillation pe b (all_nonpointwise b hb pt)
theorem Remaining.toS8Neg (rest : Remaining) : S8Neg := by
  refine ⟨?_⟩
  intro pe r hr
  by_cases eq : r=Block16.row
  · subst r;exact ⟨plan,rest.register pe⟩
  · exact rest.otherRows pe r hr eq
#print axioms Remaining.register
#print axioms Remaining.toS8Neg
end ClosedCusp.Reprice
