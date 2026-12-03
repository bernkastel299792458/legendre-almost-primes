import OriginalRich226
import LowPhysical130
import LowTail130
import LowTail135
import LowTail140
import LowTail145
import LowPanel130From1198To1261
import S9High.Low130FlexRange0To15
import S9High.Low130FlexRange100To107
import S9High.Low130FlexRange108To115
import S9High.Low130FlexRange116To123
import S9High.Low130FlexRange124To129
import S9High.Low130FlexRange130To135
import S9High.Low130FlexRange136To141
import S9High.Low130FlexRange16To31
import S9High.Low130FlexRange32To47
import S9High.Low130FlexRange48To59
import S9High.Low130FlexRange60To71
import S9High.Low130FlexRange72To83
import S9High.Low130FlexRange84To91
import S9High.Low130FlexRange92To99
namespace ClosedCusp.LowS8
open LegendreP2.Skeleton LegendreP2.Proofs G28
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option Elab.async false
def Already (i : ℕ) : Prop := (0 ≤ i ∧ i ≤ 141) ∨ (1000 ≤ i ∧ i ≤ 1000) ∨ (1198 ≤ i ∧ i ≤ 1261) ∨ (1400 ≤ i ∧ i ≤ 1400)
theorem known (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (h : Already i) : PrimeHeightJob Low130.row Low130.job (Low130.step i) := by
  unfold Already at h
  by_cases h0 : 0 ≤ i ∧ i ≤ 15
  · exact Low130FlexRange0To15.all_paid pe i (List.mem_range'_1.mpr (by omega))
  by_cases h16 : 16 ≤ i ∧ i ≤ 31
  · exact Low130FlexRange16To31.all_paid pe i (List.mem_range'_1.mpr (by omega))
  by_cases h32 : 32 ≤ i ∧ i ≤ 47
  · exact Low130FlexRange32To47.all_paid pe i (List.mem_range'_1.mpr (by omega))
  by_cases h48 : 48 ≤ i ∧ i ≤ 59
  · exact Low130FlexRange48To59.all_paid pe i (List.mem_range'_1.mpr (by omega))
  by_cases h60 : 60 ≤ i ∧ i ≤ 71
  · exact Low130FlexRange60To71.all_paid pe i (List.mem_range'_1.mpr (by omega))
  by_cases h72 : 72 ≤ i ∧ i ≤ 83
  · exact Low130FlexRange72To83.all_paid pe i (List.mem_range'_1.mpr (by omega))
  by_cases h84 : 84 ≤ i ∧ i ≤ 91
  · exact Low130FlexRange84To91.all_paid pe i (List.mem_range'_1.mpr (by omega))
  by_cases h92 : 92 ≤ i ∧ i ≤ 99
  · exact Low130FlexRange92To99.all_paid pe i (List.mem_range'_1.mpr (by omega))
  by_cases h100 : 100 ≤ i ∧ i ≤ 107
  · exact Low130FlexRange100To107.all_paid pe i (List.mem_range'_1.mpr (by omega))
  by_cases h108 : 108 ≤ i ∧ i ≤ 115
  · exact Low130FlexRange108To115.all_paid pe i (List.mem_range'_1.mpr (by omega))
  by_cases h116 : 116 ≤ i ∧ i ≤ 123
  · exact Low130FlexRange116To123.all_paid pe i (List.mem_range'_1.mpr (by omega))
  by_cases h124 : 124 ≤ i ∧ i ≤ 129
  · exact Low130FlexRange124To129.all_paid pe i (List.mem_range'_1.mpr (by omega))
  by_cases h130 : 130 ≤ i ∧ i ≤ 135
  · exact Low130FlexRange130To135.all_paid pe i (List.mem_range'_1.mpr (by omega))
  by_cases h136 : 136 ≤ i ∧ i ≤ 141
  · exact Low130FlexRange136To141.all_paid pe i (List.mem_range'_1.mpr (by omega))
  by_cases h1000 : 1000 ≤ i ∧ i ≤ 1000
  · exact ((show i=1000 from by omega).symm ▸ Low130.paid1000 pe)
  by_cases h1198 : 1198 ≤ i ∧ i ≤ 1205
  · exact LowPanel130From1198To1261.paid1198 pe i (by omega) (by omega)
  by_cases h1206 : 1206 ≤ i ∧ i ≤ 1213
  · exact LowPanel130From1198To1261.paid1206 pe i (by omega) (by omega)
  by_cases h1214 : 1214 ≤ i ∧ i ≤ 1221
  · exact LowPanel130From1198To1261.paid1214 pe i (by omega) (by omega)
  by_cases h1222 : 1222 ≤ i ∧ i ≤ 1229
  · exact LowPanel130From1198To1261.paid1222 pe i (by omega) (by omega)
  by_cases h1230 : 1230 ≤ i ∧ i ≤ 1237
  · exact LowPanel130From1198To1261.paid1230 pe i (by omega) (by omega)
  by_cases h1238 : 1238 ≤ i ∧ i ≤ 1245
  · exact LowPanel130From1198To1261.paid1238 pe i (by omega) (by omega)
  by_cases h1246 : 1246 ≤ i ∧ i ≤ 1253
  · exact LowPanel130From1198To1261.paid1246 pe i (by omega) (by omega)
  by_cases h1254 : 1254 ≤ i ∧ i ≤ 1261
  · exact LowPanel130From1198To1261.paid1254 pe i (by omega) (by omega)
  by_cases h1400 : 1400 ≤ i ∧ i ≤ 1400
  · exact ((show i=1400 from by omega).symm ▸ Low130.paid1400 pe)
  omega
theorem row130 (pe : LegendreInputs.PrimeEstimates) (rest : ∀ i < 2142, ¬ Already i → PrimeHeightJob Low130.row Low130.job (Low130.step i)) : NegativeRegistration Low130.row LowTail130.plan := by
  apply LowTail130.register
  intro s hs
  change s∈Low130.steps.take 2142 at hs
  obtain ⟨i,hi,rfl⟩ := List.mem_take_iff_getElem.mp hs
  have range : i<2142 := (Nat.lt_min.mp hi).1
  have len : i<Low130.steps.length := (Nat.lt_min.mp hi).2
  have v : PrimeHeightJob Low130.row Low130.job (Low130.step i) := by
    by_cases paid : Already i
    · exact known pe i paid
    · exact rest i range paid
  change PrimeHeightJob Low130.row Low130.job Low130.steps[i]
  simpa only [Low130.step,List.getElem?_eq_getElem len,Option.getD_some] using v
#print axioms row130
theorem row135 (rest : ∀ i < 2149, PrimeHeightJob Low135.row Low135.job (Low135.step i)) : NegativeRegistration Low135.row LowTail135.plan := by
  apply LowTail135.register
  intro s hs
  change s∈Low135.steps.take 2149 at hs
  obtain ⟨i,hi,rfl⟩ := List.mem_take_iff_getElem.mp hs
  have range : i<2149 := (Nat.lt_min.mp hi).1
  have len : i<Low135.steps.length := (Nat.lt_min.mp hi).2
  have v := rest i range
  change PrimeHeightJob Low135.row Low135.job Low135.steps[i]
  simpa only [Low135.step,List.getElem?_eq_getElem len,Option.getD_some] using v
#print axioms row135
theorem row140 (rest : ∀ i < 2155, PrimeHeightJob Low140.row Low140.job (Low140.step i)) : NegativeRegistration Low140.row LowTail140.plan := by
  apply LowTail140.register
  intro s hs
  change s∈Low140.steps.take 2155 at hs
  obtain ⟨i,hi,rfl⟩ := List.mem_take_iff_getElem.mp hs
  have range : i<2155 := (Nat.lt_min.mp hi).1
  have len : i<Low140.steps.length := (Nat.lt_min.mp hi).2
  have v := rest i range
  change PrimeHeightJob Low140.row Low140.job Low140.steps[i]
  simpa only [Low140.step,List.getElem?_eq_getElem len,Option.getD_some] using v
#print axioms row140
theorem row145 (rest : ∀ i < 2200, PrimeHeightJob Low145.row Low145.job (Low145.step i)) : NegativeRegistration Low145.row LowTail145.plan := by
  apply LowTail145.register
  intro s hs
  change s∈Low145.steps.take 2200 at hs
  obtain ⟨i,hi,rfl⟩ := List.mem_take_iff_getElem.mp hs
  have range : i<2200 := (Nat.lt_min.mp hi).1
  have len : i<Low145.steps.length := (Nat.lt_min.mp hi).2
  have v := rest i range
  change PrimeHeightJob Low145.row Low145.job Low145.steps[i]
  simpa only [Low145.step,List.getElem?_eq_getElem len,Option.getD_some] using v
#print axioms row145
theorem otherRows
    (far : LegendreInputs.PrimeEstimates → ∀ r ∈ s8Rows, r ≠ Block16.row → r ≠ Low130.row → r ≠ Low135.row → r ≠ Low140.row → r ≠ Low145.row → ∃ p : OuterPlan, NegativeRegistration r p)
    (h130 : LegendreInputs.PrimeEstimates → ∀ i < 2142, ¬ Already i → PrimeHeightJob Low130.row Low130.job (Low130.step i))
    (h135 : LegendreInputs.PrimeEstimates → ∀ i < 2149, PrimeHeightJob Low135.row Low135.job (Low135.step i))
    (h140 : LegendreInputs.PrimeEstimates → ∀ i < 2155, PrimeHeightJob Low140.row Low140.job (Low140.step i))
    (h145 : LegendreInputs.PrimeEstimates → ∀ i < 2200, PrimeHeightJob Low145.row Low145.job (Low145.step i))
    (pe : LegendreInputs.PrimeEstimates) : ∀ r ∈ s8Rows, r ≠ Block16.row → ∃ p : OuterPlan, NegativeRegistration r p := by
  intro r hr h226
  by_cases e130 : r=Low130.row
  · subst r; exact ⟨_,row130 pe (h130 pe)⟩
  by_cases e135 : r=Low135.row
  · subst r; exact ⟨_,row135 (h135 pe)⟩
  by_cases e140 : r=Low140.row
  · subst r; exact ⟨_,row140 (h140 pe)⟩
  by_cases e145 : r=Low145.row
  · subst r; exact ⟨_,row145 (h145 pe)⟩
  exact far pe r hr h226 e130 e135 e140 e145
#print axioms otherRows
end ClosedCusp.LowS8
