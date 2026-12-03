import S8.RealRows.Funded236
import RowWheel
import Caps67u1
import S8.RealRows.CommonWheel236All
namespace ClosedCusp.Funded236.CheckedPoint88
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s123_0 := job123.block.steps[0]'(by decide +kernel)
def caps123_0 : List (ℕ×ℕ) := [(9,4)]
theorem s123_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job123 s123_0 := by
  have sub : caps123_0 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps123_0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 237 rfl .leaf job123 s123_0 rfl (by decide +kernel) (by decide +kernel)
def s123_1 := job123.block.steps[1]'(by decide +kernel)
def caps123_1 : List (ℕ×ℕ) := [(9,4)]
theorem s123_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job123 s123_1 := by
  have sub : caps123_1 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps123_1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 237 rfl .leaf job123 s123_1 rfl (by decide +kernel) (by decide +kernel)
def s123_2 := job123.block.steps[2]'(by decide +kernel)
def caps123_2 : List (ℕ×ℕ) := [(8,3),(9,4)]
theorem s123_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job123 s123_2 := by
  have sub : caps123_2 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps123_2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 237 rfl .leaf job123 s123_2 rfl (by decide +kernel) (by decide +kernel)
def s123_3 := job123.block.steps[3]'(by decide +kernel)
theorem s123_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job123 s123_3 := by
  have src := CommonWheel236All.paid (123,3) (by decide +kernel) ActualS8Row236.job123 (ActualS8Row236.job123.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s123_4 := job123.block.steps[4]'(by decide +kernel)
theorem s123_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job123 s123_4 := by
  have src := CommonWheel236All.paid (123,4) (by decide +kernel) ActualS8Row236.job123 (ActualS8Row236.job123.block.steps[4]'(by decide +kernel)) rfl rfl
  exact src
theorem paid123 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job123.block.steps, PrimeHeightJob r job123 s := by
  intro s hs
  change s∈[s123_0,s123_1,s123_2,s123_3,s123_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s123_0_paid pe
  · exact s123_1_paid pe
  · exact s123_2_paid pe
  · exact s123_3_paid pe
  · exact s123_4_paid pe
#print axioms paid123
def s124_0 := job124.block.steps[0]'(by decide +kernel)
theorem s124_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job124 s124_0 := by
  have src := CommonWheel236All.paid (124,0) (by decide +kernel) ActualS8Row236.job124 (ActualS8Row236.job124.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
theorem paid124 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job124.block.steps, PrimeHeightJob r job124 s := by
  intro s hs
  change s∈[s124_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s124_0_paid pe
#print axioms paid124
end
end ClosedCusp.Funded236.CheckedPoint88
