import S8.RealRows.Dyadic237Plan
import S8.RealRows.Bank293Row237Block0
import S8.RealRows.Bank293Row237Block1
import RowWheel
import S9High.Substep
import S8.RealRows.Bank293Row237Block2
import CapsGroup109
import CapsGroup113
import CapsGroup97
import Caps73u10
import S8.RealRows.CommonWheel237All
import Caps73u4
import Caps67u4
import CapsGroup127
import Caps67u1
import S8.RealRows.Bank293Row237Block3
import S8.RealRows.Dyadic237Wheel280
import S8.RealRows.Dyadic237Wheel320
namespace ClosedCusp.Dyadic237.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s120_0 := job120.block.steps[0]'(by decide +kernel)
def caps120_0 : List (ℕ×ℕ) := [(21,7)]
theorem s120_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job120 s120_0 := ClosedCusp.Dyadic237.Wheel.B120S0.paid

def s120_1 := job120.block.steps[1]'(by decide +kernel)
theorem s120_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job120 s120_1 := ClosedCusp.Dyadic237.Wheel.B120S1.paid

def s120_2 := job120.block.steps[2]'(by decide +kernel)
theorem s120_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job120 s120_2 := ClosedCusp.Dyadic237.Wheel.B120S2.paid

def s120_3 := job120.block.steps[3]'(by decide +kernel)
def caps120_3 : List (ℕ×ℕ) := [(14,5)]
theorem s120_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job120 s120_3 := ClosedCusp.Dyadic237.Wheel.B120S3.paid

def s120_4 := job120.block.steps[4]'(by decide +kernel)
def caps120_4 : List (ℕ×ℕ) := [(13,5)]
theorem s120_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job120 s120_4 := ClosedCusp.Dyadic237.Wheel.B120S4.paid

def s120_5 := job120.block.steps[5]'(by decide +kernel)
def caps120_5 : List (ℕ×ℕ) := [(13,5)]
theorem s120_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job120 s120_5 := ClosedCusp.Dyadic237.Wheel.B120S5.paid

theorem paid120 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job120.block.steps, PrimeHeightJob r job120 s := by
  intro s hs
  change s∈[s120_0,s120_1,s120_2,s120_3,s120_4,s120_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s120_0_paid pe
  · exact s120_1_paid pe
  · exact s120_2_paid pe
  · exact s120_3_paid pe
  · exact s120_4_paid pe
  · exact s120_5_paid pe
#print axioms paid120
def s121_0 := job121.block.steps[0]'(by decide +kernel)
def caps121_0 : List (ℕ×ℕ) := [(12,4),(13,5)]
theorem s121_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job121 s121_0 := by
  have sub : caps121_0 ⊆ Caps109u1.bounds := List.Sublist.subset ((by decide +kernel) : caps121_0.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    r context.adm context.deg 240 rfl .leaf job121 s121_0 rfl (by decide +kernel) (by decide +kernel)
def s121_1 := job121.block.steps[1]'(by decide +kernel)
theorem s121_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job121 s121_1 := by
  have src := CommonWheel237All.paid (121,1) (by decide +kernel) ActualS8Row237.job121 (ActualS8Row237.job121.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s121_2 := job121.block.steps[2]'(by decide +kernel)
theorem s121_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job121 s121_2 := by
  have src := CommonWheel237All.paid (121,2) (by decide +kernel) ActualS8Row237.job121 (ActualS8Row237.job121.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s121_3 := job121.block.steps[3]'(by decide +kernel)
theorem s121_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job121 s121_3 := by
  have src := CommonWheel237All.paid (121,3) (by decide +kernel) ActualS8Row237.job121 (ActualS8Row237.job121.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s121_4 := job121.block.steps[4]'(by decide +kernel)
theorem s121_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job121 s121_4 := by
  have src := CommonWheel237All.paid (121,4) (by decide +kernel) ActualS8Row237.job121 (ActualS8Row237.job121.block.steps[4]'(by decide +kernel)) rfl rfl
  exact src
theorem paid121 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job121.block.steps, PrimeHeightJob r job121 s := by
  intro s hs
  change s∈[s121_0,s121_1,s121_2,s121_3,s121_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s121_0_paid pe
  · exact s121_1_paid pe
  · exact s121_2_paid pe
  · exact s121_3_paid pe
  · exact s121_4_paid pe
#print axioms paid121
def s122_0 := job122.block.steps[0]'(by decide +kernel)
theorem s122_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job122 s122_0 := by
  have src := CommonWheel237All.paid (122,0) (by decide +kernel) ActualS8Row237.job122 (ActualS8Row237.job122.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s122_1 := job122.block.steps[1]'(by decide +kernel)
theorem s122_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job122 s122_1 := by
  have src := CommonWheel237All.paid (122,1) (by decide +kernel) ActualS8Row237.job122 (ActualS8Row237.job122.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s122_2 := job122.block.steps[2]'(by decide +kernel)
def caps122_2 : List (ℕ×ℕ) := [(10,4)]
theorem s122_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job122 s122_2 := by
  have sub : caps122_2 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps122_2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 240 rfl (.slab .leaf .leaf) job122 s122_2 rfl (by decide +kernel) (by decide +kernel)
def s122_3 := job122.block.steps[3]'(by decide +kernel)
def caps122_3 : List (ℕ×ℕ) := [(10,4)]
theorem s122_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job122 s122_3 := by
  have sub : caps122_3 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps122_3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 240 rfl .leaf job122 s122_3 rfl (by decide +kernel) (by decide +kernel)
def s122_4 := job122.block.steps[4]'(by decide +kernel)
def caps122_4 : List (ℕ×ℕ) := [(10,4)]
theorem s122_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job122 s122_4 := by
  have sub : caps122_4 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps122_4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 240 rfl .leaf job122 s122_4 rfl (by decide +kernel) (by decide +kernel)
theorem paid122 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job122.block.steps, PrimeHeightJob r job122 s := by
  intro s hs
  change s∈[s122_0,s122_1,s122_2,s122_3,s122_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s122_0_paid pe
  · exact s122_1_paid pe
  · exact s122_2_paid pe
  · exact s122_3_paid pe
  · exact s122_4_paid pe
#print axioms paid122
def s123_0 := job123.block.steps[0]'(by decide +kernel)
def caps123_0 : List (ℕ×ℕ) := [(9,4)]
theorem s123_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job123 s123_0 := by
  have sub : caps123_0 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps123_0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 240 rfl (.slab .leaf .leaf) job123 s123_0 rfl (by decide +kernel) (by decide +kernel)
def s123_1 := job123.block.steps[1]'(by decide +kernel)
def caps123_1 : List (ℕ×ℕ) := [(9,4)]
theorem s123_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job123 s123_1 := by
  have sub : caps123_1 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps123_1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 240 rfl .leaf job123 s123_1 rfl (by decide +kernel) (by decide +kernel)
def s123_2 := job123.block.steps[2]'(by decide +kernel)
def caps123_2 : List (ℕ×ℕ) := [(9,4)]
theorem s123_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job123 s123_2 := by
  have sub : caps123_2 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps123_2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 240 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job123 s123_2 rfl (by decide +kernel) (by decide +kernel)
def s123_3 := job123.block.steps[3]'(by decide +kernel)
def caps123_3 : List (ℕ×ℕ) := [(8,3),(9,4)]
theorem s123_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job123 s123_3 := by
  have sub : caps123_3 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps123_3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 240 rfl .leaf job123 s123_3 rfl (by decide +kernel) (by decide +kernel)
def s123_4 := job123.block.steps[4]'(by decide +kernel)
theorem s123_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job123 s123_4 := by
  have src := CommonWheel237All.paid (123,4) (by decide +kernel) ActualS8Row237.job123 (ActualS8Row237.job123.block.steps[4]'(by decide +kernel)) rfl rfl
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
end
end ClosedCusp.Dyadic237.Exec
