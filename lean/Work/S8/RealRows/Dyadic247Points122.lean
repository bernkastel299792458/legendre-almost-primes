import S8.RealRows.Dyadic247Plan
import S8.RealRows.Bank293Row247Block0
import S8.RealRows.Bank293Row247Block1
import RowWheel
import S9High.Substep
import S8.RealRows.Bank293Row247Block2
import CapsGroup127
import CapsGroup109
import CapsGroup113
import Caps73u10
import Caps67u10
import S8.RealRows.CommonWheel247All
import Caps73u4
import Caps67u4
import CapsGroup97
import Caps67u1
namespace ClosedCusp.Dyadic247.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s122_0 := job122.block.steps[0]'(by decide +kernel)
theorem s122_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job122 s122_0 := by
  have src := CommonWheel247All.paid (122,0) (by decide +kernel) ActualS8Row247.job122 (ActualS8Row247.job122.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s122_1 := job122.block.steps[1]'(by decide +kernel)
theorem s122_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job122 s122_1 := by
  have src := CommonWheel247All.paid (122,1) (by decide +kernel) ActualS8Row247.job122 (ActualS8Row247.job122.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s122_2 := job122.block.steps[2]'(by decide +kernel)
theorem s122_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job122 s122_2 := by
  have src := CommonWheel247All.paid (122,2) (by decide +kernel) ActualS8Row247.job122 (ActualS8Row247.job122.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s122_3 := job122.block.steps[3]'(by decide +kernel)
theorem s122_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job122 s122_3 := by
  have src := CommonWheel247All.paid (122,3) (by decide +kernel) ActualS8Row247.job122 (ActualS8Row247.job122.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s122_4 := job122.block.steps[4]'(by decide +kernel)
def caps122_4 : List (ℕ×ℕ) := [(10,4)]
theorem s122_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job122 s122_4 := by
  have sub : caps122_4 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps122_4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 250 rfl (.slab .leaf .leaf) job122 s122_4 rfl (by decide +kernel) (by decide +kernel)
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
def caps123_0 : List (ℕ×ℕ) := [(10,4)]
theorem s123_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job123 s123_0 := by
  have sub : caps123_0 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps123_0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 250 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job123 s123_0 rfl (by decide +kernel) (by decide +kernel)
def s123_1 := job123.block.steps[1]'(by decide +kernel)
def caps123_1 : List (ℕ×ℕ) := [(10,4)]
theorem s123_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job123 s123_1 := by
  have sub : caps123_1 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps123_1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 250 rfl .leaf job123 s123_1 rfl (by decide +kernel) (by decide +kernel)
def s123_2 := job123.block.steps[2]'(by decide +kernel)
def caps123_2 : List (ℕ×ℕ) := [(9,4)]
theorem s123_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job123 s123_2 := by
  have sub : caps123_2 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps123_2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 250 rfl (.slab .leaf .leaf) job123 s123_2 rfl (by decide +kernel) (by decide +kernel)
def s123_3 := job123.block.steps[3]'(by decide +kernel)
def caps123_3 : List (ℕ×ℕ) := [(9,4)]
theorem s123_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job123 s123_3 := by
  have sub : caps123_3 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps123_3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 250 rfl .leaf job123 s123_3 rfl (by decide +kernel) (by decide +kernel)
def s123_4 := job123.block.steps[4]'(by decide +kernel)
def caps123_4 : List (ℕ×ℕ) := [(9,4)]
theorem s123_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job123 s123_4 := by
  have sub : caps123_4 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps123_4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 250 rfl .leaf job123 s123_4 rfl (by decide +kernel) (by decide +kernel)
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
  have src := CommonWheel247All.paid (124,0) (by decide +kernel) ActualS8Row247.job124 (ActualS8Row247.job124.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
theorem paid124 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job124.block.steps, PrimeHeightJob r job124 s := by
  intro s hs
  change s∈[s124_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s124_0_paid pe
#print axioms paid124
end
end ClosedCusp.Dyadic247.Exec
