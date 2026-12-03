import S8.RealRows.Dyadic236Plan
import S8.RealRows.Bank293Row236Block0
import S8.RealRows.Bank293Row236Block1
import RowWheel
import S9High.Substep
import CapsGroup127
import CapsGroup113
import CapsGroup109
import Caps73u10
import CapsGroup97
import Caps73u4
import Caps67u4
import S8.RealRows.Bank293Row236Block2
import S8.RealRows.CommonWheel236All
import Caps67u1
import S8.RealRows.Dyadic236Wheel240
namespace ClosedCusp.Dyadic236.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s119_0 := job119.block.steps[0]'(by decide +kernel)
def caps119_0 : List (ℕ×ℕ) := [(21,7)]
theorem s119_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job119 s119_0 := ClosedCusp.Dyadic236.Wheel.B119S0.paid

def s119_1 := job119.block.steps[1]'(by decide +kernel)
theorem s119_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job119 s119_1 := Bank293Row236.Collected.Block119.K1.paid
def s119_2 := job119.block.steps[2]'(by decide +kernel)
theorem s119_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job119 s119_2 := Bank293Row236.Collected.Block119.K2.paid
def s119_3 := job119.block.steps[3]'(by decide +kernel)
theorem s119_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job119 s119_3 := Bank293Row236.Collected.Block119.K3.paid
def s119_4 := job119.block.steps[4]'(by decide +kernel)
def caps119_4 : List (ℕ×ℕ) := [(21,7)]
theorem s119_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job119 s119_4 := ClosedCusp.Dyadic236.Wheel.B119S4.paid

theorem paid119 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job119.block.steps, PrimeHeightJob r job119 s := by
  intro s hs
  change s∈[s119_0,s119_1,s119_2,s119_3,s119_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s119_0_paid pe
  · exact s119_1_paid pe
  · exact s119_2_paid pe
  · exact s119_3_paid pe
  · exact s119_4_paid pe
#print axioms paid119
def s120_0 := job120.block.steps[0]'(by decide +kernel)
def caps120_0 : List (ℕ×ℕ) := [(21,7)]
theorem s120_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job120 s120_0 := ClosedCusp.Dyadic236.Wheel.B120S0.paid

def s120_1 := job120.block.steps[1]'(by decide +kernel)
theorem s120_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job120 s120_1 := Bank293Row236.Collected.Block120.K1.paid
def s120_2 := job120.block.steps[2]'(by decide +kernel)
def caps120_2 : List (ℕ×ℕ) := [(14,5)]
theorem s120_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job120 s120_2 := ClosedCusp.Dyadic236.Wheel.B120S2.paid

def s120_3 := job120.block.steps[3]'(by decide +kernel)
def caps120_3 : List (ℕ×ℕ) := [(13,5)]
theorem s120_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job120 s120_3 := ClosedCusp.Dyadic236.Wheel.B120S3.paid

def s120_4 := job120.block.steps[4]'(by decide +kernel)
def caps120_4 : List (ℕ×ℕ) := [(13,5)]
theorem s120_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job120 s120_4 := ClosedCusp.Dyadic236.Wheel.B120S4.paid

def s120_5 := job120.block.steps[5]'(by decide +kernel)
def caps120_5 : List (ℕ×ℕ) := [(13,5)]
theorem s120_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job120 s120_5 := ClosedCusp.Dyadic236.Wheel.B120S5.paid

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
    r context.adm context.deg 237 rfl .leaf job121 s121_0 rfl (by decide +kernel) (by decide +kernel)
def s121_1 := job121.block.steps[1]'(by decide +kernel)
theorem s121_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job121 s121_1 := by
  have src := CommonWheel236All.paid (121,1) (by decide +kernel) ActualS8Row236.job121 (ActualS8Row236.job121.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s121_2 := job121.block.steps[2]'(by decide +kernel)
theorem s121_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job121 s121_2 := by
  have src := CommonWheel236All.paid (121,2) (by decide +kernel) ActualS8Row236.job121 (ActualS8Row236.job121.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s121_3 := job121.block.steps[3]'(by decide +kernel)
theorem s121_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job121 s121_3 := by
  have src := CommonWheel236All.paid (121,3) (by decide +kernel) ActualS8Row236.job121 (ActualS8Row236.job121.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s121_4 := job121.block.steps[4]'(by decide +kernel)
theorem s121_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job121 s121_4 := by
  have src := CommonWheel236All.paid (121,4) (by decide +kernel) ActualS8Row236.job121 (ActualS8Row236.job121.block.steps[4]'(by decide +kernel)) rfl rfl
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
  have src := CommonWheel236All.paid (122,0) (by decide +kernel) ActualS8Row236.job122 (ActualS8Row236.job122.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s122_1 := job122.block.steps[1]'(by decide +kernel)
def caps122_1 : List (ℕ×ℕ) := [(10,4)]
theorem s122_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job122 s122_1 := by
  have sub : caps122_1 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps122_1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 237 rfl .leaf job122 s122_1 rfl (by decide +kernel) (by decide +kernel)
def s122_2 := job122.block.steps[2]'(by decide +kernel)
def caps122_2 : List (ℕ×ℕ) := [(10,4)]
theorem s122_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job122 s122_2 := by
  have sub : caps122_2 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps122_2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 237 rfl .leaf job122 s122_2 rfl (by decide +kernel) (by decide +kernel)
def s122_3 := job122.block.steps[3]'(by decide +kernel)
def caps122_3 : List (ℕ×ℕ) := [(10,4)]
theorem s122_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job122 s122_3 := by
  have sub : caps122_3 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps122_3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 237 rfl .leaf job122 s122_3 rfl (by decide +kernel) (by decide +kernel)
def s122_4 := job122.block.steps[4]'(by decide +kernel)
def caps122_4 : List (ℕ×ℕ) := [(9,4)]
theorem s122_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job122 s122_4 := by
  have sub : caps122_4 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps122_4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 237 rfl .leaf job122 s122_4 rfl (by decide +kernel) (by decide +kernel)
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
end
end ClosedCusp.Dyadic236.Exec
