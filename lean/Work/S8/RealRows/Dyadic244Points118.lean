import S8.RealRows.Dyadic244Plan
import S8.RealRows.Bank293Row244Block0
import S8.RealRows.Bank293Row244Block1
import RowWheel
import S9High.Substep
import S8.RealRows.Bank293Row244Block2
import CapsGroup127
import CapsGroup113
import CapsGroup109
import Caps73u10
import Caps73u4
import S8.RealRows.CommonWheel244All
import Caps67u4
import CapsGroup97
import Caps67u1
import S8.RealRows.Dyadic244Wheel280
namespace ClosedCusp.Dyadic244.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s118_0 := job118.block.steps[0]'(by decide +kernel)
theorem s118_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job118 s118_0 := ClosedCusp.Dyadic244.Wheel.B118S0.paid

def s118_1 := job118.block.steps[1]'(by decide +kernel)
theorem s118_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job118 s118_1 := ClosedCusp.Dyadic244.Wheel.B118S1.paid

def s118_2 := job118.block.steps[2]'(by decide +kernel)
def caps118_2 : List (ℕ×ℕ) := [(22,7)]
theorem s118_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job118 s118_2 := ClosedCusp.Dyadic244.Wheel.B118S2.paid

def s118_3 := job118.block.steps[3]'(by decide +kernel)
def caps118_3 : List (ℕ×ℕ) := [(21,7)]
theorem s118_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job118 s118_3 := ClosedCusp.Dyadic244.Wheel.B118S3.paid

def s118_4 := job118.block.steps[4]'(by decide +kernel)
def caps118_4 : List (ℕ×ℕ) := [(21,7)]
theorem s118_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job118 s118_4 := ClosedCusp.Dyadic244.Wheel.B118S4.paid

def s118_5 := job118.block.steps[5]'(by decide +kernel)
def caps118_5 : List (ℕ×ℕ) := [(21,7)]
theorem s118_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job118 s118_5 := ClosedCusp.Dyadic244.Wheel.B118S5.paid

theorem paid118 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job118.block.steps, PrimeHeightJob r job118 s := by
  intro s hs
  change s∈[s118_0,s118_1,s118_2,s118_3,s118_4,s118_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s118_0_paid pe
  · exact s118_1_paid pe
  · exact s118_2_paid pe
  · exact s118_3_paid pe
  · exact s118_4_paid pe
  · exact s118_5_paid pe
#print axioms paid118
def s119_0 := job119.block.steps[0]'(by decide +kernel)
def caps119_0 : List (ℕ×ℕ) := [(21,7)]
theorem s119_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job119 s119_0 := ClosedCusp.Dyadic244.Wheel.B119S0.paid

def s119_1 := job119.block.steps[1]'(by decide +kernel)
theorem s119_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job119 s119_1 := ClosedCusp.Dyadic244.Wheel.B119S1.paid

def s119_2 := job119.block.steps[2]'(by decide +kernel)
theorem s119_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job119 s119_2 := ClosedCusp.Dyadic244.Wheel.B119S2.paid

def s119_3 := job119.block.steps[3]'(by decide +kernel)
def caps119_3 : List (ℕ×ℕ) := [(21,7)]
theorem s119_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job119 s119_3 := ClosedCusp.Dyadic244.Wheel.B119S3.paid

def s119_4 := job119.block.steps[4]'(by decide +kernel)
def caps119_4 : List (ℕ×ℕ) := [(21,7)]
theorem s119_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job119 s119_4 := ClosedCusp.Dyadic244.Wheel.B119S4.paid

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
theorem s120_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job120 s120_0 := ClosedCusp.Dyadic244.Wheel.B120S0.paid

def s120_1 := job120.block.steps[1]'(by decide +kernel)
theorem s120_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job120 s120_1 := ClosedCusp.Dyadic244.Wheel.B120S1.paid

def s120_2 := job120.block.steps[2]'(by decide +kernel)
theorem s120_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job120 s120_2 := ClosedCusp.Dyadic244.Wheel.B120S2.paid

def s120_3 := job120.block.steps[3]'(by decide +kernel)
theorem s120_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job120 s120_3 := ClosedCusp.Dyadic244.Wheel.B120S3.paid

def s120_4 := job120.block.steps[4]'(by decide +kernel)
def caps120_4 : List (ℕ×ℕ) := [(14,5)]
theorem s120_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job120 s120_4 := ClosedCusp.Dyadic244.Wheel.B120S4.paid

def s120_5 := job120.block.steps[5]'(by decide +kernel)
def caps120_5 : List (ℕ×ℕ) := [(14,5)]
theorem s120_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job120 s120_5 := ClosedCusp.Dyadic244.Wheel.B120S5.paid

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
def caps121_0 : List (ℕ×ℕ) := [(13,5),(14,5)]
theorem s121_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job121 s121_0 := ClosedCusp.Dyadic244.Wheel.B121S0.paid

def s121_1 := job121.block.steps[1]'(by decide +kernel)
def caps121_1 : List (ℕ×ℕ) := [(12,4),(13,5)]
theorem s121_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job121 s121_1 := by
  have sub : caps121_1 ⊆ Caps109u1.bounds := List.Sublist.subset ((by decide +kernel) : caps121_1.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    r context.adm context.deg 247 rfl .leaf job121 s121_1 rfl (by decide +kernel) (by decide +kernel)
def s121_2 := job121.block.steps[2]'(by decide +kernel)
theorem s121_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job121 s121_2 := by
  have src := CommonWheel244All.paid (121,2) (by decide +kernel) ActualS8Row244.job121 (ActualS8Row244.job121.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s121_3 := job121.block.steps[3]'(by decide +kernel)
theorem s121_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job121 s121_3 := by
  have src := CommonWheel244All.paid (121,3) (by decide +kernel) ActualS8Row244.job121 (ActualS8Row244.job121.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s121_4 := job121.block.steps[4]'(by decide +kernel)
theorem s121_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job121 s121_4 := by
  have src := CommonWheel244All.paid (121,4) (by decide +kernel) ActualS8Row244.job121 (ActualS8Row244.job121.block.steps[4]'(by decide +kernel)) rfl rfl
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
end
end ClosedCusp.Dyadic244.Exec
