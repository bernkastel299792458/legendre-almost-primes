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
namespace ClosedCusp.Dyadic237.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s116_0 := job116.block.steps[0]'(by decide +kernel)
theorem s116_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job116 s116_0 := ClosedCusp.Dyadic237.Wheel.B116S0.paid

def s116_1 := job116.block.steps[1]'(by decide +kernel)
theorem s116_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job116 s116_1 := ClosedCusp.Dyadic237.Wheel.B116S1.paid

def s116_2 := job116.block.steps[2]'(by decide +kernel)
theorem s116_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job116 s116_2 := ClosedCusp.Dyadic237.Wheel.B116S2.paid

def s116_3 := job116.block.steps[3]'(by decide +kernel)
theorem s116_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job116 s116_3 := Bank293Row237.Collected.Block116.K3.paid
def s116_4 := job116.block.steps[4]'(by decide +kernel)
theorem s116_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job116 s116_4 := ClosedCusp.Dyadic237.Wheel.B116S4.paid

def s116_5 := job116.block.steps[5]'(by decide +kernel)
def caps116_5 : List (ℕ×ℕ) := [(90,21)]
theorem s116_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job116 s116_5 := ClosedCusp.Dyadic237.Wheel.B116S5.paid

theorem paid116 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job116.block.steps, PrimeHeightJob r job116 s := by
  intro s hs
  change s∈[s116_0,s116_1,s116_2,s116_3,s116_4,s116_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s116_0_paid pe
  · exact s116_1_paid pe
  · exact s116_2_paid pe
  · exact s116_3_paid pe
  · exact s116_4_paid pe
  · exact s116_5_paid pe
#print axioms paid116
def s117_0 := job117.block.steps[0]'(by decide +kernel)
theorem s117_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job117 s117_0 := ClosedCusp.Dyadic237.Wheel.B117S0.paid

def s117_1 := job117.block.steps[1]'(by decide +kernel)
theorem s117_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job117 s117_1 := ClosedCusp.Dyadic237.Wheel.B117S1.paid

def s117_2 := job117.block.steps[2]'(by decide +kernel)
theorem s117_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job117 s117_2 := ClosedCusp.Dyadic237.Wheel.B117S2.paid

def s117_3 := job117.block.steps[3]'(by decide +kernel)
theorem s117_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job117 s117_3 := ClosedCusp.Dyadic237.Wheel.B117S3.paid

def s117_4 := job117.block.steps[4]'(by decide +kernel)
def caps117_4 : List (ℕ×ℕ) := [(21,7)]
theorem s117_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job117 s117_4 := ClosedCusp.Dyadic237.Wheel.B117S4.paid

theorem paid117 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job117.block.steps, PrimeHeightJob r job117 s := by
  intro s hs
  change s∈[s117_0,s117_1,s117_2,s117_3,s117_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s117_0_paid pe
  · exact s117_1_paid pe
  · exact s117_2_paid pe
  · exact s117_3_paid pe
  · exact s117_4_paid pe
#print axioms paid117
def s118_0 := job118.block.steps[0]'(by decide +kernel)
def caps118_0 : List (ℕ×ℕ) := [(21,7)]
theorem s118_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job118 s118_0 := ClosedCusp.Dyadic237.Wheel.B118S0.paid

def s118_1 := job118.block.steps[1]'(by decide +kernel)
def caps118_1 : List (ℕ×ℕ) := [(21,7)]
theorem s118_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job118 s118_1 := ClosedCusp.Dyadic237.Wheel.B118S1.paid

def s118_2 := job118.block.steps[2]'(by decide +kernel)
theorem s118_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job118 s118_2 := ClosedCusp.Dyadic237.Wheel.B118S2.paid

def s118_3 := job118.block.steps[3]'(by decide +kernel)
theorem s118_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job118 s118_3 := ClosedCusp.Dyadic237.Wheel.B118S3.paid

def s118_4 := job118.block.steps[4]'(by decide +kernel)
theorem s118_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job118 s118_4 := ClosedCusp.Dyadic237.Wheel.B118S4.paid

def s118_5 := job118.block.steps[5]'(by decide +kernel)
def caps118_5 : List (ℕ×ℕ) := [(21,7)]
theorem s118_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job118 s118_5 := ClosedCusp.Dyadic237.Wheel.B118S5.paid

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
theorem s119_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job119 s119_0 := ClosedCusp.Dyadic237.Wheel.B119S0.paid

def s119_1 := job119.block.steps[1]'(by decide +kernel)
theorem s119_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job119 s119_1 := ClosedCusp.Dyadic237.Wheel.B119S1.paid

def s119_2 := job119.block.steps[2]'(by decide +kernel)
theorem s119_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job119 s119_2 := Bank293Row237.Collected.Block119.K2.paid
def s119_3 := job119.block.steps[3]'(by decide +kernel)
theorem s119_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job119 s119_3 := ClosedCusp.Dyadic237.Wheel.B119S3.paid

def s119_4 := job119.block.steps[4]'(by decide +kernel)
theorem s119_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job119 s119_4 := ClosedCusp.Dyadic237.Wheel.B119S4.paid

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
end
end ClosedCusp.Dyadic237.Exec
