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
import S8.RealRows.Dyadic247Wheel240
import S8.RealRows.Dyadic247Wheel280
namespace ClosedCusp.Dyadic247.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s114_0 := job114.block.steps[0]'(by decide +kernel)
theorem s114_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job114 s114_0 := ClosedCusp.Dyadic247.Wheel.B114S0.paid

def s114_1 := job114.block.steps[1]'(by decide +kernel)
theorem s114_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job114 s114_1 := Bank293Row247.Collected.Block114.K1.paid
def s114_2 := job114.block.steps[2]'(by decide +kernel)
theorem s114_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job114 s114_2 := ClosedCusp.Dyadic247.Wheel.B114S2.paid

def s114_3 := job114.block.steps[3]'(by decide +kernel)
theorem s114_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job114 s114_3 := Bank293Row247.Collected.Block114.K3.paid
def s114_4 := job114.block.steps[4]'(by decide +kernel)
theorem s114_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job114 s114_4 := ClosedCusp.Dyadic247.Wheel.B114S4.paid

theorem paid114 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job114.block.steps, PrimeHeightJob r job114 s := by
  intro s hs
  change s∈[s114_0,s114_1,s114_2,s114_3,s114_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s114_0_paid pe
  · exact s114_1_paid pe
  · exact s114_2_paid pe
  · exact s114_3_paid pe
  · exact s114_4_paid pe
#print axioms paid114
def s115_0 := job115.block.steps[0]'(by decide +kernel)
theorem s115_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job115 s115_0 := ClosedCusp.Dyadic247.Wheel.B115S0.paid

def s115_1 := job115.block.steps[1]'(by decide +kernel)
theorem s115_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job115 s115_1 := ClosedCusp.Dyadic247.Wheel.B115S1.paid

def s115_2 := job115.block.steps[2]'(by decide +kernel)
theorem s115_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job115 s115_2 := Bank293Row247.Collected.Block115.K2.paid
def s115_3 := job115.block.steps[3]'(by decide +kernel)
theorem s115_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job115 s115_3 := Bank293Row247.Collected.Block115.K3.paid
def s115_4 := job115.block.steps[4]'(by decide +kernel)
theorem s115_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job115 s115_4 := Bank293Row247.Collected.Block115.K4.paid
theorem paid115 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job115.block.steps, PrimeHeightJob r job115 s := by
  intro s hs
  change s∈[s115_0,s115_1,s115_2,s115_3,s115_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s115_0_paid pe
  · exact s115_1_paid pe
  · exact s115_2_paid pe
  · exact s115_3_paid pe
  · exact s115_4_paid pe
#print axioms paid115
def s116_0 := job116.block.steps[0]'(by decide +kernel)
theorem s116_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job116 s116_0 := ClosedCusp.Dyadic247.Wheel.B116S0.paid

def s116_1 := job116.block.steps[1]'(by decide +kernel)
theorem s116_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job116 s116_1 := Bank293Row247.Collected.Block116.K1.paid
def s116_2 := job116.block.steps[2]'(by decide +kernel)
theorem s116_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job116 s116_2 := ClosedCusp.Dyadic247.Wheel.B116S2.paid

def s116_3 := job116.block.steps[3]'(by decide +kernel)
theorem s116_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job116 s116_3 := Bank293Row247.Collected.Block116.K3.paid
def s116_4 := job116.block.steps[4]'(by decide +kernel)
theorem s116_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job116 s116_4 := ClosedCusp.Dyadic247.Wheel.B116S4.paid

def s116_5 := job116.block.steps[5]'(by decide +kernel)
def caps116_5 : List (ℕ×ℕ) := [(90,21)]
theorem s116_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job116 s116_5 := ClosedCusp.Dyadic247.Wheel.B116S5.paid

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
theorem s117_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job117 s117_0 := ClosedCusp.Dyadic247.Wheel.B117S0.paid

def s117_1 := job117.block.steps[1]'(by decide +kernel)
theorem s117_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job117 s117_1 := ClosedCusp.Dyadic247.Wheel.B117S1.paid

def s117_2 := job117.block.steps[2]'(by decide +kernel)
theorem s117_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job117 s117_2 := Bank293Row247.Collected.Block117.K2.paid
def s117_3 := job117.block.steps[3]'(by decide +kernel)
theorem s117_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job117 s117_3 := ClosedCusp.Dyadic247.Wheel.B117S3.paid

def s117_4 := job117.block.steps[4]'(by decide +kernel)
theorem s117_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job117 s117_4 := ClosedCusp.Dyadic247.Wheel.B117S4.paid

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
end
end ClosedCusp.Dyadic247.Exec
