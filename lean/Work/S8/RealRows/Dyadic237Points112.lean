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
def s112_0 := job112.block.steps[0]'(by decide +kernel)
theorem s112_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_0 := Bank293Row237.Collected.Block112.K0.paid
def s112_1 := job112.block.steps[1]'(by decide +kernel)
theorem s112_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_1 := ClosedCusp.Dyadic237.Wheel.B112S1.paid

def s112_2 := job112.block.steps[2]'(by decide +kernel)
theorem s112_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_2 := Bank293Row237.Collected.Block112.K2.paid
def s112_3 := job112.block.steps[3]'(by decide +kernel)
theorem s112_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_3 := ClosedCusp.Dyadic237.Wheel.B112S3.paid

def s112_4 := job112.block.steps[4]'(by decide +kernel)
theorem s112_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_4 := Bank293Row237.Collected.Block112.K4.paid
theorem paid112 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job112.block.steps, PrimeHeightJob r job112 s := by
  intro s hs
  change s∈[s112_0,s112_1,s112_2,s112_3,s112_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s112_0_paid pe
  · exact s112_1_paid pe
  · exact s112_2_paid pe
  · exact s112_3_paid pe
  · exact s112_4_paid pe
#print axioms paid112
def s113_0 := job113.block.steps[0]'(by decide +kernel)
theorem s113_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_0 := ClosedCusp.Dyadic237.Wheel.B113S0.paid

def s113_1 := job113.block.steps[1]'(by decide +kernel)
theorem s113_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_1 := ClosedCusp.Dyadic237.Wheel.B113S1.paid

def s113_2 := job113.block.steps[2]'(by decide +kernel)
theorem s113_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_2 := ClosedCusp.Dyadic237.Wheel.B113S2.paid

def s113_3 := job113.block.steps[3]'(by decide +kernel)
theorem s113_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_3 := ClosedCusp.Dyadic237.Wheel.B113S3.paid

def s113_4 := job113.block.steps[4]'(by decide +kernel)
theorem s113_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_4 := Bank293Row237.Collected.Block113.K4.paid
def s113_5 := job113.block.steps[5]'(by decide +kernel)
theorem s113_5_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_5 := ClosedCusp.Dyadic237.Wheel.B113S5.paid

theorem paid113 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job113.block.steps, PrimeHeightJob r job113 s := by
  intro s hs
  change s∈[s113_0,s113_1,s113_2,s113_3,s113_4,s113_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s113_0_paid pe
  · exact s113_1_paid pe
  · exact s113_2_paid pe
  · exact s113_3_paid pe
  · exact s113_4_paid pe
  · exact s113_5_paid pe
#print axioms paid113
def s114_0 := job114.block.steps[0]'(by decide +kernel)
theorem s114_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job114 s114_0 := ClosedCusp.Dyadic237.Wheel.B114S0.paid

def s114_1 := job114.block.steps[1]'(by decide +kernel)
theorem s114_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job114 s114_1 := ClosedCusp.Dyadic237.Wheel.B114S1.paid

def s114_2 := job114.block.steps[2]'(by decide +kernel)
theorem s114_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job114 s114_2 := ClosedCusp.Dyadic237.Wheel.B114S2.paid

def s114_3 := job114.block.steps[3]'(by decide +kernel)
theorem s114_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job114 s114_3 := Bank293Row237.Collected.Block114.K3.paid
def s114_4 := job114.block.steps[4]'(by decide +kernel)
theorem s114_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job114 s114_4 := ClosedCusp.Dyadic237.Wheel.B114S4.paid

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
theorem s115_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job115 s115_0 := ClosedCusp.Dyadic237.Wheel.B115S0.paid

def s115_1 := job115.block.steps[1]'(by decide +kernel)
theorem s115_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job115 s115_1 := Bank293Row237.Collected.Block115.K1.paid
def s115_2 := job115.block.steps[2]'(by decide +kernel)
theorem s115_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job115 s115_2 := Bank293Row237.Collected.Block115.K2.paid
def s115_3 := job115.block.steps[3]'(by decide +kernel)
theorem s115_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job115 s115_3 := ClosedCusp.Dyadic237.Wheel.B115S3.paid

def s115_4 := job115.block.steps[4]'(by decide +kernel)
theorem s115_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job115 s115_4 := Bank293Row237.Collected.Block115.K4.paid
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
end
end ClosedCusp.Dyadic237.Exec
