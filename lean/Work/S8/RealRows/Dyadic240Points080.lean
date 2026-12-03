import S8.RealRows.Dyadic240Plan
import S8.RealRows.Bank293Row240Block0
import S8.RealRows.Bank293Row240Block1
import RowWheel
import S9High.Substep
import S8.RealRows.Bank293Row240Block2
import S8.RealRows.CommonWheel240All
import S8.RealRows.Bank293Row240Block3
import CapsGroup97
import Caps67u4
import Caps67u1
import CapsGroup127
import S8.RealRows.Bank293Row240Block4
import CapsGroup109
import S8.RealRows.Dyadic240Wheel160
namespace ClosedCusp.Dyadic240.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s80_0 := job80.block.steps[0]'(by decide +kernel)
theorem s80_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job80 s80_0 := ClosedCusp.Dyadic240.Wheel.B80S0.paid

def s80_1 := job80.block.steps[1]'(by decide +kernel)
theorem s80_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job80 s80_1 := ClosedCusp.Dyadic240.Wheel.B80S1.paid

def s80_2 := job80.block.steps[2]'(by decide +kernel)
theorem s80_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job80 s80_2 := ClosedCusp.Dyadic240.Wheel.B80S2.paid

def s80_3 := job80.block.steps[3]'(by decide +kernel)
theorem s80_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job80 s80_3 := ClosedCusp.Dyadic240.Wheel.B80S3.paid

def s80_4 := job80.block.steps[4]'(by decide +kernel)
theorem s80_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job80 s80_4 := ClosedCusp.Dyadic240.Wheel.B80S4.paid

def s80_5 := job80.block.steps[5]'(by decide +kernel)
theorem s80_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job80 s80_5 := ClosedCusp.Dyadic240.Wheel.B80S5.paid

theorem paid80 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job80.block.steps, PrimeHeightJob r job80 s := by
  intro s hs
  change s∈[s80_0,s80_1,s80_2,s80_3,s80_4,s80_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s80_0_paid pe
  · exact s80_1_paid pe
  · exact s80_2_paid pe
  · exact s80_3_paid pe
  · exact s80_4_paid pe
  · exact s80_5_paid pe
#print axioms paid80
def s81_0 := job81.block.steps[0]'(by decide +kernel)
theorem s81_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job81 s81_0 := ClosedCusp.Dyadic240.Wheel.B81S0.paid

def s81_1 := job81.block.steps[1]'(by decide +kernel)
theorem s81_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job81 s81_1 := ClosedCusp.Dyadic240.Wheel.B81S1.paid

def s81_2 := job81.block.steps[2]'(by decide +kernel)
theorem s81_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job81 s81_2 := ClosedCusp.Dyadic240.Wheel.B81S2.paid

def s81_3 := job81.block.steps[3]'(by decide +kernel)
theorem s81_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job81 s81_3 := ClosedCusp.Dyadic240.Wheel.B81S3.paid

def s81_4 := job81.block.steps[4]'(by decide +kernel)
theorem s81_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job81 s81_4 := ClosedCusp.Dyadic240.Wheel.B81S4.paid

theorem paid81 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job81.block.steps, PrimeHeightJob r job81 s := by
  intro s hs
  change s∈[s81_0,s81_1,s81_2,s81_3,s81_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s81_0_paid pe
  · exact s81_1_paid pe
  · exact s81_2_paid pe
  · exact s81_3_paid pe
  · exact s81_4_paid pe
#print axioms paid81
def s82_0 := job82.block.steps[0]'(by decide +kernel)
theorem s82_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job82 s82_0 := ClosedCusp.Dyadic240.Wheel.B82S0.paid

def s82_1 := job82.block.steps[1]'(by decide +kernel)
theorem s82_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job82 s82_1 := ClosedCusp.Dyadic240.Wheel.B82S1.paid

def s82_2 := job82.block.steps[2]'(by decide +kernel)
theorem s82_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job82 s82_2 := ClosedCusp.Dyadic240.Wheel.B82S2.paid

def s82_3 := job82.block.steps[3]'(by decide +kernel)
theorem s82_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job82 s82_3 := ClosedCusp.Dyadic240.Wheel.B82S3.paid

def s82_4 := job82.block.steps[4]'(by decide +kernel)
theorem s82_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job82 s82_4 := ClosedCusp.Dyadic240.Wheel.B82S4.paid

theorem paid82 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job82.block.steps, PrimeHeightJob r job82 s := by
  intro s hs
  change s∈[s82_0,s82_1,s82_2,s82_3,s82_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s82_0_paid pe
  · exact s82_1_paid pe
  · exact s82_2_paid pe
  · exact s82_3_paid pe
  · exact s82_4_paid pe
#print axioms paid82
def s83_0 := job83.block.steps[0]'(by decide +kernel)
theorem s83_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job83 s83_0 := ClosedCusp.Dyadic240.Wheel.B83S0.paid

def s83_1 := job83.block.steps[1]'(by decide +kernel)
theorem s83_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job83 s83_1 := ClosedCusp.Dyadic240.Wheel.B83S1.paid

def s83_2 := job83.block.steps[2]'(by decide +kernel)
theorem s83_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job83 s83_2 := ClosedCusp.Dyadic240.Wheel.B83S2.paid

def s83_3 := job83.block.steps[3]'(by decide +kernel)
theorem s83_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job83 s83_3 := ClosedCusp.Dyadic240.Wheel.B83S3.paid

def s83_4 := job83.block.steps[4]'(by decide +kernel)
theorem s83_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job83 s83_4 := ClosedCusp.Dyadic240.Wheel.B83S4.paid

theorem paid83 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job83.block.steps, PrimeHeightJob r job83 s := by
  intro s hs
  change s∈[s83_0,s83_1,s83_2,s83_3,s83_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s83_0_paid pe
  · exact s83_1_paid pe
  · exact s83_2_paid pe
  · exact s83_3_paid pe
  · exact s83_4_paid pe
#print axioms paid83
end
end ClosedCusp.Dyadic240.Exec
