import S8.RealRows.Dyadic250Plan
import S8.RealRows.Bank293Row250Block0
import RowWheel
import S9High.Substep
import S8.RealRows.Bank293Row250Block1
import S8.RealRows.Bank293Row250Block2
import CapsGroup113
import CapsGroup109
import CapsGroup127
import S8.RealRows.CommonWheel250All
import Caps67u1
import S8.RealRows.Bank293Row250Block3
import S8.RealRows.Dyadic250Wheel280
namespace ClosedCusp.Dyadic250.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s150_0 := job150.block.steps[0]'(by decide +kernel)
theorem s150_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job150 s150_0 := ClosedCusp.Dyadic250.Wheel.B150S0.paid

def s150_1 := job150.block.steps[1]'(by decide +kernel)
theorem s150_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job150 s150_1 := ClosedCusp.Dyadic250.Wheel.B150S1.paid

def s150_2 := job150.block.steps[2]'(by decide +kernel)
theorem s150_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job150 s150_2 := ClosedCusp.Dyadic250.Wheel.B150S2.paid

def s150_3 := job150.block.steps[3]'(by decide +kernel)
theorem s150_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job150 s150_3 := Bank293Row250.Collected.Block150.K3.paid
def s150_4 := job150.block.steps[4]'(by decide +kernel)
theorem s150_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job150 s150_4 := ClosedCusp.Dyadic250.Wheel.B150S4.paid

theorem paid150 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job150.block.steps, PrimeHeightJob r job150 s := by
  intro s hs
  change s∈[s150_0,s150_1,s150_2,s150_3,s150_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s150_0_paid pe
  · exact s150_1_paid pe
  · exact s150_2_paid pe
  · exact s150_3_paid pe
  · exact s150_4_paid pe
#print axioms paid150
def s151_0 := job151.block.steps[0]'(by decide +kernel)
theorem s151_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job151 s151_0 := ClosedCusp.Dyadic250.Wheel.B151S0.paid

def s151_1 := job151.block.steps[1]'(by decide +kernel)
theorem s151_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job151 s151_1 := ClosedCusp.Dyadic250.Wheel.B151S1.paid

def s151_2 := job151.block.steps[2]'(by decide +kernel)
theorem s151_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job151 s151_2 := Bank293Row250.Collected.Block151.K2.paid
def s151_3 := job151.block.steps[3]'(by decide +kernel)
theorem s151_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job151 s151_3 := Bank293Row250.Collected.Block151.K3.paid
def s151_4 := job151.block.steps[4]'(by decide +kernel)
theorem s151_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job151 s151_4 := Bank293Row250.Collected.Block151.K4.paid
def s151_5 := job151.block.steps[5]'(by decide +kernel)
def caps151_5 : List (ℕ×ℕ) := [(90,21)]
theorem s151_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job151 s151_5 := ClosedCusp.Dyadic250.Wheel.B151S5.paid

theorem paid151 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job151.block.steps, PrimeHeightJob r job151 s := by
  intro s hs
  change s∈[s151_0,s151_1,s151_2,s151_3,s151_4,s151_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s151_0_paid pe
  · exact s151_1_paid pe
  · exact s151_2_paid pe
  · exact s151_3_paid pe
  · exact s151_4_paid pe
  · exact s151_5_paid pe
#print axioms paid151
def s152_0 := job152.block.steps[0]'(by decide +kernel)
theorem s152_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job152 s152_0 := ClosedCusp.Dyadic250.Wheel.B152S0.paid

def s152_1 := job152.block.steps[1]'(by decide +kernel)
theorem s152_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job152 s152_1 := ClosedCusp.Dyadic250.Wheel.B152S1.paid

def s152_2 := job152.block.steps[2]'(by decide +kernel)
theorem s152_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job152 s152_2 := Bank293Row250.Collected.Block152.K2.paid
def s152_3 := job152.block.steps[3]'(by decide +kernel)
theorem s152_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job152 s152_3 := ClosedCusp.Dyadic250.Wheel.B152S3.paid

def s152_4 := job152.block.steps[4]'(by decide +kernel)
theorem s152_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job152 s152_4 := ClosedCusp.Dyadic250.Wheel.B152S4.paid

theorem paid152 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job152.block.steps, PrimeHeightJob r job152 s := by
  intro s hs
  change s∈[s152_0,s152_1,s152_2,s152_3,s152_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s152_0_paid pe
  · exact s152_1_paid pe
  · exact s152_2_paid pe
  · exact s152_3_paid pe
  · exact s152_4_paid pe
#print axioms paid152
def s153_0 := job153.block.steps[0]'(by decide +kernel)
theorem s153_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job153 s153_0 := ClosedCusp.Dyadic250.Wheel.B153S0.paid

def s153_1 := job153.block.steps[1]'(by decide +kernel)
theorem s153_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job153 s153_1 := ClosedCusp.Dyadic250.Wheel.B153S1.paid

def s153_2 := job153.block.steps[2]'(by decide +kernel)
theorem s153_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job153 s153_2 := ClosedCusp.Dyadic250.Wheel.B153S2.paid

def s153_3 := job153.block.steps[3]'(by decide +kernel)
def caps153_3 : List (ℕ×ℕ) := [(22,7)]
theorem s153_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job153 s153_3 := ClosedCusp.Dyadic250.Wheel.B153S3.paid

def s153_4 := job153.block.steps[4]'(by decide +kernel)
def caps153_4 : List (ℕ×ℕ) := [(21,7)]
theorem s153_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job153 s153_4 := ClosedCusp.Dyadic250.Wheel.B153S4.paid

def s153_5 := job153.block.steps[5]'(by decide +kernel)
def caps153_5 : List (ℕ×ℕ) := [(21,7)]
theorem s153_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job153 s153_5 := ClosedCusp.Dyadic250.Wheel.B153S5.paid

theorem paid153 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job153.block.steps, PrimeHeightJob r job153 s := by
  intro s hs
  change s∈[s153_0,s153_1,s153_2,s153_3,s153_4,s153_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s153_0_paid pe
  · exact s153_1_paid pe
  · exact s153_2_paid pe
  · exact s153_3_paid pe
  · exact s153_4_paid pe
  · exact s153_5_paid pe
#print axioms paid153
end
end ClosedCusp.Dyadic250.Exec
