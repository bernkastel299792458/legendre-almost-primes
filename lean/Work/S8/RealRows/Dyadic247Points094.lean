import S8.RealRows.Dyadic247Plan
import S8.RealRows.Funded247
import RowWheel
import Caps67u4
import Caps73u4
import Caps67u1
import CapsGroup113
import S8.RealRows.CommonWheel247All
import CapsGroup127
import Caps73u1
import S8.RealRows.Dyadic247Wheel200
namespace ClosedCusp.Dyadic247.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s94_0 := job94.block.steps[0]'(by decide +kernel)
def caps94_0 : List (ℕ×ℕ) := [(1512,264),(1514,265),(1535,267),(1546,274),(1562,276),(1572,279),(1580,280),(1584,281),(1590,282),(1602,283),(1610,285),(1614,286)]
theorem s94_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job94 s94_0 := ClosedCusp.Dyadic247.Wheel.B94S0.paid

def s94_1 := job94.block.steps[1]'(by decide +kernel)
def caps94_1 : List (ℕ×ℕ) := [(1460,255),(1496,261),(1535,267),(1546,274),(1562,276),(1572,279),(1584,281),(1602,283)]
theorem s94_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job94 s94_1 := ClosedCusp.Dyadic247.Wheel.B94S1.paid

def s94_2 := job94.block.steps[2]'(by decide +kernel)
def caps94_2 : List (ℕ×ℕ) := [(1430,249),(1470,256),(1502,263),(1535,267),(1546,274),(1562,276)]
theorem s94_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job94 s94_2 := ClosedCusp.Dyadic247.Wheel.B94S2.paid

def s94_3 := job94.block.steps[3]'(by decide +kernel)
theorem s94_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job94 s94_3 := ClosedCusp.Dyadic247.Wheel.B94S3.paid

def s94_4 := job94.block.steps[4]'(by decide +kernel)
theorem s94_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job94 s94_4 := ClosedCusp.Dyadic247.Wheel.B94S4.paid

def s94_5 := job94.block.steps[5]'(by decide +kernel)
theorem s94_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job94 s94_5 := ClosedCusp.Dyadic247.Wheel.B94S5.paid

theorem paid94 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job94.block.steps, PrimeHeightJob r job94 s := by
  intro s hs
  change s∈[s94_0,s94_1,s94_2,s94_3,s94_4,s94_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s94_0_paid pe
  · exact s94_1_paid pe
  · exact s94_2_paid pe
  · exact s94_3_paid pe
  · exact s94_4_paid pe
  · exact s94_5_paid pe
#print axioms paid94
def s95_0 := job95.block.steps[0]'(by decide +kernel)
theorem s95_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job95 s95_0 := ClosedCusp.Dyadic247.Wheel.B95S0.paid

def s95_1 := job95.block.steps[1]'(by decide +kernel)
theorem s95_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job95 s95_1 := ClosedCusp.Dyadic247.Wheel.B95S1.paid

def s95_2 := job95.block.steps[2]'(by decide +kernel)
theorem s95_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job95 s95_2 := ClosedCusp.Dyadic247.Wheel.B95S2.paid

def s95_3 := job95.block.steps[3]'(by decide +kernel)
theorem s95_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job95 s95_3 := ClosedCusp.Dyadic247.Wheel.B95S3.paid

def s95_4 := job95.block.steps[4]'(by decide +kernel)
theorem s95_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job95 s95_4 := ClosedCusp.Dyadic247.Wheel.B95S4.paid

theorem paid95 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job95.block.steps, PrimeHeightJob r job95 s := by
  intro s hs
  change s∈[s95_0,s95_1,s95_2,s95_3,s95_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s95_0_paid pe
  · exact s95_1_paid pe
  · exact s95_2_paid pe
  · exact s95_3_paid pe
  · exact s95_4_paid pe
#print axioms paid95
def s96_0 := job96.block.steps[0]'(by decide +kernel)
theorem s96_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job96 s96_0 := ClosedCusp.Dyadic247.Wheel.B96S0.paid

def s96_1 := job96.block.steps[1]'(by decide +kernel)
theorem s96_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job96 s96_1 := ClosedCusp.Dyadic247.Wheel.B96S1.paid

def s96_2 := job96.block.steps[2]'(by decide +kernel)
theorem s96_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job96 s96_2 := ClosedCusp.Dyadic247.Wheel.B96S2.paid

def s96_3 := job96.block.steps[3]'(by decide +kernel)
theorem s96_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job96 s96_3 := ClosedCusp.Dyadic247.Wheel.B96S3.paid

def s96_4 := job96.block.steps[4]'(by decide +kernel)
theorem s96_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job96 s96_4 := ClosedCusp.Dyadic247.Wheel.B96S4.paid

def s96_5 := job96.block.steps[5]'(by decide +kernel)
theorem s96_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job96 s96_5 := ClosedCusp.Dyadic247.Wheel.B96S5.paid

theorem paid96 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job96.block.steps, PrimeHeightJob r job96 s := by
  intro s hs
  change s∈[s96_0,s96_1,s96_2,s96_3,s96_4,s96_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s96_0_paid pe
  · exact s96_1_paid pe
  · exact s96_2_paid pe
  · exact s96_3_paid pe
  · exact s96_4_paid pe
  · exact s96_5_paid pe
#print axioms paid96
def s97_0 := job97.block.steps[0]'(by decide +kernel)
theorem s97_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job97 s97_0 := ClosedCusp.Dyadic247.Wheel.B97S0.paid

def s97_1 := job97.block.steps[1]'(by decide +kernel)
theorem s97_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job97 s97_1 := ClosedCusp.Dyadic247.Wheel.B97S1.paid

def s97_2 := job97.block.steps[2]'(by decide +kernel)
theorem s97_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job97 s97_2 := by
  have src := CommonWheel247All.paid (97,2) (by decide +kernel) ActualS8Row247.job97 (ActualS8Row247.job97.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s97_3 := job97.block.steps[3]'(by decide +kernel)
theorem s97_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job97 s97_3 := by
  have src := CommonWheel247All.paid (97,3) (by decide +kernel) ActualS8Row247.job97 (ActualS8Row247.job97.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s97_4 := job97.block.steps[4]'(by decide +kernel)
theorem s97_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job97 s97_4 := by
  have src := CommonWheel247All.paid (97,4) (by decide +kernel) ActualS8Row247.job97 (ActualS8Row247.job97.block.steps[4]'(by decide +kernel)) rfl rfl
  exact src
theorem paid97 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job97.block.steps, PrimeHeightJob r job97 s := by
  intro s hs
  change s∈[s97_0,s97_1,s97_2,s97_3,s97_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s97_0_paid pe
  · exact s97_1_paid pe
  · exact s97_2_paid pe
  · exact s97_3_paid pe
  · exact s97_4_paid pe
#print axioms paid97
end
end ClosedCusp.Dyadic247.Exec
