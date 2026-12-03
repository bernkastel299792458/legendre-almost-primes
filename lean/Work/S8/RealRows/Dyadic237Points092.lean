import S8.RealRows.Dyadic237Plan
import S8.RealRows.Funded237
import RowWheel
import Caps67u4
import CapsGroup113
import S8.RealRows.CommonWheel237All
import CapsGroup127
import Caps67u1
import CapsGroup97
import CapsGroup109
import S8.RealRows.Dyadic237Wheel200
import S8.RealRows.Dyadic237Wheel240
namespace ClosedCusp.Dyadic237.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s92_0 := job92.block.steps[0]'(by decide +kernel)
def caps92_0 : List (ℕ×ℕ) := [(1542,273),(1568,278),(1602,283),(1650,289),(1696,297),(1722,300)]
theorem s92_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job92 s92_0 := ClosedCusp.Dyadic237.Wheel.B92S0.paid

def s92_1 := job92.block.steps[1]'(by decide +kernel)
def caps92_1 : List (ℕ×ℕ) := [(1530,266),(1535,267),(1552,275),(1562,276),(1566,277),(1568,278),(1580,280),(1584,281),(1602,283),(1606,284),(1622,286),(1636,288),(1652,290)]
theorem s92_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job92 s92_1 := ClosedCusp.Dyadic237.Wheel.B92S1.paid

def s92_2 := job92.block.steps[2]'(by decide +kernel)
def caps92_2 : List (ℕ×ℕ) := [(1476,257),(1502,263),(1535,267),(1546,274),(1562,276),(1572,279),(1584,281),(1602,283),(1610,285)]
theorem s92_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job92 s92_2 := ClosedCusp.Dyadic237.Wheel.B92S2.paid

def s92_3 := job92.block.steps[3]'(by decide +kernel)
def caps92_3 : List (ℕ×ℕ) := [(1398,244),(1436,250),(1476,257),(1512,264),(1535,267),(1552,275),(1568,278)]
theorem s92_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job92 s92_3 := ClosedCusp.Dyadic237.Wheel.B92S3.paid

def s92_4 := job92.block.steps[4]'(by decide +kernel)
theorem s92_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job92 s92_4 := ClosedCusp.Dyadic237.Wheel.B92S4.paid

theorem paid92 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job92.block.steps, PrimeHeightJob r job92 s := by
  intro s hs
  change s∈[s92_0,s92_1,s92_2,s92_3,s92_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s92_0_paid pe
  · exact s92_1_paid pe
  · exact s92_2_paid pe
  · exact s92_3_paid pe
  · exact s92_4_paid pe
#print axioms paid92
def s93_0 := job93.block.steps[0]'(by decide +kernel)
theorem s93_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job93 s93_0 := ClosedCusp.Dyadic237.Wheel.B93S0.paid

def s93_1 := job93.block.steps[1]'(by decide +kernel)
theorem s93_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job93 s93_1 := ClosedCusp.Dyadic237.Wheel.B93S1.paid

def s93_2 := job93.block.steps[2]'(by decide +kernel)
theorem s93_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job93 s93_2 := ClosedCusp.Dyadic237.Wheel.B93S2.paid

def s93_3 := job93.block.steps[3]'(by decide +kernel)
theorem s93_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job93 s93_3 := ClosedCusp.Dyadic237.Wheel.B93S3.paid

def s93_4 := job93.block.steps[4]'(by decide +kernel)
theorem s93_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job93 s93_4 := ClosedCusp.Dyadic237.Wheel.B93S4.paid

theorem paid93 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job93.block.steps, PrimeHeightJob r job93 s := by
  intro s hs
  change s∈[s93_0,s93_1,s93_2,s93_3,s93_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s93_0_paid pe
  · exact s93_1_paid pe
  · exact s93_2_paid pe
  · exact s93_3_paid pe
  · exact s93_4_paid pe
#print axioms paid93
def s94_0 := job94.block.steps[0]'(by decide +kernel)
theorem s94_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job94 s94_0 := ClosedCusp.Dyadic237.Wheel.B94S0.paid

def s94_1 := job94.block.steps[1]'(by decide +kernel)
theorem s94_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job94 s94_1 := ClosedCusp.Dyadic237.Wheel.B94S1.paid

def s94_2 := job94.block.steps[2]'(by decide +kernel)
theorem s94_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job94 s94_2 := ClosedCusp.Dyadic237.Wheel.B94S2.paid

def s94_3 := job94.block.steps[3]'(by decide +kernel)
theorem s94_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job94 s94_3 := ClosedCusp.Dyadic237.Wheel.B94S3.paid

def s94_4 := job94.block.steps[4]'(by decide +kernel)
theorem s94_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job94 s94_4 := ClosedCusp.Dyadic237.Wheel.B94S4.paid

def s94_5 := job94.block.steps[5]'(by decide +kernel)
theorem s94_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job94 s94_5 := ClosedCusp.Dyadic237.Wheel.B94S5.paid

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
theorem s95_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job95 s95_0 := ClosedCusp.Dyadic237.Wheel.B95S0.paid

def s95_1 := job95.block.steps[1]'(by decide +kernel)
theorem s95_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job95 s95_1 := ClosedCusp.Dyadic237.Wheel.B95S1.paid

def s95_2 := job95.block.steps[2]'(by decide +kernel)
theorem s95_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job95 s95_2 := ClosedCusp.Dyadic237.Wheel.B95S2.paid

def s95_3 := job95.block.steps[3]'(by decide +kernel)
theorem s95_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job95 s95_3 := ClosedCusp.Dyadic237.Wheel.B95S3.paid

def s95_4 := job95.block.steps[4]'(by decide +kernel)
theorem s95_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job95 s95_4 := ClosedCusp.Dyadic237.Wheel.B95S4.paid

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
end
end ClosedCusp.Dyadic237.Exec
