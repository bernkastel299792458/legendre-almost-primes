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
import S8.RealRows.Dyadic240Wheel200
namespace ClosedCusp.Dyadic240.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s92_0 := job92.block.steps[0]'(by decide +kernel)
theorem s92_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job92 s92_0 := ClosedCusp.Dyadic240.Wheel.B92S0.paid

def s92_1 := job92.block.steps[1]'(by decide +kernel)
def caps92_1 : List (ℕ×ℕ) := [(1622,286),(1650,289),(1682,294),(1706,299),(1726,301),(1742,304),(1750,305),(1756,306),(1770,309),(1782,312),(1802,314),(1820,318),(1830,321),(1850,323),(1866,325)]
theorem s92_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job92 s92_1 := by
  have sub : caps92_1 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps92_1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 244 rfl (.slab .leaf .leaf) job92 s92_1 rfl (by decide +kernel) (by decide +kernel)
def s92_2 := job92.block.steps[2]'(by decide +kernel)
def caps92_2 : List (ℕ×ℕ) := [(1580,280),(1590,282),(1606,284),(1630,287),(1652,290),(1662,291),(1682,294),(1688,295),(1706,299),(1730,302),(1734,303),(1756,306),(1772,310),(1784,313),(1806,315),(1812,316)]
theorem s92_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job92 s92_2 := by
  have sub : caps92_2 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps92_2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 244 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job92 s92_2 rfl (by decide +kernel) (by decide +kernel)
def s92_3 := job92.block.steps[3]'(by decide +kernel)
def caps92_3 : List (ℕ×ℕ) := [(1535,267),(1562,276),(1584,281),(1590,282),(1602,283),(1607,285),(1622,286),(1650,289),(1662,291),(1682,294),(1722,300),(1756,306),(1761,308)]
theorem s92_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job92 s92_3 := by
  have sub : caps92_3 ⊆ Caps127u1.bounds := List.Sublist.subset ((by decide +kernel) : caps92_3.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    r context.adm context.deg 244 rfl (.slab .leaf .leaf) job92 s92_3 rfl (by decide +kernel) (by decide +kernel)
def s92_4 := job92.block.steps[4]'(by decide +kernel)
def caps92_4 : List (ℕ×ℕ) := [(1488,259),(1535,267),(1542,273),(1562,276),(1572,279),(1580,280),(1584,281),(1590,282),(1602,283),(1610,285),(1630,287),(1652,290),(1672,292)]
theorem s92_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job92 s92_4 := by
  have sub : caps92_4 ⊆ Caps97u1.bounds := List.Sublist.subset ((by decide +kernel) : caps92_4.Sublist Caps97u1.bounds)
  exact RowWheel.cap_paid (domain:=p97.wheel) (fun c hc=>Caps97u1.sound c (sub hc))
    r context.adm context.deg 244 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job92 s92_4 rfl (by decide +kernel) (by decide +kernel)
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
def caps93_0 : List (ℕ×ℕ) := [(1448,252),(1488,259),(1530,266),(1542,273),(1552,275),(1566,277),(1580,280),(1590,282),(1606,284),(1622,286)]
theorem s93_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job93 s93_0 := ClosedCusp.Dyadic240.Wheel.B93S0.paid

def s93_1 := job93.block.steps[1]'(by decide +kernel)
def caps93_1 : List (ℕ×ℕ) := [(1410,246),(1448,252),(1488,259),(1530,266),(1546,274),(1562,276),(1572,279),(1584,281)]
theorem s93_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job93 s93_1 := ClosedCusp.Dyadic240.Wheel.B93S1.paid

def s93_2 := job93.block.steps[2]'(by decide +kernel)
def caps93_2 : List (ℕ×ℕ) := [(1370,240),(1404,245),(1442,251),(1482,258),(1526,265),(1542,273),(1546,274)]
theorem s93_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job93 s93_2 := ClosedCusp.Dyadic240.Wheel.B93S2.paid

def s93_3 := job93.block.steps[3]'(by decide +kernel)
theorem s93_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job93 s93_3 := ClosedCusp.Dyadic240.Wheel.B93S3.paid

def s93_4 := job93.block.steps[4]'(by decide +kernel)
theorem s93_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job93 s93_4 := ClosedCusp.Dyadic240.Wheel.B93S4.paid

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
theorem s94_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job94 s94_0 := ClosedCusp.Dyadic240.Wheel.B94S0.paid

def s94_1 := job94.block.steps[1]'(by decide +kernel)
theorem s94_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job94 s94_1 := ClosedCusp.Dyadic240.Wheel.B94S1.paid

def s94_2 := job94.block.steps[2]'(by decide +kernel)
theorem s94_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job94 s94_2 := ClosedCusp.Dyadic240.Wheel.B94S2.paid

def s94_3 := job94.block.steps[3]'(by decide +kernel)
theorem s94_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job94 s94_3 := ClosedCusp.Dyadic240.Wheel.B94S3.paid

def s94_4 := job94.block.steps[4]'(by decide +kernel)
theorem s94_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job94 s94_4 := ClosedCusp.Dyadic240.Wheel.B94S4.paid

def s94_5 := job94.block.steps[5]'(by decide +kernel)
theorem s94_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job94 s94_5 := ClosedCusp.Dyadic240.Wheel.B94S5.paid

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
theorem s95_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job95 s95_0 := ClosedCusp.Dyadic240.Wheel.B95S0.paid

def s95_1 := job95.block.steps[1]'(by decide +kernel)
theorem s95_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job95 s95_1 := ClosedCusp.Dyadic240.Wheel.B95S1.paid

def s95_2 := job95.block.steps[2]'(by decide +kernel)
theorem s95_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job95 s95_2 := ClosedCusp.Dyadic240.Wheel.B95S2.paid

def s95_3 := job95.block.steps[3]'(by decide +kernel)
theorem s95_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job95 s95_3 := ClosedCusp.Dyadic240.Wheel.B95S3.paid

def s95_4 := job95.block.steps[4]'(by decide +kernel)
theorem s95_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job95 s95_4 := ClosedCusp.Dyadic240.Wheel.B95S4.paid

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
end ClosedCusp.Dyadic240.Exec
