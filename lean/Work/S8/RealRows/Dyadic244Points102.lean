import S8.RealRows.Dyadic244Plan
import S8.RealRows.Funded244
import RowWheel
import S8.RealRows.CommonWheel244All
import S8.RealRows.Dyadic244Wheel240
namespace ClosedCusp.Dyadic244.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s102_0 := job102.block.steps[0]'(by decide +kernel)
theorem s102_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job102 s102_0 := ClosedCusp.Dyadic244.Wheel.B102S0.paid

def s102_1 := job102.block.steps[1]'(by decide +kernel)
theorem s102_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job102 s102_1 := ClosedCusp.Dyadic244.Wheel.B102S1.paid

def s102_2 := job102.block.steps[2]'(by decide +kernel)
theorem s102_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job102 s102_2 := ClosedCusp.Dyadic244.Wheel.B102S2.paid

def s102_3 := job102.block.steps[3]'(by decide +kernel)
theorem s102_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job102 s102_3 := ClosedCusp.Dyadic244.Wheel.B102S3.paid

def s102_4 := job102.block.steps[4]'(by decide +kernel)
theorem s102_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job102 s102_4 := ClosedCusp.Dyadic244.Wheel.B102S4.paid

theorem paid102 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job102.block.steps, PrimeHeightJob r job102 s := by
  intro s hs
  change s∈[s102_0,s102_1,s102_2,s102_3,s102_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s102_0_paid pe
  · exact s102_1_paid pe
  · exact s102_2_paid pe
  · exact s102_3_paid pe
  · exact s102_4_paid pe
#print axioms paid102
def s103_0 := job103.block.steps[0]'(by decide +kernel)
theorem s103_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_0 := ClosedCusp.Dyadic244.Wheel.B103S0.paid

def s103_1 := job103.block.steps[1]'(by decide +kernel)
theorem s103_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_1 := ClosedCusp.Dyadic244.Wheel.B103S1.paid

def s103_2 := job103.block.steps[2]'(by decide +kernel)
theorem s103_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_2 := ClosedCusp.Dyadic244.Wheel.B103S2.paid

def s103_3 := job103.block.steps[3]'(by decide +kernel)
theorem s103_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_3 := ClosedCusp.Dyadic244.Wheel.B103S3.paid

def s103_4 := job103.block.steps[4]'(by decide +kernel)
theorem s103_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_4 := ClosedCusp.Dyadic244.Wheel.B103S4.paid

theorem paid103 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job103.block.steps, PrimeHeightJob r job103 s := by
  intro s hs
  change s∈[s103_0,s103_1,s103_2,s103_3,s103_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s103_0_paid pe
  · exact s103_1_paid pe
  · exact s103_2_paid pe
  · exact s103_3_paid pe
  · exact s103_4_paid pe
#print axioms paid103
def s104_0 := job104.block.steps[0]'(by decide +kernel)
theorem s104_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_0 := ClosedCusp.Dyadic244.Wheel.B104S0.paid

def s104_1 := job104.block.steps[1]'(by decide +kernel)
theorem s104_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_1 := ClosedCusp.Dyadic244.Wheel.B104S1.paid

def s104_2 := job104.block.steps[2]'(by decide +kernel)
theorem s104_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_2 := ClosedCusp.Dyadic244.Wheel.B104S2.paid

def s104_3 := job104.block.steps[3]'(by decide +kernel)
theorem s104_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_3 := ClosedCusp.Dyadic244.Wheel.B104S3.paid

def s104_4 := job104.block.steps[4]'(by decide +kernel)
theorem s104_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_4 := by
  have src := CommonWheel244All.paid (104,4) (by decide +kernel) ActualS8Row244.job104 (ActualS8Row244.job104.block.steps[4]'(by decide +kernel)) rfl rfl
  exact src
theorem paid104 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job104.block.steps, PrimeHeightJob r job104 s := by
  intro s hs
  change s∈[s104_0,s104_1,s104_2,s104_3,s104_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s104_0_paid pe
  · exact s104_1_paid pe
  · exact s104_2_paid pe
  · exact s104_3_paid pe
  · exact s104_4_paid pe
#print axioms paid104
def s105_0 := job105.block.steps[0]'(by decide +kernel)
theorem s105_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_0 := by
  have src := CommonWheel244All.paid (105,0) (by decide +kernel) ActualS8Row244.job105 (ActualS8Row244.job105.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s105_1 := job105.block.steps[1]'(by decide +kernel)
theorem s105_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_1 := by
  have src := CommonWheel244All.paid (105,1) (by decide +kernel) ActualS8Row244.job105 (ActualS8Row244.job105.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s105_2 := job105.block.steps[2]'(by decide +kernel)
theorem s105_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_2 := by
  have src := CommonWheel244All.paid (105,2) (by decide +kernel) ActualS8Row244.job105 (ActualS8Row244.job105.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s105_3 := job105.block.steps[3]'(by decide +kernel)
theorem s105_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_3 := by
  have src := CommonWheel244All.paid (105,3) (by decide +kernel) ActualS8Row244.job105 (ActualS8Row244.job105.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s105_4 := job105.block.steps[4]'(by decide +kernel)
theorem s105_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_4 := by
  have src := CommonWheel244All.paid (105,4) (by decide +kernel) ActualS8Row244.job105 (ActualS8Row244.job105.block.steps[4]'(by decide +kernel)) rfl rfl
  exact src
def s105_5 := job105.block.steps[5]'(by decide +kernel)
theorem s105_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_5 := ClosedCusp.Dyadic244.Wheel.B105S5.paid

theorem paid105 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job105.block.steps, PrimeHeightJob r job105 s := by
  intro s hs
  change s∈[s105_0,s105_1,s105_2,s105_3,s105_4,s105_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s105_0_paid pe
  · exact s105_1_paid pe
  · exact s105_2_paid pe
  · exact s105_3_paid pe
  · exact s105_4_paid pe
  · exact s105_5_paid pe
#print axioms paid105
end
end ClosedCusp.Dyadic244.Exec
