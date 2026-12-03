import SmoothPrices.S8Plan325
import SmoothPrices.PointGroups
import SmoothPrices.S8Transfer325
namespace K1Next.SmoothPrices.S8Row325.Point28
open LegendreP2.Skeleton LegendreP2.Proofs Q7 G28
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s141_0 := (job 141).block.steps[0]'(by decide +kernel)
theorem s141_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 141) s141_0 := by
  let oldStep := ClosedCusp.ActualS8Row325.job141.block.steps[0]'(by decide +kernel)
  have src := ClosedCusp.Wheel325All.paid (141,0) (by decide +kernel) ClosedCusp.ActualS8Row325.job141 oldStep rfl rfl
  exact transport (old:=ClosedCusp.ActualS8Row325.job141) (box:=oldStep) (by decide +kernel) (by decide +kernel) src
def s141_1 := (job 141).block.steps[1]'(by decide +kernel)
theorem s141_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 141) s141_1 := by
  let oldStep := ClosedCusp.ActualS8Row325.job141.block.steps[1]'(by decide +kernel)
  have src := ClosedCusp.Wheel325All.paid (141,1) (by decide +kernel) ClosedCusp.ActualS8Row325.job141 oldStep rfl rfl
  exact transport (old:=ClosedCusp.ActualS8Row325.job141) (box:=oldStep) (by decide +kernel) (by decide +kernel) src
theorem p141 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 141).block.steps,PrimeHeightJob r (job 141) s := by
  intro s hs
  change s ∈ [s141_0,s141_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s141_0_paid pe
  · exact s141_1_paid pe
def s142_0 := (job 142).block.steps[0]'(by decide +kernel)
theorem s142_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 142) s142_0 := by
  let oldStep := ClosedCusp.ActualS8Row325.job142.block.steps[0]'(by decide +kernel)
  have src := ClosedCusp.Wheel325All.paid (142,0) (by decide +kernel) ClosedCusp.ActualS8Row325.job142 oldStep rfl rfl
  exact transport (old:=ClosedCusp.ActualS8Row325.job142) (box:=oldStep) (by decide +kernel) (by decide +kernel) src
theorem p142 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 142).block.steps,PrimeHeightJob r (job 142) s := by
  intro s hs
  change s ∈ [s142_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s142_0_paid pe
def s143_0 := (job 143).block.steps[0]'(by decide +kernel)
theorem s143_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 143) s143_0 := by
  let oldStep := ClosedCusp.ActualS8Row325.job143.block.steps[0]'(by decide +kernel)
  have src := ClosedCusp.Wheel325All.paid (143,0) (by decide +kernel) ClosedCusp.ActualS8Row325.job143 oldStep rfl rfl
  exact transport (old:=ClosedCusp.ActualS8Row325.job143) (box:=oldStep) (by decide +kernel) (by decide +kernel) src
def s143_1 := (job 143).block.steps[1]'(by decide +kernel)
theorem s143_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 143) s143_1 := by
  let oldStep := ClosedCusp.ActualS8Row325.job143.block.steps[1]'(by decide +kernel)
  have src := ClosedCusp.Wheel325All.paid (143,1) (by decide +kernel) ClosedCusp.ActualS8Row325.job143 oldStep rfl rfl
  exact transport (old:=ClosedCusp.ActualS8Row325.job143) (box:=oldStep) (by decide +kernel) (by decide +kernel) src
theorem p143 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 143).block.steps,PrimeHeightJob r (job 143) s := by
  intro s hs
  change s ∈ [s143_0,s143_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s143_0_paid pe
  · exact s143_1_paid pe
def s144_0 := (job 144).block.steps[0]'(by decide +kernel)
theorem s144_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 144) s144_0 := by
  let oldStep := ClosedCusp.ActualS8Row325.job144.block.steps[0]'(by decide +kernel)
  have src := ClosedCusp.Wheel325All.paid (144,0) (by decide +kernel) ClosedCusp.ActualS8Row325.job144 oldStep rfl rfl
  exact transport (old:=ClosedCusp.ActualS8Row325.job144) (box:=oldStep) (by decide +kernel) (by decide +kernel) src
theorem p144 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 144).block.steps,PrimeHeightJob r (job 144) s := by
  intro s hs
  change s ∈ [s144_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s144_0_paid pe
def s145_0 := (job 145).block.steps[0]'(by decide +kernel)
theorem s145_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 145) s145_0 := by
  let oldStep := ClosedCusp.ActualS8Row325.job145.block.steps[0]'(by decide +kernel)
  have src := ClosedCusp.Wheel325All.paid (145,0) (by decide +kernel) ClosedCusp.ActualS8Row325.job145 oldStep rfl rfl
  exact transport (old:=ClosedCusp.ActualS8Row325.job145) (box:=oldStep) (by decide +kernel) (by decide +kernel) src
def s145_1 := (job 145).block.steps[1]'(by decide +kernel)
theorem s145_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 145) s145_1 := by
  let oldStep := ClosedCusp.ActualS8Row325.job145.block.steps[1]'(by decide +kernel)
  have src := ClosedCusp.Wheel325All.paid (145,1) (by decide +kernel) ClosedCusp.ActualS8Row325.job145 oldStep rfl rfl
  exact transport (old:=ClosedCusp.ActualS8Row325.job145) (box:=oldStep) (by decide +kernel) (by decide +kernel) src
theorem p145 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 145).block.steps,PrimeHeightJob r (job 145) s := by
  intro s hs
  change s ∈ [s145_0,s145_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s145_0_paid pe
  · exact s145_1_paid pe
def s146_0 := (job 146).block.steps[0]'(by decide +kernel)
theorem s146_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 146) s146_0 := by
  let oldStep := ClosedCusp.ActualS8Row325.job146.block.steps[0]'(by decide +kernel)
  have src := ClosedCusp.Wheel325All.paid (146,0) (by decide +kernel) ClosedCusp.ActualS8Row325.job146 oldStep rfl rfl
  exact transport (old:=ClosedCusp.ActualS8Row325.job146) (box:=oldStep) (by decide +kernel) (by decide +kernel) src
def s146_1 := (job 146).block.steps[1]'(by decide +kernel)
theorem s146_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 146) s146_1 := by
  let oldStep := ClosedCusp.ActualS8Row325.job146.block.steps[1]'(by decide +kernel)
  have src := ClosedCusp.Wheel325All.paid (146,1) (by decide +kernel) ClosedCusp.ActualS8Row325.job146 oldStep rfl rfl
  exact transport (old:=ClosedCusp.ActualS8Row325.job146) (box:=oldStep) (by decide +kernel) (by decide +kernel) src
theorem p146 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 146).block.steps,PrimeHeightJob r (job 146) s := by
  intro s hs
  change s ∈ [s146_0,s146_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s146_0_paid pe
  · exact s146_1_paid pe
def s147_0 := (job 147).block.steps[0]'(by decide +kernel)
theorem s147_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 147) s147_0 := by
  let oldStep := ClosedCusp.ActualS8Row325.job147.block.steps[0]'(by decide +kernel)
  have src := ClosedCusp.Wheel325All.paid (147,0) (by decide +kernel) ClosedCusp.ActualS8Row325.job147 oldStep rfl rfl
  exact transport (old:=ClosedCusp.ActualS8Row325.job147) (box:=oldStep) (by decide +kernel) (by decide +kernel) src
theorem p147 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 147).block.steps,PrimeHeightJob r (job 147) s := by
  intro s hs
  change s ∈ [s147_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s147_0_paid pe
def s148_0 := (job 148).block.steps[0]'(by decide +kernel)
theorem s148_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 148) s148_0 := by
  let oldStep := ClosedCusp.ActualS8Row325.job148.block.steps[0]'(by decide +kernel)
  have src := ClosedCusp.Wheel325All.paid (148,0) (by decide +kernel) ClosedCusp.ActualS8Row325.job148 oldStep rfl rfl
  exact transport (old:=ClosedCusp.ActualS8Row325.job148) (box:=oldStep) (by decide +kernel) (by decide +kernel) src
def s148_1 := (job 148).block.steps[1]'(by decide +kernel)
theorem s148_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 148) s148_1 := by
  let oldStep := ClosedCusp.ActualS8Row325.job148.block.steps[1]'(by decide +kernel)
  have src := ClosedCusp.Wheel325All.paid (148,1) (by decide +kernel) ClosedCusp.ActualS8Row325.job148 oldStep rfl rfl
  exact transport (old:=ClosedCusp.ActualS8Row325.job148) (box:=oldStep) (by decide +kernel) (by decide +kernel) src
theorem p148 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 148).block.steps,PrimeHeightJob r (job 148) s := by
  intro s hs
  change s ∈ [s148_0,s148_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s148_0_paid pe
  · exact s148_1_paid pe
def s149_0 := (job 149).block.steps[0]'(by decide +kernel)
theorem s149_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 149) s149_0 := by
  let oldStep := ClosedCusp.ActualS8Row325.job149.block.steps[0]'(by decide +kernel)
  have src := ClosedCusp.Wheel325All.paid (149,0) (by decide +kernel) ClosedCusp.ActualS8Row325.job149 oldStep rfl rfl
  exact transport (old:=ClosedCusp.ActualS8Row325.job149) (box:=oldStep) (by decide +kernel) (by decide +kernel) src
theorem p149 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 149).block.steps,PrimeHeightJob r (job 149) s := by
  intro s hs
  change s ∈ [s149_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s149_0_paid pe
def s150_0 := (job 150).block.steps[0]'(by decide +kernel)
theorem s150_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 150) s150_0 := by
  let oldStep := ClosedCusp.ActualS8Row325.job150.block.steps[0]'(by decide +kernel)
  have src := ClosedCusp.Wheel325All.paid (150,0) (by decide +kernel) ClosedCusp.ActualS8Row325.job150 oldStep rfl rfl
  exact transport (old:=ClosedCusp.ActualS8Row325.job150) (box:=oldStep) (by decide +kernel) (by decide +kernel) src
def s150_1 := (job 150).block.steps[1]'(by decide +kernel)
theorem s150_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 150) s150_1 := by
  let oldStep := ClosedCusp.ActualS8Row325.job150.block.steps[1]'(by decide +kernel)
  have src := ClosedCusp.Wheel325All.paid (150,1) (by decide +kernel) ClosedCusp.ActualS8Row325.job150 oldStep rfl rfl
  exact transport (old:=ClosedCusp.ActualS8Row325.job150) (box:=oldStep) (by decide +kernel) (by decide +kernel) src
theorem p150 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 150).block.steps,PrimeHeightJob r (job 150) s := by
  intro s hs
  change s ∈ [s150_0,s150_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s150_0_paid pe
  · exact s150_1_paid pe
def s151_0 := (job 151).block.steps[0]'(by decide +kernel)
theorem s151_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 151) s151_0 := by
  let oldStep := ClosedCusp.ActualS8Row325.job151.block.steps[0]'(by decide +kernel)
  have src := ClosedCusp.Wheel325All.paid (151,0) (by decide +kernel) ClosedCusp.ActualS8Row325.job151 oldStep rfl rfl
  exact transport (old:=ClosedCusp.ActualS8Row325.job151) (box:=oldStep) (by decide +kernel) (by decide +kernel) src
theorem p151 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 151).block.steps,PrimeHeightJob r (job 151) s := by
  intro s hs
  change s ∈ [s151_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s151_0_paid pe
def s152_0 := (job 152).block.steps[0]'(by decide +kernel)
theorem s152_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 152) s152_0 := by
  let oldStep := ClosedCusp.ActualS8Row325.job152.block.steps[0]'(by decide +kernel)
  have src := ClosedCusp.Wheel325All.paid (152,0) (by decide +kernel) ClosedCusp.ActualS8Row325.job152 oldStep rfl rfl
  exact transport (old:=ClosedCusp.ActualS8Row325.job152) (box:=oldStep) (by decide +kernel) (by decide +kernel) src
def s152_1 := (job 152).block.steps[1]'(by decide +kernel)
theorem s152_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 152) s152_1 := by
  let oldStep := ClosedCusp.ActualS8Row325.job152.block.steps[1]'(by decide +kernel)
  have src := ClosedCusp.Wheel325All.paid (152,1) (by decide +kernel) ClosedCusp.ActualS8Row325.job152 oldStep rfl rfl
  exact transport (old:=ClosedCusp.ActualS8Row325.job152) (box:=oldStep) (by decide +kernel) (by decide +kernel) src
theorem p152 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 152).block.steps,PrimeHeightJob r (job 152) s := by
  intro s hs
  change s ∈ [s152_0,s152_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s152_0_paid pe
  · exact s152_1_paid pe
def s153_0 := (job 153).block.steps[0]'(by decide +kernel)
theorem s153_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 153) s153_0 := by
  let oldStep := ClosedCusp.ActualS8Row325.job153.block.steps[0]'(by decide +kernel)
  have src := ClosedCusp.Wheel325All.paid (153,0) (by decide +kernel) ClosedCusp.ActualS8Row325.job153 oldStep rfl rfl
  exact transport (old:=ClosedCusp.ActualS8Row325.job153) (box:=oldStep) (by decide +kernel) (by decide +kernel) src
theorem p153 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 153).block.steps,PrimeHeightJob r (job 153) s := by
  intro s hs
  change s ∈ [s153_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s153_0_paid pe
def s154_0 := (job 154).block.steps[0]'(by decide +kernel)
theorem s154_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 154) s154_0 := by
  let oldStep := ClosedCusp.ActualS8Row325.job154.block.steps[0]'(by decide +kernel)
  have src := ClosedCusp.Wheel325All.paid (154,0) (by decide +kernel) ClosedCusp.ActualS8Row325.job154 oldStep rfl rfl
  exact transport (old:=ClosedCusp.ActualS8Row325.job154) (box:=oldStep) (by decide +kernel) (by decide +kernel) src
def s154_1 := (job 154).block.steps[1]'(by decide +kernel)
theorem s154_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 154) s154_1 := by
  let oldStep := ClosedCusp.ActualS8Row325.job154.block.steps[1]'(by decide +kernel)
  have src := ClosedCusp.Wheel325All.paid (154,1) (by decide +kernel) ClosedCusp.ActualS8Row325.job154 oldStep rfl rfl
  exact transport (old:=ClosedCusp.ActualS8Row325.job154) (box:=oldStep) (by decide +kernel) (by decide +kernel) src
theorem p154 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 154).block.steps,PrimeHeightJob r (job 154) s := by
  intro s hs
  change s ∈ [s154_0,s154_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s154_0_paid pe
  · exact s154_1_paid pe
def slots : List ℕ := [141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154]
theorem paid (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (hj : j∈slots) :
    ∀s∈(job j).block.steps, PrimeHeightJob r (job j) s := by
  simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p141 pe
  · exact p142 pe
  · exact p143 pe
  · exact p144 pe
  · exact p145 pe
  · exact p146 pe
  · exact p147 pe
  · exact p148 pe
  · exact p149 pe
  · exact p150 pe
  · exact p151 pe
  · exact p152 pe
  · exact p153 pe
  · exact p154 pe
#print axioms paid
end
end K1Next.SmoothPrices.S8Row325.Point28
