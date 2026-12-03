import SmoothPrices.S8Plan325
import SmoothPrices.PointGroups
import SmoothPrices.S8Transfer325
import RowWheel
import Caps67u1
import CapsGroup127
namespace K1Next.SmoothPrices.S8Row325.Point42
open LegendreP2.Skeleton LegendreP2.Proofs Q7 G28
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s155_0 := (job 155).block.steps[0]'(by decide +kernel)
theorem s155_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 155) s155_0 := by
  let oldStep := ClosedCusp.ActualS8Row325.job155.block.steps[0]'(by decide +kernel)
  have src := ClosedCusp.Wheel325All.paid (155,0) (by decide +kernel) ClosedCusp.ActualS8Row325.job155 oldStep rfl rfl
  exact transport (old:=ClosedCusp.ActualS8Row325.job155) (box:=oldStep) (by decide +kernel) (by decide +kernel) src
theorem p155 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 155).block.steps,PrimeHeightJob r (job 155) s := by
  intro s hs
  change s ∈ [s155_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s155_0_paid pe
def s156_0 := (job 156).block.steps[0]'(by decide +kernel)
theorem s156_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 156) s156_0 := by
  let oldStep := ClosedCusp.ActualS8Row325.job156.block.steps[0]'(by decide +kernel)
  have src := ClosedCusp.Wheel325All.paid (156,0) (by decide +kernel) ClosedCusp.ActualS8Row325.job156 oldStep rfl rfl
  exact transport (old:=ClosedCusp.ActualS8Row325.job156) (box:=oldStep) (by decide +kernel) (by decide +kernel) src
def s156_1 := (job 156).block.steps[1]'(by decide +kernel)
theorem s156_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 156) s156_1 := by
  let oldStep := ClosedCusp.ActualS8Row325.job156.block.steps[1]'(by decide +kernel)
  have src := ClosedCusp.Wheel325All.paid (156,1) (by decide +kernel) ClosedCusp.ActualS8Row325.job156 oldStep rfl rfl
  exact transport (old:=ClosedCusp.ActualS8Row325.job156) (box:=oldStep) (by decide +kernel) (by decide +kernel) src
theorem p156 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 156).block.steps,PrimeHeightJob r (job 156) s := by
  intro s hs
  change s ∈ [s156_0,s156_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s156_0_paid pe
  · exact s156_1_paid pe
def s157_0 := (job 157).block.steps[0]'(by decide +kernel)
theorem s157_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 157) s157_0 := by
  let oldStep := ClosedCusp.ActualS8Row325.job157.block.steps[0]'(by decide +kernel)
  have src := ClosedCusp.Wheel325All.paid (157,0) (by decide +kernel) ClosedCusp.ActualS8Row325.job157 oldStep rfl rfl
  exact transport (old:=ClosedCusp.ActualS8Row325.job157) (box:=oldStep) (by decide +kernel) (by decide +kernel) src
def s157_1 := (job 157).block.steps[1]'(by decide +kernel)
theorem s157_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 157) s157_1 := by
  let oldStep := ClosedCusp.ActualS8Row325.job157.block.steps[1]'(by decide +kernel)
  have src := ClosedCusp.Wheel325All.paid (157,1) (by decide +kernel) ClosedCusp.ActualS8Row325.job157 oldStep rfl rfl
  exact transport (old:=ClosedCusp.ActualS8Row325.job157) (box:=oldStep) (by decide +kernel) (by decide +kernel) src
theorem p157 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 157).block.steps,PrimeHeightJob r (job 157) s := by
  intro s hs
  change s ∈ [s157_0,s157_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s157_0_paid pe
  · exact s157_1_paid pe
def s158_0 := (job 158).block.steps[0]'(by decide +kernel)
def capss158_0 : List (ℕ×ℕ) := [(90,21),(94,22),(100,23),(110,24)]
theorem s158_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 158) s158_0 := by
  have sub : capss158_0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capss158_0.Sublist Caps67u1.bounds)
  exact ClosedCusp.RowWheel.cap_paid (domain:=H25.WheelTables.p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r ctx.adm ctx.deg 339 rfl (.slab .leaf .leaf) (job 158) s158_0 rfl (by decide +kernel) (by decide +kernel)
theorem p158 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 158).block.steps,PrimeHeightJob r (job 158) s := by
  intro s hs
  change s ∈ [s158_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s158_0_paid pe
def s159_0 := (job 159).block.steps[0]'(by decide +kernel)
def capss159_0 : List (ℕ×ℕ) := [(90,21)]
theorem s159_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 159) s159_0 := by
  have sub : capss159_0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capss159_0.Sublist Caps67u1.bounds)
  exact ClosedCusp.RowWheel.cap_paid (domain:=H25.WheelTables.p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r ctx.adm ctx.deg 339 rfl .leaf (job 159) s159_0 rfl (by decide +kernel) (by decide +kernel)
def s159_1 := (job 159).block.steps[1]'(by decide +kernel)
def capss159_1 : List (ℕ×ℕ) := [(90,21)]
theorem s159_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 159) s159_1 := by
  have sub : capss159_1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capss159_1.Sublist Caps67u1.bounds)
  exact ClosedCusp.RowWheel.cap_paid (domain:=H25.WheelTables.p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r ctx.adm ctx.deg 339 rfl .leaf (job 159) s159_1 rfl (by decide +kernel) (by decide +kernel)
theorem p159 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 159).block.steps,PrimeHeightJob r (job 159) s := by
  intro s hs
  change s ∈ [s159_0,s159_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s159_0_paid pe
  · exact s159_1_paid pe
def s160_0 := (job 160).block.steps[0]'(by decide +kernel)
def capss160_0 : List (ℕ×ℕ) := [(90,21)]
theorem s160_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 160) s160_0 := by
  have sub : capss160_0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capss160_0.Sublist Caps67u1.bounds)
  exact ClosedCusp.RowWheel.cap_paid (domain:=H25.WheelTables.p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r ctx.adm ctx.deg 339 rfl .leaf (job 160) s160_0 rfl (by decide +kernel) (by decide +kernel)
theorem p160 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 160).block.steps,PrimeHeightJob r (job 160) s := by
  intro s hs
  change s ∈ [s160_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s160_0_paid pe
def s161_0 := (job 161).block.steps[0]'(by decide +kernel)
def capss161_0 : List (ℕ×ℕ) := [(90,21)]
theorem s161_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 161) s161_0 := by
  have sub : capss161_0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capss161_0.Sublist Caps67u1.bounds)
  exact ClosedCusp.RowWheel.cap_paid (domain:=H25.WheelTables.p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r ctx.adm ctx.deg 339 rfl .leaf (job 161) s161_0 rfl (by decide +kernel) (by decide +kernel)
def s161_1 := (job 161).block.steps[1]'(by decide +kernel)
def capss161_1 : List (ℕ×ℕ) := [(90,21)]
theorem s161_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 161) s161_1 := by
  have sub : capss161_1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capss161_1.Sublist Caps67u1.bounds)
  exact ClosedCusp.RowWheel.cap_paid (domain:=H25.WheelTables.p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r ctx.adm ctx.deg 339 rfl .leaf (job 161) s161_1 rfl (by decide +kernel) (by decide +kernel)
theorem p161 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 161).block.steps,PrimeHeightJob r (job 161) s := by
  intro s hs
  change s ∈ [s161_0,s161_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s161_0_paid pe
  · exact s161_1_paid pe
def s162_0 := (job 162).block.steps[0]'(by decide +kernel)
def capss162_0 : List (ℕ×ℕ) := [(90,21)]
theorem s162_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 162) s162_0 := by
  have sub : capss162_0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capss162_0.Sublist Caps67u1.bounds)
  exact ClosedCusp.RowWheel.cap_paid (domain:=H25.WheelTables.p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r ctx.adm ctx.deg 339 rfl .leaf (job 162) s162_0 rfl (by decide +kernel) (by decide +kernel)
theorem p162 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 162).block.steps,PrimeHeightJob r (job 162) s := by
  intro s hs
  change s ∈ [s162_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s162_0_paid pe
def s163_0 := (job 163).block.steps[0]'(by decide +kernel)
def capss163_0 : List (ℕ×ℕ) := [(90,21)]
theorem s163_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 163) s163_0 := by
  have sub : capss163_0 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capss163_0.Sublist Caps67u1.bounds)
  exact ClosedCusp.RowWheel.cap_paid (domain:=H25.WheelTables.p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r ctx.adm ctx.deg 339 rfl .leaf (job 163) s163_0 rfl (by decide +kernel) (by decide +kernel)
def s163_1 := (job 163).block.steps[1]'(by decide +kernel)
def capss163_1 : List (ℕ×ℕ) := [(90,21)]
theorem s163_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 163) s163_1 := by
  have sub : capss163_1 ⊆ Caps67u1.bounds := List.Sublist.subset (by decide +kernel : capss163_1.Sublist Caps67u1.bounds)
  exact ClosedCusp.RowWheel.cap_paid (domain:=H25.WheelTables.p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r ctx.adm ctx.deg 339 rfl .leaf (job 163) s163_1 rfl (by decide +kernel) (by decide +kernel)
theorem p163 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 163).block.steps,PrimeHeightJob r (job 163) s := by
  intro s hs
  change s ∈ [s163_0,s163_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s163_0_paid pe
  · exact s163_1_paid pe
def s164_0 := (job 164).block.steps[0]'(by decide +kernel)
def capss164_0 : List (ℕ×ℕ) := [(22,7),(90,21)]
theorem s164_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 164) s164_0 := by
  have sub : capss164_0 ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : capss164_0.Sublist Caps127u1.bounds)
  exact ClosedCusp.RowWheel.cap_paid (domain:=H25.WheelTables.p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    r ctx.adm ctx.deg 339 rfl .leaf (job 164) s164_0 rfl (by decide +kernel) (by decide +kernel)
theorem p164 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 164).block.steps,PrimeHeightJob r (job 164) s := by
  intro s hs
  change s ∈ [s164_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s164_0_paid pe
def s165_0 := (job 165).block.steps[0]'(by decide +kernel)
def capss165_0 : List (ℕ×ℕ) := [(21,7)]
theorem s165_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 165) s165_0 := by
  have sub : capss165_0 ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : capss165_0.Sublist Caps127u1.bounds)
  exact ClosedCusp.RowWheel.cap_paid (domain:=H25.WheelTables.p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    r ctx.adm ctx.deg 339 rfl (.slab .leaf .leaf) (job 165) s165_0 rfl (by decide +kernel) (by decide +kernel)
def s165_1 := (job 165).block.steps[1]'(by decide +kernel)
def capss165_1 : List (ℕ×ℕ) := [(21,7)]
theorem s165_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 165) s165_1 := by
  have sub : capss165_1 ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : capss165_1.Sublist Caps127u1.bounds)
  exact ClosedCusp.RowWheel.cap_paid (domain:=H25.WheelTables.p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    r ctx.adm ctx.deg 339 rfl .leaf (job 165) s165_1 rfl (by decide +kernel) (by decide +kernel)
theorem p165 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 165).block.steps,PrimeHeightJob r (job 165) s := by
  intro s hs
  change s ∈ [s165_0,s165_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s165_0_paid pe
  · exact s165_1_paid pe
def s166_0 := (job 166).block.steps[0]'(by decide +kernel)
def capss166_0 : List (ℕ×ℕ) := [(21,7)]
theorem s166_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r (job 166) s166_0 := by
  have sub : capss166_0 ⊆ Caps127u1.bounds := List.Sublist.subset (by decide +kernel : capss166_0.Sublist Caps127u1.bounds)
  exact ClosedCusp.RowWheel.cap_paid (domain:=H25.WheelTables.p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    r ctx.adm ctx.deg 339 rfl .leaf (job 166) s166_0 rfl (by decide +kernel) (by decide +kernel)
theorem p166 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈(job 166).block.steps,PrimeHeightJob r (job 166) s := by
  intro s hs
  change s ∈ [s166_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s;exact s166_0_paid pe
def slots : List ℕ := [155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166]
theorem paid (pe : LegendreInputs.PrimeEstimates) (j : ℕ) (hj : j∈slots) :
    ∀s∈(job j).block.steps, PrimeHeightJob r (job j) s := by
  simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p155 pe
  · exact p156 pe
  · exact p157 pe
  · exact p158 pe
  · exact p159 pe
  · exact p160 pe
  · exact p161 pe
  · exact p162 pe
  · exact p163 pe
  · exact p164 pe
  · exact p165 pe
  · exact p166 pe
#print axioms paid
end
end K1Next.SmoothPrices.S8Row325.Point42
