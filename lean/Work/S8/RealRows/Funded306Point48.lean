import S8.RealRows.Funded306
import RowWheel
import Caps67u1
import CapsGroup127
namespace ClosedCusp.Funded306.Point48
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s157_0 := job157.block.steps[0]'(by decide +kernel)
def caps157_0 : List (ℕ×ℕ) := [(90,21),(94,22),(110,24),(114,25)]
theorem s157_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job157 s157_0 := by
  have sub : caps157_0 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps157_0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 325 rfl (.slab .leaf .leaf) job157 s157_0 rfl (by decide +kernel) (by decide +kernel)
def s157_1 := job157.block.steps[1]'(by decide +kernel)
def caps157_1 : List (ℕ×ℕ) := [(90,21),(100,23)]
theorem s157_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job157 s157_1 := by
  have sub : caps157_1 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps157_1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 325 rfl (.slab .leaf .leaf) job157 s157_1 rfl (by decide +kernel) (by decide +kernel)
theorem paid157 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job157.block.steps, PrimeHeightJob r job157 s := by
  intro s hs
  change s∈[s157_0,s157_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s157_0_paid pe
  · exact s157_1_paid pe
#print axioms paid157
def s158_0 := job158.block.steps[0]'(by decide +kernel)
def caps158_0 : List (ℕ×ℕ) := [(94,22)]
theorem s158_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job158 s158_0 := by
  have sub : caps158_0 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps158_0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 325 rfl .leaf job158 s158_0 rfl (by decide +kernel) (by decide +kernel)
theorem paid158 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job158.block.steps, PrimeHeightJob r job158 s := by
  intro s hs
  change s∈[s158_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s158_0_paid pe
#print axioms paid158
def s159_0 := job159.block.steps[0]'(by decide +kernel)
def caps159_0 : List (ℕ×ℕ) := [(90,21)]
theorem s159_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job159 s159_0 := by
  have sub : caps159_0 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps159_0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 325 rfl (.slab .leaf .leaf) job159 s159_0 rfl (by decide +kernel) (by decide +kernel)
def s159_1 := job159.block.steps[1]'(by decide +kernel)
def caps159_1 : List (ℕ×ℕ) := [(90,21)]
theorem s159_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job159 s159_1 := by
  have sub : caps159_1 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps159_1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 325 rfl .leaf job159 s159_1 rfl (by decide +kernel) (by decide +kernel)
theorem paid159 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job159.block.steps, PrimeHeightJob r job159 s := by
  intro s hs
  change s∈[s159_0,s159_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s159_0_paid pe
  · exact s159_1_paid pe
#print axioms paid159
def s160_0 := job160.block.steps[0]'(by decide +kernel)
def caps160_0 : List (ℕ×ℕ) := [(90,21)]
theorem s160_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job160 s160_0 := by
  have sub : caps160_0 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps160_0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 325 rfl .leaf job160 s160_0 rfl (by decide +kernel) (by decide +kernel)
theorem paid160 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job160.block.steps, PrimeHeightJob r job160 s := by
  intro s hs
  change s∈[s160_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s160_0_paid pe
#print axioms paid160
def s161_0 := job161.block.steps[0]'(by decide +kernel)
def caps161_0 : List (ℕ×ℕ) := [(90,21)]
theorem s161_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job161 s161_0 := by
  have sub : caps161_0 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps161_0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 325 rfl (.slab .leaf .leaf) job161 s161_0 rfl (by decide +kernel) (by decide +kernel)
def s161_1 := job161.block.steps[1]'(by decide +kernel)
def caps161_1 : List (ℕ×ℕ) := [(90,21)]
theorem s161_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job161 s161_1 := by
  have sub : caps161_1 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps161_1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 325 rfl .leaf job161 s161_1 rfl (by decide +kernel) (by decide +kernel)
theorem paid161 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job161.block.steps, PrimeHeightJob r job161 s := by
  intro s hs
  change s∈[s161_0,s161_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s161_0_paid pe
  · exact s161_1_paid pe
#print axioms paid161
def s162_0 := job162.block.steps[0]'(by decide +kernel)
def caps162_0 : List (ℕ×ℕ) := [(90,21)]
theorem s162_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job162 s162_0 := by
  have sub : caps162_0 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps162_0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 325 rfl .leaf job162 s162_0 rfl (by decide +kernel) (by decide +kernel)
theorem paid162 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job162.block.steps, PrimeHeightJob r job162 s := by
  intro s hs
  change s∈[s162_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s162_0_paid pe
#print axioms paid162
def s163_0 := job163.block.steps[0]'(by decide +kernel)
def caps163_0 : List (ℕ×ℕ) := [(90,21)]
theorem s163_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job163 s163_0 := by
  have sub : caps163_0 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps163_0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 325 rfl .leaf job163 s163_0 rfl (by decide +kernel) (by decide +kernel)
def s163_1 := job163.block.steps[1]'(by decide +kernel)
def caps163_1 : List (ℕ×ℕ) := [(90,21)]
theorem s163_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job163 s163_1 := by
  have sub : caps163_1 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps163_1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 325 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job163 s163_1 rfl (by decide +kernel) (by decide +kernel)
theorem paid163 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job163.block.steps, PrimeHeightJob r job163 s := by
  intro s hs
  change s∈[s163_0,s163_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s163_0_paid pe
  · exact s163_1_paid pe
#print axioms paid163
def s164_0 := job164.block.steps[0]'(by decide +kernel)
def caps164_0 : List (ℕ×ℕ) := [(22,7),(90,21)]
theorem s164_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job164 s164_0 := by
  have sub : caps164_0 ⊆ Caps127u1.bounds := List.Sublist.subset ((by decide +kernel) : caps164_0.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    r context.adm context.deg 325 rfl .leaf job164 s164_0 rfl (by decide +kernel) (by decide +kernel)
theorem paid164 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job164.block.steps, PrimeHeightJob r job164 s := by
  intro s hs
  change s∈[s164_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s164_0_paid pe
#print axioms paid164
end
end ClosedCusp.Funded306.Point48
