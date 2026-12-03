import S8.RealRows.Funded279
import RowWheel
import Caps67u1
import CapsGroup127
import SmoothPrices.S8Wheel279
import SmoothPrices.S8PlanSparse279
import SmoothPrices.S8Sparse279Short
import S9High.Substep
namespace K1Next.SmoothPrices.S8Row279.Point80
open LegendreP2.Skeleton LegendreP2.Proofs ClosedCusp
noncomputable section
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables Q4 Q7 G28
abbrev job155 := Ledger.editJob values 155 Funded279.job155
abbrev job156 := Ledger.editJob values 156 Funded279.job156
abbrev job157 := Ledger.editJob values 157 Funded279.job157
abbrev job158 := Ledger.editJob values 158 Funded279.job158
abbrev job159 := Ledger.editJob values 159 Funded279.job159
abbrev job160 := Ledger.editJob values 160 Funded279.job160
def s155_0 := job155.block.steps[0]'(by decide +kernel)
def caps155_0 : List (ℕ×ℕ) := [(90,21)]
theorem s155_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job155 s155_0 := by
  have sub : caps155_0 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps155_0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 290 rfl .leaf job155 s155_0 rfl (by decide +kernel) (by decide +kernel)
def s155_1 := job155.block.steps[1]'(by decide +kernel)
theorem s155_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job155 s155_1 := S8FlexTree.price_substep r job155 K1Next.SmoothPrices.Sparse279.J155K1s s155_1 context.adm context.deg (by decide +kernel) K1Next.SmoothPrices.Sparse279.J155K1
def s155_2 := job155.block.steps[2]'(by decide +kernel)
theorem s155_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job155 s155_2 := S8FlexTree.price_substep r job155 K1Next.SmoothPrices.Sparse279.J155K2s s155_2 context.adm context.deg (by decide +kernel) K1Next.SmoothPrices.Sparse279.J155K2
def s155_3 := job155.block.steps[3]'(by decide +kernel)
def caps155_3 : List (ℕ×ℕ) := [(90,21)]
theorem s155_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job155 s155_3 := by
  have sub : caps155_3 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps155_3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 290 rfl .leaf job155 s155_3 rfl (by decide +kernel) (by decide +kernel)
theorem paid155 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job155.block.steps, PrimeHeightJob r job155 s := by
  intro s hs
  change s∈[s155_0,s155_1,s155_2,s155_3] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact s155_0_paid pe
  · exact s155_1_paid pe
  · exact s155_2_paid pe
  · exact s155_3_paid pe
#print axioms paid155
def s156_0 := job156.block.steps[0]'(by decide +kernel)
theorem s156_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job156 s156_0 := S8FlexTree.price_substep r job156 K1Next.SmoothPrices.Sparse279.J156K0s s156_0 context.adm context.deg (by decide +kernel) K1Next.SmoothPrices.Sparse279.J156K0
def s156_1 := job156.block.steps[1]'(by decide +kernel)
theorem s156_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job156 s156_1 := S8FlexTree.price_substep r job156 K1Next.SmoothPrices.Sparse279.J156K1s s156_1 context.adm context.deg (by decide +kernel) K1Next.SmoothPrices.Sparse279.J156K1
def s156_2 := job156.block.steps[2]'(by decide +kernel)
def caps156_2 : List (ℕ×ℕ) := [(21,7),(22,7)]
theorem s156_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job156 s156_2 := by
  have sub : caps156_2 ⊆ Caps127u1.bounds := List.Sublist.subset ((by decide +kernel) : caps156_2.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    r context.adm context.deg 290 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job156 s156_2 rfl (by decide +kernel) (by decide +kernel)
theorem paid156 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job156.block.steps, PrimeHeightJob r job156 s := by
  intro s hs
  change s∈[s156_0,s156_1,s156_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s156_0_paid pe
  · exact s156_1_paid pe
  · exact s156_2_paid pe
#print axioms paid156
def s157_0 := job157.block.steps[0]'(by decide +kernel)
def caps157_0 : List (ℕ×ℕ) := [(21,7)]
theorem s157_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job157 s157_0 := by
  have sub : caps157_0 ⊆ Caps127u1.bounds := List.Sublist.subset ((by decide +kernel) : caps157_0.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    r context.adm context.deg 290 rfl (.slab .leaf .leaf) job157 s157_0 rfl (by decide +kernel) (by decide +kernel)
def s157_1 := job157.block.steps[1]'(by decide +kernel)
def caps157_1 : List (ℕ×ℕ) := [(21,7)]
theorem s157_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job157 s157_1 := by
  have sub : caps157_1 ⊆ Caps127u1.bounds := List.Sublist.subset ((by decide +kernel) : caps157_1.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    r context.adm context.deg 290 rfl (.slab .leaf .leaf) job157 s157_1 rfl (by decide +kernel) (by decide +kernel)
def s157_2 := job157.block.steps[2]'(by decide +kernel)
def caps157_2 : List (ℕ×ℕ) := [(21,7)]
theorem s157_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job157 s157_2 := by
  have sub : caps157_2 ⊆ Caps127u1.bounds := List.Sublist.subset ((by decide +kernel) : caps157_2.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    r context.adm context.deg 290 rfl .leaf job157 s157_2 rfl (by decide +kernel) (by decide +kernel)
theorem paid157 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job157.block.steps, PrimeHeightJob r job157 s := by
  intro s hs
  change s∈[s157_0,s157_1,s157_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s157_0_paid pe
  · exact s157_1_paid pe
  · exact s157_2_paid pe
#print axioms paid157
def s158_0 := job158.block.steps[0]'(by decide +kernel)
def caps158_0 : List (ℕ×ℕ) := [(21,7)]
theorem s158_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job158 s158_0 := by
  have sub : caps158_0 ⊆ Caps127u1.bounds := List.Sublist.subset ((by decide +kernel) : caps158_0.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    r context.adm context.deg 290 rfl (.slab .leaf .leaf) job158 s158_0 rfl (by decide +kernel) (by decide +kernel)
def s158_1 := job158.block.steps[1]'(by decide +kernel)
def caps158_1 : List (ℕ×ℕ) := [(21,7)]
theorem s158_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job158 s158_1 := by
  have sub : caps158_1 ⊆ Caps127u1.bounds := List.Sublist.subset ((by decide +kernel) : caps158_1.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    r context.adm context.deg 290 rfl .leaf job158 s158_1 rfl (by decide +kernel) (by decide +kernel)
def s158_2 := job158.block.steps[2]'(by decide +kernel)
def caps158_2 : List (ℕ×ℕ) := [(21,7)]
theorem s158_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job158 s158_2 := by
  have sub : caps158_2 ⊆ Caps127u1.bounds := List.Sublist.subset ((by decide +kernel) : caps158_2.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    r context.adm context.deg 290 rfl .leaf job158 s158_2 rfl (by decide +kernel) (by decide +kernel)
theorem paid158 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job158.block.steps, PrimeHeightJob r job158 s := by
  intro s hs
  change s∈[s158_0,s158_1,s158_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s158_0_paid pe
  · exact s158_1_paid pe
  · exact s158_2_paid pe
#print axioms paid158
def s159_0 := job159.block.steps[0]'(by decide +kernel)
theorem s159_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job159 s159_0 := by
  have src := ClosedCusp.Direct279.W84.paidJ159K0
  exact src
def s159_1 := job159.block.steps[1]'(by decide +kernel)
theorem s159_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job159 s159_1 := by
  have src := ClosedCusp.Direct279.W96.paidJ159K1
  exact src
def s159_2 := job159.block.steps[2]'(by decide +kernel)
theorem s159_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job159 s159_2 := by
  have src := ClosedCusp.Direct279.W96.paidJ159K2
  exact src
theorem paid159 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job159.block.steps, PrimeHeightJob r job159 s := by
  intro s hs
  change s∈[s159_0,s159_1,s159_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s159_0_paid pe
  · exact s159_1_paid pe
  · exact s159_2_paid pe
#print axioms paid159
def s160_0 := job160.block.steps[0]'(by decide +kernel)
theorem s160_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job160 s160_0 := by
  have src := ClosedCusp.Direct279.W96.paidJ160K0
  exact src
theorem paid160 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job160.block.steps, PrimeHeightJob r job160 s := by
  intro s hs
  change s∈[s160_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s160_0_paid pe
#print axioms paid160
end
end K1Next.SmoothPrices.S8Row279.Point80
namespace K1Next.SmoothPrices.S8Row279
open LegendreP2.Skeleton LegendreP2.Proofs ClosedCusp
noncomputable section
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def Point80Bank : Ledger.Prices r plan := by
  refine ⟨[155, 156, 157, 158, 159, 160],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : Point80.job155=b := Option.some.inj atJob
    exact e ▸ Point80.paid155 pe
  rcases listed with rfl | listed
  · have e : Point80.job156=b := Option.some.inj atJob
    exact e ▸ Point80.paid156 pe
  rcases listed with rfl | listed
  · have e : Point80.job157=b := Option.some.inj atJob
    exact e ▸ Point80.paid157 pe
  rcases listed with rfl | listed
  · have e : Point80.job158=b := Option.some.inj atJob
    exact e ▸ Point80.paid158 pe
  rcases listed with rfl | listed
  · have e : Point80.job159=b := Option.some.inj atJob
    exact e ▸ Point80.paid159 pe
  subst j
  have e : Point80.job160=b := Option.some.inj atJob
  exact e ▸ Point80.paid160 pe
end
end K1Next.SmoothPrices.S8Row279
