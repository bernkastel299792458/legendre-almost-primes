import S8.RealRows.Funded279
import RowWheel
import SmoothPrices.S8Wheel279
import Caps67u1
import SmoothPrices.S8PlanSparse279
import SmoothPrices.S8Sparse279Short
import S9High.Substep
namespace K1Next.SmoothPrices.S8Row279.Point72
open LegendreP2.Skeleton LegendreP2.Proofs ClosedCusp
noncomputable section
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables Q4 Q7 G28
abbrev job147 := Ledger.editJob values 147 Funded279.job147
abbrev job148 := Ledger.editJob values 148 Funded279.job148
abbrev job149 := Ledger.editJob values 149 Funded279.job149
abbrev job150 := Ledger.editJob values 150 Funded279.job150
abbrev job151 := Ledger.editJob values 151 Funded279.job151
abbrev job152 := Ledger.editJob values 152 Funded279.job152
abbrev job153 := Ledger.editJob values 153 Funded279.job153
abbrev job154 := Ledger.editJob values 154 Funded279.job154
def s147_0 := job147.block.steps[0]'(by decide +kernel)
theorem s147_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job147 s147_0 := by
  have src := ClosedCusp.Direct279.W84.paidJ147K0
  exact src
def s147_1 := job147.block.steps[1]'(by decide +kernel)
theorem s147_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job147 s147_1 := by
  have src := ClosedCusp.Direct279.W84.paidJ147K1
  exact src
def s147_2 := job147.block.steps[2]'(by decide +kernel)
theorem s147_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job147 s147_2 := by
  have src := ClosedCusp.Direct279.W84.paidJ147K2
  exact src
theorem paid147 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job147.block.steps, PrimeHeightJob r job147 s := by
  intro s hs
  change s∈[s147_0,s147_1,s147_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s147_0_paid pe
  · exact s147_1_paid pe
  · exact s147_2_paid pe
#print axioms paid147
def s148_0 := job148.block.steps[0]'(by decide +kernel)
theorem s148_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job148 s148_0 := by
  have src := ClosedCusp.Direct279.W84.paidJ148K0
  exact src
def s148_1 := job148.block.steps[1]'(by decide +kernel)
theorem s148_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job148 s148_1 := by
  have src := ClosedCusp.Direct279.W84.paidJ148K1
  exact src
def s148_2 := job148.block.steps[2]'(by decide +kernel)
theorem s148_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job148 s148_2 := by
  have src := ClosedCusp.Direct279.W84.paidJ148K2
  exact src
theorem paid148 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job148.block.steps, PrimeHeightJob r job148 s := by
  intro s hs
  change s∈[s148_0,s148_1,s148_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s148_0_paid pe
  · exact s148_1_paid pe
  · exact s148_2_paid pe
#print axioms paid148
def s149_0 := job149.block.steps[0]'(by decide +kernel)
theorem s149_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job149 s149_0 := by
  have src := ClosedCusp.Direct279.W84.paidJ149K0
  exact src
def s149_1 := job149.block.steps[1]'(by decide +kernel)
theorem s149_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job149 s149_1 := by
  have src := ClosedCusp.Direct279.W84.paidJ149K1
  exact src
def s149_2 := job149.block.steps[2]'(by decide +kernel)
def caps149_2 : List (ℕ×ℕ) := [(90,21),(94,22),(100,23)]
theorem s149_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job149 s149_2 := by
  have sub : caps149_2 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps149_2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 290 rfl (.slab .leaf .leaf) job149 s149_2 rfl (by decide +kernel) (by decide +kernel)
theorem paid149 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job149.block.steps, PrimeHeightJob r job149 s := by
  intro s hs
  change s∈[s149_0,s149_1,s149_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s149_0_paid pe
  · exact s149_1_paid pe
  · exact s149_2_paid pe
#print axioms paid149
def s150_0 := job150.block.steps[0]'(by decide +kernel)
def caps150_0 : List (ℕ×ℕ) := [(90,21)]
theorem s150_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job150 s150_0 := by
  have sub : caps150_0 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps150_0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 290 rfl (.slab .leaf .leaf) job150 s150_0 rfl (by decide +kernel) (by decide +kernel)
def s150_1 := job150.block.steps[1]'(by decide +kernel)
def caps150_1 : List (ℕ×ℕ) := [(90,21)]
theorem s150_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job150 s150_1 := by
  have sub : caps150_1 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps150_1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 290 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job150 s150_1 rfl (by decide +kernel) (by decide +kernel)
def s150_2 := job150.block.steps[2]'(by decide +kernel)
theorem s150_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job150 s150_2 := S8FlexTree.price_substep r job150 K1Next.SmoothPrices.Sparse279.J150K2s s150_2 context.adm context.deg (by decide +kernel) K1Next.SmoothPrices.Sparse279.J150K2
def s150_3 := job150.block.steps[3]'(by decide +kernel)
def caps150_3 : List (ℕ×ℕ) := [(90,21)]
theorem s150_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job150 s150_3 := by
  have sub : caps150_3 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps150_3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 290 rfl .leaf job150 s150_3 rfl (by decide +kernel) (by decide +kernel)
theorem paid150 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job150.block.steps, PrimeHeightJob r job150 s := by
  intro s hs
  change s∈[s150_0,s150_1,s150_2,s150_3] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact s150_0_paid pe
  · exact s150_1_paid pe
  · exact s150_2_paid pe
  · exact s150_3_paid pe
#print axioms paid150
def s151_0 := job151.block.steps[0]'(by decide +kernel)
theorem s151_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job151 s151_0 := S8FlexTree.price_substep r job151 K1Next.SmoothPrices.Sparse279.J151K0s s151_0 context.adm context.deg (by decide +kernel) K1Next.SmoothPrices.Sparse279.J151K0
def s151_1 := job151.block.steps[1]'(by decide +kernel)
theorem s151_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job151 s151_1 := S8FlexTree.price_substep r job151 K1Next.SmoothPrices.Sparse279.J151K1s s151_1 context.adm context.deg (by decide +kernel) K1Next.SmoothPrices.Sparse279.J151K1
def s151_2 := job151.block.steps[2]'(by decide +kernel)
def caps151_2 : List (ℕ×ℕ) := [(90,21)]
theorem s151_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job151 s151_2 := by
  have sub : caps151_2 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps151_2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 290 rfl .leaf job151 s151_2 rfl (by decide +kernel) (by decide +kernel)
theorem paid151 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job151.block.steps, PrimeHeightJob r job151 s := by
  intro s hs
  change s∈[s151_0,s151_1,s151_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s151_0_paid pe
  · exact s151_1_paid pe
  · exact s151_2_paid pe
#print axioms paid151
def s152_0 := job152.block.steps[0]'(by decide +kernel)
theorem s152_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job152 s152_0 := S8FlexTree.price_substep r job152 K1Next.SmoothPrices.Sparse279.J152K0s s152_0 context.adm context.deg (by decide +kernel) K1Next.SmoothPrices.Sparse279.J152K0
def s152_1 := job152.block.steps[1]'(by decide +kernel)
theorem s152_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job152 s152_1 := S8FlexTree.price_substep r job152 K1Next.SmoothPrices.Sparse279.J152K1s s152_1 context.adm context.deg (by decide +kernel) K1Next.SmoothPrices.Sparse279.J152K1
def s152_2 := job152.block.steps[2]'(by decide +kernel)
theorem s152_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job152 s152_2 := S8FlexTree.price_substep r job152 K1Next.SmoothPrices.Sparse279.J152K2s s152_2 context.adm context.deg (by decide +kernel) K1Next.SmoothPrices.Sparse279.J152K2
theorem paid152 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job152.block.steps, PrimeHeightJob r job152 s := by
  intro s hs
  change s∈[s152_0,s152_1,s152_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s152_0_paid pe
  · exact s152_1_paid pe
  · exact s152_2_paid pe
#print axioms paid152
def s153_0 := job153.block.steps[0]'(by decide +kernel)
theorem s153_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job153 s153_0 := S8FlexTree.price_substep r job153 K1Next.SmoothPrices.Sparse279.J153K0s s153_0 context.adm context.deg (by decide +kernel) K1Next.SmoothPrices.Sparse279.J153K0
def s153_1 := job153.block.steps[1]'(by decide +kernel)
theorem s153_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job153 s153_1 := S8FlexTree.price_substep r job153 K1Next.SmoothPrices.Sparse279.J153K1s s153_1 context.adm context.deg (by decide +kernel) K1Next.SmoothPrices.Sparse279.J153K1
def s153_2 := job153.block.steps[2]'(by decide +kernel)
theorem s153_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job153 s153_2 := S8FlexTree.price_substep r job153 K1Next.SmoothPrices.Sparse279.J153K2s s153_2 context.adm context.deg (by decide +kernel) K1Next.SmoothPrices.Sparse279.J153K2
theorem paid153 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job153.block.steps, PrimeHeightJob r job153 s := by
  intro s hs
  change s∈[s153_0,s153_1,s153_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s153_0_paid pe
  · exact s153_1_paid pe
  · exact s153_2_paid pe
#print axioms paid153
def s154_0 := job154.block.steps[0]'(by decide +kernel)
def caps154_0 : List (ℕ×ℕ) := [(90,21)]
theorem s154_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job154 s154_0 := by
  have sub : caps154_0 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps154_0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 290 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job154 s154_0 rfl (by decide +kernel) (by decide +kernel)
def s154_1 := job154.block.steps[1]'(by decide +kernel)
theorem s154_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job154 s154_1 := S8FlexTree.price_substep r job154 K1Next.SmoothPrices.Sparse279.J154K1s s154_1 context.adm context.deg (by decide +kernel) K1Next.SmoothPrices.Sparse279.J154K1
def s154_2 := job154.block.steps[2]'(by decide +kernel)
theorem s154_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job154 s154_2 := S8FlexTree.price_substep r job154 K1Next.SmoothPrices.Sparse279.J154K2s s154_2 context.adm context.deg (by decide +kernel) K1Next.SmoothPrices.Sparse279.J154K2
theorem paid154 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job154.block.steps, PrimeHeightJob r job154 s := by
  intro s hs
  change s∈[s154_0,s154_1,s154_2] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s154_0_paid pe
  · exact s154_1_paid pe
  · exact s154_2_paid pe
#print axioms paid154
end
end K1Next.SmoothPrices.S8Row279.Point72
namespace K1Next.SmoothPrices.S8Row279
open LegendreP2.Skeleton LegendreP2.Proofs ClosedCusp
noncomputable section
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
def Point72Bank : Ledger.Prices r plan := by
  refine ⟨[147, 148, 149, 150, 151, 152, 153, 154],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : Point72.job147=b := Option.some.inj atJob
    exact e ▸ Point72.paid147 pe
  rcases listed with rfl | listed
  · have e : Point72.job148=b := Option.some.inj atJob
    exact e ▸ Point72.paid148 pe
  rcases listed with rfl | listed
  · have e : Point72.job149=b := Option.some.inj atJob
    exact e ▸ Point72.paid149 pe
  rcases listed with rfl | listed
  · have e : Point72.job150=b := Option.some.inj atJob
    exact e ▸ Point72.paid150 pe
  rcases listed with rfl | listed
  · have e : Point72.job151=b := Option.some.inj atJob
    exact e ▸ Point72.paid151 pe
  rcases listed with rfl | listed
  · have e : Point72.job152=b := Option.some.inj atJob
    exact e ▸ Point72.paid152 pe
  rcases listed with rfl | listed
  · have e : Point72.job153=b := Option.some.inj atJob
    exact e ▸ Point72.paid153 pe
  subst j
  have e : Point72.job154=b := Option.some.inj atJob
  exact e ▸ Point72.paid154 pe
end
end K1Next.SmoothPrices.S8Row279
