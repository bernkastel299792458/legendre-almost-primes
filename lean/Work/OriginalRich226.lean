import Repriced226
import S9High.Tail226Block10Cell0
import PanelCells12
import PanelCells14
import RichCells46
namespace ClosedCusp.OriginalRich
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G28
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
def cells : List (BlockJob × AbelStep) := [(job226_12,PanelCells12.e0), (job226_12,PanelCells12.e1), (job226_12,PanelCells12.e2), (job226_14,PanelCells14.e0), (job226_14,PanelCells14.e1), (job226_14,PanelCells14.e2), (job226_14,PanelCells14.e3), (job226_14,PanelCells14.e4), (job226_14,PanelCells14.e5), (job226_14,PanelCells14.e11), (job226_14,PanelCells14.e12), (job226_14,PanelCells14.e13), (job226_14,PanelCells14.e14), (job226_14,PanelCells14.e15), (job226_14,PanelCells14.e16), (job226_14,PanelCells14.e17), (job226_14,PanelCells14.e18), (job226_14,PanelCells14.e19), (job226_14,PanelCells14.e20), (job226_14,PanelCells14.e21), (job226_14,PanelCells14.e22), (job226_14,PanelCells14.e23), (job226_14,PanelCells14.e24), (job226_14,PanelCells14.e25), (job226_14,PanelCells14.e26), (job226_14,PanelCells14.e27), (job226_14,PanelCells14.e28), (job226_14,PanelCells14.e29), (job226_46,RichCells46.e0), (job226_46,RichCells46.e1), (job226_46,RichCells46.e2), (job226_46,RichCells46.e3), (job226_10,Tail226Block10Cell0.entry)]
theorem paid (pe : LegendreInputs.PrimeEstimates) (j : BlockJob) (s : AbelStep) (h : (j,s) ∈ cells) : PrimeHeightJob Block16.row j s := by
  simp only [cells,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact PanelCells12.paid0 pe
  · exact PanelCells12.paid1 pe
  · exact PanelCells12.paid2 pe
  · exact PanelCells14.paid0 pe
  · exact PanelCells14.paid1 pe
  · exact PanelCells14.paid2 pe
  · exact PanelCells14.paid3 pe
  · exact PanelCells14.paid4 pe
  · exact PanelCells14.paid5 pe
  · exact PanelCells14.paid11 pe
  · exact PanelCells14.paid12 pe
  · exact PanelCells14.paid13 pe
  · exact PanelCells14.paid14 pe
  · exact PanelCells14.paid15 pe
  · exact PanelCells14.paid16 pe
  · exact PanelCells14.paid17 pe
  · exact PanelCells14.paid18 pe
  · exact PanelCells14.paid19 pe
  · exact PanelCells14.paid20 pe
  · exact PanelCells14.paid21 pe
  · exact PanelCells14.paid22 pe
  · exact PanelCells14.paid23 pe
  · exact PanelCells14.paid24 pe
  · exact PanelCells14.paid25 pe
  · exact PanelCells14.paid26 pe
  · exact PanelCells14.paid27 pe
  · exact PanelCells14.paid28 pe
  · exact PanelCells14.paid29 pe
  · exact RichCells46.paid0 pe
  · exact RichCells46.paid1 pe
  · exact RichCells46.paid2 pe
  · exact RichCells46.paid3 pe
  · exact Tail226Block10Cell0.paid pe
structure Remaining : Prop where
  otherRows : LegendreInputs.PrimeEstimates → ∀ r ∈ s8Rows, r ≠ Block16.row → ∃ p : OuterPlan, NegativeRegistration r p
  pointHeights : LegendreInputs.PrimeEstimates → ∀ j ∈ plan226.jobs, j.model = .pointwise → ∀ s ∈ j.block.steps,
    (j,s) ∉ Height226.pricedRect → (j,s) ∉ WheelCells.receipts → (j,s) ∉ Reprice.changed → (j,s) ∉ cells → PrimeHeightJob Block16.row j s
theorem Remaining.toReprice (rest : Remaining) : Reprice.Remaining := by
  refine ⟨rest.otherRows,?_⟩
  intro pe j hj pt s hs a b c
  by_cases h : (j,s) ∈ cells
  · exact paid pe j s h
  · exact rest.pointHeights pe j hj pt s hs a b c h
theorem Remaining.toS8Neg (rest : Remaining) : S8Neg := rest.toReprice.toS8Neg
#print axioms Remaining.toS8Neg
end ClosedCusp.OriginalRich
