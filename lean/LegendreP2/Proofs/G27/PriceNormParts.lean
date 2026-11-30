import LegendreP2.Proofs.G27.PriceDivision
import LegendreP2.Proofs.G27.PriceCoarse
import LegendreP2.Proofs.G27.PriceNorm

/-! S7 [339,340]. Check the uniform 64th-layer norm for the coarse grid.
Division into blocks of 32 limits the size of each kernel reduction. -/
namespace LegendreP2.Proofs.G27.RosserPrice
private def normSlot (j : ℕ) : Bool :=
  decide (32 ≤ j → normCheck (Coarse.book.divisionHeight 64 j) (10^9) (j/16+1))

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000
private theorem normSlotBlock0 : queryBlock normSlot 0 32 = true := by decide +kernel
private theorem normSlotBlock1 : queryBlock normSlot 32 32 = true := by decide +kernel
private theorem normSlotBlock2 : queryBlock normSlot 64 32 = true := by decide +kernel
private theorem normSlotBlock3 : queryBlock normSlot 96 32 = true := by decide +kernel
private theorem normSlotBlock4 : queryBlock normSlot 128 32 = true := by decide +kernel
private theorem normSlotBlock5 : queryBlock normSlot 160 32 = true := by decide +kernel
private theorem normSlotBlock6 : queryBlock normSlot 192 32 = true := by decide +kernel
private theorem normSlotBlock7 : queryBlock normSlot 224 32 = true := by decide +kernel
private theorem normSlotBlock8 : queryBlock normSlot 256 32 = true := by decide +kernel
private theorem normSlotBlock9 : queryBlock normSlot 288 32 = true := by decide +kernel
private theorem normSlotBlock10 : queryBlock normSlot 320 32 = true := by decide +kernel
private theorem normSlotBlock11 : queryBlock normSlot 352 32 = true := by decide +kernel
private theorem normSlotBlock12 : queryBlock normSlot 384 32 = true := by decide +kernel
private theorem normSlotBlock13 : queryBlock normSlot 416 32 = true := by decide +kernel
private theorem normSlotBlock14 : queryBlock normSlot 448 32 = true := by decide +kernel
private theorem normSlotBlock15 : queryBlock normSlot 480 32 = true := by decide +kernel
private theorem normSlotBlock16 : queryBlock normSlot 512 32 = true := by decide +kernel
private theorem normSlotBlock17 : queryBlock normSlot 544 32 = true := by decide +kernel
private theorem normSlotBlock18 : queryBlock normSlot 576 32 = true := by decide +kernel
private theorem normSlotBlock19 : queryBlock normSlot 608 32 = true := by decide +kernel
private theorem normSlotBlock20 : queryBlock normSlot 640 32 = true := by decide +kernel
private theorem normSlotBlock21 : queryBlock normSlot 672 32 = true := by decide +kernel
private theorem normSlotBlock22 : queryBlock normSlot 704 32 = true := by decide +kernel
private theorem normSlotBlock23 : queryBlock normSlot 736 32 = true := by decide +kernel
private theorem normSlotBlock24 : queryBlock normSlot 768 32 = true := by decide +kernel
private theorem normSlotBlock25 : queryBlock normSlot 800 32 = true := by decide +kernel
private theorem normSlotBlock26 : queryBlock normSlot 832 32 = true := by decide +kernel
private theorem normSlotBlock27 : queryBlock normSlot 864 32 = true := by decide +kernel
private theorem normSlotBlock28 : queryBlock normSlot 896 32 = true := by decide +kernel
private theorem normSlotBlock29 : queryBlock normSlot 928 32 = true := by decide +kernel
private theorem normSlotBlock30 : queryBlock normSlot 960 32 = true := by decide +kernel
private theorem normSlotBlock31 : queryBlock normSlot 992 32 = true := by decide +kernel
private theorem normSlotBlock32 : queryBlock normSlot 1024 32 = true := by decide +kernel

private theorem normSlotBlocks : ∀ i : Fin 33, queryBlock normSlot (32*i.val) 32 = true
  | ⟨0, _⟩ => normSlotBlock0
  | ⟨1, _⟩ => normSlotBlock1
  | ⟨2, _⟩ => normSlotBlock2
  | ⟨3, _⟩ => normSlotBlock3
  | ⟨4, _⟩ => normSlotBlock4
  | ⟨5, _⟩ => normSlotBlock5
  | ⟨6, _⟩ => normSlotBlock6
  | ⟨7, _⟩ => normSlotBlock7
  | ⟨8, _⟩ => normSlotBlock8
  | ⟨9, _⟩ => normSlotBlock9
  | ⟨10, _⟩ => normSlotBlock10
  | ⟨11, _⟩ => normSlotBlock11
  | ⟨12, _⟩ => normSlotBlock12
  | ⟨13, _⟩ => normSlotBlock13
  | ⟨14, _⟩ => normSlotBlock14
  | ⟨15, _⟩ => normSlotBlock15
  | ⟨16, _⟩ => normSlotBlock16
  | ⟨17, _⟩ => normSlotBlock17
  | ⟨18, _⟩ => normSlotBlock18
  | ⟨19, _⟩ => normSlotBlock19
  | ⟨20, _⟩ => normSlotBlock20
  | ⟨21, _⟩ => normSlotBlock21
  | ⟨22, _⟩ => normSlotBlock22
  | ⟨23, _⟩ => normSlotBlock23
  | ⟨24, _⟩ => normSlotBlock24
  | ⟨25, _⟩ => normSlotBlock25
  | ⟨26, _⟩ => normSlotBlock26
  | ⟨27, _⟩ => normSlotBlock27
  | ⟨28, _⟩ => normSlotBlock28
  | ⟨29, _⟩ => normSlotBlock29
  | ⟨30, _⟩ => normSlotBlock30
  | ⟨31, _⟩ => normSlotBlock31
  | ⟨32, _⟩ => normSlotBlock32
  | ⟨i+33, hi⟩ => by omega

theorem coarseNorm64Checks (j : Fin 1056) :
    32 ≤ j.val → normCheck (Coarse.book.height 64 j.val) (10^9) (j.val/16+1) := by
  have h : 32 ≤ j.val → normCheck (Coarse.book.divisionHeight 64 j.val) (10^9) (j.val/16+1) :=
    of_decide_eq_true (query_of_blocks (by decide) normSlotBlocks j.val j.isLt)
  simpa only [PriceBook.divisionHeight_eq] using h

end LegendreP2.Proofs.G27.RosserPrice
