import LegendreP2.Proofs.G27.SlabRootCharges01To11
import LegendreP2.Proofs.G27.SlabRootCharges12To22
import LegendreP2.Proofs.G27.SlabRootCharges23To33
import LegendreP2.Proofs.G27.SlabMarkedCharges03To13

/-! S7 finite_fourier. Assemble the 46 checked [339,340] block budgets. -/
namespace LegendreP2.Proofs.G27
open SlabRows

private theorem rootTable : ∀ i : Fin 34, checkRoot i = true
  | ⟨0, _⟩ => root0
  | ⟨1, _⟩ => root1
  | ⟨2, _⟩ => root2
  | ⟨3, _⟩ => root3
  | ⟨4, _⟩ => root4
  | ⟨5, _⟩ => root5
  | ⟨6, _⟩ => root6
  | ⟨7, _⟩ => root7
  | ⟨8, _⟩ => root8
  | ⟨9, _⟩ => root9
  | ⟨10, _⟩ => root10
  | ⟨11, _⟩ => root11
  | ⟨12, _⟩ => root12
  | ⟨13, _⟩ => root13
  | ⟨14, _⟩ => root14
  | ⟨15, _⟩ => root15
  | ⟨16, _⟩ => root16
  | ⟨17, _⟩ => root17
  | ⟨18, _⟩ => root18
  | ⟨19, _⟩ => root19
  | ⟨20, _⟩ => root20
  | ⟨21, _⟩ => root21
  | ⟨22, _⟩ => root22
  | ⟨23, _⟩ => root23
  | ⟨24, _⟩ => root24
  | ⟨25, _⟩ => root25
  | ⟨26, _⟩ => root26
  | ⟨27, _⟩ => root27
  | ⟨28, _⟩ => root28
  | ⟨29, _⟩ => root29
  | ⟨30, _⟩ => root30
  | ⟨31, _⟩ => root31
  | ⟨32, _⟩ => root32
  | ⟨33, _⟩ => root33
  | ⟨k + 34, h⟩ => by omega

private theorem markedTable : ∀ i : Fin 15, 3 ≤ i.val → checkMarked i = true
  | ⟨0, _⟩, h => False.elim ((by decide : ¬ 3 ≤ (0 : ℕ)) h)
  | ⟨1, _⟩, h => False.elim ((by decide : ¬ 3 ≤ (1 : ℕ)) h)
  | ⟨2, _⟩, h => False.elim ((by decide : ¬ 3 ≤ (2 : ℕ)) h)
  | ⟨3, _⟩, _ => marked3
  | ⟨4, _⟩, _ => marked4
  | ⟨5, _⟩, _ => marked5
  | ⟨6, _⟩, _ => marked6
  | ⟨7, _⟩, _ => marked7
  | ⟨8, _⟩, _ => marked8
  | ⟨9, _⟩, _ => marked9
  | ⟨10, _⟩, _ => marked10
  | ⟨11, _⟩, _ => marked11
  | ⟨12, _⟩, _ => marked12
  | ⟨13, _⟩, _ => marked13
  | ⟨14, _⟩, _ => marked14
  | ⟨k + 15, h⟩, _ => by omega

theorem slabRootCharge (i : Fin 34) :
    slabCharge (((13/25)*rootBlockHi i:ℚ):ℝ) ((rootBlockTotal i-(13/25)*rootBlockHi i:ℚ):ℝ)
      ((tightRow.U-tightRow.V:ℚ):ℝ) (rootCountRate i) (rootCountRate i) 1 (rootFourierK i) ≤
      (tightRootFee i:ℝ) :=
  SlabCert.sound (rootTable i)

theorem slabMarkedCharge (i : Fin 15) (hi : 3 ≤ i.val) :
    slabCharge (((13/25)*markedBlockHi i:ℚ):ℝ) ((markedBlockTotal i-(13/25)*markedBlockHi i:ℚ):ℝ)
      (markedWeight (markedBlockHi i):ℝ) (markedCountRate i) 1 (if i.val=14 then 1 else 3)
      (markedFourierK i) ≤ (tightMarkedFee i:ℝ) := by
  simpa only [Rat.cast_one] using SlabCert.sound (markedTable i hi)

end LegendreP2.Proofs.G27
