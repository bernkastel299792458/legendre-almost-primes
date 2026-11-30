import LegendreP2.Proofs.G27.PriceFineRows20To21

/-! S7 [339,340]. Assemble the 21 checked rows of the fine Rosser table. -/
namespace LegendreP2.Proofs.G27.RosserPrice.Fine
theorem checked : ∀ k : Fin 21, book.rowOK (k.val+1) = true
  | ⟨0, _⟩ => checked1
  | ⟨1, _⟩ => checked2
  | ⟨2, _⟩ => checked3
  | ⟨3, _⟩ => checked4
  | ⟨4, _⟩ => checked5
  | ⟨5, _⟩ => checked6
  | ⟨6, _⟩ => checked7
  | ⟨7, _⟩ => checked8
  | ⟨8, _⟩ => checked9
  | ⟨9, _⟩ => checked10
  | ⟨10, _⟩ => checked11
  | ⟨11, _⟩ => checked12
  | ⟨12, _⟩ => checked13
  | ⟨13, _⟩ => checked14
  | ⟨14, _⟩ => checked15
  | ⟨15, _⟩ => checked16
  | ⟨16, _⟩ => checked17
  | ⟨17, _⟩ => checked18
  | ⟨18, _⟩ => checked19
  | ⟨19, _⟩ => checked20
  | ⟨20, _⟩ => checked21
  | ⟨k+21, h⟩ => by omega
end LegendreP2.Proofs.G27.RosserPrice.Fine
