import LegendreP2.Proofs.G28.TightRow
import LegendreP2.Proofs.G28.Priorities

/-! U2t. Install the concrete S7-00 plan in the global dispatch, so a caller
never has to resupply its budget, square domains, or closed wheel prices. -/

namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton

theorem registerWithTight
    (geometry : type_of% band_geometry)
    (fees : WithInputs TightSquareFees) (other : WithInputs TightOtherPrices)
    (sq339 : WithInputs (SquareOscillations tightRow tightPlan))
    (tr339 : WithInputs (TreeOscillations tightRow tightPlan))
    (plans : RowId → OuterPlan)
    (checked : ∀ id, id ≠ row339 → (plans id).check (rowAt id) = true)
    (prices : ∀ id, id ≠ row339 → ∀ m, WithInputs (CellPrices (rowAt id) (plans id) m))
    (square : ∀ id, id ≠ row339 → WithInputs (SquareOscillations (rowAt id) (plans id)))
    (tree : ∀ id, id ≠ row339 → WithInputs (TreeOscillations (rowAt id) (plans id))) :
    type_of% LegendreP2.Skeleton.registerOuterPlan := by
  intro stage h rs sq wh f tail r hr
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
  let id : RowId := ⟨stage, i, hi⟩
  change ∃ p, NegativeRegistration (rowAt id) p
  by_cases ht : id = row339
  · rw [ht]
    exact ⟨tightPlan, tightRegistration sq geometry (fees h rs sq wh f tail)
      (other h rs sq wh f tail) (sq339 h rs sq wh f tail) (tr339 h rs sq wh f tail)⟩
  · exact ⟨plans id, registerRow (rowAt id) (plans id) (checked id ht)
      (fun m => prices id ht m h rs sq wh f tail) (square id ht h rs sq wh f tail)
      (tree id ht h rs sq wh f tail)⟩

#print axioms registerWithTight

end LegendreP2.Proofs.G28
