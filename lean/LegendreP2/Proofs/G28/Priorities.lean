import LegendreP2.Proofs.G28.Rows

/-! U2t. Locate the four initial jobs in the frozen tables, and check the
minimum positive-minus-negative gap against all eighty frozen rows. -/

namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton

def row226 : RowId := ⟨.s8, 34, by decide⟩
def row339 : RowId := ⟨.s7, 0, by decide⟩
def row468 : RowId := ⟨.s5, 0, by decide⟩
def row950 : RowId := ⟨.s5, 8, by decide⟩

theorem priorityEndpoints :
    ((rowAt row226).lo, (rowAt row226).hi) = (226, some 228) ∧
    ((rowAt row339).lo, (rowAt row339).hi) = (339, some 340) ∧
    ((rowAt row468).lo, (rowAt row468).hi) = (468, some 469) ∧
    ((rowAt row950).lo, (rowAt row950).hi) = (950, none) := by decide

private def gapOK (r : BandRow) : Bool :=
  decide (6007/100000000 ≤ r.grant-r.cost ∧
    (r.grant-r.cost = 6007/100000000 ↔ r = rowAt row339))

set_option maxRecDepth 20000 in
private theorem gapsChecked (stage : UpperStage) : stage.rows.all gapOK = true := by
  cases stage <;> decide +kernel

theorem minimumGap (id : RowId) :
    6007/100000000 ≤ (rowAt id).grant-(rowAt id).cost ∧
    ((rowAt id).grant-(rowAt id).cost = 6007/100000000 ↔ rowAt id = rowAt row339) := by
  exact of_decide_eq_true (List.all_eq_true.mp (gapsChecked id.1) (rowAt id)
    (List.getElem_mem id.2.isLt))

#print axioms priorityEndpoints
#print axioms minimumGap

end LegendreP2.Proofs.G28
