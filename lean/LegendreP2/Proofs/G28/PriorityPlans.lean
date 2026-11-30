import LegendreP2.Proofs.G28.Priority226
import LegendreP2.Proofs.G28.Priority468
import LegendreP2.Proofs.G28.Priority950
import LegendreP2.Proofs.G28.TightCheck

/-! U2t. Install the four verified plans before taking a window. The 76
remaining row owners supply their own fixed plan and rational check.
For each priority row only the true-window jobs are passed to the router. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton

noncomputable def priorityPlan (id : RowId) : Option OuterPlan := by
  classical
  exact if id = row226 then some plan226 else if id = row339 then some tightPlan
    else if id = row468 then some plan468 else if id = row950 then some plan950 else none

theorem priorityPlan_checked (id : RowId) (p : OuterPlan) (found : priorityPlan id = some p) :
    p.check (rowAt id) = true := by
  unfold priorityPlan at found
  split at found
  · rename_i hi
    cases hi
    cases found
    exact plan226_check
  split at found
  · rename_i hi
    cases hi
    cases found
    exact tightPlan_check
  split at found
  · rename_i hi
    cases hi
    cases found
    exact plan468_check
  split at found
  · rename_i hi
    cases hi
    cases found
    exact plan950_check
  contradiction

/-- The original U2t signature, given a price for each actual cell and
the signed fee for its own square or tree block. -/
theorem registerPriorityRows (plans : RowId → OuterPlan)
    (checked : ∀ id, priorityPlan id = none → (plans id).check (rowAt id) = true)
    (prices : ∀ id method, WithInputs
      (CellPrices (rowAt id) ((priorityPlan id).getD (plans id)) method))
    (square : ∀ id, WithInputs
      (SquareOscillations (rowAt id) ((priorityPlan id).getD (plans id))))
    (tree : ∀ id, WithInputs
      (TreeOscillations (rowAt id) ((priorityPlan id).getD (plans id)))) :
    type_of% LegendreP2.Skeleton.registerOuterPlan := by
  apply registerOuterPlan (fun id => (priorityPlan id).getD (plans id)) _ prices square tree
  intro id
  cases hv : priorityPlan id with
  | none => exact checked id hv
  | some p => exact priorityPlan_checked id p hv

end LegendreP2.Proofs.G28
