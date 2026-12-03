import Block16

namespace ClosedCusp
open LegendreP2.Skeleton LegendreP2.Proofs G28

def allSquares226 : List BlockJob := [job226_16,job226_17,job226_18,job226_19,job226_20,
  job226_21,job226_22,job226_23,job226_24,job226_25,job226_26,job226_27,job226_28,
  job226_29,job226_30,job226_31,job226_32]

theorem square_slots : (plan226.jobs.drop 16).take 17 = allSquares226 := rfl

private def isSquare (j : BlockJob) := match j.model with | .square .. => true | _ => false
private def allowed (j : BlockJob) := match j.model with | .square .. | .pointwise => true | _ => false

theorem square_iff_in_list (j : BlockJob) (hj : j∈plan226.jobs) :
    (∃ r c sh, j.model=OuterKernel.square r c sh) ↔ j∈allSquares226 := by
  have computed : plan226.jobs.filter isSquare=allSquares226 := rfl
  rw [←computed,List.mem_filter]
  cases h : j.model <;> simp [hj,isSquare,h]

theorem all_nonpointwise (j : BlockJob) (hj : j∈plan226.jobs) (hn : j.model ≠ .pointwise) :
    j∈allSquares226 := by
  have registered : plan226.jobs.all allowed = true := rfl
  have ok := List.all_eq_true.mp registered j hj
  apply (square_iff_in_list j hj).mp
  cases h : j.model with
  | pointwise => exact False.elim (hn h)
  | square r c sh => exact ⟨r,c,sh,rfl⟩
  | oddTree a b f => simp [allowed,h] at ok

#print axioms all_nonpointwise
end ClosedCusp
