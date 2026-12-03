import Row226Modes

namespace ClosedCusp.UnitShare
open LegendreP2.Skeleton LegendreP2.Proofs G28

def full (j : BlockJob) : BlockJob :=
  {j with model := match j.model with | .square r c _ => .square r c 1 | x => x}

def plan : OuterPlan := {plan226 with jobs := plan226.jobs.map full}

theorem point_fixed (j : BlockJob) (h : j.model = .pointwise) : full j = j := by
  cases j with
  | mk b m => change m = .pointwise at h; subst m; rfl

theorem receipt : plan.receipt = plan226.receipt := rfl

private theorem full_matches (j : BlockJob) (h : j.model.matches j.block.method = true) :
    (full j).model.matches j.block.method = true := by
  cases j with
  | mk b m =>
    cases m <;> cases mode : b.method <;>
      simp_all [full, OuterKernel.matches]

set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
theorem checked : plan.check Block16.row = true := by
  have old := plan226_check
  simp only [OuterPlan.check,Bool.and_eq_true] at old ⊢
  refine ⟨⟨old.1.1, List.all_eq_true.mpr ?_⟩,old.2⟩
  intro j hj
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hj
  have h := List.all_eq_true.mp old.1.2 b hb
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨⟨full_matches b h.1.1,h.1.2⟩,h.2⟩

#print axioms checked
end ClosedCusp.UnitShare
