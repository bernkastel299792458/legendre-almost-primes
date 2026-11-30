import LegendreP2.Proofs.G25.WheelRange

/-! S9 §5. The periodically sifted jobs discharged at the two priority rows.
Indices are zero-based in the unaltered V8/V10 receipts. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton

def priorityProfileCells : List (Fin 38 × ℕ) :=
  ((List.range' 725 96 ++ List.range' 831 8).map fun j => (18,j)) ++
  ((List.range' 1167 31 ++ List.range' 1201 4 ++ List.range' 1206 7 ++
    List.range' 1219 5 ++ List.range' 1231 4).map fun j => (31,j))

private def profileAt (i : Fin 38) (j : ℕ) : Bool :=
  let r := (frozenRow i).band
  match (packedRow i).codes[j]?, r.hi with
  | some c, some h => decide (recipeNumber c = 0 ∧ 1 ≤ 2*r.a+(rowStep i c).lo) &&
      profileTest r h (rowStep i c)
  | _, _ => false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem priorityProfile_checked :
    priorityProfileCells.all (fun ij => profileAt ij.1 ij.2) = true := by
  decide +kernel

/-- This job bounds the actual rough quotient mass for every n and q in
the named cell. It attaches to the original row and original height. -/
theorem priorityProfile_job {i : Fin 38} {j : ℕ} (mem : (i,j) ∈ priorityProfileCells) :
    ∃ c, (packedRow i).codes[j]? = some c ∧ recipeNumber c = 0 ∧
      WheelCountJob (frozenRow i).band (rowStep i c) ∧
        ∀ n : ℕ, 1 ≤ n → (frozenRow i).band.Contains (logX n) →
          singletonPaid (frozenRow i).band n (rowStep i c) := by
  have h := List.all_eq_true.mp priorityProfile_checked (i,j) mem
  change profileAt i j = true at h
  unfold profileAt at h
  cases idx : (packedRow i).codes[j]? with
  | none => simp [idx] at h
  | some c =>
    cases hhi : (frozenRow i).band.hi with
    | none => simp [idx,hhi] at h
    | some stop =>
      simp only [idx,hhi,Bool.and_eq_true,decide_eq_true_eq] at h
      exact ⟨c,by first | rfl | exact idx,h.1.1,profileTest_wheel hhi h.2,
        profileTest_paid hhi h.2 h.1.2⟩

/-- Remaining wheel work can be distributed by cell index. The two
already paid lists are removed from the obligations. -/
def RemainingWheelJobs (i : Fin 38) : Prop :=
  ∀ j c, (packedRow i).codes[j]? = some c → (i,j) ∉ priorityProfileCells →
    recipeNumber c = 0 → ¬ ShortCell (frozenRow i).band (rowStep i c) →
    WheelCountJob (frozenRow i).band (rowStep i c)

theorem rowWheelJob_of_remaining (i : Fin 38) (left : RemainingWheelJobs i) : RowWheelJob i := by
  intro c mem method other
  obtain ⟨j,idx⟩ := List.mem_iff_getElem?.mp mem
  by_cases listed : (i,j) ∈ priorityProfileCells
  · obtain ⟨c',idx',_,job,_⟩ := priorityProfile_job listed
    have : c' = c := Option.some.inj (idx'.symm.trans idx)
    exact this ▸ job
  · exact left j c idx listed method other

end LegendreP2.Proofs.G25
