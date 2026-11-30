import LegendreP2.Proofs.G25.ShortWheel
import LegendreP2.Proofs.G25.Data

/-! S9 §5. Consecutive, zero-based indices into the two priority ledgers.
The lookup check requires a real entry and its original wheel selector. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton

def priorityCells : List (Fin 38 × ℕ) :=
  ((List.range' 846 38).map fun j => (18,j)) ++ ((List.range' 1241 23).map fun j => (31,j))

def shortAt (i : Fin 38) (j : ℕ) : Bool :=
  let p := packedRow i
  let r := (frozenRow i).band
  match p.codes[j]?, r.hi with
  | some c, some h =>
    decide (recipeNumber c = 0) && shortCheck r h (stepOfCode r p.grid c)
  | _, _ => false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem priorityCells_checked : priorityCells.all (fun ij => shortAt ij.1 ij.2) = true := by
  decide +kernel

/-- A single frozen step works for every integer in the closed row and
every prime in the half-open cell. It occurs in the actual receipt. -/
theorem priorityCells_paid (i : Fin 38) (j : ℕ) (mem : (i,j) ∈ priorityCells) :
    let p := packedRow i
    let r := (frozenRow i).band
    ∃ c, p.codes[j]? = some c ∧ blockOfCode r p.grid c ∈ (frozenReceipt i).blocks ∧
      recipeNumber c = 0 ∧ ∀ n : ℕ, 1 ≤ n → r.Contains (logX n) →
        singletonPaid r n (stepOfCode r p.grid c) := by
  obtain h := List.all_eq_true.mp priorityCells_checked (i,j) mem
  change shortAt i j = true at h
  unfold shortAt at h
  cases hidx : (packedRow i).codes[j]? with
  | none => simp [hidx] at h
  | some c =>
    cases hhi : (frozenRow i).band.hi with
    | none => simp [hidx,hhi] at h
    | some stop =>
      simp only [hidx,hhi,Bool.and_eq_true,decide_eq_true_eq] at h
      exact ⟨c,hidx, List.mem_map_of_mem (List.mem_of_getElem? hidx),
        h.1, shortCheck_paid _ _ _ hhi h.2⟩

end LegendreP2.Proofs.G25
