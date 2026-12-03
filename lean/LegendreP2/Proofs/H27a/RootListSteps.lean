import LegendreP2.Proofs.H27a.RootIntegerSteps

/-! S8/S7. Compute each integer convolution by walking two consecutive
lists. Reversing the count table makes the neighbors contiguous; the
part of the list below index zero is padded by the unit density. -/
namespace LegendreP2.Proofs.H27a
open Finset

def listWeight (ws : List ℕ) (j : ℕ) := ws[j]?.getD 0
def reverseCount (r : List ℕ) (N i : ℕ) := r[N-i]?.getD densityScale

def countDot : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | w::ws, [] => w*densityScale + countDot ws []
  | w::ws, v::vs => w*v + countDot ws vs

private theorem dot_eq (ws vs : List ℕ) :
    countDot ws vs = ∑ j ∈ range ws.length, listWeight ws j * vs[j]?.getD densityScale := by
  induction ws generalizing vs with
  | nil => simp [countDot]
  | cons w ws ih =>
    rw [List.length_cons, sum_range_succ']
    cases vs with
    | nil => simp [countDot,ih,listWeight,add_comm]
    | cons v vs => simp [countDot,ih,listWeight,add_comm]

private theorem dot_conv (ws r : List ℕ) (N i : ℕ) (hi : i ≤ N) (hl : r.length = N+1)
    (h₀ : reverseCount r N 0 = densityScale) :
    countDot ws (r.drop (N-i+1)) =
    ∑ j ∈ range ws.length, listWeight ws j * reverseCount r N (i-(j+1)) := by
  rw [dot_eq]
  apply sum_congr rfl
  intro j _
  rw [List.getElem?_drop]
  by_cases hj : j+1 ≤ i
  · rw [reverseCount, show N-i+1+j=N-(i-(j+1)) by omega]
  · have hj' : i-(j+1)=0 := by omega
    rw [hj',h₀,List.getElem?_eq_none (by omega : r.length ≤ N-i+1+j)]
    rfl

def listStep (ws r : List ℕ) (N i code : ℕ) : Prop :=
  if code < 2 then SmoothStep ws.length i code (scaled (listWeight ws)) (scaled (reverseCount r N)) else
  let k := code-2
  let I := if k=0 then densityScale else reverseCount r N (i-k)+splitCost k
  k ≤ i ∧ k < 21 ∧
    2*(I*densityScale+countDot ws (r.drop (N-i+1))) ≤ i*reverseCount r N i*densityScale

instance (ws r : List ℕ) (N i code : ℕ) : Decidable (listStep ws r N i code) := by
  unfold listStep
  infer_instance

theorem listStep_sound (ws r : List ℕ) (N i code : ℕ) (hi : i ≤ N) (hl : r.length=N+1)
    (h₀ : reverseCount r N 0 = densityScale) (h : listStep ws r N i code) :
    SmoothStep ws.length i code (scaled (listWeight ws)) (scaled (reverseCount r N)) := by
  apply integerStep_sound
  unfold listStep at h
  unfold integerStep
  simpa only [dot_conv ws r N i hi hl h₀] using h

end LegendreP2.Proofs.H27a
