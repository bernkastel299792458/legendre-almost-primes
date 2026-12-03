import Wheel.BaseDigits
import Wheel.PointRecurrence

namespace LegendreP2.Proofs.H25.WheelTables.QuotientTable
open LegendreP2.Skeleton FutureWheel37Sieve FutureWheel37Scaled FutureWheel37Base
  FutureWheel37Table FutureWheel37Data19 Base
set_option maxRecDepth 180000
set_option maxHeartbeats 0

def Base.value (a : Packed) (n : ℕ) := 480*(n/2310) + a.read (n%2310)

theorem Base.bound (s n : ℕ) :
    wheelCount 2310 s n ≤ Base.value top2310 n ∧ Base.value bottom2310 n ≤ wheelCount 2310 s n := by
  simpa only [DirectGrid.value,Base.value,List.getElem?_toArray,eq_top2310,eq_bottom2310,Packed.agrees] using
    DirectGrid.period_bounds s n

def periodic (u len : ℕ) : Bounds :=
  ⟨len,fun j=>Base.value top2310 (u*j),fun j=>Base.value bottom2310 (u*j)⟩

theorem periodic_valid (u len : ℕ) : (periodic u len).Valid u 2310 :=
  ⟨fun _ _ s=>(Base.bound s _).1,fun _ s=>(Base.bound s _).2⟩

private theorem ub_get {W b : ℕ} {xs : List ℕ} (h : UB W b xs) (i : ℕ) (hi : i<xs.length) (s : ℕ) :
    wheelCount W s (b+i) ≤ xs[i] := by
  induction xs generalizing b i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simpa using h.1 s
    | succ j => simpa [Nat.add_assoc,Nat.add_comm 1] using ih h.2 j (by simpa using hi)

private theorem lb_get {W b : ℕ} {xs : List ℕ} (h : LB W b xs) (i s : ℕ) :
    (xs[i]?.getD 0) ≤ wheelCount W s (b+i) := by
  induction xs generalizing b i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simpa using h.1 s
    | succ j => simpa [Nat.add_assoc,Nat.add_comm 1] using ih h.2 j

theorem top19_bound (j : ℕ) (hj : j<top19.size) (s : ℕ) : wheelCount W19 s j ≤ top19.read j := by
  have h := h1
  rw [eq_top19] at h
  have len : j<top19.values.length := by simpa [Packed.values] using hj
  have g := top19.agrees j
  rw [List.getElem?_eq_getElem len,Option.getD_some] at g
  simpa only [Nat.zero_add,g] using ub_get h j len s

theorem bottom19_bound (j s : ℕ) : bottom19.read j ≤ wheelCount W19 s j := by
  simpa only [Nat.zero_add,eq_bottom19,Packed.agrees] using lb_get l1 j s

def after (u : ℕ) (cs : List Charge) (j : ℕ) : ℕ :=
  let x := price cs j (Base.value top2310 (u*j))
  if u*j<top19.size then min x (top19.read (u*j)) else x

theorem after_bound {u : ℕ} {cs : List Charge} (h : Sound u 2310 W19 cs) (j s : ℕ) :
    wheelCount W19 s (u*j) ≤ after u cs j := by
  have v := h j (Base.value top2310 (u*j)) (fun t=>(Base.bound t _).1) s
  unfold after
  split
  · rename_i e; exact le_min v (top19_bound _ e s)
  · exact v

theorem certify_fast (P : PrimeTail) (u : ℕ) (cs0 cs : List Charge) (b : ℕ) (quotes : List (ℕ×ℕ))
    (s0 : Sound u 2310 W19 cs0) (s1 : Sound u W19 P.wheel.period cs)
    (h : check (fun j=>price cs j (after u cs0 j)) b quotes=true) :
    P.wheel.CapTable (absTableU u b quotes) := by
  apply claims_abs_u
  induction quotes generalizing b with
  | nil => trivial
  | cons x xs ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨fun t=>(s1 b _ (after_bound s0 b) t).trans h.1,ih _ h.2⟩

#print axioms certify_fast
end LegendreP2.Proofs.H25.WheelTables.QuotientTable
