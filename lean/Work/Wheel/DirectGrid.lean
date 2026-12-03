import Domains

namespace LegendreP2.Proofs.H25.WheelTables.DirectGrid
open LegendreP2.Skeleton FutureWheel37Sieve FutureWheel37Scaled FutureWheel37Base
  FutureWheel37Data19 FutureWheel37Table

private theorem upper_at {w : ℕ} (xs : List ℕ) (b : ℕ) (ok : UB w b xs)
    (j : ℕ) (hj : j < xs.length) (s : ℕ) : wheelCount w s (b+j) ≤ xs[j] := by
  induction xs generalizing b j with
  | nil => simp at hj
  | cons head tail ih =>
    cases j with
    | zero => simpa using (UB_cons.mp ok).1 s
    | succ j =>
      simpa [Nat.add_assoc,Nat.add_comm 1] using
        ih (b+1) (UB_cons.mp ok).2 j (by simpa using hj)

private theorem lower_at {w : ℕ} (xs : List ℕ) (b : ℕ) (ok : LB w b xs)
    (j : ℕ) (hj : j < xs.length) (s : ℕ) : xs[j] ≤ wheelCount w s (b+j) := by
  induction xs generalizing b j with
  | nil => simp at hj
  | cons head tail ih =>
    cases j with
    | zero => simpa using (LB_cons.mp ok).1 s
    | succ j =>
      simpa [Nat.add_assoc,Nat.add_comm 1] using
        ih (b+1) (LB_cons.mp ok).2 j (by simpa using hj)

private theorem periods (k s : ℕ) : wheelCount 2310 s (2310*k) = 480*k := by
  induction k with
  | zero => simp [wc_zero]
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ,wc_add,ih]
    exact congrArg (480*k+·) (le_antisymm (full2310 _).1 (full2310 _).2)

def value (base : Array ℕ) (n : ℕ) : ℕ :=
  480*(n/2310) + (base[n%2310]?.getD 0)

theorem period_bounds (s n : ℕ) :
    wheelCount 2310 s n ≤ value hi2310.toArray n ∧
      value lo2310.toArray n ≤ wheelCount 2310 s n := by
  have hr := Nat.mod_lt n (by decide : 0 < 2310)
  have a := upper_at hi2310 0 ub2310 (n%2310) (by rw [len1]; exact hr) (s+2310*(n/2310))
  have b := lower_at lo2310 0 lb2310 (n%2310) (by rw [len2]; exact hr) (s+2310*(n/2310))
  have e : wheelCount 2310 s n =
      480*(n/2310) + wheelCount 2310 (s+2310*(n/2310)) (n%2310) := by
    conv_lhs => rw [← Nat.div_add_mod n 2310]
    rw [wc_add,periods]
  rw [e]
  unfold value
  simp only [List.getElem?_toArray,List.getElem?_eq_getElem (show n%2310<hi2310.length by rw [len1]; exact hr),
    List.getElem?_eq_getElem (show n%2310<lo2310.length by rw [len2]; exact hr),Option.getD_some]
  exact ⟨Nat.add_le_add_left (by simpa using a) _,Nat.add_le_add_left (by simpa using b) _⟩

/-- Sample the periodic table only at queried multiples of the grid spacing. -/
def samples (table : Array ℕ) (u start count : ℕ) : List ℕ :=
  (List.range' start count).map fun j => value table (u*j)

theorem sample_bounds (u b count : ℕ) :
    UBu u 2310 b (samples hi2310.toArray u b count) ∧
      LBu u 2310 b (samples lo2310.toArray u b count) := by
  induction count generalizing b with
  | zero => trivial
  | succ count ih =>
    simp only [samples,List.range'_succ,List.map_cons] at *
    exact ⟨⟨fun s => (period_bounds s _).1,(ih (b+1)).1⟩,
      ⟨fun s => (period_bounds s _).2,(ih (b+1)).2⟩⟩

def upper (P : PrimeTail) (u count : ℕ) : List ℕ :=
  let a := sieve [13,17,19] (samples hi2310.toArray u 0 count) (samples lo2310.toArray u 0 count)
  (sieve P.primes (tightHi a.1 (decAux u 0 hi19)) (tightLo a.2 (decAux u 0 lo19))).1

theorem upperSound (P : PrimeTail) (u count : ℕ) (hu : 0 < u) :
    UBu u P.wheel.period 0 (upper P u count) := by
  have a := sample_bounds u 0 count
  have s1 := sieve_sound_u (u:=u) [13,17,19] 2310 _ _ p1 c1 a.1 a.2
  exact (sieve_sound_u (u:=u) P.primes _ _ _ P.prime P.coprime
    (tightHi_ubu _ _ 0 s1.1 (dec_ub hu _ 0 0 0 (by simp) h1))
    (tightLo_lbu _ _ 0 s1.2 (dec_lb hu _ 0 0 0 (by simp) l1))).1

theorem arrayUpper {u W : ℕ} (xs : List ℕ) (b : ℕ) (ok : UBu u W b xs)
    (i : ℕ) (hi : i<xs.length) (s : ℕ) : wheelCount W s (u*(b+i)) ≤ xs[i] := by
  induction xs generalizing b i with
  | nil => simp at hi
  | cons h tail ih =>
    cases i with
    | zero => simpa using (UBu_cons.mp ok).1 s
    | succ i =>
      simpa [Nat.add_assoc,Nat.add_comm 1] using
        ih (b+1) (UBu_cons.mp ok).2 i (by simpa using hi)

theorem certified (P : PrimeTail) (u count first : ℕ) (hu : 0 < u) (cs : List (ℕ×ℕ))
    (ok : chk (upper P u count) first cs = true) : P.wheel.CapTable (absTableU u first cs) := by
  have sound := chk_sound_u (u:=u) (W:=P.wheel.period) (upper P u count) 0 first cs ok (upperSound P u count hu)
  rw [Nat.zero_add] at sound
  exact claims_abs_u cs first sound

#print axioms certified
end LegendreP2.Proofs.H25.WheelTables.DirectGrid
