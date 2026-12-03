import Wheel.DirectGrid

namespace LegendreP2.Proofs.H25.WheelTables.QuotientTable
open LegendreP2.Skeleton FutureWheel37Sieve FutureWheel37Scaled FutureWheel37Base
  FutureWheel37Data19 FutureWheel37Table

structure Pair where
  hi : List ℕ
  lo : List ℕ
deriving DecidableEq

def Pair.Valid (a : Pair) (u W : ℕ) := UBu u W 0 a.hi ∧ LBu u W 0 a.lo

private theorem takeUpper {u W : ℕ} (xs : List ℕ) (b k : ℕ) (h : UBu u W b xs) :
    UBu u W b (xs.take k) := by
  induction k generalizing xs b with
  | zero => trivial
  | succ k ih =>
    cases xs with
    | nil => trivial
    | cons x xs => exact ⟨h.1, ih xs (b+1) h.2⟩

private theorem takeLower {u W : ℕ} (xs : List ℕ) (b k : ℕ) (h : LBu u W b xs) :
    LBu u W b (xs.take k) := by
  induction k generalizing xs b with
  | zero => trivial
  | succ k ih =>
    cases xs with
    | nil => trivial
    | cons x xs => exact ⟨h.1, ih xs (b+1) h.2⟩

def start (u k : ℕ) : Pair :=
  ⟨DirectGrid.samples hi2310.toArray u 0 k,DirectGrid.samples lo2310.toArray u 0 k⟩

theorem start_valid (u k : ℕ) : (start u k).Valid u 2310 := DirectGrid.sample_bounds u 0 k

def pass (a : Pair) (p k : ℕ) : Pair :=
  ⟨(stepHi p a.hi a.lo 0).take k,(stepLo p a.lo a.hi 0).take k⟩

theorem pass_valid {u W p : ℕ} {a : Pair} (h : a.Valid u W) (pp : p.Prime) (cp : p.Coprime W)
    (k : ℕ) : (pass a p k).Valid u (p*W) :=
  ⟨takeUpper _ 0 k (stepHi_ubu pp cp _ _ 0 0 pp.pos h.1 h.2),
   takeLower _ 0 k (stepLo_lbu pp cp _ _ 0 0 pp.pos h.2 h.1)⟩

def tighten (a : Pair) (u : ℕ) : Pair :=
  ⟨tightHi a.hi (decAux u 0 hi19),tightLo a.lo (decAux u 0 lo19)⟩

abbrev W19 := modulus 2310 [13,17,19]

theorem tighten_valid {u : ℕ} {a : Pair} (h : a.Valid u W19) (hu : 0<u) :
    (tighten a u).Valid u W19 :=
  ⟨tightHi_ubu _ _ 0 h.1 (dec_ub hu _ 0 0 0 (by simp) h1),
   tightLo_lbu _ _ 0 h.2 (dec_lb hu _ 0 0 0 (by simp) l1)⟩

private theorem lower_get {u W : ℕ} (xs : List ℕ) (b : ℕ) (h : LBu u W b xs) (i s : ℕ) :
    (xs[i]?.getD 0) ≤ wheelCount W s (u*(b+i)) := by
  induction xs generalizing b i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simpa using h.1 s
    | succ j => simpa [Nat.add_assoc,Nat.add_comm 1] using ih (b+1) h.2 j

structure Charge where
  p : ℕ
  lower : ℕ → ℕ

def price (cs : List Charge) (j initial : ℕ) : ℕ :=
  cs.foldl (fun h c => h-c.lower (j/c.p)) initial

def Sound (u W W' : ℕ) (cs : List Charge) : Prop :=
  ∀ j initial, (∀ s, wheelCount W s (u*j) ≤ initial) →
    ∀ s, wheelCount W' s (u*j)≤price cs j initial

theorem empty (u W : ℕ) : Sound u W W [] := fun _ _ h => h

theorem append {u W W' W'' : ℕ} {a b : List Charge}
    (ha : Sound u W W' a) (hb : Sound u W' W'' b) : Sound u W W'' (a++b) := by
  intro j initial h s
  simpa only [price,List.foldl_append] using hb j _ (ha j initial h) s

theorem charge_of_lower {u W p : ℕ} (pp : p.Prime) (cp : p.Coprime W)
    (f : ℕ → ℕ) (hf : ∀ i s, f i ≤ wheelCount W s (u*i)) : Sound u W (p*W) [⟨p,f⟩] := by
  intro j initial h s
  let d := f (j/p)
  have low : LBu u W (j/p) [d] := ⟨hf _,trivial⟩
  have e : p*(j/p)+j%p=j := Nat.div_add_mod j p
  have hi : UBu u W (p*(j/p)+j%p) [initial] := ⟨fun t=>e.symm ▸ h t,trivial⟩
  have bound := (UBu_cons.mp (stepHi_ubu pp cp [initial] [d] (j/p) (j%p) (Nat.mod_lt _ pp.pos) hi low)).1 s
  simpa only [e,price,List.foldl_cons,List.foldl_nil,List.headD_cons,d] using bound

theorem charge {u W p : ℕ} {a : Pair} (v : a.Valid u W) (pp : p.Prime) (cp : p.Coprime W)
    (f : ℕ → ℕ) (hf : ∀ i, a.lo[i]?.getD 0 = f i) : Sound u W (p*W) [⟨p,f⟩] := by
  apply charge_of_lower pp cp
  intro i s
  simpa only [←hf,Nat.zero_add] using lower_get a.lo 0 v.2 i s

def initial (u j : ℕ) : ℕ := DirectGrid.value hi2310.toArray (u*j)

def after19 (u : ℕ) (cs : List Charge) (j : ℕ) : ℕ :=
  let a := price cs j (initial u j)
  match hi19.toArray[u*j]? with
  | none => a
  | some b => min a b

theorem after19_bound {u : ℕ} {cs : List Charge} (h : Sound u 2310 W19 cs) (j s : ℕ) :
    wheelCount W19 s (u*j) ≤ after19 u cs j := by
  have first := h j (initial u j) (fun t => (DirectGrid.period_bounds t (u*j)).1) s
  unfold after19
  split
  · exact first
  · rename_i value eq
    refine le_min first ?_
    rw [List.getElem?_toArray] at eq
    obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp eq
    have known := h1
    have tablet := dec_ub (u:=1) (by decide) _ 0 0 0 (by simp) known
    have e : ∀ xs : List ℕ, decAux 1 0 xs=xs := by
      intro xs; induction xs with
      | nil => rfl
      | cons x xs ih => simpa [decAux] using ih
    rw [e] at tablet
    simpa [he] using DirectGrid.arrayUpper hi19 0 tablet (u*j) hi s

def check (fee : ℕ → ℕ) : ℕ → List (ℕ×ℕ) → Bool
  | _, [] => true
  | j, x::xs => (fee j ≤ x.2) && check fee (j+1+x.1) xs

theorem certify (P : PrimeTail) (u : ℕ) (cs0 cs : List Charge) (b : ℕ) (quotes : List (ℕ×ℕ))
    (s0 : Sound u 2310 W19 cs0) (s1 : Sound u W19 P.wheel.period cs)
    (h : check (fun j=>price cs j (after19 u cs0 j)) b quotes=true) :
    P.wheel.CapTable (absTableU u b quotes) := by
  apply claims_abs_u
  induction quotes generalizing b with
  | nil => trivial
  | cons x xs ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨fun t => (s1 b _ (after19_bound s0 b) t).trans h.1, ih _ h.2⟩

#print axioms certify
end LegendreP2.Proofs.H25.WheelTables.QuotientTable
