import Wheel.QuotientPacked

namespace LegendreP2.Proofs.H25.WheelTables.QuotientTable
open LegendreP2.Skeleton FutureWheel37Sieve FutureWheel37Scaled

def allFrom (f : ℕ→Bool) : ℕ → ℕ → Bool
  | _,0 => true
  | l,n+1 => f l && allFrom f (l+1) n

def Between (f : ℕ→Bool) (l h : ℕ) : Prop := ∀ j, l≤j → j<h → f j=true

theorem fromCheck (f : ℕ→Bool) (l k : ℕ) (ok : allFrom f l k=true) : Between f l (l+k) := by
  intro j a b
  induction k generalizing l with
  | zero => omega
  | succ k ih =>
    simp only [allFrom,Bool.and_eq_true] at ok
    by_cases e : j=l
    · exact e ▸ ok.1
    · exact ih (l+1) ok.2 (by omega) (by omega)

theorem merge {f : ℕ→Bool} {a b c : ℕ} (x : Between f a b) (y : Between f b c) : Between f a c := by
  intro j lo hi
  by_cases small : j<b
  · exact x j lo small
  · exact y j (by omega) hi

structure Bounds where
  size : ℕ
  hi : ℕ → ℕ
  lo : ℕ → ℕ

def Bounds.Valid (a : Bounds) (u W : ℕ) : Prop :=
  (∀ j, j<a.size → ∀ s, wheelCount W s (u*j)≤a.hi j) ∧
  (∀ j s, a.lo j≤wheelCount W s (u*j))

def ofPacked (hi lo : Packed) : Bounds := ⟨hi.size,hi.read,lo.read⟩

def passes (a : Bounds) (hi lo : Packed) (p j : ℕ) : Bool :=
  decide (j<a.size ∧ j/p+1<a.size ∧ a.hi j-a.lo (j/p)≤hi.read j ∧
    lo.read j≤pickSub (a.lo j) [a.hi (j/p),a.hi (j/p+1)] (j%p))

theorem pointStep {u W p : ℕ} {a : Bounds} {hi lo : Packed} (v : a.Valid u W)
    (pp : p.Prime) (cp : p.Coprime W) (same : hi.size=lo.size)
    (tab : Between (passes a hi lo p) 0 hi.size) : (ofPacked hi lo).Valid u (p*W) := by
  have cell (j : ℕ) (hj : j<hi.size) := of_decide_eq_true (tab j (Nat.zero_le _) hj)
  have upper := charge_of_lower pp cp a.lo v.2
  refine ⟨?_,?_⟩
  · intro j hj s
    have c := cell j hj
    exact (upper j (a.hi j) (v.1 j c.1) s).trans c.2.2.1
  · intro j s
    by_cases hj : j<hi.size
    · have c := cell j hj
      have e := Nat.div_add_mod j p
      have U : UBu u W (j/p) [a.hi (j/p),a.hi (j/p+1)] :=
        ⟨v.1 _ (by omega),v.1 _ c.2.1,trivial⟩
      have L : LBu u W (p*(j/p)+j%p) [a.lo j] := ⟨e.symm ▸ v.2 j,trivial⟩
      have next := (LBu_cons.mp (stepLo_lbu pp cp _ _ (j/p) (j%p) (Nat.mod_lt _ pp.pos) L U)).1 s
      exact c.2.2.2.trans (by simpa only [e] using next)
    · have neg : ¬ j<lo.size := same ▸ hj
      simp [ofPacked,Packed.read,neg]

def tightened (a : Bounds) (u : ℕ) (hi lo : Packed) : Bounds :=
  ⟨a.size,fun j=>if u*j<hi.size then min (a.hi j) (hi.read (u*j)) else a.hi j,
   fun j=>max (a.lo j) (lo.read (u*j))⟩

theorem tightened_valid {u W : ℕ} {a : Bounds} (va : a.Valid u W) (hi lo : Packed)
    (top : ∀ k, k<hi.size → ∀ s, wheelCount W s k≤hi.read k)
    (btm : ∀ k s, lo.read k≤wheelCount W s k) : (tightened a u hi lo).Valid u W := by
  refine ⟨?_,fun j s=>max_le (va.2 j s) (btm _ _)⟩
  intro j hj s
  change _ ≤ if _ then _ else _
  split
  · rename_i e; exact le_min (va.1 j hj s) (top _ e s)
  · exact va.1 j hj s

#print axioms pointStep
end LegendreP2.Proofs.H25.WheelTables.QuotientTable
