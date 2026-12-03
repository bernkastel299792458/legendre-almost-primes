import PyramidCaps
import S8.RealRows.IndexedCaps

namespace ClosedCusp.SumWheelBounds
open LegendreP2.Skeleton LegendreP2.Proofs H25 H25.WheelTables H25.FutureWheel37Sieve
open QuotientTable K1Next.SmoothPrices.SparseWheel

def atIndex (size : ℕ) (table : ℕ → ℕ) (i : ℕ) : ℕ := if i < size then table i else 0

def cost (size : ℕ) (width upper : ℕ → ℕ) (n : ℕ) (ij : ℕ × ℕ) : ℕ :=
  atIndex size upper ij.1 + atIndex size upper ij.2 +
    (n - (atIndex size width ij.1 + atIndex size width ij.2))

theorem interval (W size : ℕ) (width upper : ℕ → ℕ)
    (bank : ∀ i, i < size → ∀ s, wheelCount W s (width i) ≤ upper i)
    (s n : ℕ) (ij : ℕ × ℕ) : wheelCount W s n ≤ cost size width upper n ij := by
  have use (i p : ℕ) : wheelCount W p (atIndex size width i) ≤ atIndex size upper i := by
    by_cases h : i < size
    · simpa [atIndex,h] using bank i h p
    · simp [atIndex,h,wheelCount]
  let a := atIndex size width ij.1
  let b := atIndex size width ij.2
  have split : wheelCount W s (a+b) ≤ atIndex size upper ij.1 + atIndex size upper ij.2 := by
    rw [wc_add]
    exact Nat.add_le_add (use ij.1 s) (use ij.2 (s+a))
  exact (PyramidCaps.moveBound W s n (a+b)).trans (Nat.add_le_add_right split _)

def check (size : ℕ) (width upper : ℕ → ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | [],[] => true
  | x::xs, ij::tail => decide (cost size width upper x.1 ij ≤ x.2) && check size width upper xs tail
  | _,_ => false

theorem table (w : WheelDomain) (size : ℕ) (width upper : ℕ → ℕ)
    (bank : ∀ i, i < size → ∀ s, wheelCount w.period s (width i) ≤ upper i)
    (entries refs : List (ℕ × ℕ)) (ok : check size width upper entries refs = true) :
    w.CapTable entries := by
  induction entries generalizing refs with
  | nil => intro e he; simp at he
  | cons e es ih =>
    cases refs with
    | nil => simp [check] at ok
    | cons ij tail =>
      simp only [check,Bool.and_eq_true] at ok
      obtain ⟨h,t⟩ := ok
      intro x hx s
      rcases List.mem_cons.mp hx with eq | hx
      · subst x
        exact (interval w.period size width upper bank s e.1 ij).trans (of_decide_eq_true h)
      · exact ih tail t x hx s

theorem fromPacked (w : WheelDomain) (n : ℕ) (width upper : Packed)
    (bank : ∀ ids : List ℕ, ids.all (fun i => decide (i<n)) = true →
      w.CapTable (indexedCaps width upper ids))
    (entries refs : List (ℕ × ℕ)) (ok : check n width.read upper.read entries refs = true) :
    w.CapTable entries := by
  apply table w n width.read upper.read _ entries refs ok
  intro i hi s
  have h := bank [i] (by simp [hi]) (width.read i,upper.read i) (by simp [indexedCaps]) s
  exact h

#print axioms interval
#print axioms table
#print axioms fromPacked
end ClosedCusp.SumWheelBounds
