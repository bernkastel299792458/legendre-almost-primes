import S8.RealRows.IndexedCaps

namespace ClosedCusp.PhysicalWheelIndex
open LegendreP2.Skeleton LegendreP2.Proofs H25 H25.WheelDomain H25.WheelTables
open QuotientTable K1Next.SmoothPrices.SparseWheel

def Span (f : ℕ → Prop) (a b : ℕ) := ∀ i, a ≤ i → i < b → f i

theorem join {f : ℕ → Prop} {a b c : ℕ} (left : Span f a b) (right : Span f b c) :
    Span f a c := by
  intro i hi hj
  by_cases h : i<b
  · exact left i hi h
  · exact right i (by omega) hj

def physical (w : WheelDomain) (width count : Packed) (i : ℕ) :=
  ∀ s, wheelCount w.period s (width.read i) ≤ count.read i

theorem tile (w : WheelDomain) (width count : Packed) (a n : ℕ) (caps : List (ℕ×ℕ))
    (same : indexedCaps width count (List.range' a n) = caps)
    (known : w.CapTable caps) : Span (physical w width count) a (a+n) := by
  intro i hi hj s
  apply known (width.read i,count.read i)
  rw [←same]
  apply List.mem_map.mpr
  exact ⟨i, List.mem_range'_1.mpr ⟨hi,hj⟩,rfl⟩

theorem select (w : WheelDomain) (width count : Packed) (n : ℕ)
    (total : Span (physical w width count) 0 n)
    (ids : List ℕ) (bounds : ids.all (fun i=>decide (i<n))=true) :
    w.CapTable (indexedCaps width count ids) := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  exact total i (Nat.zero_le _) (of_decide_eq_true (List.all_eq_true.mp bounds _ hi))

#print axioms select
end ClosedCusp.PhysicalWheelIndex
