import SmoothPrices.S8HybridBoth

namespace K1Next.SmoothPrices.SparseWheel
open LegendreP2.Skeleton LegendreP2.Proofs H25 H25.WheelTables QuotientTable

def indexedCaps (widths counts : Packed) (ids : List ℕ) : List (ℕ × ℕ) :=
  ids.map fun i => (widths.read i, counts.read i)

/-- Each use from a shared table only checks the indices of its own width certificates. -/
theorem selectedCaps {a : Stage} (av : Valid a) (p : PrimeTail) (same : a.modulus = p.wheel.period)
    (widths counts : Packed) (n : ℕ)
    (proofs : Between (fun i => affordable a p (widths.read i, counts.read i)) 0 n)
    (ids : List ℕ) (inside : ids.all (fun i => decide (i < n)) = true) :
    p.wheel.CapTable (indexedCaps widths counts ids) := by
  apply eitherCaps av p same
  apply List.all_eq_true.mpr
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  exact proofs i (Nat.zero_le i) (of_decide_eq_true (List.all_eq_true.mp inside i hi))

#print axioms selectedCaps
end K1Next.SmoothPrices.SparseWheel
