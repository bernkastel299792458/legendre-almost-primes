import S9High.RichTree
import S9High.FrozenTable
import ReadOnlyBridge

namespace S9Reprice
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2 LegendreP2.Proofs.K2.PhaseSquareA

def raw (i : Fin 38) (j : ℕ) (h : ℚ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → (frozenRow i).band.Contains (logX n) →
    singletonPaid (frozenRow i).band n (ReadOnlyReview.atHeight i j h)

theorem richPrice (pe : LegendreInputs.PrimeEstimates) (i : Fin 38) (j : ℕ)
    (h upper : ℚ) (t : ResidualTree) (hj : j < (packedRow i).codes.length)
    (top : (frozenRow i).band.hi = some upper)
    (ok : S9RichTree.treeCheck4 t (frozenRow i).band upper (ReadOnlyReview.atHeight i j h) = true) :
    raw i j h := by
  intro n hn hc
  have tab := lowTableChecks (frozenRow i) (List.getElem_mem ..)
  have hk := (G21.band_geometry _ n hn hc tab.1 (H25.verifiedDegree _ _ tab.2.1)).1
  apply S9RichTree.treeSound pe t top ok n hn hc hk
  intro q hq
  have hm : (packedRow i).codes[j]! ∈ (packedRow i).codes := by simp [getElem!_pos,hj]
  exact cell_outer_domain _ _ n q _ (frozen_check i) hm hk hq.1 hq.2

theorem window {i : Fin 38} {j : ℕ} {h : ℚ} {hs : List ℚ}
    (pr : raw i j h) (eq : hs[j]! = h) : Repriced.WindowPrice i hs j := by
  intro n hn hc
  change singletonPaid _ _ (ReadOnlyReview.atHeight i j hs[j]!)
  rw [eq]
  exact pr n hn hc

/-- Raising any subset of the prefix leaves every frozen certificate usable. -/
def heights (i : Fin 38) (floors : List ℚ) : List ℚ :=
  (List.range (packedRow i).codes.length).map fun j =>
    max (rowStep i (packedRow i).codes[j]!).height (floors[j]?.getD 0)

theorem dominates (i : Fin 38) (floors : List ℚ) (j : ℕ) (hj : j < (packedRow i).codes.length) :
    (rowStep i (packedRow i).codes[j]!).height ≤ (heights i floors)[j]! := by
  have atJ : (heights i floors)[j]? = some (max (rowStep i (packedRow i).codes[j]!).height (floors[j]?.getD 0)) := by
    rw [heights,List.getElem?_map,List.getElem?_range hj]
    rfl
  rw [List.getElem!_eq_getElem?_getD (l := heights i floors) (i := j),atJ]
  exact le_max_left _ _

theorem lift (i : Fin 38) (floors : List ℚ) (j : ℕ) (hj : j < (packedRow i).codes.length)
    (old : H25.PaidIndex i j) : Repriced.WindowPrice i (heights i floors) j :=
  Repriced.oldPrice i _ j hj (dominates i floors j hj) old

theorem freeze {i : Fin 38} {j : ℕ} {h : ℚ} (pr : raw i j h)
    (bound : h ≤ (rowStep i (packedRow i).codes[j]!).height) : H25.PaidIndex i j := by
  intro c hc n hn window
  have eq : (packedRow i).codes[j]! = c := by simp [List.getElem!_eq_getElem?_getD,hc]
  have old := Repriced.monoPrice i j _ _ bound n hn window (pr n hn window)
  rw [←eq]
  exact old

structure Entry (i : Fin 38) (hs : List ℚ) (pe : LegendreInputs.PrimeEstimates) where
  j : ℕ
  price : Repriced.WindowPrice i hs j

theorem prefix_paid {i : Fin 38} {hs : List ℚ} {pe : LegendreInputs.PrimeEstimates}
    (table : List (Entry i hs pe)) (bound : ℕ) (complete : table.map Entry.j = List.range bound)
    (j : ℕ) (lt : j < bound) : Repriced.WindowPrice i hs j := by
  have hm : j ∈ table.map Entry.j := complete ▸ List.mem_range.mpr lt
  obtain ⟨e,_,eq⟩ := List.mem_map.mp hm
  exact eq ▸ e.price

#print axioms richPrice
end S9Reprice
