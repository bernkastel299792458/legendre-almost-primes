import LegendreP2.Proofs.G23.TightMarkedData
import LegendreP2.Proofs.G23.TightRootSieve

/-! S9 §4. Rational densities, error counts and prime coverage by the three sieve blocks. -/
namespace LegendreP2.Proofs.G23
open LegendreP2.Skeleton

def markA : List ℕ := [2,3,5,7]
def markB : List ℕ := [11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103]
def markC (i : Fin 16) : Finset ℕ :=
  ((Finset.range (cellTop i)).filter Nat.Prime).filter fun p => 103 < p

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

theorem mark_sieve_receipt : ∀ i : Fin 16,
    markDensity i ≤ (bonMain markA markB).three -
      (bonMain markA markB).two * ∑ q ∈ markC i, 1/(q:ℚ) ∧
    (bonError markA markB).three + (markC i).card * (bonError markA markB).two ≤ markError i := by
  decide +kernel

theorem cover_mark (i : Fin 16) (q : ℕ) (hq : q.Prime) (ht : q < cellTop i) :
    q ∈ (markC i).toList ++ (markB ++ markA) := by
  rcases le_or_gt q 103 with h | h
  · have hs : ∀ p : Fin 104, p.val.Prime → p.val ∈ markB ++ markA := by decide +kernel
    exact List.mem_append_right _ (hs ⟨q,by omega⟩ hq)
  · exact List.mem_append_left _ (Finset.mem_toList.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht,hq⟩,h⟩))


end LegendreP2.Proofs.G23
