import LegendreP2.Proofs.K4.PhaseQuote4

/- A numerical tree may be used at a different height on the same cell.
   The element need only exist and its admissible outer-prime range is unchanged. -/
namespace ReadOnlyReview
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA LegendreP2.Proofs.K4.PhaseSquareK4
def atHeight (i : Fin 38) (j : ℕ) (height : ℚ) : AbelStep :=
  { rowStep i ((packedRow i).codes[j]!) with height := height }

theorem paidAtHeight (i : Fin 38) (j : ℕ) (height hi : ℚ) (tree : ResidualTree)
    (hj : j < (packedRow i).codes.length) (hiEq : (frozenRow i).band.hi = some hi)
    (ok : treeCheck4 tree (frozenRow i).band hi (atHeight i j height) = true)
    (n : ℕ) (hn : 1 ≤ n) (hL : (frozenRow i).band.Contains (logX n)) :
    singletonPaid (frozenRow i).band n (atHeight i j height) := by
  have tab := lowTableChecks (frozenRow i) (List.getElem_mem ..)
  have hk := (G21.band_geometry _ n hn hL tab.1 (H25.verifiedDegree _ _ tab.2.1)).1
  apply treeSound4 tree hiEq ok n hn hL hk
  intro q hq
  have mem : (packedRow i).codes[j]! ∈ (packedRow i).codes := by
    simp [getElem!_pos, hj]
  exact cell_outer_domain _ _ n q _ (frozen_check i) mem hk hq.1 hq.2

#print axioms paidAtHeight
end ReadOnlyReview


