import LegendreP2.Proofs.H25.WheelSquareCell
import LegendreP2.Proofs.H25.Geometry
import LegendreP2.Proofs.G25.DataAllChecks
import LegendreP2.Proofs.G21.Band

/-! S9 §5. Look up the unchanged frozen price and convert successful checks
into a statement on all primes in its original half-open cell. -/
namespace LegendreP2.Proofs.H25
open LegendreP2.Skeleton LegendreP2.Proofs.G25

def squareAt (i : Fin 38) (ds : List SquareData) (p : ℕ × ℕ × ℚ) : Bool :=
  let r := (frozenRow i).band
  match (packedRow i).codes[p.1]?, ds[p.2.1]?, r.hi with
  | some c, some d, some b => decide (recipeNumber c ≠ 0) && squareCellCheck d r b (rowStep i c) p.2.2
  | _, _, _ => false

theorem squareAt_sound (api : SelbergAPI) (i : Fin 38) (ds : List SquareData) (j k : ℕ) (w : ℚ)
    (checked : ds.all SquareData.check = true) (ok : squareAt i ds (j,k,w) = true) :
    ∃ c, (packedRow i).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow i).band.Contains (logX n) →
        singletonPaid (frozenRow i).band n (rowStep i c) := by
  let r := (frozenRow i).band
  unfold squareAt at ok
  cases hc : (packedRow i).codes[j]? with
  | none => simp [hc] at ok
  | some c =>
    cases hd : ds[k]? with
    | none => simp [hd,hc] at ok
    | some d =>
      cases hb : (frozenRow i).band.hi with
      | none => simp [hc,hd,hb] at ok
      | some b =>
        simp only [hc,hd,hb,Bool.and_eq_true,decide_eq_true_eq] at ok
        have f := d.sound (List.all_eq_true.mp checked _ (List.mem_of_getElem? hd))
        refine ⟨c,rfl,?_⟩
        intro n hn hwin
        have ht := lowTableChecks (frozenRow i) (List.getElem_mem ..)
        have hk := (G21.band_geometry r n hn hwin ht.1 (verifiedDegree _ _ ht.2.1)).1
        exact squareCell_paid api d f hb ok.2 n hn hwin hk (fun q hm =>
          cell_outer_domain _ _ n q c (frozen_check i) (List.mem_of_getElem? hc) hk hm.1 hm.2)

end LegendreP2.Proofs.H25