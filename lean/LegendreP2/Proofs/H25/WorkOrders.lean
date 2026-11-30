import LegendreP2.Proofs.H25.RowAssembly
import LegendreP2.Proofs.H25.WheelSquareAPI
import LegendreP2.Proofs.G25.PhaseJobs

/-! S9 §5, L9. One dispatch entry registers its original code and radius.
Workers provide its substantive price witnesses once, with the geometric
domain, the Selberg API and the frozen indexing supplied here. -/
namespace LegendreP2.Proofs.H25
open LegendreP2.Skeleton LegendreP2.Proofs.G25

theorem paidIndex_of_wheel {i : Fin 38} {j c : ℕ}
    (idx : (packedRow i).codes[j]? = some c)
    (job : WheelCountJob (frozenRow i).band (rowStep i c)) : PaidIndex i j := by
  apply paidIndex_intro
  refine ⟨c,idx,?_⟩
  intro n hn hwin
  have tab := lowTableChecks (frozenRow i) (List.getElem_mem ..)
  have hk := (G21.band_geometry _ n hn hwin tab.1 (verifiedDegree _ _ tab.2.1)).1
  exact wheelCount_paid job n hn hwin hk fun q hq =>
    cell_outer_domain _ _ n q c (frozen_check i) (List.mem_of_getElem? idx) hk hq.1 hq.2

theorem paidIndex_of_phasePrices {i : Fin 38} {j c : ℕ} {a b : ℚ}
    (idx : (packedRow i).codes[j]? = some c) (method : recipeNumber c ≠ 0)
    (radii : (packedRow i).squareRadii c = some (a,b)) (t : PhasePrices)
    (errors : PhaseErrorJob (frozenRow i).band (rowStep i c) a b t)
    (pairs : PairCountJob (frozenRow i).band (rowStep i c) a b t)
    (budget : PhaseBudgetJob (frozenRow i).band (rowStep i c) a b t) : PaidIndex i j := by
  let r := (frozenRow i).band
  have hm := List.mem_of_getElem? idx
  have tab := lowTableChecks (frozenRow i) (List.getElem_mem ..)
  obtain ⟨a',b',h',fit⟩ := radius_of_check (frozen_radius_check i) c hm method
  rw [radii] at h'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h')
  have valid (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n)) :=
    (G21.band_geometry _ n hn hc tab.1 (verifiedDegree _ _ tab.2.1)).1
  have job : PhaseCellJob r (rowStep i c) a b := by
    apply phaseCellJob_of_prices squareAPI _ _ _ _ t errors pairs budget
    · obtain ⟨_,_,_,hd,hhalf,_⟩ := tab.1
      exact ⟨Rat.cast_nonneg.mpr hd,by
        simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hhalf⟩
    · intro n hn hc q hq
      have hk := valid n hn hc
      exact ⟨hk,(cell_outer_domain _ _ n q c (frozen_check i) hm hk hq.1 hq.2).2,
        (cell_square_domain _ _ n q c _ _ hk hq.1 hq.2 fit).1⟩
  apply paidIndex_intro
  refine ⟨c,idx,?_⟩
  intro n hn hc
  have hk := valid n hn hc
  exact phaseCell_paid squareAPI job n hn hc hk
    (fun q hq => cell_outer_domain _ _ n q c (frozen_check i) hm hk hq.1 hq.2)
    (fun q hq => cell_square_domain _ _ n q c _ _ hk hq.1 hq.2 fit)

end LegendreP2.Proofs.H25
