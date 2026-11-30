import LegendreP2.Proofs.G23.Rows

/-! S9 §4. The closed bands of the actual G23 rows R17–R31 cover [40,105]. -/
namespace LegendreP2.Proofs.H23
open LegendreP2.Skeleton LegendreP2.Proofs.G23

private def indicesFrom40 : List TagIndex :=
  (List.finRange 31).filter (fun i => decide (16 ≤ i.val))

set_option maxRecDepth 8000 in
private theorem chain_from_40 :
    chainCheck (indicesFrom40.map (fun i => (tagRow i).band)) 40 (some 105) = true := by
  decide +kernel

/-- Pick a tagged row containing the given real logarithm, including either endpoint. -/
theorem exists_tagRow_40_105 (L : ℝ) (hlo : 40 ≤ L) (hhi : L ≤ 105) :
    ∃ i : TagIndex, 16 ≤ i.val ∧ (tagRow i).band.Contains L := by
  obtain ⟨r, hr, hc⟩ := chainCovers chain_from_40 L (by exact_mod_cast hlo) (by
    intro t ht
    simp at ht
    subst t
    exact_mod_cast hhi)
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
  exact ⟨i, of_decide_eq_true (List.mem_filter.mp hi).2, hc⟩

end LegendreP2.Proofs.H23
