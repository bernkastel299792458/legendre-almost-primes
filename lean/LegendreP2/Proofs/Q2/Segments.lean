import LegendreP2.Proofs.H25.FutureHybrid38Marked

/-! Q2 (S9 §4, L7). Prime-band reciprocal segments for the marked receipts of
rows 32, 33, 35, 36, 37: the row-38 list of H25A plus the band [122,129],
which only row 32 needs. -/
namespace LegendreP2.Proofs.Q2.Segments
open LegendreP2.Proofs.H25 HybridMarkedA

def segments : List Segment := ⟨122,129,7874015⟩ :: FutureHybrid38Marked.segments

private theorem v122_130 : reciprocal 122 130 = 7874015 := by
  rw [← fastRecip_eq]
  decide +kernel

theorem segments_valid : ∀ t ∈ segments, t.Valid := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | h
  · exact v122_130.symm
  · exact FutureHybrid38Marked.segments_valid t h

end LegendreP2.Proofs.Q2.Segments
