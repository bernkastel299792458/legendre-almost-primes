import LegendreP2.Proofs.G28.AnalyticShort

/-! S7 EXTENSION_PROOF §V. Uniform coprime counts and the frozen heights of block 173. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

private abbrev b173c0 := tightBlock173.block.steps[0]
private def b173c0Data : ShortCert := ⟨210, 23, 25, 12163/512, [7, 7, 7]⟩
private theorem b173c0Geom : b173c0Data.Geom b173c0 := by decide +kernel
private theorem b173c0Scan : b173c0Data.scanOK := by decide +kernel
private theorem b173c0Fees : b173c0Data.Fees b173c0 := by decide +kernel
private theorem b173c0Price : PrimeHeightJob tightRow tightBlock173 b173c0 :=
  shortCell_price _ _ b173c0Geom (b173c0Data.counts_of_scan b173c0Scan) b173c0Fees

private abbrev b173c1 := tightBlock173.block.steps[1]
private def b173c1Data : ShortCert := ⟨30, 22, 24, 22603/1024, [7, 7, 7]⟩
private theorem b173c1Geom : b173c1Data.Geom b173c1 := by decide +kernel
private theorem b173c1Scan : b173c1Data.scanOK := by decide +kernel
private theorem b173c1Fees : b173c1Data.Fees b173c1 := by decide +kernel
private theorem b173c1Price : PrimeHeightJob tightRow tightBlock173 b173c1 :=
  shortCell_price _ _ b173c1Geom (b173c1Data.counts_of_scan b173c1Scan) b173c1Fees

private abbrev b173c2 := tightBlock173.block.steps[2]
private def b173c2Data : ShortCert := ⟨30, 20, 23, 10501/512, [6, 7, 7, 7]⟩
private theorem b173c2Geom : b173c2Data.Geom b173c2 := by decide +kernel
private theorem b173c2Scan : b173c2Data.scanOK := by decide +kernel
private theorem b173c2Fees : b173c2Data.Fees b173c2 := by decide +kernel
private theorem b173c2Price : PrimeHeightJob tightRow tightBlock173 b173c2 :=
  shortCell_price _ _ b173c2Geom (b173c2Data.counts_of_scan b173c2Scan) b173c2Fees

private abbrev b173c3 := tightBlock173.block.steps[3]
private def b173c3Data : ShortCert := ⟨30, 19, 21, 9835/512, [6, 6, 7]⟩
private theorem b173c3Geom : b173c3Data.Geom b173c3 := by decide +kernel
private theorem b173c3Scan : b173c3Data.scanOK := by decide +kernel
private theorem b173c3Fees : b173c3Data.Fees b173c3 := by decide +kernel
private theorem b173c3Price : PrimeHeightJob tightRow tightBlock173 b173c3 :=
  shortCell_price _ _ b173c3Geom (b173c3Data.counts_of_scan b173c3Scan) b173c3Fees

theorem tightBlock173_prices : ∀ s ∈ tightBlock173.block.steps,
    PrimeHeightJob tightRow tightBlock173 s := by
  intro s hs
  change s ∈ [b173c0, b173c1, b173c2, b173c3] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact b173c0Price
  · exact b173c1Price
  · exact b173c2Price
  · exact b173c3Price

#print axioms tightBlock173_prices

end LegendreP2.Proofs.G28
