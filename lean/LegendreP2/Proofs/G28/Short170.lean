import LegendreP2.Proofs.G28.AnalyticShort

/-! S7 EXTENSION_PROOF §V. Uniform coprime counts and the frozen heights of block 170. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

private abbrev b170c0 := tightBlock170.block.steps[0]
private def b170c0Data : ShortCert := ⟨210, 49, 52, 25353/512, [13, 13, 14, 14]⟩
private theorem b170c0Geom : b170c0Data.Geom b170c0 := by decide +kernel
private theorem b170c0Scan : b170c0Data.scanOK := by decide +kernel
private theorem b170c0Fees : b170c0Data.Fees b170c0 := by decide +kernel
private theorem b170c0Price : PrimeHeightJob tightRow tightBlock170 b170c0 :=
  shortCell_price _ _ b170c0Geom (b170c0Data.counts_of_scan b170c0Scan) b170c0Fees

private abbrev b170c1 := tightBlock170.block.steps[1]
private def b170c1Data : ShortCert := ⟨210, 46, 50, 11779/256, [12, 12, 12, 13, 13]⟩
private theorem b170c1Geom : b170c1Data.Geom b170c1 := by decide +kernel
private theorem b170c1Scan : b170c1Data.scanOK := by decide +kernel
private theorem b170c1Fees : b170c1Data.Fees b170c1 := by decide +kernel
private theorem b170c1Price : PrimeHeightJob tightRow tightBlock170 b170c1 :=
  shortCell_price _ _ b170c1Geom (b170c1Data.counts_of_scan b170c1Scan) b170c1Fees

private abbrev b170c2 := tightBlock170.block.steps[2]
private def b170c2Data : ShortCert := ⟨210, 42, 47, 43779/1024, [11, 12, 12, 12, 12, 12]⟩
private theorem b170c2Geom : b170c2Data.Geom b170c2 := by decide +kernel
private theorem b170c2Scan : b170c2Data.scanOK := by decide +kernel
private theorem b170c2Fees : b170c2Data.Fees b170c2 := by decide +kernel
private theorem b170c2Price : PrimeHeightJob tightRow tightBlock170 b170c2 :=
  shortCell_price _ _ b170c2Geom (b170c2Data.counts_of_scan b170c2Scan) b170c2Fees

private abbrev b170c3 := tightBlock170.block.steps[3]
private def b170c3Data : ShortCert := ⟨210, 39, 44, 40803/1024, [11, 11, 11, 11, 12, 12]⟩
private theorem b170c3Geom : b170c3Data.Geom b170c3 := by decide +kernel
private theorem b170c3Scan : b170c3Data.scanOK := by decide +kernel
private theorem b170c3Fees : b170c3Data.Fees b170c3 := by decide +kernel
private theorem b170c3Price : PrimeHeightJob tightRow tightBlock170 b170c3 :=
  shortCell_price _ _ b170c3Geom (b170c3Data.counts_of_scan b170c3Scan) b170c3Fees

theorem tightBlock170_prices : ∀ s ∈ tightBlock170.block.steps,
    PrimeHeightJob tightRow tightBlock170 s := by
  intro s hs
  change s ∈ [b170c0, b170c1, b170c2, b170c3] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact b170c0Price
  · exact b170c1Price
  · exact b170c2Price
  · exact b170c3Price

#print axioms tightBlock170_prices

end LegendreP2.Proofs.G28
