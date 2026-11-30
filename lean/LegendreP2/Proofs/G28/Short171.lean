import LegendreP2.Proofs.G28.AnalyticShort

/-! S7 EXTENSION_PROOF §V. Uniform coprime counts and the frozen heights of block 171. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

private abbrev b171c0 := tightBlock171.block.steps[0]
private def b171c0Data : ShortCert := ⟨210, 39, 41, 40679/1024, [11, 11, 11]⟩
private theorem b171c0Geom : b171c0Data.Geom b171c0 := by decide +kernel
private theorem b171c0Scan : b171c0Data.scanOK := by decide +kernel
private theorem b171c0Fees : b171c0Data.Fees b171c0 := by decide +kernel
private theorem b171c0Price : PrimeHeightJob tightRow tightBlock171 b171c0 :=
  shortCell_price _ _ b171c0Geom (b171c0Data.counts_of_scan b171c0Scan) b171c0Fees

private abbrev b171c1 := tightBlock171.block.steps[1]
private def b171c1Data : ShortCert := ⟨210, 36, 41, 18899/512, [10, 11, 11, 11, 11, 11]⟩
private theorem b171c1Geom : b171c1Data.Geom b171c1 := by decide +kernel
private theorem b171c1Scan : b171c1Data.scanOK := by decide +kernel
private theorem b171c1Fees : b171c1Data.Fees b171c1 := by decide +kernel
private theorem b171c1Price : PrimeHeightJob tightRow tightBlock171 b171c1 :=
  shortCell_price _ _ b171c1Geom (b171c1Data.counts_of_scan b171c1Scan) b171c1Fees

private abbrev b171c2 := tightBlock171.block.steps[2]
private def b171c2Data : ShortCert := ⟨30, 34, 38, 35121/1024, [10, 10, 10, 11, 11]⟩
private theorem b171c2Geom : b171c2Data.Geom b171c2 := by decide +kernel
private theorem b171c2Scan : b171c2Data.scanOK := by decide +kernel
private theorem b171c2Fees : b171c2Data.Fees b171c2 := by decide +kernel
private theorem b171c2Price : PrimeHeightJob tightRow tightBlock171 b171c2 :=
  shortCell_price _ _ b171c2Geom (b171c2Data.counts_of_scan b171c2Scan) b171c2Fees

private abbrev b171c3 := tightBlock171.block.steps[3]
private def b171c3Data : ShortCert := ⟨30, 31, 35, 16317/512, [9, 9, 10, 10, 10]⟩
private theorem b171c3Geom : b171c3Data.Geom b171c3 := by decide +kernel
private theorem b171c3Scan : b171c3Data.scanOK := by decide +kernel
private theorem b171c3Fees : b171c3Data.Fees b171c3 := by decide +kernel
private theorem b171c3Price : PrimeHeightJob tightRow tightBlock171 b171c3 :=
  shortCell_price _ _ b171c3Geom (b171c3Data.counts_of_scan b171c3Scan) b171c3Fees

private abbrev b171c4 := tightBlock171.block.steps[4]
private def b171c4Data : ShortCert := ⟨30, 31, 33, 15997/512, [9, 9, 10]⟩
private theorem b171c4Geom : b171c4Data.Geom b171c4 := by decide +kernel
private theorem b171c4Scan : b171c4Data.scanOK := by decide +kernel
private theorem b171c4Fees : b171c4Data.Fees b171c4 := by decide +kernel
private theorem b171c4Price : PrimeHeightJob tightRow tightBlock171 b171c4 :=
  shortCell_price _ _ b171c4Geom (b171c4Data.counts_of_scan b171c4Scan) b171c4Fees

theorem tightBlock171_prices : ∀ s ∈ tightBlock171.block.steps,
    PrimeHeightJob tightRow tightBlock171 s := by
  intro s hs
  change s ∈ [b171c0, b171c1, b171c2, b171c3, b171c4] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact b171c0Price
  · exact b171c1Price
  · exact b171c2Price
  · exact b171c3Price
  · exact b171c4Price

#print axioms tightBlock171_prices

end LegendreP2.Proofs.G28
