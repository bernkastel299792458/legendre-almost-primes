import LegendreP2.Proofs.G28.AnalyticShort

/-! S7 EXTENSION_PROOF §V. Uniform coprime counts and the frozen heights of block 169. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

private abbrev b169c0 := tightBlock169.block.steps[0]
private def b169c0Data : ShortCert := ⟨2310, 61, 66, 31603/512, [16, 16, 16, 16, 16, 16]⟩
private theorem b169c0Geom : b169c0Data.Geom b169c0 := by decide +kernel
private theorem b169c0Scan : b169c0Data.scanOK := by decide +kernel
private theorem b169c0Fees : b169c0Data.Fees b169c0 := by decide +kernel
private theorem b169c0Price : PrimeHeightJob tightRow tightBlock169 b169c0 :=
  shortCell_price _ _ b169c0Geom (b169c0Data.counts_of_scan b169c0Scan) b169c0Fees

private abbrev b169c1 := tightBlock169.block.steps[1]
private def b169c1Data : ShortCert := ⟨2310, 57, 63, 29365/512, [15, 15, 15, 15, 16, 16, 16]⟩
private theorem b169c1Geom : b169c1Data.Geom b169c1 := by decide +kernel
private theorem b169c1Scan : b169c1Data.scanOK := by decide +kernel
private theorem b169c1Fees : b169c1Data.Fees b169c1 := by decide +kernel
private theorem b169c1Price : PrimeHeightJob tightRow tightBlock169 b169c1 :=
  shortCell_price _ _ b169c1Geom (b169c1Data.counts_of_scan b169c1Scan) b169c1Fees

private abbrev b169c2 := tightBlock169.block.steps[2]
private def b169c2Data : ShortCert := ⟨210, 53, 58, 54571/1024, [14, 14, 14, 14, 15, 15]⟩
private theorem b169c2Geom : b169c2Data.Geom b169c2 := by decide +kernel
private theorem b169c2Scan : b169c2Data.scanOK := by decide +kernel
private theorem b169c2Fees : b169c2Data.Fees b169c2 := by decide +kernel
private theorem b169c2Price : PrimeHeightJob tightRow tightBlock169 b169c2 :=
  shortCell_price _ _ b169c2Geom (b169c2Data.counts_of_scan b169c2Scan) b169c2Fees

private abbrev b169c3 := tightBlock169.block.steps[3]
private def b169c3Data : ShortCert := ⟨210, 50, 54, 52037/1024, [13, 14, 14, 14, 14]⟩
private theorem b169c3Geom : b169c3Data.Geom b169c3 := by decide +kernel
private theorem b169c3Scan : b169c3Data.scanOK := by decide +kernel
private theorem b169c3Fees : b169c3Data.Fees b169c3 := by decide +kernel
private theorem b169c3Price : PrimeHeightJob tightRow tightBlock169 b169c3 :=
  shortCell_price _ _ b169c3Geom (b169c3Data.counts_of_scan b169c3Scan) b169c3Fees

theorem tightBlock169_prices : ∀ s ∈ tightBlock169.block.steps,
    PrimeHeightJob tightRow tightBlock169 s := by
  intro s hs
  change s ∈ [b169c0, b169c1, b169c2, b169c3] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact b169c0Price
  · exact b169c1Price
  · exact b169c2Price
  · exact b169c3Price

#print axioms tightBlock169_prices

end LegendreP2.Proofs.G28
