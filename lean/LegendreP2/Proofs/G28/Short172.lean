import LegendreP2.Proofs.G28.AnalyticShort

/-! S7 EXTENSION_PROOF §V. Uniform coprime counts and the frozen heights of block 172. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

private abbrev b172c0 := tightBlock172.block.steps[0]
private def b172c0Data : ShortCert := ⟨30, 29, 32, 30323/1024, [8, 8, 9, 9]⟩
private theorem b172c0Geom : b172c0Data.Geom b172c0 := by decide +kernel
private theorem b172c0Scan : b172c0Data.scanOK := by decide +kernel
private theorem b172c0Fees : b172c0Data.Fees b172c0 := by decide +kernel
private theorem b172c0Price : PrimeHeightJob tightRow tightBlock172 b172c0 :=
  shortCell_price _ _ b172c0Geom (b172c0Data.counts_of_scan b172c0Scan) b172c0Fees

private abbrev b172c1 := tightBlock172.block.steps[1]
private def b172c1Data : ShortCert := ⟨30, 27, 30, 28175/1024, [8, 8, 8, 8]⟩
private theorem b172c1Geom : b172c1Data.Geom b172c1 := by decide +kernel
private theorem b172c1Scan : b172c1Data.scanOK := by decide +kernel
private theorem b172c1Fees : b172c1Data.Fees b172c1 := by decide +kernel
private theorem b172c1Price : PrimeHeightJob tightRow tightBlock172 b172c1 :=
  shortCell_price _ _ b172c1Geom (b172c1Data.counts_of_scan b172c1Scan) b172c1Fees

private abbrev b172c2 := tightBlock172.block.steps[2]
private def b172c2Data : ShortCert := ⟨210, 25, 28, 6545/256, [7, 7, 8, 8]⟩
private theorem b172c2Geom : b172c2Data.Geom b172c2 := by decide +kernel
private theorem b172c2Scan : b172c2Data.scanOK := by decide +kernel
private theorem b172c2Fees : b172c2Data.Fees b172c2 := by decide +kernel
private theorem b172c2Price : PrimeHeightJob tightRow tightBlock172 b172c2 :=
  shortCell_price _ _ b172c2Geom (b172c2Data.counts_of_scan b172c2Scan) b172c2Fees

private abbrev b172c3 := tightBlock172.block.steps[3]
private def b172c3Data : ShortCert := ⟨210, 24, 26, 12543/512, [7, 7, 7]⟩
private theorem b172c3Geom : b172c3Data.Geom b172c3 := by decide +kernel
private theorem b172c3Scan : b172c3Data.scanOK := by decide +kernel
private theorem b172c3Fees : b172c3Data.Fees b172c3 := by decide +kernel
private theorem b172c3Price : PrimeHeightJob tightRow tightBlock172 b172c3 :=
  shortCell_price _ _ b172c3Geom (b172c3Data.counts_of_scan b172c3Scan) b172c3Fees

theorem tightBlock172_prices : ∀ s ∈ tightBlock172.block.steps,
    PrimeHeightJob tightRow tightBlock172 s := by
  intro s hs
  change s ∈ [b172c0, b172c1, b172c2, b172c3] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact b172c0Price
  · exact b172c1Price
  · exact b172c2Price
  · exact b172c3Price

#print axioms tightBlock172_prices

end LegendreP2.Proofs.G28
