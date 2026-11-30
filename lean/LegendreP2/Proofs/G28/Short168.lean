import LegendreP2.Proofs.G28.AnalyticShort

/-! S7 EXTENSION_PROOF §V. Uniform coprime counts and the frozen heights of block 168. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

private abbrev b168c0 := tightBlock168.block.steps[0]
private def b168c0Data : ShortCert := ⟨2310, 76, 84, 19697/256, [18, 19, 19, 19, 19, 20, 20, 20, 20]⟩
private theorem b168c0Geom : b168c0Data.Geom b168c0 := by decide +kernel
private theorem b168c0Scan : b168c0Data.scanOK := by decide +kernel
private theorem b168c0Fees : b168c0Data.Fees b168c0 := by decide +kernel
private theorem b168c0Price : PrimeHeightJob tightRow tightBlock168 b168c0 :=
  shortCell_price _ _ b168c0Geom (b168c0Data.counts_of_scan b168c0Scan) b168c0Fees

private abbrev b168c1 := tightBlock168.block.steps[1]
private def b168c1Data : ShortCert := ⟨2310, 71, 78, 9151/128, [18, 18, 18, 18, 18, 18, 19, 19]⟩
private theorem b168c1Geom : b168c1Data.Geom b168c1 := by decide +kernel
private theorem b168c1Scan : b168c1Data.scanOK := by decide +kernel
private theorem b168c1Fees : b168c1Data.Fees b168c1 := by decide +kernel
private theorem b168c1Price : PrimeHeightJob tightRow tightBlock168 b168c1 :=
  shortCell_price _ _ b168c1Geom (b168c1Data.counts_of_scan b168c1Scan) b168c1Fees

private abbrev b168c2 := tightBlock168.block.steps[2]
private def b168c2Data : ShortCert := ⟨2310, 66, 73, 8503/128, [16, 17, 17, 17, 17, 18, 18, 18]⟩
private theorem b168c2Geom : b168c2Data.Geom b168c2 := by decide +kernel
private theorem b168c2Scan : b168c2Data.scanOK := by decide +kernel
private theorem b168c2Fees : b168c2Data.Fees b168c2 := by decide +kernel
private theorem b168c2Price : PrimeHeightJob tightRow tightBlock168 b168c2 :=
  shortCell_price _ _ b168c2Geom (b168c2Data.counts_of_scan b168c2Scan) b168c2Fees

private abbrev b168c3 := tightBlock168.block.steps[3]
private def b168c3Data : ShortCert := ⟨2310, 64, 68, 66365/1024, [16, 16, 16, 17, 17]⟩
private theorem b168c3Geom : b168c3Data.Geom b168c3 := by decide +kernel
private theorem b168c3Scan : b168c3Data.scanOK := by decide +kernel
private theorem b168c3Fees : b168c3Data.Fees b168c3 := by decide +kernel
private theorem b168c3Price : PrimeHeightJob tightRow tightBlock168 b168c3 :=
  shortCell_price _ _ b168c3Geom (b168c3Data.counts_of_scan b168c3Scan) b168c3Fees

theorem tightBlock168_prices : ∀ s ∈ tightBlock168.block.steps,
    PrimeHeightJob tightRow tightBlock168 s := by
  intro s hs
  change s ∈ [b168c0, b168c1, b168c2, b168c3] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact b168c0Price
  · exact b168c1Price
  · exact b168c2Price
  · exact b168c3Price

#print axioms tightBlock168_prices

end LegendreP2.Proofs.G28
