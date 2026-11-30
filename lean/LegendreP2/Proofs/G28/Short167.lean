import LegendreP2.Proofs.G28.AnalyticShort

/-! S7 EXTENSION_PROOF §V. The two fine cells with left endpoint at least
47/50 in wheel block 167 of the frozen row [339,340]. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

private def cert3 : ShortCert :=
  ⟨2310, 82, 91, 84793/1024, [20,20,20,21,21,21,21,21,21,22]⟩

private def cert4 : ShortCert :=
  ⟨210, 82, 84, 84637/1024, [20,20,20]⟩

private theorem ok3 : cert3.scanOK := by decide +kernel
private theorem ok4 : cert4.scanOK := by decide +kernel

theorem tightBlock167_price3 : PrimeHeightJob tightRow tightBlock167 tightBlock167.block.steps[3] :=
  shortCell_price _ cert3 (by decide +kernel) (cert3.counts_of_scan ok3) (by decide +kernel)

theorem tightBlock167_price4 : PrimeHeightJob tightRow tightBlock167 tightBlock167.block.steps[4] :=
  shortCell_price _ cert4 (by decide +kernel) (cert4.counts_of_scan ok4) (by decide +kernel)

#print axioms tightBlock167_price3
#print axioms tightBlock167_price4
end LegendreP2.Proofs.G28
