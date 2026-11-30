import LegendreP2.Proofs.H27b.Interfaces
import LegendreP2.Proofs.H27b.RootAll
import LegendreP2.Proofs.H27b.MarkedAll
import LegendreP2.Proofs.H27b.Row0
import LegendreP2.Proofs.H27b.Row1
import LegendreP2.Proofs.H27b.Row2
import LegendreP2.Proofs.H27b.Row3
import LegendreP2.Proofs.H27b.Row4
import LegendreP2.Proofs.H27b.Row5
import LegendreP2.Proofs.H27b.Row6
import LegendreP2.Proofs.H27b.Row7
import LegendreP2.Proofs.H27b.Row8

/-! S5 U1a/U1b. Substitute both replay families into the G27 interfaces
without any additional analytical or numerical hypothesis. -/
namespace LegendreP2.Proofs.H27b
open LegendreP2.Skeleton

theorem s5RootPrices (h : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI)
    (tail : TailControl) (r : BandRow) (hr : r ∈ s5Rows) : RootJob r (s5Positive r) :=
  G27.s5RootPrices rootRows h rs f tail r hr

theorem s5MarkedPrices (h : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI)
    (tail : TailControl) (r : BandRow) (hr : r ∈ s5Rows) : MarkedJob r (s5Positive r) :=
  G27.s5MarkedPrices markedRows h rs f tail r hr

#print axioms rootRows
#print axioms markedRows
#print axioms s5RootPrices
#print axioms s5MarkedPrices
#print axioms rootReplay0
#print axioms rootReplay1
#print axioms rootReplay2
#print axioms rootReplay3
#print axioms rootReplay4
#print axioms rootReplay5
#print axioms rootReplay6
#print axioms rootReplay7
#print axioms rootReplay8
#print axioms markedReplay0
#print axioms markedReplay1
#print axioms markedReplay2
#print axioms markedReplay3
#print axioms markedReplay4
#print axioms markedReplay5
#print axioms markedReplay6
#print axioms markedReplay7
#print axioms markedReplay8
end LegendreP2.Proofs.H27b
