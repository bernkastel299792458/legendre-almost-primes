import LegendreP2.Proofs.G27.S5Columns

/-! S5 ASSEMBLY §2. Type-check the two delivery signatures at the
actual G27 application sites. -/
namespace LegendreP2.Proofs.H27b
open LegendreP2.Skeleton LegendreP2.Proofs.G27

abbrev RootRows := ∀ i, LegendreInputs.PrimeEstimates → RosserAPI → FourierAPI → TailControl → S5RootReplay i
abbrev MarkedRows := ∀ i, LegendreInputs.PrimeEstimates → RosserAPI → FourierAPI → TailControl → S5MarkedReplay i

example (rows : RootRows) :
    ∀ (h : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI)
      (tail : TailControl) (r : BandRow), r ∈ s5Rows → RootJob r (s5Positive r) :=
  s5RootPrices rows

example (rows : MarkedRows) :
    ∀ (h : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI)
      (tail : TailControl) (r : BandRow), r ∈ s5Rows → MarkedJob r (s5Positive r) :=
  s5MarkedPrices rows

end LegendreP2.Proofs.H27b
