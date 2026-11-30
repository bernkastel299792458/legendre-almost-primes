import LegendreP2.Proofs.G27.S5Columns
import LegendreP2.Proofs.G27.BadRows
import LegendreP2.Proofs.G27.TightPaidSlab
import LegendreP2.Proofs.G27.InhabitedRows

/-! G27 signature audit. Supply only the locally enumerated replay jobs
and type-check the resulting functions against the original leaf types. -/
namespace LegendreP2.Proofs.G27
open LegendreP2.Skeleton

example (rows : ∀ i, LegendreInputs.PrimeEstimates → RosserAPI → FourierAPI → TailControl →
    S5RootReplay i) : type_of% LegendreP2.Skeleton.s5RootPrices := s5RootPrices rows

example (rows : ∀ i, LegendreInputs.PrimeEstimates → RosserAPI → FourierAPI → TailControl →
    S5MarkedReplay i) : type_of% LegendreP2.Skeleton.s5MarkedPrices := s5MarkedPrices rows

example : type_of% LegendreP2.Skeleton.s5BadPrices := s5BadPrices

example
    (roots : ∀ i, i ≠ tightIndex → LegendreInputs.PrimeEstimates → RosserAPI →
      SelbergAPI → FourierAPI → MiddleRoot i)
    (marks : ∀ i, i ≠ tightIndex → LegendreInputs.PrimeEstimates → RosserAPI →
      SelbergAPI → FourierAPI → MiddleMarked i)
    (bads : ∀ i : MiddleIndex, i.val < 53 → SelbergAPI → MiddleBad i) :
    type_of% LegendreP2.Skeleton.middlePositiveTable := middlePositiveTable roots marks bads

#print axioms s5RootPrices
#print axioms s5MarkedPrices
#print axioms s5BadPrices
#print axioms middlePositiveTable
#print axioms tightFullRegistration
#print axioms tightFullBound

end LegendreP2.Proofs.G27
