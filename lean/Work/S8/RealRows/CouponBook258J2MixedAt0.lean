import S8.ActualCoupon258J2K0End1MixedD3Correlated
import S9High.Substep

namespace ClosedCusp.GroupedCoupon258J2K0End1MixedD3
open LegendreP2.Skeleton LegendreP2.Proofs
def entry := (⟨63673234166666666666666776717/320830293333333333333333888000, 239/1200, 2517582924904630897/1000000000000000000, 0, 0⟩ : AbelStep)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job2 entry :=
  S8FlexTree.price_substep _ _ _ _ (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 (by decide +kernel) (_root_.ClosedCusp.ActualCoupon258J2K0End1MixedD3Correlated.paid pe)
#print axioms paid
end ClosedCusp.GroupedCoupon258J2K0End1MixedD3
