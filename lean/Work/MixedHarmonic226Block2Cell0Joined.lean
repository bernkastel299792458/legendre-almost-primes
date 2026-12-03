import MixedHarmonic226Block2Cell0L0
import MixedHarmonic226Block2Cell0L1
namespace ClosedCusp.MixedHarmonic226Block2Cell0
open LegendreP2.Skeleton LegendreP2.Proofs G28 S8MixedTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def certificate : Tree := (.split (.leaf v0 2955 bins0) (.leaf v1 3061 bins1))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Block16.row job226_2 entry :=
  priceJob pe _ _ _ 228 certificate rfl rfl (by decide +kernel) Block16.row_degree (by decide +kernel) (by decide +kernel) (by
    change verify certificate (H25.restrictWindow Block16.row 226 228) 228 entry=true
    exact (windowNode Block16.row (226) (227) (228) entry (.leaf v0 2955 bins0) (.leaf v1 3061 bins1) (by decide +kernel) ok0 ok1))
#print axioms paid
end ClosedCusp.MixedHarmonic226Block2Cell0
