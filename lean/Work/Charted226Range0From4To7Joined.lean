import Charted226Range0From4To7L0
import Charted226Range0From4To7L1
namespace ClosedCusp.Charted226Range0From4To7
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def certificate : Tree := (.split (.leaf rules0 v0 2955 bins0) (.leaf rules1 v1 3061 bins1))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Block16.row job226_0 entry :=
  priceJob pe _ _ _ 228 certificate rfl rfl (by decide +kernel) Block16.row_degree (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow Block16.row 226 228) 228 entry=true
    exact (windowNode Block16.row (226) (227) (228) entry (.leaf rules0 v0 2955 bins0) (.leaf rules1 v1 3061 bins1) (by decide +kernel) ok0 ok1))
#print axioms paid
def e4 := job226_0.block.steps[4]
theorem paid4 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Block16.row job226_0 e4 :=
  S8FlexTree.price_substep _ _ _ _ (by decide +kernel) Block16.row_degree (by decide +kernel) (paid pe)
#print axioms paid4
def e5 := job226_0.block.steps[5]
theorem paid5 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Block16.row job226_0 e5 :=
  S8FlexTree.price_substep _ _ _ _ (by decide +kernel) Block16.row_degree (by decide +kernel) (paid pe)
#print axioms paid5
def e6 := job226_0.block.steps[6]
theorem paid6 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Block16.row job226_0 e6 :=
  S8FlexTree.price_substep _ _ _ _ (by decide +kernel) Block16.row_degree (by decide +kernel) (paid pe)
#print axioms paid6
def e7 := job226_0.block.steps[7]
theorem paid7 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Block16.row job226_0 e7 :=
  S8FlexTree.price_substep _ _ _ _ (by decide +kernel) Block16.row_degree (by decide +kernel) (paid pe)
#print axioms paid7
end ClosedCusp.Charted226Range0From4To7
