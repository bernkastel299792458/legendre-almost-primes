import Charted226Range0From0To3L0
import Charted226Range0From0To3L1
namespace ClosedCusp.Charted226Range0From0To3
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
def e0 := job226_0.block.steps[0]
theorem paid0 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Block16.row job226_0 e0 :=
  S8FlexTree.price_substep _ _ _ _ (by decide +kernel) Block16.row_degree (by decide +kernel) (paid pe)
#print axioms paid0
def e1 := job226_0.block.steps[1]
theorem paid1 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Block16.row job226_0 e1 :=
  S8FlexTree.price_substep _ _ _ _ (by decide +kernel) Block16.row_degree (by decide +kernel) (paid pe)
#print axioms paid1
def e2 := job226_0.block.steps[2]
theorem paid2 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Block16.row job226_0 e2 :=
  S8FlexTree.price_substep _ _ _ _ (by decide +kernel) Block16.row_degree (by decide +kernel) (paid pe)
#print axioms paid2
def e3 := job226_0.block.steps[3]
theorem paid3 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Block16.row job226_0 e3 :=
  S8FlexTree.price_substep _ _ _ _ (by decide +kernel) Block16.row_degree (by decide +kernel) (paid pe)
#print axioms paid3
end ClosedCusp.Charted226Range0From0To3
