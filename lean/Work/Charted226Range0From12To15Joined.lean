import Charted226Range0From12To15L0
import Charted226Range0From12To15L1
namespace ClosedCusp.Charted226Range0From12To15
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
def e12 := job226_0.block.steps[12]
theorem paid12 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Block16.row job226_0 e12 :=
  S8FlexTree.price_substep _ _ _ _ (by decide +kernel) Block16.row_degree (by decide +kernel) (paid pe)
#print axioms paid12
def e13 := job226_0.block.steps[13]
theorem paid13 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Block16.row job226_0 e13 :=
  S8FlexTree.price_substep _ _ _ _ (by decide +kernel) Block16.row_degree (by decide +kernel) (paid pe)
#print axioms paid13
def e14 := job226_0.block.steps[14]
theorem paid14 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Block16.row job226_0 e14 :=
  S8FlexTree.price_substep _ _ _ _ (by decide +kernel) Block16.row_degree (by decide +kernel) (paid pe)
#print axioms paid14
def e15 := job226_0.block.steps[15]
theorem paid15 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Block16.row job226_0 e15 :=
  S8FlexTree.price_substep _ _ _ _ (by decide +kernel) Block16.row_degree (by decide +kernel) (paid pe)
#print axioms paid15
end ClosedCusp.Charted226Range0From12To15
