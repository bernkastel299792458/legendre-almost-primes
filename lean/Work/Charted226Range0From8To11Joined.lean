import Charted226Range0From8To11L0
import Charted226Range0From8To11L1
namespace ClosedCusp.Charted226Range0From8To11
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
def e8 := job226_0.block.steps[8]
theorem paid8 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Block16.row job226_0 e8 :=
  S8FlexTree.price_substep _ _ _ _ (by decide +kernel) Block16.row_degree (by decide +kernel) (paid pe)
#print axioms paid8
def e9 := job226_0.block.steps[9]
theorem paid9 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Block16.row job226_0 e9 :=
  S8FlexTree.price_substep _ _ _ _ (by decide +kernel) Block16.row_degree (by decide +kernel) (paid pe)
#print axioms paid9
def e10 := job226_0.block.steps[10]
theorem paid10 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Block16.row job226_0 e10 :=
  S8FlexTree.price_substep _ _ _ _ (by decide +kernel) Block16.row_degree (by decide +kernel) (paid pe)
#print axioms paid10
def e11 := job226_0.block.steps[11]
theorem paid11 (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Block16.row job226_0 e11 :=
  S8FlexTree.price_substep _ _ _ _ (by decide +kernel) Block16.row_degree (by decide +kernel) (paid pe)
#print axioms paid11
end ClosedCusp.Charted226Range0From8To11
