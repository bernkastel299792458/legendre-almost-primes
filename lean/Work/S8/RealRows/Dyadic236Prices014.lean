import S8.RealRows.ActualS8Row236
import S8.IndependentCutTree

namespace ClosedCusp.Dyadic236PriceJ70K44End47D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(257/320),(1287/1600),(807178683847911883/500000000000000000),0,0⟩
private def cert : MovingRadius.Cert := ⟨22600,2,2015,(1/25)⟩
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job70 entry :=
  MovingRadius.job pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms paid
end ClosedCusp.Dyadic236PriceJ70K44End47D2
