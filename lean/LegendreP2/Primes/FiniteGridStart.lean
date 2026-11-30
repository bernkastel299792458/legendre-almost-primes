import LegendreP2.Primes.FiniteGrid
/-! The three boundary points of the two finite A ranges. -/
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
namespace LegendreP2.Primes
def point1000 : GridPoint := ⟨1000,9,2,69077551,19326445,2474818210418978⟩
def point59874 : GridPoint := ⟨59874,15,3,109999975,23978948,2994827550399606⟩
def point2278383 : GridPoint := ⟨2278383,21,3,146389764,26836873,3316055052661415⟩
theorem state1000 : point1000.State := by
  refine ⟨?_, GridPoint.logsOK_sound (by decide +kernel), by decide⟩
  change fixedBlock gridScale 1510 bridgeMask 0 1000 = _
  refine (bridgeSum_eq _ _ _ (by decide)).symm.trans ?_
  decide +kernel
end LegendreP2.Primes
