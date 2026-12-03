import PrimeAlternative.LcmEnergy
import PrimeAlternative.LcmPhysicalCore

namespace PrimeAlternative.MovingLcm
open Finset Real LegendreP2.Skeleton LegendreP2.Proofs H28 G28 K1Next.Wide
noncomputable section

theorem nonzero (p : Profile) (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (ha : r.Admissible)
    (degree : r.DegreeOK) (b : OuterBlock) (rad cut κ cap g root : ℚ)
    (checked : tests p r b rad cut κ cap g root=true) : RestrictedNonzero .lcm r b rad cut κ cap :=
  nonzero_of_energy p (energy p) pe r ha degree b rad cut κ cap g root checked

#print axioms nonzero
end
end PrimeAlternative.MovingLcm
