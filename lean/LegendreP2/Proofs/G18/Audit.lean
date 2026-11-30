import LegendreP2.Proofs.G18.B2Full
import LegendreP2.Proofs.G18.B3a
import LegendreP2.Proofs.G18.B4b

/-! G18 acceptance checks against the three original skeleton interfaces. -/
namespace LegendreP2.Proofs.G18

example : Skeleton.oddPoisson := oddPoisson_bound
example : Skeleton.oddStationary := oddStationary_bound
example (hp : Skeleton.oddPoisson) (hs : Skeleton.oddStationary) : Skeleton.oddSingle :=
  oddSingle_bound hp hs
example : Skeleton.oddSingle := oddSingle_bound oddPoisson_bound oddStationary_bound

#print axioms LegendreP2.Proofs.G18.oddPoisson_bound
#print axioms LegendreP2.Proofs.G18.oddStationary_bound
#print axioms LegendreP2.Proofs.G18.oddSingle_bound

end LegendreP2.Proofs.G18
