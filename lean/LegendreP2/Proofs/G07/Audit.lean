import LegendreP2.Proofs.G07.SieveWeight
import LegendreP2.Proofs.G07.SieveSquare

/-! Audit the types and axiom closures of the two G07 leaves, W2 and W3. -/

namespace LegendreP2.Proofs.G07

example : type_of% Skeleton.buchstab_diagonal := buchstab_diagonal
example : type_of% Skeleton.bad_square_bound := bad_square_bound

#print axioms buchstab_diagonal
#print axioms bad_square_bound

end LegendreP2.Proofs.G07
