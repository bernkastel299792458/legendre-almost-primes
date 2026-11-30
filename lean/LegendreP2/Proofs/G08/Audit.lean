import LegendreP2.Proofs.G08.P4a
import LegendreP2.Proofs.G08.P4b

/-! Check the two G08 results against the original Rosser interfaces and list
their transitive axioms. The skeleton declarations supply only the types. -/

namespace LegendreP2.Proofs.G08

example : type_of% Skeleton.hybrid_record := hybrid_record
example : type_of% Skeleton.hybrid_ratio := hybrid_ratio

#print axioms hybrid_record
#print axioms hybrid_ratio

end LegendreP2.Proofs.G08
