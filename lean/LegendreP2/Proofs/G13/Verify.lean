import LegendreP2.Proofs.G13.FullGram
import LegendreP2.Proofs.G13.G2b

/-! Check the two SieveSquare field types by definitional equality and
print the actual transitive axioms of G13's final declarations. -/
namespace LegendreP2.Proofs.G13

example : type_of% LegendreP2.Skeleton.full_gram := full_gram
example : type_of% LegendreP2.Skeleton.restricted_gram := restricted_gram

#print axioms LegendreP2.Proofs.G13.full_gram
#print axioms LegendreP2.Proofs.G13.restricted_gram
#print axioms LegendreP2.Proofs.G13.restricted_gram_exact
#print axioms LegendreP2.Proofs.G13.restricted_gram_twice

end LegendreP2.Proofs.G13
