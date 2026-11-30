import LegendreP2.Proofs.G09.Pointwise
import LegendreP2.Proofs.G09.FirstFailure

/-! 手稿 §4.1 引理 4.1 与式 (4.2)：检查两条证明可直接代入骨架签名，并打印公理依赖。 -/

namespace LegendreP2.Proofs.G09

example : type_of% Skeleton.rosser_pointwise := rosser_pointwise
example : type_of% Skeleton.first_failure := first_failure

end LegendreP2.Proofs.G09

#print axioms LegendreP2.Proofs.G09.rosser_pointwise
#print axioms LegendreP2.Proofs.G09.first_failure
