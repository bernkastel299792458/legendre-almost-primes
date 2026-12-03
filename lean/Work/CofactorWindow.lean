import CofactorMixedTree

namespace LegendreP2.Proofs.S8CofactorTree
open LegendreP2.Skeleton H25

/-- Compose children whose numerical midpoint and parent intervals have already been normalized. -/
theorem windowNode (r : BandRow) (l m h : ℚ) (e : AbelStep) (t u : Tree)
    (mid : (l+h)/2=m)
    (left : verify t (restrictWindow r l m) m e=true)
    (right : verify u (restrictWindow r m h) h e=true) :
    verify (.split t u) (restrictWindow r l h) h e=true := by
  simp only [verify,Bool.and_eq_true]
  change verify t (restrictWindow r l ((l+h)/2)) ((l+h)/2) e=true ∧
    verify u (restrictWindow r ((l+h)/2) h) h e=true
  rw [mid];exact ⟨left,right⟩

#print axioms windowNode
end LegendreP2.Proofs.S8CofactorTree
