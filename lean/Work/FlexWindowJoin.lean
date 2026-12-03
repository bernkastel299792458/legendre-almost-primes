import S9High.FlexTree
namespace LegendreP2.Proofs.S8FlexTree
open LegendreP2.Skeleton H25

theorem windowNode (r : BandRow) (l m h : ℚ) (e : AbelStep) (t u : Tree)
    (mid : (l+h)/2=m)
    (left : treeCheck4 t (restrictWindow r l m) m e=true)
    (right : treeCheck4 u (restrictWindow r m h) h e=true) :
    treeCheck4 (.split t u) (restrictWindow r l h) h e=true := by
  simp only [treeCheck4,Bool.and_eq_true]
  change treeCheck4 t (restrictWindow r l ((l+h)/2)) ((l+h)/2) e=true ∧
    treeCheck4 u (restrictWindow r ((l+h)/2) h) h e=true
  rw [mid]; exact ⟨left,right⟩

#print axioms windowNode
end LegendreP2.Proofs.S8FlexTree
