import LegendreP2.Proofs.H28.RankMeans
/-! Finite slab data independent of the ambient size of the integer window. -/
namespace LegendreP2.Proofs.H28

structure LcmShape where
  radiusLog : ℚ
  gramLower : ℚ
  boxes : Array LcmNorm

def LcmShape.norm (s : LcmShape) (j : ℕ) := s.boxes[j]?.getD default

def LcmShape.rowOK (s : LcmShape) (j : ℕ) : Prop :=
  let v := s.norm j
  v.check j (rankRateQ s.gramLower s.radiusLog) ∧
  (v.degree=0 ∨ v.degree=1 ∨ v.degree=2 ∨ v.degree=4) ∧
  2*s.radiusLog ≤ v.logTop + (69/100)*(j:ℚ)

instance lcmShapeProofDecidableRow (s : LcmShape) (j : ℕ) : Decidable (s.rowOK j) := by unfold LcmShape.rowOK; infer_instance

def LcmShape.check (s : LcmShape) : Prop :=
  0 ≤ s.radiusLog ∧ 0 < s.gramLower ∧ 2*s.radiusLog < (69/100)*(s.boxes.size:ℚ) ∧
  ∀ i : Fin s.boxes.size, s.rowOK i.val

instance lcmShapeProofDecidableCheck (s : LcmShape) : Decidable s.check := by unfold LcmShape.check; infer_instance

end LegendreP2.Proofs.H28
