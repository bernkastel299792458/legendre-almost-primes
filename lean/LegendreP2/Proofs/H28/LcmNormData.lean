import LegendreP2.Proofs.H28.MeanPrefix

/-! Rational receipts for one lcm-energy bin and its chosen degree. -/
namespace LegendreP2.Proofs.H28
open Finset

def rationalPoly (k : ℕ) (y : ℚ) : ℚ :=
  ∑ i ∈ range (k+1), (k.choose i:ℚ)*((8/35*y)^i/(i.factorial:ℚ))

def rationalPrefix (rate : ℕ → ℚ) (j : ℕ) : ℚ :=
  ∑ i ∈ range (j+1), rate i/(2:ℚ)^i

structure LcmNorm where
  logTop : ℕ
  degree : ℕ
  height : ℚ
  deriving Inhabited

def LcmNorm.check (v : LcmNorm) (j : ℕ) (rate : ℕ → ℕ → ℚ) : Prop :=
  0 ≤ v.height ∧
  if v.degree = 0 then (559/10:ℚ)*rationalPoly 8 v.logTop ≤ v.height^2
  else (2:ℚ)^(j*v.degree+j+1)*(rationalPrefix (rate v.degree) j)^(2*v.degree) ≤ v.height^(2*v.degree)

instance lcmNormProofDecidableCheck (v : LcmNorm) (j : ℕ) (rate : ℕ → ℕ → ℚ) : Decidable (v.check j rate) := by
  unfold LcmNorm.check; infer_instance

end LegendreP2.Proofs.H28
