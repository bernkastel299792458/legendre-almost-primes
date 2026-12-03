import LegendreP2.Proofs.H28.LcmShapeData
import LegendreP2.Interval.Exp

/-! Data format for the four homogeneous spatial terms and the complete
window grant. All entries are independent of the actual window integer. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Interval Finset

def lcmP4 : Fin 4 → ℕ := ![4,2,6,1]
def lcmQ4 : Fin 4 → ℕ := ![2,4,6,3]
def lcmScale4 : Fin 4 → ℚ := ![1,2,16,4]
def lcmPhi4 : Fin 4 → ℚ := ![0,0,-1/2,1/4]
def lcmPad4 : Fin 4 → ℚ := ![1,1,1,101/100]

structure LcmTerm where
  primeRatio : ℚ
  modulusRatio : ℚ
  modulusSum : ℚ
  factor : ℚ
  phase : ℚ
  expCap : ℚ
  deriving Inhabited

structure LcmGrant where
  swap : Bool
  depth : ℕ
  rho : ℚ
  rootRho : ℚ
  inverse : ℚ
  shape : LcmShape
  term : Fin 4 → LcmTerm
  moment : Fin 4 → ℚ

def LcmGrant.qPower (g : LcmGrant) (i : Fin 4) := if g.swap then lcmQ4 i else lcmP4 i
def LcmGrant.mPower (g : LcmGrant) (i : Fin 4) := if g.swap then lcmP4 i else lcmQ4 i
def LcmGrant.sparse (g : LcmGrant) (i : Fin 4) := if g.swap && (i==1 || i==3) then g.rho else g.rootRho
def LcmGrant.coef (g : LcmGrant) : Fin 4 → ℚ := ![1,2,g.inverse,4]
def LcmGrant.slope (g : LcmGrant) (τ b rad : ℚ) (i : Fin 4) :=
  τ*(b*g.qPower i/4+2*rad*g.mPower i/4)+lcmPhi4 i-1/2

def LcmGrant.spatialCheck (g : LcmGrant) (i : Fin 4) : Prop :=
  let t := g.term i
  0 ≤ t.primeRatio ∧ 0 ≤ t.modulusRatio ∧ 0 ≤ t.factor ∧
  1 ≤ t.primeRatio^4*(2:ℚ)^(g.qPower i) ∧ 1 ≤ t.modulusRatio^4*(2:ℚ)^(g.mPower i) ∧
  (∑ j ∈ range g.shape.boxes.size, (g.shape.norm j).height*t.modulusRatio^j) ≤ t.modulusSum ∧
  g.coef i*g.sparse i*((∑ n ∈ range g.depth, t.primeRatio^n)*t.modulusSum) ≤ lcmScale4 i*t.factor

def LcmGrant.check (g : LcmGrant) (lo hi τ a b rad gram A ac : ℚ) : Prop :=
  12 ≤ lo ∧ lo ≤ hi ∧ 0<τ ∧ 0<a ∧ a≤b ∧ 0<rad ∧ 0≤A ∧
  23 ≤ τ*lo*a-7/10 ∧ (let y := τ*lo*a; let z := y-7/10
    min (b/a-1+(42/100)/y^3) (1/(2*z)+(42/100)/z^3) ≤ g.rho) ∧
  0≤g.rho ∧ 0≤g.rootRho ∧ g.rho ≤ g.rootRho^2 ∧
  τ*hi*(b-a) < (69/100)*g.depth ∧
  4+τ*hi*b ≤ hi ∧ 4+2*τ*hi*rad ≤ hi ∧ 0≤g.inverse ∧ 2*hi ≤ 3*g.inverse^2 ∧
  g.shape.radiusLog = τ*hi*rad ∧ g.shape.gramLower = gram ∧
  g.moment 1 = g.moment 0 ∧ (∀ i, g.spatialCheck i) ∧
  (∀ i, 0≤g.moment i ∧ lo*g.slope τ b rad i ≤ (g.term i).phase ∧
    hi*g.slope τ b rad i ≤ (g.term i).phase ∧ (expPoint 18 (g.term i).phase).hi ≤ (g.term i).expCap) ∧
  τ*hi*A*(∑ i : Fin 4, lcmScale4 i*(g.term i).factor*lcmPad4 i*g.moment i*(g.term i).expCap) ≤ ac

instance lcmGrantDecidableSpatial (g : LcmGrant) (i : Fin 4) : Decidable (g.spatialCheck i) := by unfold LcmGrant.spatialCheck; infer_instance
instance lcmGrantDecidableCheck (g : LcmGrant) (lo hi τ a b rad gram A ac : ℚ) : Decidable (g.check lo hi τ a b rad gram A ac) := by
  unfold LcmGrant.check; infer_instance

end LegendreP2.Proofs.H28
