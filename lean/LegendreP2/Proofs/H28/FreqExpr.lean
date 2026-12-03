import LegendreP2.Proofs.G28.OddSpectrumData
import LegendreP2.Interval.Expr

/-! S7 F-ROS. Rational data and reflected interval evaluation of the
normalized four-term charge. The variable is log(x) on a full closed slab.
Products of powers have already been combined in the exponent. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Interval LegendreP2.Proofs.G28

structure OddIntervalData where
  loL : ℚ
  hiL : ℚ
  tau : ℚ
  qlo : ℚ
  qhi : ℚ
  level : ℚ
  amplitude : ℚ
  depth : ℕ
  useHalf : Bool
  flat : ℚ
  inverse : ℚ
  fourth : ℚ
  deriving DecidableEq

def OddIntervalData.halfDensity (D : OddIntervalData) : ℚ :=
  let y := D.tau*D.loL*D.qlo
  let s := y-7/10
  1/(2*s)+(42/100)/s^3

def OddIntervalData.recipExp (D : OddIntervalData) : Expr :=
  let y := D.tau*D.loL*D.qlo
  .add (.log (.lit (D.qhi/D.qlo))) (.lit ((42/100)/y^3))

def OddIntervalData.densityExp (D : OddIntervalData) : Expr :=
  if D.useHalf then .lit D.halfDensity else D.recipExp

def checkDensity (D : OddIntervalData) : Bool :=
  let lower (a b : Expr) := Expr.checkLT 112 14 (fun _ => ⟨D.loL,D.hiL⟩) a b
  lower D.densityExp (.lit (33/128)) &&
    (if D.useHalf then lower (.lit D.halfDensity) D.recipExp
     else lower D.recipExp (.lit D.halfDensity))

def logCapExp (hiL : ℚ) (K : ℕ) : Expr :=
  .add (.lit 4) (.mul (.div (.lit 3) (.pi 12))
    (.add (.lit hiL) (.log (.lit (34*K)))))

def monomial (D : OddIntervalData) (φ p q : ℚ) : Expr :=
  let ratio (e : ℚ) := Expr.pow (.lit 2) (.lit (-e))
  let prime := Expr.div (.sub (.lit 1) (.ipow (ratio p) D.depth))
    (.sub (.lit 1) (ratio p))
  let modulus := Expr.div (.lit 1) (.sub (.lit 1) (ratio q))
  let slope := D.tau*D.qhi*p+D.tau*D.level*q+φ-1/2
  .mul (.mul (.mul (.pow (.lit (10331/100000)) (.lit q)) prime) modulus)
    (.exp (.mul (.lit slope) (.var 0)))

def product (xs : List Expr) := xs.foldl Expr.mul (.lit 1)

def oddPriceExp (D : OddIntervalData) (v : OddSpectrum) : Expr :=
  let d := D.densityExp
  let η := Expr.lit (33/128)
  let a := if v.primeOuter then d else η
  let b := if v.primeOuter then η else d
  let g (φ p q : ℚ) := if v.primeOuter then monomial D φ p q else monomial D φ q p
  let high := Expr.pow (.div (.add (.lit 1) (.mul (.lit 2)
    (.exp (.mul (.lit (-1/2)) (.var 0))))) (.lit 2)) (.lit (1/4))
  let A := product [.sqrt (product [a,η,b]),.lit D.flat,g 0 1 (1/2)]
  let B := product [b,.sqrt (.mul a (logCapExp D.hiL v.order)),.lit D.flat,g 0 (1/2) 1]
  let C := product [.sqrt (.div (product [a,b,.lit D.hiL]) (.mul (.lit 2) (.pi 12))),
    .sqrt (.lit 2),.lit D.inverse,g (-1/2) (3/2) (3/2)]
  let E := product [.lit 4,.pow (.div (.lit 2) (.pi 12)) (.lit (1/4)),.sqrt a,b,
    high,.lit D.fourth,g (1/4) (1/4) (3/4)]
  product [.lit D.tau,.var 0,.lit D.amplitude,.add (.add (.add A B) C) E]

def checkOddInterval (D : OddIntervalData) (v : OddSpectrum) : Bool :=
  Expr.checkLT 112 14 (fun _ => ⟨D.loL,D.hiL⟩) (oddPriceExp D v) (.lit v.ac)

end LegendreP2.Proofs.H28
