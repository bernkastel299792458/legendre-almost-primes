import S8.SmoothNormalized
import LegendreP2.Proofs.H28.FreqWholeMass

namespace LegendreP2.Proofs.S8SmoothMoments
open Real Q6 G28 H28 LegendreP2.Interval
noncomputable section
set_option maxHeartbeats 0

def normalizedExpr (D : OddIntervalData) (outer : Bool) (δ : ℚ) : Expr :=
  let a := if outer then D.densityExp else .lit (33/128)
  let b := if outer then Expr.lit (33/128) else D.densityExp
  let M := Expr.div (.add (.lit 2) (.log (.lit (4*(1-δ)/δ)))) (.pi 12)
  let F := Expr.div (.lit 16) (.mul (.lit 3) (.pi 12))
  let G (φ p q : ℚ) := if outer then monomial D φ p q else monomial D φ q p
  let hi := Expr.pow (.div (.add (.lit (1/2)) (.exp (.mul (.lit (-1/2)) (.var 0))))
    (.mul (.pi 12) (.lit δ))) (.lit (1/4))
  let A := product [.sqrt (product [a,.lit (33/128),b]),M,G 0 1 (1/2)]
  let B := product [b,.sqrt a,.add (.mul (.lit D.hiL) M) (.mul (.div (.lit 3) (.pi 12)) F),G 0 (1/2) 1]
  let C := product [.sqrt (.div (product [a,b,.lit D.hiL]) (.mul (.lit 2) (.pi 12))),.sqrt (.lit 2),
    .div (.lit 3) (.pi 12),G (-1/2) (3/2) (3/2)]
  let E := product [.lit 4,.pow (.div (.lit 2) (.pi 12)) (.lit (1/4)),.sqrt a,b,F,hi,G (1/8) (1/2) 1]
  product [.lit D.tau,.var 0,.lit D.amplitude,.add (.add (.add A B) C) E]

def smallExpr (D : OddIntervalData) : Expr :=
  .mul (.mul (.lit (32*D.tau*D.amplitude*D.primeRate)) (.var 0))
    (.exp (.mul (.lit (D.tau*D.qhi-1/2)) (.var 0)))

def smallNormalized (D : OddIntervalData) (t : ℝ) :=
  32*(D.tau:ℝ)*D.amplitude*D.primeRate*t*exp (((D.tau:ℝ)*D.qhi-1/2)*t)

def receipt (bits : ℕ) (D : OddIntervalData) (outer : Bool) (δ fee : ℚ) : Bool :=
  Expr.checkLT bits 14 (fun _=>⟨D.loL,D.hiL⟩) (.add (smallExpr D) (normalizedExpr D outer δ))
    (.lit ((1-δ)*fee))

private theorem denote_axis (D : OddIntervalData) (φ p q : ℚ) (t : ℝ) :
    Expr.denote (fun _=>t) (monomial D φ p q) =
      normalizedAxis D.depth (D.tau*D.qhi) (D.tau*D.level) (10331/100000) t φ p q := by
  simp only [monomial,Expr.denote,normalizedAxis,primeGeom,modulusGeom,dyadicRatio,
    Rat.cast_neg,Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_one,
    Rat.cast_ofNat,zpow_natCast,one_div,Rat.cast_inv]

theorem reflected (bits : ℕ) (D : OddIntervalData) (outer : Bool) (δ fee : ℚ) (t : ℝ)
    (lo : (D.loL:ℝ)≤t) (hi : t≤(D.hiL:ℝ)) (ok : receipt bits D outer δ fee = true) :
    smallNormalized D t + normalized outer D.depth (D.tau*D.qhi) (D.tau*D.level) (10331/100000)
      (Expr.denote (fun _=>t) D.densityExp) D.hiL D.amplitude D.tau δ t < (1-(δ:ℝ))*fee := by
  have bd := Expr.checkLT_sound bits 14 (v := fun _=>t) (env := fun _=>⟨D.loL,D.hiL⟩)
    (fun _=>⟨lo,hi⟩) _ _ ok
  have neg : (-1/2:ℝ)*t = -(t/2) := by ring
  cases outer <;> simpa only [normalizedExpr,smallExpr,smallNormalized,normalized,oriented,
    ite_true,ite_false,Bool.false_eq_true,product,List.foldl_cons,List.foldl_nil,Expr.denote,
    denote_axis,fourthMass,Rat.cast_neg,Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_div,
    Rat.cast_one,Rat.cast_zero,Rat.cast_ofNat,one_mul,neg] using bd

#print axioms reflected
end
end LegendreP2.Proofs.S8SmoothMoments
