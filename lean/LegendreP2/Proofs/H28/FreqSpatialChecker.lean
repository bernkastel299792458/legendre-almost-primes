import LegendreP2.Proofs.G28.OddBoxPrice
import LegendreP2.Proofs.H28.FreqCharge
import LegendreP2.Proofs.H28.FreqExpr
import LegendreP2.Proofs.H28.FreqGeometry
import LegendreP2.Proofs.H28.FreqOddGrid

/-! S7 F-ROS. Extract the frequency powers from the four odd single-sum
terms on one rectangle; the decreasing phase uses X and the increasing
phase uses X+H. Only one logarithm cap is needed for all k through K. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton LegendreP2.Proofs.G28 Finset
noncomputable section

def oddEnvelope (U V a b η L X H P α : ℝ) : FrequencyEnvelope :=
  ⟨α*(Real.sqrt (a*η*b)*U*Real.sqrt V + b*Real.sqrt (a*P)*Real.sqrt U*V),
   α*(Real.sqrt (a*b*L/(2*Real.pi))*(U*V)^(3/2:ℝ)/Real.sqrt X),
   α*(4*(2/Real.pi)^(1/4:ℝ)*Real.sqrt a*b*U^(1/4:ℝ)*V^(3/4:ℝ)*(X+H)^(1/4:ℝ))⟩

theorem oddLocalCharge (U V a b η L X H P α l m : ℝ) (K : ℕ)
    (M : FrequencyPower → ℝ) (hu : 0 < U) (hv : 0 < V) (hx : 0 < X)
    (hh : 0 ≤ H) (ha : 0 ≤ a) (hb : 0 ≤ b) (hα : 0 ≤ α)
    (maxLog : 4 + 3/Real.pi * Real.log (2+12*((K:ℝ)*(X+H))/(U^2*V)) ≤ P)
    (mom : ∀ p, ∑ k ∈ Icc 1 K, gridTerm p K k ≤ M p) :
    2*∑ k ∈ Icc 1 K, α*oddFrequencyRate U V a b η L (k*X) (k*(X+H)) *
      hardPrice K k l m ≤ (oddEnvelope U V a b η L X H P α).charge M := by
  apply hardBox_charge _ K _ l m M
  · unfold oddEnvelope
    exact ⟨by positivity,by positivity,by positivity⟩
  · exact mom
  · intro k _
    unfold oddFrequencyRate
    positivity
  · intro k hk
    obtain ⟨kl,ku⟩ := mem_Icc.mp hk
    have kp : 0 < (k:ℝ) := by exact_mod_cast kl
    have kU : (k:ℝ) ≤ K := by exact_mod_cast ku
    have arg : 2+12*((k:ℝ)*(X+H))/(U^2*V) ≤ 2+12*((K:ℝ)*(X+H))/(U^2*V) := by gcongr
    have logle := (add_le_add_right (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) arg) (by positivity : 0 ≤ 3/Real.pi)) 4)
    have logcap : 4+3/Real.pi*Real.log (2+12*((k:ℝ)*(X+H))/(U^2*V)) ≤ P :=
      logle.trans maxLog
    have first : b*Real.sqrt (a*(4+3/Real.pi*Real.log (2+12*((k:ℝ)*(X+H))/(U^2*V)))) *
        Real.sqrt U*V ≤ b*Real.sqrt (a*P)*Real.sqrt U*V := by gcongr
    have quarter : (k:ℝ)^(1/4:ℝ) = Real.sqrt (Real.sqrt k) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul kp.le]
      norm_num
    unfold oddFrequencyRate
    simp only [Real.sqrt_mul kp.le,Real.mul_rpow kp.le (by positivity : 0 ≤ X+H),quarter]
    calc
      _ ≤ α*(Real.sqrt (a*η*b)*U*Real.sqrt V + b*Real.sqrt (a*P)*Real.sqrt U*V +
        Real.sqrt (a*b*L/(2*Real.pi))*(U*V)^(3/2:ℝ)/(Real.sqrt k*Real.sqrt X) +
        4*(2/Real.pi)^(1/4:ℝ)*Real.sqrt a*b*U^(1/4:ℝ)*V^(3/4:ℝ)*
          (Real.sqrt (Real.sqrt k)*(X+H)^(1/4:ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add le_rfl first) le_rfl) le_rfl) hα
      _ = _ := by
        simp only [FrequencyEnvelope.rate,FrequencyPower.factor,oddEnvelope, div_eq_mul_inv,mul_inv_rev]
        ring

#print axioms oddLocalCharge
end
end LegendreP2.Proofs.H28

/-! S7 F-ROS. Sum the four endpoint majorants over the actual spatial
indices. Either orientation is bounded with the same prime depth and
an infinite geometric sum on the modulus side. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Proofs.G28 Finset
noncomputable section

def axisMonomial (p q U V : ℝ) := U^p*V^q

def axisTotal (T B : ℝ) (depth : ℕ) (p q : ℝ) :=
  T^p*B^q*primeGeom p depth*modulusGeom q

def oriented {α : Type*} (outer : Bool) (F : ℝ → ℝ → α) (x y : ℝ) :=
  if outer then F x y else F y x

/-- The single spatial function occurs four times with different powers. -/
def oddFourTerms (g : ℝ → ℝ → ℝ) (a b η L X H P α : ℝ) (M : FrequencyPower → ℝ) :=
  2*α*(Real.sqrt (a*η*b) * M .flat * g 1 (1/2) +
    b*Real.sqrt (a*P) * M .flat * g (1/2) 1 +
    (Real.sqrt (a*b*L/(2*Real.pi))/Real.sqrt X) * M .invRoot * g (3/2) (3/2) +
    (4*(2/Real.pi)^(1/4:ℝ)*Real.sqrt a*b*(X+H)^(1/4:ℝ)) * M .fourthRoot * g (1/4) (3/4))

private theorem envelope_four (U V a b η L X H P α : ℝ) (M : FrequencyPower → ℝ)
    (hu : 0 ≤ U) (hv : 0 ≤ V) :
    (oddEnvelope U V a b η L X H P α).charge M =
      oddFourTerms (fun p q => axisMonomial p q U V) a b η L X H P α M := by
  simp only [oddEnvelope,FrequencyEnvelope.charge,oddFourTerms,axisMonomial,Real.rpow_one,
    Real.sqrt_eq_rpow,Real.mul_rpow hu hv]
  ring

theorem spatialCharge (Q D : Finset ℕ) (depth : ℕ) (T B a b η L X H P α : ℝ)
    (M : FrequencyPower → ℝ) (outer : Bool) (qh : Q ⊆ range depth)
    (ht : 0 < T) (hb : 0 < B) (bpos : 0 ≤ b) (ap : 0 ≤ α)
    (xx : 0 ≤ X) (hh : 0 ≤ H) (mp : ∀ p, 0 ≤ M p) :
    (∑ ij ∈ Q ×ˢ D,
      oriented outer (fun U V => (oddEnvelope U V a b η L X H P α).charge M)
        (oddBoxTop T ij.1) (oddBoxTop B ij.2)) ≤
      oddFourTerms (oriented outer (axisTotal T B depth)) a b η L X H P α M := by
  let F (p q : ℝ) (ij : ℕ × ℕ) := oriented outer (axisMonomial p q)
    (oddBoxTop T ij.1) (oddBoxTop B ij.2)
  have term (p q : ℝ) (pp : 0 < p) (qp : 0 < q) :
      (∑ ij ∈ Q ×ˢ D, F p q ij) ≤ oriented outer (axisTotal T B depth) p q := by
    cases outer
    · simpa only [F,oriented,Bool.false_eq_true,ite_false,axisMonomial,mul_comm (oddBoxTop B _ ^ p),
        axisTotal] using dyadic_grid_sum Q D T B q p depth qh ht.le hb.le qp pp
    · exact dyadic_grid_sum Q D T B p q depth qh ht.le hb.le pp qp
  have eq (ij : ℕ × ℕ) :
    oriented outer (fun U V => (oddEnvelope U V a b η L X H P α).charge M)
      (oddBoxTop T ij.1) (oddBoxTop B ij.2) =
    oddFourTerms (fun p q => F p q ij) a b η L X H P α M := by
    have u : 0 ≤ oddBoxTop T ij.1 := div_nonneg ht.le (by positivity)
    have v : 0 ≤ oddBoxTop B ij.2 := div_nonneg hb.le (by positivity)
    cases outer
    · exact envelope_four _ _ _ _ _ _ _ _ _ _ M v u
    · exact envelope_four _ _ _ _ _ _ _ _ _ _ M u v
  simp only [eq, oddFourTerms, ← mul_sum, sum_add_distrib]
  have flat := mp .flat
  have inv := mp .invRoot
  have fourth := mp .fourthRoot
  gcongr
  all_goals exact term _ _ (by norm_num) (by norm_num)

#print axioms spatialCharge
end
end LegendreP2.Proofs.H28

/-! S7 F-ROS. Bound the actual occupied dyadic grid by the four scalar
terms of V6. Their prime depth, both directions, Fourier order and three
moment caps remain explicit inputs. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton LegendreP2.Proofs.G28 Finset
noncomputable section

def oddClosedCharge (v : OddSpectrum) (depth : ℕ) (T B d L X H P α : ℝ)
    (M : FrequencyPower → ℝ) : ℝ :=
  let η : ℝ := 33/128
  let a := if v.primeOuter then d else η
  let b := if v.primeOuter then η else d
  oddFourTerms (oriented v.primeOuter (axisTotal T B depth)) a b η L X H P α M

theorem oddGrid_le_closed (Q : Finset ℕ) (x₁ z Y : ℝ) (v : OddSpectrum) (depth : ℕ)
    (d L X H P α : ℝ) (M : FrequencyPower → ℝ)
    (ypos : 0 < Y) (dp : 0 ≤ d) (xp : 0 < X) (hp : 0 ≤ H) (αp : 0 ≤ α)
    (qh : Q.image (oddBin (Real.exp x₁)) ⊆ range depth)
    (large : ∀ ij ∈ gridIndices Q (Real.exp x₁) z Y,
      1 ≤ oddBoxTop (Real.exp x₁) ij.1 ∧ 1 ≤ oddBoxTop (0.10331*Y) ij.2)
    (maxLog : 4+3/Real.pi*Real.log (2+12*((v.order:ℝ)*(X+H))) ≤ P)
    (mp : ∀ p, 0 ≤ M p)
    (mom : ∀ p, ∑ k ∈ Icc 1 v.order, gridTerm p v.order k ≤ M p) :
    oddGridCharge Q x₁ z Y v d L X H α ≤
      oddClosedCharge v depth (Real.exp x₁) (0.10331*Y) d L X H P α M := by
  let T := Real.exp x₁
  let B := 0.10331*Y
  let ids := gridIndices Q T z Y
  let η : ℝ := 33/128
  let a := if v.primeOuter then d else η
  let b := if v.primeOuter then η else d
  let e (U V : ℝ) := (oddEnvelope U V a b η L X H P α).charge M
  have bp : 0 ≤ b := by dsimp [b,η]; split <;> first | exact dp | norm_num
  have ep : 0 ≤ η := by norm_num [η]
  have step (U V : ℝ) (hU : 1 ≤ U) (hV : 1 ≤ V) :
      4+3/Real.pi*Real.log (2+12*((v.order:ℝ)*(X+H))/(U^2*V)) ≤ P := by
    have pos : 0 ≤ 12*((v.order:ℝ)*(X+H)) := by positivity
    have denom : 1 ≤ U^2*V := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hU) hV
    apply le_trans _ maxLog
    gcongr
    exact div_le_self pos denom
  refine le_trans (b := ∑ ij ∈ ids,
    oriented v.primeOuter e (oddBoxTop T ij.1) (oddBoxTop B ij.2)) ?_ ?_
  · unfold oddGridCharge
    apply sum_le_sum
    intro ij hij
    let U := oddBoxTop T ij.1
    let V := oddBoxTop B ij.2
    obtain ⟨hu,hv⟩ := large ij hij
    have up : 0 < U := zero_lt_one.trans_le hu
    have vp : 0 < V := zero_lt_one.trans_le hv
    cases dir : v.primeOuter
    · simpa [gridFee,oriented,e,a,b,dir,η,U,V,T,B] using oddLocalCharge V U η d η L X H P α H
        ((U/2)*(V/2)) v.order M vp up xp hp ep dp αp (step V U hv hu) mom
    · simpa [gridFee,oriented,e,a,b,dir,η,U,V,T,B] using oddLocalCharge U V d η η L X H P α H
        ((U/2)*(V/2)) v.order M up vp xp hp dp ep αp (step U V hu hv) mom
  · exact spatialCharge _ _ depth T B a b η L X H P α M v.primeOuter qh (Real.exp_pos _)
      (by dsimp [B]; positivity) bp αp xp.le hp mp

#print axioms oddGrid_le_closed
end
end LegendreP2.Proofs.H28

/-! S7 F-ROS. Cancel the common window mass before evaluating a whole
logarithmic slab. All remaining exponentials are evaluated at the single
linear combination of exponents for that term. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Proofs.G28
noncomputable section

def normalizedAxis (depth : ℕ) (u v c t φ p q : ℝ) : ℝ :=
  c^q * primeGeom p depth * modulusGeom q * Real.exp ((u*p+v*q+φ-1/2)*t)

private theorem axis_scale (depth : ℕ) (u v c t φ p q : ℝ) (cp : 0 ≤ c) :
    axisTotal (Real.exp (u*t)) (c*Real.exp (v*t)) depth p q * Real.exp (φ*t) /
      Real.exp (t/2) = normalizedAxis depth u v c t φ p q := by
  simp only [axisTotal,normalizedAxis,Real.mul_rpow cp (Real.exp_nonneg _),← Real.exp_mul,
    div_eq_mul_inv, ← Real.exp_neg]
  rw [show Real.exp (u*t*p)*(c^q*Real.exp (v*t*q))*primeGeom p depth*modulusGeom q*
    Real.exp (φ*t)*Real.exp (-(t*2⁻¹)) = c^q*primeGeom p depth*modulusGeom q*
    (Real.exp (u*t*p)*Real.exp (v*t*q)*Real.exp (φ*t)*Real.exp (-(t*2⁻¹))) by ring]
  simp only [← Real.exp_add]
  congr 2
  ring

def oddNormalized (v : OddSpectrum) (depth : ℕ) (u s c d L P α τ t : ℝ)
    (M : FrequencyPower → ℝ) : ℝ :=
  let η : ℝ := 33/128
  let a := if v.primeOuter then d else η
  let b := if v.primeOuter then η else d
  let g (φ : ℝ) := oriented v.primeOuter (normalizedAxis depth u s c t φ)
  τ*t*α*(Real.sqrt (a*η*b) * M .flat * g 0 1 (1/2) +
    b*Real.sqrt (a*P) * M .flat * g 0 (1/2) 1 +
    Real.sqrt (a*b*L/(2*Real.pi))*Real.sqrt 2 * M .invRoot * g (-1/2) (3/2) (3/2) +
    4*(2/Real.pi)^(1/4:ℝ)*Real.sqrt a*b*((1+2*Real.exp (-(t/2)))/2)^(1/4:ℝ) *
      M .fourthRoot * g (1/4) (1/4) (3/4))

theorem normalize_charge (v : OddSpectrum) (depth : ℕ) (u s c d L P α τ t : ℝ)
    (M : FrequencyPower → ℝ) (cp : 0 ≤ c) :
    oddClosedCharge v depth (Real.exp (u*t)) (c*Real.exp (s*t)) d L
      (Real.exp t/2) (Real.exp (t/2)) P α M * (τ*t)/(2*Real.exp (t/2)) =
    oddNormalized v depth u s c d L P α τ t M := by
  let T (p q : ℝ) := oriented v.primeOuter
    (axisTotal (Real.exp (u*t)) (c*Real.exp (s*t)) depth) p q
  let G (φ p q : ℝ) := oriented v.primeOuter (normalizedAxis depth u s c t φ) p q
  have h (φ p q : ℝ) : T p q * Real.exp (φ*t) / Real.exp (t/2) = G φ p q := by
    cases dir : v.primeOuter <;> simp only [T,G,oriented,dir,Bool.false_eq_true,ite_false,ite_true]
    all_goals apply axis_scale _ _ _ _ _ _ _ _ cp
  have h0 (p q : ℝ) : T p q / Real.exp (t/2) = G 0 p q := by simpa using h 0 p q
  have hneg : 1/Real.sqrt (Real.exp t/2) = Real.sqrt 2*Real.exp ((-1/2)*t) := by
    rw [Real.sqrt_div (Real.exp_nonneg _),← Real.exp_half]
    rw [show (-1/2:ℝ)*t = -(t/2) by ring,Real.exp_neg]
    field_simp
  have hhigh : (Real.exp t/2+Real.exp (t/2))^(1/4:ℝ) =
      ((1+2*Real.exp (-(t/2)))/2)^(1/4:ℝ)*Real.exp ((1/4)*t) := by
    have arg : Real.exp t/2+Real.exp (t/2) = ((1+2*Real.exp (-(t/2)))/2)*Real.exp t := by
      rw [div_mul_eq_mul_div,add_mul,one_mul,mul_assoc,← Real.exp_add,
        show -(t/2)+t=t/2 by ring] <;> ring
    rw [arg, Real.mul_rpow (by positivity) (Real.exp_nonneg _), ← Real.exp_mul, mul_comm t]
  let η : ℝ := 33/128
  let a := if v.primeOuter then d else η
  let b := if v.primeOuter then η else d
  let A := Real.sqrt (a*η*b)*M .flat
  let B := b*Real.sqrt (a*P)*M .flat
  let C := Real.sqrt (a*b*L/(2*Real.pi))
  let D := 4*(2/Real.pi)^(1/4:ℝ)*Real.sqrt a*b
  let E := ((1+2*Real.exp (-(t/2)))/2)^(1/4:ℝ)
  change 2*α*(A*T 1 (1/2) + B*T (1/2) 1 +
    (C/Real.sqrt (Real.exp t/2))*M .invRoot*T (3/2) (3/2) +
    (D*((Real.exp t/2+Real.exp (t/2))^(1/4:ℝ)))*M .fourthRoot*T (1/4) (3/4)) *
    (τ*t)/(2*Real.exp (t/2)) =
    τ*t*α*(A*G 0 1 (1/2) + B*G 0 (1/2) 1 +
      C*Real.sqrt 2*M .invRoot*G (-1/2) (3/2) (3/2) +
      D*E*M .fourthRoot*G (1/4) (1/4) (3/4))
  rw [show C/Real.sqrt (Real.exp t/2) = C*(1/Real.sqrt (Real.exp t/2)) by ring,hneg,hhigh,
    ← h0,← h0,← h,← h]
  dsimp only [E]
  ring

#print axioms normalize_charge
end
end LegendreP2.Proofs.H28

namespace LegendreP2.Proofs.H28
open LegendreP2.Interval LegendreP2.Proofs.G28
noncomputable section

def OddIntervalData.moment (D : OddIntervalData) : FrequencyPower → ℚ
  | .flat => D.flat
  | .invRoot => D.inverse
  | .fourthRoot => D.fourth

theorem checkedDensity (D : OddIntervalData) (t : ℝ) (lo : (D.loL:ℝ) ≤ t)
    (hi : t ≤ (D.hiL:ℝ)) (ell : ℝ) (hn : ell ≠ 0) (ha : (D.qlo:ℝ) ≠ 0)
    (ok : checkDensity D = true) :
    let y : ℝ := (D.tau:ℝ)*D.loL*D.qlo
    oddPrimeDensity (ell*D.qlo) (ell*D.qhi) (y-7/10) y =
      Expr.denote (fun _ => t) D.densityExp := by
  let env : ℕ → Box := fun _ => ⟨D.loL,D.hiL⟩
  have sound (a b : Expr) (test : Expr.checkLT 112 14 env a b = true) :=
    Expr.checkLT_sound 112 14 (v := fun _ => t) (env := env) (fun _ => ⟨lo,hi⟩) a b test
  simp only [checkDensity,Bool.and_eq_true] at ok
  obtain ⟨small,other⟩ := ok
  have first := sound _ _ small
  have ratio : ell*(D.qhi:ℝ)/(ell*D.qlo) = D.qhi/(D.qlo:ℝ) := by field_simp
  unfold oddPrimeDensity
  rw [ratio]
  cases dir : D.useHalf
  · simp only [dir,Bool.false_eq_true,ite_false] at other
    have a := sound _ _ other
    simp [OddIntervalData.densityExp,OddIntervalData.recipExp,OddIntervalData.halfDensity,dir,
      Expr.denote] at first a ⊢
    rw [min_eq_left a.le,min_eq_right first.le]
  · simp only [dir,ite_true] at other
    have a := sound _ _ other
    simp [OddIntervalData.densityExp,OddIntervalData.recipExp,OddIntervalData.halfDensity,dir,
      Expr.denote] at first a ⊢
    rw [min_eq_right a.le,min_eq_right first.le]

private theorem mono_denote (D : OddIntervalData) (φ p q : ℚ) (t : ℝ) :
    Expr.denote (fun _ => t) (monomial D φ p q) =
      normalizedAxis D.depth (D.tau*D.qhi) (D.tau*D.level) (10331/100000) t φ p q := by
  simp only [monomial,Expr.denote,normalizedAxis,primeGeom,modulusGeom,dyadicRatio,
    Rat.cast_neg,Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_one,
    Rat.cast_ofNat,zpow_natCast,one_div,Rat.cast_inv]

theorem checkedOddInterval (D : OddIntervalData) (v : OddSpectrum) (t : ℝ)
    (lo : (D.loL:ℝ) ≤ t) (hi : t ≤ (D.hiL:ℝ)) (ok : checkOddInterval D v = true) :
    oddNormalized v D.depth (D.tau*D.qhi) (D.tau*D.level) (10331/100000)
      (Expr.denote (fun _ => t) D.densityExp) D.hiL
      (Expr.denote (fun _ => t) (logCapExp D.hiL v.order))
      D.amplitude D.tau t (fun p => (D.moment p:ℝ)) < v.ac := by
  have bd := Expr.checkLT_sound 112 14 (v := fun _ => t) (env := fun _ => ⟨D.loL,D.hiL⟩)
    (fun _ => ⟨lo,hi⟩) _ _ ok
  have expArg : (-1/2:ℝ)*t = -(t/2) := by ring
  cases dir : v.primeOuter <;>
    simpa only [oddPriceExp,dir,Bool.false_eq_true,ite_false,ite_true,oriented,oddNormalized,
      product,List.foldl_cons,List.foldl_nil,Expr.denote,mono_denote,OddIntervalData.moment,
      Rat.cast_neg,Rat.cast_div,Rat.cast_one,Rat.cast_zero,Rat.cast_ofNat,one_mul,expArg]
        using bd

#print axioms checkedOddInterval
end
end LegendreP2.Proofs.H28

/-! S7 F-ROS. Apply the finite scalar certificate to every legal window.
The only prime-level inputs are the endpoints of the block and the
Rosser API's support bound for the reduced modulus axis. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton LegendreP2.Proofs.G28 LegendreP2.Interval Finset
noncomputable section

private theorem maxLogCap {t h : ℝ} (tp : 0 ≤ t) (th : t ≤ h) {K : ℕ} (hk : 1 ≤ K) :
    4+3/Real.pi*Real.log (2+12*((K:ℝ)*(Real.exp t/2+Real.exp (t/2)))) ≤
      4+3/Real.pi*(h+Real.log (34*K)) := by
  have hp := tp.trans th
  have e := Real.one_le_exp hp
  have Kp : 1 ≤ (K:ℝ) := by exact_mod_cast hk
  have one : 1 ≤ (K:ℝ)*Real.exp h := one_le_mul_of_one_le_of_one_le Kp e
  have e' := Real.exp_le_exp.mpr th
  have h' := Real.exp_le_exp.mpr (by linarith : t/2 ≤ h)
  have sumLe : Real.exp t/2+Real.exp (t/2) ≤ 2*Real.exp h := by linarith
  have le := mul_le_mul_of_nonneg_left sumLe (Nat.cast_nonneg K)
  have A : 2+12*((K:ℝ)*(Real.exp t/2+Real.exp (t/2))) ≤ 34*K*Real.exp h := by nlinarith only [one,le]
  have L := Real.log_le_log (by positivity) A
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp,add_comm _ h] at L
  gcongr

theorem priceGridAt (D : OddIntervalData) (v : OddSpectrum) (rs : RosserAPI)
    (t z : ℝ) (Q : Finset ℕ)
    (lo : (D.loL:ℝ) ≤ t) (hi : t ≤ (D.hiL:ℝ)) (tp : 0 < t)
    (tau : 0 < D.tau) (qp : 0 < D.qlo) (order : D.qlo ≤ D.qhi)
    (amp : 0 ≤ D.amplitude) (hk : 1 ≤ v.order)
    (width : D.tau*D.hiL*(D.qhi-D.qlo) < (69/100)*D.depth)
    (mem : ∀ q ∈ Q, 0 < q ∧ Real.exp ((D.tau:ℝ)*t*D.qlo) ≤ q ∧
      (q:ℝ) ≤ Real.exp ((D.tau:ℝ)*t*D.qhi))
    (level : 100 ≤ Real.exp ((D.tau:ℝ)*t*D.level))
    (dp : 0 ≤ oddPrimeDensity ((D.tau:ℝ)*t*D.qlo) ((D.tau:ℝ)*t*D.qhi)
      ((D.tau:ℝ)*D.loL*D.qlo-7/10) ((D.tau:ℝ)*D.loL*D.qlo))
    (mpos : ∀ p, 0 ≤ D.moment p)
    (mom : ∀ p, ∑ k ∈ Icc 1 v.order, gridTerm p v.order k ≤ (D.moment p:ℝ))
    (density : checkDensity D = true) (ok : checkOddInterval D v = true) :
    let ell := (D.tau:ℝ)*t
    let y := (D.tau:ℝ)*D.loL*D.qlo
    let d := oddPrimeDensity (ell*D.qlo) (ell*D.qhi) (y-7/10) y
    oddGridCharge Q (ell*D.qhi) z (Real.exp (ell*D.level)) v d D.hiL
      (Real.exp t/2) (Real.exp (t/2)) D.amplitude ≤
      (2*Real.exp (t/2)/ell)*v.ac := by
  let ell := (D.tau:ℝ)*t
  let x₀ := ell*(D.qlo:ℝ)
  let x₁ := ell*(D.qhi:ℝ)
  let y := (D.tau:ℝ)*D.loL*D.qlo
  let d := oddPrimeDensity x₀ x₁ (y-7/10) y
  let Y := Real.exp (ell*(D.level:ℝ))
  let P := Expr.denote (fun _ => t) (logCapExp D.hiL v.order)
  let M (p : FrequencyPower) := (D.moment p:ℝ)
  have tau' : (0:ℝ) < D.tau := by exact_mod_cast tau
  have qp' : (0:ℝ) < D.qlo := by exact_mod_cast qp
  have ord : (D.qlo:ℝ) ≤ D.qhi := by exact_mod_cast order
  have ep : 0 < ell := mul_pos tau' tp
  have amp' : (0:ℝ) ≤ D.amplitude := by exact_mod_cast amp
  have w : (D.tau:ℝ)*D.hiL*(D.qhi-D.qlo) < (69/100)*(D.depth:ℝ) := by
    simpa only [Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using
      (Rat.cast_lt (K:=ℝ)).mpr width
  have dep : Real.exp x₁ < Real.exp x₀ * (2:ℝ)^D.depth := by
    have lg : (69/100:ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have grow := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi tau'.le) (sub_nonneg.mpr ord)
    have e := (grow.trans_lt w).trans_le (mul_le_mul_of_nonneg_right lg.le (Nat.cast_nonneg _))
    rw [← Real.exp_log (show (0:ℝ) < 2 by norm_num),← Real.exp_nat_mul,← Real.exp_add,
      Real.exp_lt_exp]
    dsimp [x₀,x₁,ell]
    nlinarith only [e]
  have large (ij : ℕ × ℕ) (hi : ij ∈ gridIndices Q (Real.exp x₁) z Y) :
      1 ≤ oddBoxTop (Real.exp x₁) ij.1 ∧ 1 ≤ oddBoxTop (0.10331*Y) ij.2 := by
    obtain ⟨q,hq,eq⟩ := mem_image.mp (mem_product.mp hi).1
    obtain ⟨j,hj,ej⟩ := mem_image.mp (mem_product.mp hi).2
    obtain ⟨hj, sml, ne⟩ := mem_filter.mp hj
    have bound : (j:ℝ) ≤ 0.10331*Y := le_of_lt (lt_of_not_ge (fun big =>
      ne (oddAxis_support rs z Y level j hj big)))
    rw [← eq,← ej]
    exact ⟨(by exact_mod_cast (mem q hq).1 : (1:ℝ) ≤ q).trans
      (oddBin_mem _ q (mem q hq).1 (mem q hq).2.2).2,
      (by exact_mod_cast (show 1 ≤ j by omega) : (1:ℝ) ≤ j).trans
        (oddBin_mem _ j (by omega) bound).2⟩
  have logBound : 4+3/Real.pi*Real.log (2+12*((v.order:ℝ)*(Real.exp t/2+Real.exp (t/2)))) ≤ P := by
    simpa [P,logCapExp,Expr.denote] using maxLogCap tp.le hi hk
  have total := oddGrid_le_closed Q x₁ z Y v D.depth d D.hiL (Real.exp t/2) (Real.exp (t/2))
    P D.amplitude M (Real.exp_pos _) dp (by positivity) (Real.exp_pos _).le amp'
    (dyadic_depth Q _ _ D.depth dep mem) large logBound (fun p => Rat.cast_nonneg.mpr (mpos p)) mom
  have dec := checkedDensity D t lo hi ell ep.ne' qp'.ne' density
  have cert := checkedOddInterval D v t lo hi ok
  have g := normalize_charge v D.depth ((D.tau:ℝ)*D.qhi) ((D.tau:ℝ)*D.level)
    (10331/100000) d D.hiL P D.amplitude D.tau t M (by norm_num)
  rw [show (D.tau:ℝ)*D.qhi*t = x₁ by dsimp [x₁,ell]; ring,
    show (D.tau:ℝ)*D.level*t = ell*D.level by dsimp [ell]; ring] at g
  change oddGridCharge _ _ _ _ _ _ _ _ _ _ ≤ _
  apply total.trans
  rw [show 2*Real.exp (t/2)/ell*(v.ac:ℝ) = (v.ac:ℝ)*(2*Real.exp (t/2))/ell by ring]
  apply (le_div_iff₀ ep).mpr
  apply (div_le_iff₀ (by positivity : 0 < 2*Real.exp (t/2))).mp
  rw [show (0.10331:ℝ) = 10331/100000 by norm_num,g]
  rw [show d = _ from dec]
  exact cert.le

#print axioms priceGridAt
end
end LegendreP2.Proofs.H28

