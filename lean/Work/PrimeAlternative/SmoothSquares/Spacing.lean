import PrimeAlternative.LcmSource.LcmRate
import S8.SmoothRates
import SmoothPriceCusp
import LegendreP2.Proofs.H28.LcmRectangle

namespace PrimeAlternative.SmoothSquares
open LegendreP2.Skeleton LegendreP2.Proofs H28 G28 Real Finset Q6 S8SmoothMoments
noncomputable section

def coeff (U V L A B C D : ℝ) : Fin 4 → ℝ := ![
  A*B*sqrt D*U^((1:ℝ))*V^(1/2:ℝ),
  A*C*sqrt (5/2)*U^(1/2:ℝ)*V^((1:ℝ)),
  A*B*sqrt (2*L/π)*U^(3/2:ℝ)*V^(3/2:ℝ),
  A*C*sqrt (20/sqrt 2)*U^(1/4:ℝ)*V^(3/4:ℝ)]

theorem expand (U V Y L A B C D : ℝ) (yp : 0 < Y) :
    geFourTerms (fun p q : ℝ=>U^p*V^q) Y L A B C D =
      ∑ i : Fin 4,coeff U V L A B C D i*Y^(lcmPhi4 i:ℝ) := by
  have inv : Y^(-(1/2):ℝ)=(sqrt Y)⁻¹ := by rw [Real.rpow_neg yp.le,Real.sqrt_eq_rpow]
  norm_num [geFourTerms,coeff,Fin.sum_univ_succ,lcmPhi4,inv];ring

def rectCoeff (sw : Bool) (U V L A ρ H : ℝ) : Fin 4 → ℝ :=
  if sw then coeff V U L H (A*sqrt ρ) (A*ρ) 1 else coeff U V L (A*sqrt ρ) H H 1

theorem rect_nonneg (sw : Bool) {U V L A ρ H : ℝ} (u : 0 ≤ U) (v : 0 ≤ V)
    (lp : 0 ≤ L) (ap : 0 ≤ A) (rp : 0 ≤ ρ) (hp : 0 ≤ H) (i : Fin 4) : 0 ≤ rectCoeff sw U V L A ρ H i := by
  cases sw <;> fin_cases i <;> dsimp [rectCoeff,coeff] <;> positivity

private theorem complex_spacing (I J : Finset ℕ) (a b : ℕ → ℂ) {u r y : ℝ}
    (up : 0 < u) (rr : 2*u ≤ r) (yp : 0 < y) (inside : I ⊆ fullAxis u r) (jp : ∀j∈J,0 < j) :
    ‖singleSum I J a b y‖ ≤ spacingNorm I J (fun i=>‖a i‖) (fun i=>‖b i‖) u r y := by
  apply Real.le_sqrt_of_sq_le
  simpa [spacingNorm,abs_of_nonneg (norm_nonneg _)] using fourier.weighted u r y I J a b up rr yp inside jp

private theorem inside {S : Finset ℕ} {U : ℝ} (u : 1 ≤ U)
    (box : ∀ i∈S,U/2<(i:ℝ) ∧ (i:ℝ) ≤ U) : S ⊆ fullAxis (U/2) U := by
  intro i hi
  exact mem_Ioc.mpr ⟨(Nat.floor_lt (show 0≤U/2 by linarith)).mpr (box i hi).1,Nat.le_floor (box i hi).2⟩

theorem rectangle (sw : Bool) (Q M : Finset ℕ) (qw mw : ℕ→ℝ) {U V L A ρ H X len : ℝ}
    (up : 1 ≤ U) (vp : 1 ≤ V) (lp : 0 ≤ L) (ap : 0 ≤ A) (rp : 0 ≤ ρ) (hp : 0 ≤ H) (xp : 0 < X)
    (qb : ∀ i∈Q,U/2<(i:ℝ) ∧ (i:ℝ) ≤ U) (mb : ∀ i∈M,V/2<(i:ℝ) ∧ (i:ℝ) ≤ V)
    (qu : 1+log (2*U+2) ≤ L) (mv : 1+log (2*V+2) ≤ L)
    (count : (Q.card:ℝ) ≤ ρ*U) (amp : ∀ q∈Q,|qw q| ≤ A)
    (energy : (∑ i∈M,|mw i|^2) ≤ H^2*V) :
    FrequencyMajorant Q M (fun q=>|qw q|) (fun m=>|mw m|) X len
      (geEndpointBill (rectCoeff sw U V L A ρ H) X len).rate := by
  intro k kp y hy a b ha hb
  have uu : 0 < U := zero_lt_one.trans_le up
  have vv : 0 < V := zero_lt_one.trans_le vp
  have ky : 0<(k:ℝ)*y := mul_pos (Nat.cast_pos.mpr kp) (xp.trans_le hy.1)
  have qpos (i : ℕ) (h : i∈Q) : 0 < i := Nat.cast_pos.mp ((half_pos uu).trans (qb i h).1)
  have mpos (i : ℕ) (h : i∈M) : 0 < i := Nat.cast_pos.mp ((half_pos vv).trans (mb i h).1)
  have estimates := lcmRectangle_bound Q M (fun q=>‖a q‖) (fun m=>‖b m‖) sw U V ((k:ℝ)*y) L A ρ H
    up vp ky lp ap rp hp qb mb qu mv count (fun q h=> (abs_of_nonneg (norm_nonneg _)).le.trans ((ha q h).trans (amp q h)))
    ((sum_le_sum fun m hm=>pow_le_pow_left₀ (abs_nonneg _) ((abs_of_nonneg (norm_nonneg _)).le.trans (hb m hm)) 2).trans energy)
  have raw : ‖singleSum Q M a b (k*y)‖ ≤ (lcmRectangle sw U V).cost Q M (fun q=>‖a q‖) (fun m=>‖b m‖) (k*y) := by
    cases sw
    · exact complex_spacing Q M a b (u:=U/2) (r:=U) (half_pos uu) (by linarith) ky (inside up qb) mpos
    · rw [singleSwap]
      exact complex_spacing M Q b a (u:=V/2) (r:=V) (half_pos vv) (by linarith) ky (inside vp mb) qpos
  apply (raw.trans estimates).trans
  apply le_trans _ (lcmEndpointRate (rectCoeff sw U V L A ρ H) X len y k kp xp hy.1 hy.2
    (rect_nonneg sw uu.le vv.le lp ap rp hp))
  cases sw <;> unfold lcmRectangleCost rectCoeff <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  · rw [geRootMonomials _ _ _ _ _ _ _ _ uu vv ky lp (by positivity) hp hp zero_le_one,expand _ _ _ _ _ _ _ _ ky]
  · rw [geRootMonomials _ _ _ _ _ _ _ _ vv uu ky lp hp (by positivity) (by positivity) zero_le_one,expand _ _ _ _ _ _ _ _ ky]

#print axioms rectangle
end
end PrimeAlternative.SmoothSquares
