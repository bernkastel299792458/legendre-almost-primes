import PrimeAlternative.MovingMoments

namespace PrimeAlternative.MovingGE
open Finset Real LegendreP2.Skeleton LegendreP2.Proofs H28 G28
noncomputable section

def spacing (L : ℝ) (lh : 1≤L) : GESpacingLog :=
  ⟨L,L,by linarith,by linarith,by nlinarith only [sq_nonneg (L-1),lh]⟩

def D (G : ℚ) (α q : ℝ) (i : Fin 4) : ℝ := α*q*coeff i*(geSpatialQ G i:ℝ)

theorem spatial_pos (G : ℚ) (g : 0<G) (i : Fin 4) : (0:ℝ) ≤ (geSpatialQ G i:ℝ) := by
  apply Rat.cast_nonneg.mpr
  have hc : ∀ z : Fin 4, ∀ j : Fin 3, 0≤gePolynomialBound z j := by decide +kernel
  have a : 0≤55/G := div_nonneg (by norm_num) g.le
  exact add_nonneg (add_nonneg (hc i 0) (mul_nonneg (hc i 1) a)) (mul_nonneg (hc i 2) (sq_nonneg _))

theorem D_pos (G : ℚ) (g : 0<G) {α q : ℝ} (ap : 0≤α) (qp : 0≤q) (i : Fin 4) : 0≤D G α q i := by
  have c : 0≤coeff i := by fin_cases i <;> norm_num [coeff]
  exact mul_nonneg (mul_nonneg (mul_nonneg ap qp) c) (spatial_pos G g i)

private theorem adaptHead (g : ℚ) (gp : 0<g) (d : ℕ) (hd : d∈(210:ℕ).divisors) (j : ℕ) (hj : j<12) :
    ((d:ℝ)/d.totient)^2*(K1Ray.frozen_mean.cap d j*1.0715) ≤ ((g:ℝ)*geDataWeight g d j)^2 := by
  have b := K1Ray.frozen_mean.head d hd j hj
  rw [geDataWeight,if_pos hj] at b ⊢
  push_cast at b ⊢
  have nz := ((Rat.cast_pos (K:=ℝ)).mpr gp).ne'
  convert b using 1 <;> field_simp <;> ring

private theorem weight_pos (g : ℚ) (gp : 0<g) (d j : ℕ) : 0≤geDataWeight g d j := by
  unfold geDataWeight
  split
  · unfold ge58Amplitude;push_cast;have h := (Rat.cast_pos (K:=ℝ)).mpr gp;positivity
  · norm_num

private theorem endpoint_price (G : ℚ) (gp : 0<G) (α q t b rad L H : ℝ) (hL : 1≤L)
    (ap : 0≤α) (qp : 0≤q) (hh : 0≤H) (hr : H≤2*exp L) (k : ℕ) :
    let T := exp ((t*b)*L)
    let R := exp ((t*rad)*L)
    let X := exp L
    let A := fun i : Fin 4 => (α*sqrt (q^2)*geCoeff i (spacing L hL))*
      (T^((geP4 i:ℝ)/4)*R^(((geP4 i:ℝ)/4)+((geQ4 i:ℝ)/4)))*(geSpatialQ G i:ℝ)
    (geEndpointBill A X H).rate k ≤ (envelope (D G α q) (fun i=>S i t b rad) L).rate k := by
  intro T R X A
  have geo (i : Fin 4) : T^((geP4 i:ℝ)/4)*R^(((geP4 i:ℝ)/4)+((geQ4 i:ℝ)/4)) = exp (S i t b rad*L) := by
    dsimp [T,R]
    rw [←Real.exp_mul,←Real.exp_mul,←exp_add]
    congr 1
    dsimp [S]
    ring
  have f (i : Fin 4) : A i = D G α q i * exp (S i t b rad*L)*(if i=2 then L else 1) := by
    dsimp only [A,D]
    rw [geo,Real.sqrt_sq qp]
    fin_cases i <;> norm_num [geCoeff,coeff,spacing] <;> ring
  have inv : A 2/sqrt X = D G α q 2*L*exp ((S 2 t b rad-1/2)*L) := by
    rw [f]
    dsimp [X]
    rw [sqrt_eq_rpow,←Real.exp_mul,div_eq_mul_inv,←exp_neg]
    rw [show (S 2 t b rad-1/2)*L=S 2 t b rad*L+ -(L*(1/2)) by ring,exp_add]
    simp;ring
  have high : X+H ≤ 3*exp L := by dsimp [X];linarith only [hr]
  have xh := Real.rpow_le_rpow (show 0≤X+H by dsimp [X];positivity) high (by norm_num : 0≤(1/4:ℝ))
  rw [Real.mul_rpow (by norm_num) (exp_pos _).le,←Real.exp_mul] at xh
  have pad : (3:ℝ)^(1/4:ℝ) ≤ 4/3 := (show (3:ℝ)^(1/4:ℝ)<4/3 by interval_cert 20 13).le
  have fourth := xh.trans (mul_le_mul_of_nonneg_right pad (exp_pos _).le)
  have grow : A 3*(X+H)^(1/4:ℝ) ≤ D G α q 3*(4/3)*exp ((S 3 t b rad+1/4)*L) := by
    rw [f]
    have fp := D_pos G gp ap qp 3
    have z := mul_le_mul_of_nonneg_left fourth (mul_nonneg fp (exp_pos (S 3 t b rad*L)).le)
    rw [add_mul,exp_add]
    simp
    convert z using 1 <;> ring
  change A 0+A 1+(A 2/sqrt X)*_+(A 3*(X+H)^(1/4:ℝ))*_ ≤ _
  rw [inv]
  have ff := mul_le_mul_of_nonneg_right grow (show 0≤FrequencyPower.fourthRoot.factor k from by dsimp [FrequencyPower.factor];positivity)
  rw [f 0,f 1]
  norm_num [FrequencyEnvelope.rate,envelope]
  simpa only [one_div] using ff

theorem charge (G : ℚ) (gp : 0<G) (α q t b rad L B κ H C : ℝ) (ap : 0≤α) (qp : 0≤q)
    (lh : 1≤L) (bp : 0<B) (bl : B≤L) (κp : 0≤κ) (hH : 0≤H) (hHmax : H≤2*exp L)
    (Q : Finset ℕ) (M K : ℕ) (kEq : K=⌈exp (κ*L)⌉₊) (a : ℕ → ℝ)
    (R1 : 1<exp ((t*rad)*L))
    (gramLow : (G:ℝ)≤gram (gramSupport (exp ((t*rad)*L)) C))
    (ssub : gramSupport (exp ((t*rad)*L)) C ⊆ Icc 1 M)
    (logcap : 1+log (2*exp ((t*rad)*L)+2) ≤ L)
    (qbig : ∀ i : ℕ, i ∈ Q → (100:ℝ) ≤ (i:ℝ)) (amp : ∀ i : ℕ, i ∈ Q → (a i)^2 ≤ α^2)
    (mass : (∑ i∈Q,(i:ℝ)⁻¹) ≤ q^2)
    (pr : ∀ i : ℕ, i ∈ Q → i.Prime ∧ C≤(i:ℝ) ∧ (i:ℝ)≤exp ((t*b)*L)) :
    (tripleSignal Q (gramSupport (exp ((t*rad)*L)) C) a).ac (exp L) H K ≤
      2*L*∑ i : Fin 4,D G α q i*charges B κ i*exp ((S i t b rad+shift κ i)*L) := by
  let T := exp ((t*b)*L)
  let R := exp ((t*rad)*L)
  let E := envelope (D G α q) (fun i=>S i t b rad) L
  have dpos := D_pos G gp ap qp
  have ep : 0≤E.flat ∧ 0≤E.inverse ∧ 0≤E.fourth := by
    have d0:=dpos 0;have d1:=dpos 1;have d2:=dpos 2;have d3:=dpos 3;have lp:=bp.trans_le bl
    dsimp [E,envelope]; constructor; positivity; constructor <;> positivity
  apply (squareAC_charge _ _ _ _ E (moments B L κ) ep (payable_moments bp bl κp kEq) _).trans
  · exact envelope_charge _ _ bp bl dpos
  · intro k hk y hy
    have l : exp L ≤ y ∧ y≤exp L+H := by
      rcases Finset.mem_insert.mp hy with h|h <;> first | subst y;exact ⟨by linarith,by linarith⟩ | simp only [mem_singleton] at h;subst y;exact ⟨by linarith,by linarith⟩
    have kp : 0<k := (mem_Icc.mp hk).1
    have ky : 0<(k:ℝ)*y := mul_pos (Nat.cast_pos.mpr kp) ((exp_pos _).trans_le l.1)
    have ends (s : Bool) := geTransformBound (spacing L lh) Q M k T R C G y α (q^2)
      (geDataWeight G) K1Ray.frozen_mean.cap a s ky (exp_pos _) R1 (Rat.cast_pos.mpr gp) ap (sq_nonneg _) gramLow
      (K1Ray.frozen_mean.receipt R C R1) ssub logcap qbig amp mass pr (weight_pos G gp) (adaptHead G gp)
      (fun _ _ hj => if_neg (Nat.not_lt.mpr hj))
    have spread := geEndpointRate (spacing L lh) (geDataWeight G) T R (exp L) H α (q^2) k y
      (fun i=>(geSpatialQ G i:ℝ)) (exp_pos _) (exp_pos _) (exp_pos _) hH ap kp l.1 l.2
      (spatial_pos G gp) (geSpatialBound G gp)
    have fund := spread.trans (endpoint_price G gp α q t b rad L H lh ap qp hH hHmax k)
    exact ⟨(ends false).trans fund,(ends true).trans fund⟩

#print axioms charge
end
end PrimeAlternative.MovingGE

