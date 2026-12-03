import PrimeAlternative.SmoothSquares.Spacing

namespace PrimeAlternative.SmoothSquares
open LegendreP2.Skeleton LegendreP2.Proofs H28 G28 Real Finset Q6 S8SmoothMoments
noncomputable section

def cusp (r : ℝ) := (16/3-16/(5*r^(1/4:ℝ)))/π
def boxCharge (E : FrequencyEnvelope) (U V l s : ℝ) :=
  E.flat*((2+log (4*l/s))/π)+E.inverse*(3/π)+E.fourth*(cusp (4*l/s)*(U*V/(π*s))^(1/4:ℝ))

theorem charge (box : FourierBox) (E : FrequencyEnvelope) {l s : ℝ}
    (hu : box.u₀=box.u₁/2) (hv : box.v₀=box.v₁/2) (sp : 0<s) (ord : s≤l)
    (ep : 0≤E.flat ∧ 0≤E.inverse ∧ 0≤E.fourth) :
    Summable (fun k : ℕ=>E.rate (k+1)*smoothPrice box (k+1) l s) ∧
    (∑' k : ℕ,E.rate (k+1)*smoothPrice box (k+1) l s) ≤ boxCharge E box.u₁ box.v₁ l s := by
  let U:=box.u₁
  let V:=box.v₁
  let w:=fun i=>weight U V l s i
  let q:=fun (p:ℝ) (i:ℕ)=>((i+1:ℕ):ℝ)^p*w i
  have up : 0<U := box.hu.trans_le box.u_order
  have vp : 0<V := box.hv.trans_le box.v_order
  have lp := sp.trans_le ord
  have W (i : ℕ) : smoothPrice box (i+1) l s=w i := by
    rw [smoothPrice_eq,hu,hv];rfl
  have summ (p : ℝ) (p1 : p<1) : Summable (q p) := weight_summable _ _ _ _ p up vp lp.le sp p1
  have h0 := summ 0 (by norm_num)
  have h1 := summ (-1/2) (by norm_num)
  have h2 := summ (1/4) (by norm_num)
  have f0 : (∑' i,q 0 i)≤(2+log (4*l/s))/π := by
    simpa only [q,w,weight,Real.rpow_zero,one_mul] using smooth_mass U V l s up vp lp sp (by linarith)
  have f1 : (∑' i,q (-1/2) i)≤3/π := inverse_mass _ _ _ _ up vp lp.le sp
  have fourth := (ClosedCusp.dyadic_smoothPrice_cusp box sp ord (by rw [hu];linarith) (by rw [hv];linarith)).2
  have f2 : (∑' i,q (1/4) i)≤cusp (4*l/s)*(U*V/(π*s))^(1/4:ℝ) := by
    simpa only [q,U,V,W,Nat.cast_add,Nat.cast_one,cusp,ClosedCusp.highFrequency] using fourth
  have form (k : ℕ) : E.rate (k+1)*smoothPrice box (k+1) l s =
      E.flat*q 0 k+E.inverse*q (-1/2) k+E.fourth*q (1/4) k := by
    let a:ℝ:=((k+1:ℕ):ℝ)
    have ap : 0<a := by dsimp [a];positivity
    have inv : a^(-1/2:ℝ)=(sqrt a)⁻¹ := by rw [show (-1/2:ℝ)=-(1/2) by ring,Real.rpow_neg ap.le,Real.sqrt_eq_rpow]
    have fr : sqrt (sqrt a)=a^(1/4:ℝ) := by rw [sqrt_eq_rpow,sqrt_eq_rpow,←Real.rpow_mul ap.le];norm_num
    rw [W]
    change (E.flat+E.inverse*(1/sqrt a)+E.fourth*sqrt (sqrt a))*w k =
      E.flat*(a^((0:ℝ))*w k)+E.inverse*(a^(-1/2:ℝ)*w k)+E.fourth*(a^(1/4:ℝ)*w k)
    rw [inv,fr,Real.rpow_zero];ring
  simp_rw [form]
  have A:=h0.mul_left E.flat
  have B:=h1.mul_left E.inverse
  have C:=h2.mul_left E.fourth
  refine ⟨(A.add B).add C,?_⟩
  rw [(A.add B).tsum_add C,A.tsum_add B,tsum_mul_left,tsum_mul_left,tsum_mul_left]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left f0 ep.1) (mul_le_mul_of_nonneg_left f1 ep.2.1))
    (mul_le_mul_of_nonneg_left f2 ep.2.2)

#print axioms charge
end
end PrimeAlternative.SmoothSquares
