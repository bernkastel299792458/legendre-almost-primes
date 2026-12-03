import PrimeAlternative.SmoothSquares.Constants
import PrimeAlternative.SmoothSquares.GEFees
import PrimeAlternative.SmoothSquares.GETransform
import PrimeAlternative.SmoothSquares.Cash
import PrimeAlternative.MovingGeometry
import PrimeAlternative.SmoothSquares.Flexible.Prime
import PrimeAlternative.SmoothSquares.GEScalar
import PrimeAlternative.MovingPhysical
import PrimeAlternative.LcmPhysicalCore
namespace PrimeAlternative.SmoothSquares.Sharp32
open Real
noncomputable section

theorem fixedTariff {D inv L : ℝ} {n : ℕ} (npos : 0<(n:ℝ)) (large : 200 ≤ (n:ℝ))
    (xe : exp L=(n:ℝ)^2) (nlog : exp (L/2)=(n:ℝ)) (iv : 0 ≤ inv) (ds : 2*D ≤ 3*inv^2) :
    let δ:ℝ:=8/25
    let h:ℝ:=2*n
    ((2+log (4*((1-δ)*h)/(δ*h)))/π ≤ 659/500) ∧
    (sqrt (5/2)*((2+log (4*((1-δ)*h)/(δ*h)))/π) ≤ 20837/10000) ∧
    (sqrt (2*D/π)*(3/π) ≤ inv) ∧
    (sqrt (20/sqrt 2)*cusp (4*((1-δ)*h)/(δ*h))*((exp L+h)/(π*(δ*h)))^(1/4:ℝ) ≤ 34861/10000*exp (L/8)) := by
  dsimp only
  have ratio : 4*((1-8/25:ℝ)*(2*n))/((8/25)*(2*n))=17/2 := by field_simp;ring
  rw [ratio]
  have flat : (2+log (17/2:ℝ))/π < 659/500 := by interval_cert 22 15
  have mid : sqrt (5/2:ℝ)*((2+log (17/2:ℝ))/π) < 20837/10000 := by interval_cert 22 15
  have invcap := (tariff_constants npos large xe nlog iv ds).2.2.1
  let c : ℝ := (101/100)/(π*(2*8/25))
  have cp : 0<c := by dsimp [c];positivity
  have sc : sqrt (20/sqrt 2:ℝ)*cusp (17/2:ℝ)*c^(1/4:ℝ) < 34861/10000 := by
    unfold c cusp
    interval_cert 25 16
  have fee0 : 0 ≤ sqrt (20/sqrt 2:ℝ)*cusp (17/2:ℝ) := by
    apply le_of_lt;unfold cusp;interval_cert 20 12
  have pre : (exp L+2*n)/(π*((8/25)*(2*n))) ≤ c*n := by
    rw [xe,div_le_iff₀ (by positivity)]
    have cancel : c*(π*(2*8/25))=101/100 := div_mul_cancel₀ _ (by positivity)
    have right : c*(n:ℝ)*(π*((8/25)*(2*n)))=(101/100)*(n:ℝ)^2 := by
      rw [←cancel];ring
    rw [right]
    nlinarith only [mul_le_mul_of_nonneg_right large npos.le]
  have powcap:=Real.rpow_le_rpow (by positivity) pre (by norm_num : 0≤(1/4:ℝ))
  have nv : (n:ℝ)^(1/4:ℝ)=exp (L/8) := by rw [←nlog,←Real.exp_mul];congr 1;ring
  rw [Real.mul_rpow cp.le npos.le,nv] at powcap
  refine ⟨flat.le,mid.le,invcap,(mul_le_mul_of_nonneg_left powcap fee0).trans ?_⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right sc.le (exp_pos _).le

#print axioms fixedTariff
end
end PrimeAlternative.SmoothSquares.Sharp32

namespace PrimeAlternative.SmoothSquares.Sharp32
open Real
noncomputable section

theorem deltaRatio {δ h : ℝ} (low : 8/25 ≤ δ) (high : δ ≤ 1/2) (hp : 0<h) :
    4 ≤ 4*((1-δ)*h)/(δ*h) ∧ 4*((1-δ)*h)/(δ*h) ≤ 17/2 := by
  have dp : 0<δ := by linarith
  have eq : 4*((1-δ)*h)/(δ*h) = 4*(1-δ)/δ := by field_simp
  rw [eq]
  exact ⟨(le_div_iff₀ dp).mpr (by linarith), (div_le_iff₀ dp).mpr (by linarith)⟩

theorem deltaCuspMono {a b : ℝ} (ap : 0<a) (ab : a≤b) : cusp a ≤ cusp b := by
  have p : a^(1/4:ℝ) ≤ b^(1/4:ℝ) := Real.rpow_le_rpow ap.le ab (by norm_num)
  have pp : 0<a^(1/4:ℝ) := Real.rpow_pos_of_pos ap _
  unfold cusp
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  exact sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)) _

theorem tariff {D inv L δ : ℝ} {n : ℕ} (low : 8/25 ≤ δ) (high : δ ≤ 1/2)
    (npos : 0<(n:ℝ)) (large : 200 ≤ (n:ℝ)) (xe : exp L=(n:ℝ)^2) (nlog : exp (L/2)=(n:ℝ))
    (iv : 0 ≤ inv) (ds : 2*D ≤ 3*inv^2) :
    let h:ℝ:=2*n
    ((2+log (4*((1-δ)*h)/(δ*h)))/π ≤ 659/500) ∧
    (sqrt (5/2)*((2+log (4*((1-δ)*h)/(δ*h)))/π) ≤ 20837/10000) ∧
    (sqrt (2*D/π)*(3/π) ≤ inv) ∧
    (sqrt (20/sqrt 2)*cusp (4*((1-δ)*h)/(δ*h))*((exp L+h)/(π*(δ*h)))^(1/4:ℝ) ≤ 34861/10000*exp (L/8)) := by
  let h:ℝ:=2*n
  have hp : 0<h := by dsimp [h];positivity
  have dp : 0<δ := by linarith
  let r:=4*((1-δ)*h)/(δ*h)
  obtain ⟨rlo,rhi⟩ := deltaRatio low high hp
  change 4 ≤ r at rlo
  change r ≤ 17/2 at rhi
  have rp : 0<r := by linarith
  have baseRatio : 4*((1-8/25:ℝ)*h)/((8/25)*h)=17/2 := by field_simp;ring
  obtain ⟨f,m,i,s⟩ := fixedTariff npos large xe nlog iv ds
  change (2+log (4*((1-8/25:ℝ)*h)/((8/25)*h)))/π ≤ _ at f
  change sqrt (5/2)*((2+log (4*((1-8/25:ℝ)*h)/((8/25)*h)))/π) ≤ _ at m
  change sqrt (20/sqrt 2)*cusp (4*((1-8/25:ℝ)*h)/((8/25)*h))*((exp L+h)/(π*((8/25)*h)))^(1/4:ℝ) ≤ _ at s
  rw [baseRatio] at f m s
  have flat : (2+log r)/π ≤ (2+log (17/2:ℝ))/π :=
    div_le_div_of_nonneg_right (add_le_add (le_refl (2:ℝ)) (log_le_log rp rhi)) pi_pos.le
  have cap : (exp L+h)/(π*(δ*h)) ≤ (exp L+h)/(π*((8/25)*h)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right low hp.le) pi_pos.le)
  have cp : 0≤cusp r := ClosedCusp.coefficient_nonneg (by linarith)
  have cm := deltaCuspMono rp rhi
  refine ⟨flat.trans f,(mul_le_mul_of_nonneg_left flat (sqrt_nonneg _)).trans m,i,?_⟩
  exact (mul_le_mul (mul_le_mul_of_nonneg_left cm (sqrt_nonneg _))
    (Real.rpow_le_rpow (by positivity) cap (by norm_num : 0≤(1/4:ℝ)))
    (Real.rpow_nonneg (by positivity) _) (mul_nonneg (sqrt_nonneg _) (cp.trans cm))).trans s

#print axioms tariff
end
end PrimeAlternative.SmoothSquares.Sharp32
namespace PrimeAlternative.SmoothSquares.Sharp32
open LegendreP2.Skeleton LegendreP2.Proofs H28 G28 Real Finset Q6
noncomputable section
def deltaScales (inv ph : ℝ) : Fin 4→ℝ := ![9412/10000,20837/10000,inv,(34861/10000)*ph]

theorem deltaFees {L D inv c δ : ℝ} (dl : 8/25 ≤ δ) (dh : δ ≤ 1/2) {n : ℕ} (np : 0<(n:ℝ)) (large : 200 ≤ (n:ℝ))
    (xe : exp L=(n:ℝ)^2) (nlog : exp (L/2)=(n:ℝ)) (iv : 0 ≤ inv) (ds : 2*D ≤ 3*inv^2)
    (cp : 0<c) (i : Fin 4) :
    let h:ℝ:=2*n
    let F:=geFees (exp L/c) (h/c) D ((1-δ)*h/c) (δ*h/c) i
    0 ≤ F ∧ F ≤ deltaScales inv (exp (L/8)) i*(exp L/c)^gePhase (entry i) := by
  let h:ℝ:=2*n
  have hp : 0<h := by dsimp [h];positivity
  have dp : 0<δ := by linarith
  have eq0 : 4*((1-δ)*h/c)/(δ*h/c)=4*((1-δ)*h)/(δ*h) := by field_simp
  have eq1 : (exp L/c+h/c)/(π*(δ*h/c))=(exp L+h)/(π*(δ*h)) := by field_simp <;> ring
  let r:=4*((1-δ)*h)/(δ*h)
  obtain ⟨rlo,rhi⟩:=deltaRatio dl dh hp
  change 4 ≤ r at rlo
  change r ≤ 17/2 at rhi
  have rp : 0<r := by linarith
  have sq0 : 0<exp L/c := div_pos (exp_pos _) cp
  have p : (exp L/c)^(-(1/2):ℝ)=(sqrt (exp L/c))⁻¹ := by rw [Real.rpow_neg sq0.le,Real.sqrt_eq_rpow]
  have cu : 0 ≤ cusp r := ClosedCusp.coefficient_nonneg (by linarith)
  have ff : 0 ≤ (2+log r)/π := div_nonneg (by linarith [Real.log_nonneg (show 1 ≤ r by linarith)]) pi_pos.le
  obtain ⟨cap,mid,ic,high⟩ := tariff dl dh np large xe nlog iv ds
  change (2+log (4*((1-δ)*h)/(δ*h)))/π ≤ _ at cap
  change sqrt (5/2)*((2+log (4*((1-δ)*h)/(δ*h)))/π) ≤ _ at mid
  change sqrt (20/sqrt 2)*cusp (4*((1-δ)*h)/(δ*h))*((exp L+h)/(π*(δ*h)))^(1/4:ℝ) ≤ _ at high
  change 0 ≤ geFees _ _ _ _ _ i ∧ _
  have a0 : sqrt (51/100:ℝ)*((2+log r)/π) ≤ 9412/10000 := by
    have logCap:=div_le_div_of_nonneg_right (add_le_add (le_refl (2:ℝ)) (log_le_log rp rhi)) pi_pos.le
    exact (mul_le_mul_of_nonneg_left logCap (sqrt_nonneg _)).trans
      (le_of_lt (show sqrt (51/100:ℝ)*((2+log (17/2:ℝ))/π) < 9412/10000 by interval_cert 24 16))
  have low : 0 ≤ ((exp L+h)/(π*(δ*h)))^(1/4:ℝ) := Real.rpow_nonneg (by positivity) _
  have a2 := mul_le_mul_of_nonneg_right ic (inv_nonneg.mpr (sqrt_nonneg (exp L/c)))
  change (0 ≤ geFees (exp L/c) (h/c) D ((1-δ)*h/c) (δ*h/c) i) ∧
    geFees (exp L/c) (h/c) D ((1-δ)*h/c) (δ*h/c) i ≤ deltaScales inv (exp (L/8)) i*(exp L/c)^gePhase (entry i)
  fin_cases i <;> dsimp [geFees,deltaScales,entry,gePhase]
  · rw [eq0,Real.rpow_zero,mul_one];exact ⟨mul_nonneg (sqrt_nonneg _) ff,a0⟩
  · rw [eq0,Real.rpow_zero,mul_one];exact ⟨mul_nonneg (sqrt_nonneg _) ff,mid⟩
  · rw [show (-1/2:ℝ)=-(1/2) by ring,p,div_eq_mul_inv]
    exact ⟨by positivity,a2⟩
  · rw [eq0,eq1,Real.rpow_zero,mul_one]
    exact ⟨mul_nonneg (mul_nonneg (sqrt_nonneg _) cu) low,high⟩

#print axioms deltaFees
end
end PrimeAlternative.SmoothSquares.Sharp32

namespace PrimeAlternative.SmoothSquares.Sharp32
open LegendreP2.Skeleton LegendreP2.Proofs H28 G28 Q6 Real Finset
open private primeProductMul from PrimeAlternative.H28Source.FreqGETransform
noncomputable section
def deltaPairedFee (W : ℕ→ℕ→ℝ) (T R X α recip inv ep : ℝ) :=
  ∑ i : Fin 4, (α*sqrt recip*deltaScales inv ep i)*
    (T^firstPower i*R^(firstPower i+secondPower i)*X^gePhase (entry i))*
    gePairFactor ((geA4 (entry i):ℝ)/4) ((geB4 (entry i):ℝ)/4) (geShape W (entry i))

set_option maxHeartbeats 1600000 in
theorem deltaLattice (Q : Finset ℕ) (M n : ℕ) (T R C G L D inv α recip : ℝ)
    {δ : ℝ} (dl : 8/25 ≤ δ) (dh : δ ≤ 1/2) (W cap : ℕ→ℕ→ℝ) (a : ℕ→ℝ) (np : 0<(n:ℝ)) (nlarge : 200 ≤ (n:ℝ))
    (xe : exp L=(n:ℝ)^2) (nlog : exp (L/2)=(n:ℝ)) (iv : 0 ≤ inv) (ds : 2*D ≤ 3*inv^2)
    (ht : 0<T) (hr : 1<R) (hG : 0<G) (hα : 0 ≤ α) (hrec : 0 ≤ recip) (dpos : 0 ≤ D)
    (gramLower : G ≤ gram (gramSupport R C)) (receipt : GEMeanReceipt R C cap)
    (support : gramSupport R C ⊆ Icc 1 M) (logcap : 1+log (2*R+2) ≤ D)
    (largePrime : ∀q∈Q,100 ≤ (q:ℝ))
    (amp : ∀q∈Q,a q^2 ≤ α^2) (qsum : (∑q∈Q,(q:ℝ)⁻¹) ≤ recip)
    (prime : ∀q∈Q,q.Prime ∧ C ≤ (q:ℝ) ∧ (q:ℝ) ≤ T)
    (w0 : ∀d j,0 ≤ W d j)
    (head : ∀d∈(210:ℕ).divisors,∀j<12,((d:ℝ)/d.totient)^2*(cap d j*1.0715) ≤ (G*W d j)^2)
    (tail : ∀d j,12 ≤ j → W d j=1) :
    let S:=gramSupport R C
    |boxLattice Q (lcmSupport S) a (lcmCoeff S (selbergCoeff S)) (exp L) (2*n) 1 0 δ| ≤ 
      2*deltaPairedFee W T R (exp L) α recip inv (exp (L/8)) := by
  let S:=gramSupport R C
  let Y:=exp L
  let h:ℝ:=2*n
  have dp : 0<δ := by linarith
  let N:=M^2
  let Tpr:=largePrimes N
  let P:=primeProduct totientExcess Tpr
  let X:=(Icc 1 M)×ˢ(Icc 1 M)
  let Good:=X.filter (fun z : ℕ×ℕ=>Squarefree (z.1*z.2))
  let p:=firstPower
  let q:=secondPower
  let aa:=fun i : Fin 4=>(geA4 (entry i):ℝ)/4
  let bb:=fun i : Fin 4=>(geB4 (entry i):ℝ)/4
  let coef:=deltaScales inv (exp (L/8))
  let ph:=fun i : Fin 4=>gePhase (entry i)
  let C0:=fun i : Fin 4=>(α*sqrt recip*coef i)*(T^p i*R^(p i+q i)*Y^ph i)
  let terms:=fun (i : Fin 4) (z : ℕ×ℕ)=>
    ((z.1:ℝ)^(-aa i)*P z.1)*((z.2:ℝ)^(-bb i)*P z.2)*geShape W (entry i) ((z.1*z.2).gcd 210)
  let summand:=fun g e : ℕ=>
    let J:=geAxis S M g e
    let b:=fun u=>selbergCoeff S (g*e*u)
    (ArithmeticFunction.moebius e:ℝ)*boxLattice (productAxis Q J) J (productWeight Q J a b) b
       Y h (g*e^2:ℕ) 0 δ
  have prs (p : ℕ) (hp : p ∈ Tpr) : p.Prime ∧ p.Coprime 210 ∧ 7<p ∧ 0 ≤ totientExcess p := by
    obtain ⟨_,pp,no⟩ := mem_filter.mp hp
    have big : 7<p := by by_contra! low; interval_cases p <;> norm_num at *
    have gt : (1:ℝ)<p := by exact_mod_cast pp.one_lt
    have rat : 1 ≤ primeRatio p := by unfold primeRatio; rw [one_le_div (by linarith)]; linarith
    exact ⟨pp,pp.coprime_iff_not_dvd.mpr no,big,by unfold totientExcess; nlinarith [sq_nonneg (primeRatio p-1)]⟩
  have P0 (m : ℕ) : 0 ≤ P m := by
    apply prod_nonneg
    intro z hz
    have := (prs z hz).2.2.2
    split <;> linarith
  have posW (i : Fin 4) (d : ℕ) : 0 ≤ geShape W i d := by
    have each (v : ℝ) (vp : 0<v) : 0 ≤ geAxisSeries (W d) 1 (dyadicRatio v) 12 := by
      have r0 : 0 ≤ dyadicRatio v := Real.rpow_nonneg (by norm_num) _
      have r1 : dyadicRatio v < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      apply add_nonneg (sum_nonneg (fun j _ => mul_nonneg (w0 d j) (pow_nonneg r0 _)))
      positivity
    apply mul_nonneg (each _ ?_) (each _ ?_)
    all_goals fin_cases i <;> norm_num [geP4,geQ4]
  have cutoff (z : ℕ × ℕ) (hz : z ∈ Good) :
      Squarefree (z.1*z.2) ∧ z.1 ≤ M ∧ z.2 ≤ M := by
    obtain ⟨pair,sq⟩ := mem_filter.mp hz
    obtain ⟨hl,hr⟩ := mem_product.mp pair
    exact ⟨sq,(mem_Icc.mp hl).2,(mem_Icc.mp hr).2⟩
  have loc (z : ℕ × ℕ) (hz : z∈Good) : |summand z.1 z.2| ≤ 2*(∑ i:Fin 4,C0 i*terms i z) := by
    obtain ⟨pair,sq⟩ := mem_filter.mp hz
    obtain ⟨gM,eM⟩ := mem_product.mp pair
    obtain ⟨gp,gu⟩ := mem_Icc.mp gM
    obtain ⟨ep,eu⟩ := mem_Icc.mp eM
    have kg : z.1*z.2 ≤ M^2 := (Nat.mul_le_mul gu eu).trans_eq (by ring)
    have kp : (0:ℝ)<(z.1*z.2:ℕ) := by exact_mod_cast Nat.mul_pos gp ep
    have gp' : (0:ℝ)<z.1 := by exact_mod_cast gp
    have ep' : (0:ℝ)<z.2 := by exact_mod_cast ep
    let d := (z.1*z.2).gcd 210
    have dv : d ∈ (210:ℕ).divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,by decide⟩
    have energies := geSelbergAxes Q M z.1 z.2 R C T G α recip sq gp ep kg a false W cap receipt
      hr ht hG gramLower hrec amp qsum prime (w0 d) (head d dv) (fun j hj => (tail d j hj).ge)
    have axes := gePhysicalAxes Q S M z.1 z.2 T R gp ep (fun v hv =>
      ⟨(prime v hv).1.pos,(prime v hv).2.2⟩) (fun n hn => (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hn).1)).le)
    have Upos := div_pos (mul_pos ht (zero_lt_one.trans hr)) kp
    have Vpos := div_pos (zero_lt_one.trans hr) kp
    have Ypos : 0<Y/(z.1*z.2^2:ℕ) := div_pos (exp_pos _) (by positivity)
    have top : R/(z.1*z.2:ℕ) ≤ R := div_le_self (zero_lt_one.trans hr).le (by exact_mod_cast Nat.mul_pos gp ep)
    have LL := (add_le_add_right (Real.log_le_log (by positivity : 0<2*(R/(z.1*z.2:ℕ))+2)
      (by linarith : 2*(R/(z.1*z.2:ℕ))+2 ≤ 2*R+2)) 1).trans logcap
    let J := geAxis S M z.1 z.2
    let b := fun u => selbergCoeff S (z.1*z.2*u)
    have big (m : ℕ) (hm : m ∈ productAxis Q J) : (100:ℝ) ≤ m := by
      obtain ⟨⟨v,u⟩,pair,rfl⟩ := mem_image.mp hm
      obtain ⟨vq,uj⟩ := mem_product.mp pair
      have uv : 1 ≤ u := (mem_Icc.mp (mem_filter.mp uj).1).1
      exact (largePrime v vq).trans (by exact_mod_cast (Nat.le_mul_of_pos_right v uv))
    let U:=T*R/(z.1*z.2:ℕ)
    let V:=R/(z.1*z.2:ℕ)
    let c:ℝ:=(z.1*z.2^2:ℕ)
    let A:=(α*sqrt recip)*sqrt (P (z.1*z.2))
    let B:=sqrt (P (z.1*z.2))
    let I:=productAxis Q J
    have cp : 0<c := by dsimp [c];positivity
    have hp : 0<h := by dsimp [h];positivity
    have ap : 0 ≤ A := by dsimp [A];positivity
    have bp : 0 ≤ B := sqrt_nonneg _
    have origWeight : transformWeight false a=a := by funext z;rfl
    have en:=energy_lattice I J (productWeight Q J a b) b (x:=Y) (len:=h) (c:=c) (δ:=δ) (θ:=0) (L:=D)
      (fun i=>A*W d i) (fun j=>B*W d j) Upos Vpos (exp_pos _) hp cp dp dh
      dpos axes.2 axes.1 big LL (fun i=>mul_nonneg ap (w0 d i)) (fun i=>mul_nonneg bp (w0 d i))
      (by simpa only [origWeight,I,b,J,S,P,d,N,Tpr,A,transformWeight,Bool.false_eq_true,ite_false,mul_assoc] using energies.2)
      (by simpa only [b,J,S,P,d,N,Tpr,B,transformWeight,Bool.false_eq_true,ite_false,mul_assoc] using energies.1)
    have f := PrimeAlternative.SmoothSquares.Sharp32.deltaFees dl dh np nlarge xe nlog iv ds cp
    have prg := profile_grid (I.image (oddBin U)) (J.image (oddBin V)) (U:=U) (V:=V) (X:=Y/c) (h:=h/c)
      (L:=D) (l:=(1-δ)*h/c) (s:=δ*h/c) (A:=A) (B:=B) (W d) Upos Vpos (by positivity)
      (by positivity) ap bp (w0 d) (fun j hj=>(tail d j hj).le) (fun i=>(f i).1)
    have mob : |(ArithmeticFunction.moebius z.2:ℝ)| ≤ 1 := by
      simpa using (show ((|ArithmeticFunction.moebius z.2|:ℤ):ℝ) ≤ 1 by exact_mod_cast ArithmeticFunction.abs_moebius_le_one)
    dsimp only [summand]
    rw [abs_mul]
    apply ((mul_le_of_le_one_left (abs_nonneg _) mob).trans en).trans
    apply mul_le_mul_of_nonneg_left (prg.trans _) (by norm_num)
    apply sum_le_sum
    intro i _
    have aeq : aa i=p i+q i+ph i := by fin_cases i <;> norm_num [aa,p,q,ph,firstPower,secondPower,entry,geP4,geQ4,geA4,gePhase]
    have beq : bb i=p i+q i+2*ph i := by fin_cases i <;> norm_num [bb,p,q,ph,firstPower,secondPower,entry,geP4,geQ4,geB4,gePhase]
    have shape := posW (entry i) d
    change 0 ≤ geAxisSeries _ _ (dyadicRatio (p i)) _*geAxisSeries _ _ (dyadicRatio (q i)) _ at shape
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (f i).2
      (show 0 ≤ (A*B)*(U^p i*V^q i) by positivity)) shape).trans_eq
    have Psplit := primeProductMul Tpr totientExcess (fun n hn => (prs n hn).1) z.1 z.2 (Nat.coprime_of_squarefree_mul sq)
    change P (z.1*z.2)=P z.1*P z.2 at Psplit
    have prodRoot : A*B=(α*sqrt recip)*(P z.1*P z.2) := by
      dsimp [A,B];rw [mul_assoc,Real.mul_self_sqrt (P0 _),Psplit]
    have geo := geSeparatedPower T R Y (z.1:ℝ) (z.2:ℝ) (p i) (q i) (ph i)
      ht (zero_lt_one.trans hr) (exp_pos _) gp' ep'
    have sh : geShape W (entry i) ((z.1*z.2).gcd 210) =
        geAxisSeries (W d) 1 (dyadicRatio (p i)) 12*geAxisSeries (W d) 1 (dyadicRatio (q i)) 12 := rfl
    dsimp only [C0,terms]
    rw [sh,prodRoot,aeq,beq]
    dsimp [c,U,V];push_cast
    linear_combination (coef i*((α*sqrt recip)*(P z.1*P z.2))*geAxisSeries (W d) 1 (dyadicRatio (p i)) 12*
      geAxisSeries (W d) 1 (dyadicRatio (q i)) 12)*geo
  have zero (z : ℕ × ℕ) (hz : z ∈ X) (out : z ∉ Good) : summand z.1 z.2 = 0 := by
    have no : ¬Squarefree (z.1*z.2) := fun h => out (mem_filter.mpr ⟨hz,h⟩)
    have empty : geAxis S M z.1 z.2 = ∅ := eq_empty_iff_forall_notMem.mpr (fun u hu =>
      no ((mem_filter.mp (mem_filter.mp hu).2).2.2.1.squarefree_of_dvd (dvd_mul_right ..)))
    simp [summand,empty,boxLattice]
  dsimp only
  rw [ClosedCusp.separated_boxLattice Q S M support]
  have natc (g e:ℕ) : (g:ℝ)*(e:ℝ)^2=((g*e^2:ℕ):ℝ) := by push_cast <;> rfl
  simp_rw [natc]
  change |∑ g∈Icc 1 M,∑ e∈Icc 1 M,summand g e| ≤ _
  rw [←sum_product' _ _ summand]
  have trim:=sum_subset (s₁:=Good) (s₂:=X) (f:=fun z=>summand z.1 z.2) (filter_subset ..) zero
  rw [←trim]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum loc).trans
  rw [←mul_sum,sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold deltaPairedFee
  apply sum_le_sum
  intro i _
  rw [←mul_sum]
  have ha : 1<aa i := by fin_cases i <;> norm_num [aa,entry,geA4]
  have hb : 1<bb i := by fin_cases i <;> norm_num [bb,entry,geB4]
  have cf : 0 ≤ coef i := by fin_cases i <;> dsimp [coef,deltaScales] <;> positivity
  have yy : 0<Y := exp_pos _
  exact mul_le_mul_of_nonneg_left (gePairDirichlet Good Tpr M (aa i) (bb i) (geShape W (entry i)) ha hb
    (posW (entry i)) prs cutoff) (by dsimp [C0];positivity)

#print axioms deltaLattice
end
end PrimeAlternative.SmoothSquares.Sharp32

namespace PrimeAlternative.SmoothSquares.Sharp32.GE
open LegendreP2.Skeleton LegendreP2.Proofs H28 G28 Q6 Real Finset LegendreP2.Interval
noncomputable section

def deltaPrice (inv : ℚ) : Fin 4→ℚ := ![9412/10000,20837/10000,inv,34861/10000]
def deltaPower (t b rad : ℚ) (i : Fin 4) :=
  t*b*((geP4 (entry i):ℚ)/4)+t*rad*(((geP4 (entry i):ℚ)/4)+((geQ4 (entry i):ℚ)/4))+qShift i
def deltaFee (g A root inv : ℚ) (i : Fin 4) := A*root*deltaPrice inv i*geSpatialQ g (entry i)
def deltaBudget (B D t b rad g A root inv : ℚ) :=
  t*D*∑ i:Fin 4, deltaFee g A root inv i*ceilingExp B D (deltaPower t b rad i)

theorem deltaScalar {t b rad g A root inv : ℚ} {L : ℝ} (gp : 0<g) (ap : 0 ≤ A) (qp : 0 ≤ root) (ip : 0 ≤ inv) :
    deltaPairedFee (geDataWeight g) (exp (((t:ℝ)*b)*L)) (exp (((t:ℝ)*rad)*L)) (exp L) A ((root:ℝ)^2) inv (exp (L/8))
        ≤  ∑ i:Fin 4, (deltaFee g A root inv i:ℝ)*exp ((deltaPower t b rad i:ℝ)*L) := by
  have ar := (Rat.cast_nonneg (K:=ℝ)).mpr ap
  have qr := (Rat.cast_nonneg (K:=ℝ)).mpr qp
  have ir := (Rat.cast_nonneg (K:=ℝ)).mpr ip
  unfold deltaPairedFee
  rw [Real.sqrt_sq qr]
  apply sum_le_sum
  intro i _
  have factor:=geSpatialBound g gp (entry i)
  have cc : 0 ≤ deltaScales inv (exp (L/8)) i := by fin_cases i <;> dsimp [deltaScales] <;> positivity
  apply (mul_le_mul_of_nonneg_left factor (show 0  ≤  _ by positivity)).trans_eq
  let extra : Fin 4→ℝ:=![0,0,0,1/8]
  have split : deltaScales inv (exp (L/8)) i=(deltaPrice inv i:ℝ)*exp (extra i*L) := by
    fin_cases i <;> norm_num [deltaScales,deltaPrice,extra] <;> ring_nf
  have power : (deltaPower t b rad i:ℝ)=((t:ℝ)*b)*firstPower i+
      ((t:ℝ)*rad)*(firstPower i+secondPower i)+gePhase (entry i)+extra i := by
    fin_cases i <;> norm_num [deltaPower,firstPower,secondPower,qShift,entry,geP4,geQ4,gePhase,extra] <;> ring
  have arith : exp (((t:ℝ)*b)*L)^firstPower i*
      exp (((t:ℝ)*rad)*L)^(firstPower i+secondPower i)*(exp L)^gePhase (entry i)*
      exp (extra i*L)=exp ((deltaPower t b rad i:ℝ)*L) := by
    rw [←Real.exp_mul,←Real.exp_mul,←Real.exp_mul,←exp_add,←exp_add,←exp_add,power]
    congr 1;ring
  rw [split,←arith]
  unfold deltaFee
  push_cast only [Rat.cast_mul]
  ring

theorem deltaPay {B D t b rad g A root inv price : ℚ} {L : ℝ} (tp : 0<t) (lp : 0<L)
    (bl : (B:ℝ)  ≤  L) (ld : L  ≤  (D:ℝ)) (zp : ∀ i,0  ≤  deltaFee g A root inv i)
    (cash : deltaBudget B D t b rad g A root inv  ≤  (1-8/25)*price) :
    2*∑ i : Fin 4, (deltaFee g A root inv i:ℝ)*exp ((deltaPower t b rad i:ℝ)*L)   ≤  
      (1-8/25:ℝ)*(2*exp (L/2))/((t:ℝ)*L)*price := by
  have tr := (Rat.cast_pos (K:=ℝ)).mpr tp
  have dp := lp.trans_le ld
  let Z:=fun i=>((deltaFee g A root inv i:ℚ):ℝ)
  have z (i) : 0  ≤  Z i := Rat.cast_nonneg.mpr (zp i)
  have eq (s : ℝ) : exp (s*L)=exp ((s-1/2)*L)*exp (L/2) := by rw [←exp_add];congr 1;ring
  let xx:=fun i=>exp (((deltaPower t b rad i:ℝ)-1/2)*L)
  have reduced : (t:ℝ)*L*(∑ i:Fin 4,Z i*xx i)   ≤   (1-8/25:ℝ)*price := by
    have s := sum_le_sum (s:=univ) (fun i _=>mul_le_mul_of_nonneg_left (ceiling (s:=deltaPower t b rad i) bl ld) (z i))
    have h0 : 0   ≤   ∑ i:Fin 4,Z i*xx i := sum_nonneg (fun i _=>mul_nonneg (z _) (exp_pos _).le)
    have mul := mul_le_mul (mul_le_mul_of_nonneg_left ld tr.le) s h0 (mul_nonneg tr.le dp.le)
    apply mul.trans
    have money := (Rat.cast_le (K:=ℝ)).mpr cash
    simpa only [deltaBudget,Z,Rat.cast_mul,Rat.cast_sum,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using money
  have scale := mul_le_mul_of_nonneg_right reduced (show 0  ≤  2*exp (L/2) by positivity)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (mul_pos tr lp)).mpr
  have sumEq : (∑ i : Fin 4, (deltaFee g A root inv i:ℝ)*exp ((deltaPower t b rad i:ℝ)*L)) =
      (∑ i : Fin 4,Z i*xx i)*exp (L/2) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    dsimp only [Z,xx]
    rw [eq]
    ring
  rw [sumEq]
  linarith only [scale]


#print axioms deltaScalar
#print axioms deltaPay
end
end PrimeAlternative.SmoothSquares.Sharp32.GE
namespace PrimeAlternative.SmoothSquares.Sharp32.GE
open Finset Real LegendreP2.Skeleton LegendreP2.Proofs H28 G28 Q6 K1Next.Wide
open private restrictedGram from PrimeAlternative.LcmPhysicalCore
open private weight_pos adaptHead from PrimeAlternative.MovingGeometry
noncomputable section

def check (r : BandRow) (b : OuterBlock) (rad cut D g root inv : ℚ) : Bool := decide
   ((8/25 ≤ r.delta ∧ r.delta ≤ 1/2) ∧ r.hi=some D ∧ 50 ≤ r.lo ∧ 0<r.tau ∧ 0<b.lo ∧ b.lo ≤ b.hi ∧
    0<cut ∧ cut ≤ rad ∧ cut ≤ b.lo ∧ 23 ≤ r.tau*r.lo*b.lo ∧ 0<g ∧ g ≤ r.tau*r.lo*cut ∧
    0 ≤ root ∧ b.hi/b.lo-1+(42/100)/(r.tau*r.lo*b.lo)^3 ≤ root^2 ∧ 0 ≤ inv ∧
    2*(r.tau*rad*D+3) ≤ 3*inv^2 ∧ (∀i,0 ≤ PrimeAlternative.SmoothSquares.Sharp32.GE.deltaFee g (oddAmplitude r b.lo) root inv i) ∧
    PrimeAlternative.SmoothSquares.Sharp32.GE.deltaBudget r.lo D r.tau b.hi rad g (oddAmplitude r b.lo) root inv ≤ (1-r.delta)*b.oscillation)

theorem physical (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (ha : r.Admissible)
    (degree : r.DegreeOK) (b : OuterBlock) (rad cut D g root inv : ℚ)
    (checked : check r b rad cut D g root inv=true) :
    OnRow r fun n=>(OuterKernel.square rad cut 1).paysOscillation r n b := by
  obtain ⟨delta,endEq,Blo,τ,alo,ab,cutp,cr,clo,qlo,gp,gb,rp,qrt,inv0,invSq,zero,money⟩:=of_decide_eq_true checked
  intro n hn hc
  let L := logX n
  let t := (r.tau:ℝ)
  let R := r.cut n rad
  let C := r.cut n cut
  let Q := blockPrimes r n b
  have lb : (r.lo:ℝ) ≤ L := hc.1
  have br : 50 ≤ (r.lo:ℝ) := by exact_mod_cast Blo
  have big : 50 ≤ L := br.trans lb
  have lp : 0<L := by linarith
  have tp : 0<t := Rat.cast_pos.mpr τ
  have ap : 0<(b.lo:ℝ) := Rat.cast_pos.mpr alo
  have cp : 0<(cut:ℝ) := Rat.cast_pos.mpr cutp
  have radial := cp.trans_le ((Rat.cast_le (K:=ℝ)).mpr cr)
  have root0 := (Rat.cast_nonneg (K:=ℝ)).mpr rp
  have cutEq (z : ℚ) : r.cut n z = exp ((t*z)*L) := by
    change exp _ ^ (z:ℝ) = _
    rw [rpow_def_of_pos (exp_pos _),log_exp]
    congr 1;dsimp [t,L];ring
  have ellEq (z : ℚ) : r.cut n z=exp ((t*L)*z) := by rw [cutEq];congr 1;ring
  have c1 : 1<C := by dsimp only [C];rw [cutEq];apply one_lt_exp_iff.mpr;positivity
  have rr : 1<R := by dsimp only [R];rw [cutEq];apply one_lt_exp_iff.mpr;positivity
  have cR : C ≤ R := by dsimp only [C,R];rw [ellEq,ellEq];exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr cr) (mul_pos tp lp).le)
  have grid : (g:ℝ) ≤ gram (gramSupport R C) := by
    apply le_trans _ (restrictedGram c1 cR)
    rw [show C=r.cut n cut from rfl,cutEq,log_exp]
    have v := (Rat.cast_le (K:=ℝ)).mpr gb
    push_cast at v
    dsimp [t]
    nlinarith only [v,mul_le_mul_of_nonneg_right lb (mul_nonneg tp.le cp.le)]
  have ssub : gramSupport R C ⊆ Icc 1 ⌊R⌋₊ := by
    intro d hd
    obtain ⟨rg,p,_,_⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨p,Nat.le_floor (Nat.lt_ceil.mp (mem_range.mp rg)).le⟩
  have ld : L ≤ (D:ℝ) := hc.2 D (by rw [endEq];simp)
  let Mlog:=t*(rad:ℝ)*(D:ℝ)+3
  have logcap : 1+log (2*R+2) ≤ Mlog := by
    have v := log_le_log (by positivity : 0<2*R+2) (show 2*R+2 ≤ 4*R by linarith)
    rw [log_mul (by norm_num) (by linarith : R≠0),show log R=(t*rad)*L by rw [show R=r.cut n rad from rfl,cutEq,log_exp]] at v
    have l4 : log (4:ℝ)<2 := by interval_cert 18 12
    dsimp [Mlog]
    linarith only [v,l4,mul_le_mul_of_nonneg_left ld (mul_nonneg tp.le radial.le)]
  have xp : exp L=(n:ℝ)^2 := exp_log (sq_pos_of_pos (by exact_mod_cast hn : 0<(n:ℝ)))
  have length : 2*(n:ℝ) ≤ 2*exp L := by
    rw [xp]
    have nt : (1:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith only [sq_nonneg ((n:ℝ)-1),nt]
  let Y:ℚ:=r.tau*r.lo*b.lo
  have yp:23 ≤ (Y:ℝ) := by exact_mod_cast qlo
  have lowq : (Y:ℝ) ≤ (t*L)*b.lo := by
    dsimp [Y,t]
    push_cast
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lb tp.le) ap.le
  have qmass : (∑ q∈Q,(q:ℝ)⁻¹) ≤ (root:ℝ)^2 := by
    have v := (Rat.cast_le (K:=ℝ)).mpr qrt
    push_cast at v
    have ord := (Rat.cast_le (K:=ℝ)).mpr ab
    have ll := log_le_sub_one_of_pos (div_pos (ap.trans_le ord) ap)
    apply le_trans _ ((add_le_add ll (le_refl ((42/100)/(Y:ℝ)^3))).trans (by simpa only [Y,Rat.cast_mul] using v))
    simpa only [Q,blockPrimes,ellEq] using PrimeBand.localReciprocal pe (t*L) b.lo b.hi (mul_pos tp lp) ap ord Y yp lowq
  have primes (q : ℕ) (hq : q∈Q) : q.Prime ∧ C ≤ (q:ℝ) ∧ (q:ℝ) ≤ exp ((t*b.hi)*L) := by
    obtain ⟨inQ,qL⟩ := mem_filter.mp hq
    obtain ⟨qt,pr⟩ := Nat.mem_primesBelow.mp inQ
    refine ⟨pr,?_,(Nat.lt_ceil.mp qt).le.trans_eq (cutEq _)⟩
    apply le_trans _ qL
    rw [show C=r.cut n cut from rfl,ellEq,ellEq]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr clo) (mul_pos tp lp).le)
  have qbig (q : ℕ) (hq : q∈Q) : (100:ℝ) ≤ q := by
    have lo := (mem_filter.mp hq).2
    rw [ellEq] at lo
    exact (show (100:ℝ)<exp 23 by interval_cert 28 16).le.trans ((exp_le_exp.mpr (yp.trans lowq)).trans lo)
  let A := (oddAmplitude r b.lo:ℝ)
  have az : 0 ≤ oddAmplitude r b.lo := sub_nonneg.mpr (min_le_left _ _)
  have ar : 0 ≤ A := Rat.cast_nonneg.mpr az
  have valid := (G21.band_geometry r n hn hc ha degree).1
  have wgt (q : ℕ) (hq : q∈Q) : (squareWeight r n 1 q)^2 ≤ A^2 := by
    have bnd := amplitude_le r n q ⟨b.lo,b.hi,0,0,0⟩ valid (primes q hq).1.pos alo.le (mem_filter.mp hq).2
    have nonn : 0 ≤ (r.kernel n).W-(r.kernel n).w q := sub_nonneg.mpr (min_le_left _ _)
    simpa only [squareWeight,Rat.cast_one,mul_one] using pow_le_pow_left₀ nonn bnd 2
  have npos : 0<(n:ℝ) := by exact_mod_cast hn
  have nlog : exp (L/2)=(n:ℝ) := by
    change exp (log ((n:ℝ)^2)/2)=n;rw [log_pow];norm_num;exact exp_log npos
  have nlarge : (200:ℝ) ≤ n := by
    have v:=(show (40000:ℝ)<exp 50 by interval_cert 23 15).trans_le (exp_le_exp.mpr big)
    rw [xp] at v
    by_contra! nn
    nlinarith only [mul_self_lt_mul_self (Nat.cast_nonneg n) nn,v]
  have iv : 0 ≤ (inv:ℝ) := Rat.cast_nonneg.mpr inv0
  have ds := (Rat.cast_le (K:=ℝ)).mpr invSq
  push_cast at ds
  have dx : 0 ≤ (D:ℝ) := lp.le.trans ld
  have mp : 0 ≤ Mlog := by dsimp [Mlog];positivity
  have dl : 8/25 ≤ (r.delta:ℝ) := by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr delta.1
  have dh : (r.delta:ℝ) ≤ 1/2 := by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr delta.2
  have raw:=PrimeAlternative.SmoothSquares.Sharp32.deltaLattice Q ⌊R⌋₊ n (exp ((t*b.hi)*L)) R C g L Mlog inv A ((root:ℝ)^2)
    dl dh (geDataWeight g) K1Ray.frozen_mean.cap (squareWeight r n 1) npos nlarge xp nlog iv ds
    (exp_pos _) rr (Rat.cast_pos.mpr gp) ar (sq_nonneg _) mp grid
    (K1Ray.frozen_mean.receipt R C rr) ssub logcap qbig wgt qmass primes
    (weight_pos g gp) (adaptHead g gp) (fun _ _ hj=>if_neg (Nat.not_lt.mpr hj))
  have scalarFee:=PrimeAlternative.SmoothSquares.Sharp32.GE.deltaScalar (t:=r.tau) (b:=b.hi) (rad:=rad) (L:=L) gp az rp inv0
  let v:ℚ:=(1-r.delta)*b.oscillation/(1-8/25)
  have scaled : (1-8/25:ℚ)*v=(1-r.delta)*b.oscillation := by dsimp [v];ring
  have moneyV : PrimeAlternative.SmoothSquares.Sharp32.GE.deltaBudget r.lo D r.tau b.hi rad g (oddAmplitude r b.lo) root inv ≤ (1-8/25)*v := scaled.symm ▸ money
  have payFee:=PrimeAlternative.SmoothSquares.Sharp32.GE.deltaPay (A:=oddAmplitude r b.lo) (b:=b.hi) (rad:=rad) (price:=v) τ lp lb ld zero moneyV
  change (∑q∈Q,(OuterKernel.square rad cut 1).remainderAt r n q) ≤ _
  rw [squareRemainder_eq_box]
  apply (le_abs_self _).trans
  rw [←xp]
  apply raw.trans
  apply le_trans _ (payFee.trans_eq _)
  · rw [show R=r.cut n rad from rfl,cutEq]
    exact mul_le_mul_of_nonneg_left scalarFee (by norm_num)
  · rw [nlog]
    change _=(1-(r.delta:ℝ))*(2*n)/((r.tau:ℝ)*L)*_
    dsimp [v];push_cast;ring

#print axioms physical
end
end PrimeAlternative.SmoothSquares.Sharp32.GE
