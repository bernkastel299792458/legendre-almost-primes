import PrimeAlternative.SmoothSquares.GEFees
import PrimeAlternative.SmoothSquares.GETransform
import PrimeAlternative.SmoothSquares.Flexible.Prime
import PrimeAlternative.SmoothSquares.GEScalar
import PrimeAlternative.MovingPhysical
import PrimeAlternative.LcmPhysicalCore
import PrimeAlternative.SmoothSquares.FinitePhysical
import PrimeAlternative.SmoothSquares.Direct

namespace PrimeAlternative.SmoothSquares.Flexible.Range
open Real
noncomputable section

theorem ratio_bounds {δ h : ℝ} (low : 19/100 ≤ δ) (high : δ ≤ 1/2) (hp : 0<h) :
    4 ≤ 4*((1-δ)*h)/(δ*h) ∧ 4*((1-δ)*h)/(δ*h) ≤ 324/19 := by
  have dp : 0<δ := by linarith
  have eq : 4*((1-δ)*h)/(δ*h) = 4*(1-δ)/δ := by field_simp
  rw [eq]
  exact ⟨(le_div_iff₀ dp).mpr (by linarith), (div_le_iff₀ dp).mpr (by linarith)⟩

theorem cusp_mono {a b : ℝ} (ap : 0<a) (ab : a≤b) : cusp a ≤ cusp b := by
  have p : a^(1/4:ℝ) ≤ b^(1/4:ℝ) := Real.rpow_le_rpow ap.le ab (by norm_num)
  have pp : 0<a^(1/4:ℝ) := Real.rpow_pos_of_pos ap _
  unfold cusp
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  exact sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)) _

theorem tariff {D inv L δ : ℝ} {n : ℕ} (low : 19/100 ≤ δ) (high : δ ≤ 1/2)
    (npos : 0<(n:ℝ)) (large : 200 ≤ (n:ℝ)) (xe : exp L=(n:ℝ)^2) (nlog : exp (L/2)=(n:ℝ))
    (iv : 0 ≤ inv) (ds : 2*D ≤ 3*inv^2) :
    let h:ℝ:=2*n
    ((2+log (4*((1-δ)*h)/(δ*h)))/π ≤ 77/50) ∧
    (sqrt (5/2)*((2+log (4*((1-δ)*h)/(δ*h)))/π) ≤ 487/200) ∧
    (sqrt (2*D/π)*(3/π) ≤ inv) ∧
    (sqrt (20/sqrt 2)*cusp (4*((1-δ)*h)/(δ*h))*((exp L+h)/(π*(δ*h)))^(1/4:ℝ) ≤ 108/25*exp (L/8)) := by
  let h:ℝ:=2*n
  have hp : 0<h := by dsimp [h];positivity
  have dp : 0<δ := by linarith
  let r:=4*((1-δ)*h)/(δ*h)
  obtain ⟨rlo,rhi⟩ := ratio_bounds low high hp
  change 4 ≤ r at rlo
  change r ≤ 324/19 at rhi
  have rp : 0<r := by linarith
  have baseRatio : 4*((1-19/100:ℝ)*h)/((19/100)*h)=324/19 := by field_simp;ring
  obtain ⟨f,m,i,s⟩ := tight_tariff npos large xe nlog iv ds
  change (2+log (4*((1-19/100:ℝ)*h)/((19/100)*h)))/π ≤ _ at f
  change sqrt (5/2)*((2+log (4*((1-19/100:ℝ)*h)/((19/100)*h)))/π) ≤ _ at m
  change sqrt (20/sqrt 2)*cusp (4*((1-19/100:ℝ)*h)/((19/100)*h))*((exp L+h)/(π*((19/100)*h)))^(1/4:ℝ) ≤ _ at s
  rw [baseRatio] at f m s
  have flat : (2+log r)/π ≤ (2+log (324/19:ℝ))/π :=
    div_le_div_of_nonneg_right (add_le_add (le_refl (2:ℝ)) (log_le_log rp rhi)) pi_pos.le
  have cap : (exp L+h)/(π*(δ*h)) ≤ (exp L+h)/(π*((19/100)*h)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right low hp.le) pi_pos.le)
  have cp : 0≤cusp r := ClosedCusp.coefficient_nonneg (by linarith)
  have cm := cusp_mono rp rhi
  refine ⟨flat.trans f,(mul_le_mul_of_nonneg_left flat (sqrt_nonneg _)).trans m,i,?_⟩
  exact (mul_le_mul (mul_le_mul_of_nonneg_left cm (sqrt_nonneg _))
    (Real.rpow_le_rpow (by positivity) cap (by norm_num : 0≤(1/4:ℝ)))
    (Real.rpow_nonneg (by positivity) _) (mul_nonneg (sqrt_nonneg _) (cp.trans cm))).trans s

#print axioms tariff
end
end PrimeAlternative.SmoothSquares.Flexible.Range
namespace PrimeAlternative.SmoothSquares.Flexible.Range
open LegendreP2.Skeleton LegendreP2.Proofs H28 G28 Real Finset Q6
noncomputable section
theorem local_fees {L D inv c δ : ℝ} (dl : 19/100 ≤ δ) (dh : δ ≤ 1/2) {n : ℕ} (np : 0<(n:ℝ)) (large : 200 ≤ (n:ℝ))
    (xe : exp L=(n:ℝ)^2) (nlog : exp (L/2)=(n:ℝ)) (iv : 0 ≤ inv) (ds : 2*D ≤ 3*inv^2)
    (cp : 0<c) (i : Fin 4) :
    let h:ℝ:=2*n
    let F:=geFees (exp L/c) (h/c) D ((1-δ)*h/c) (δ*h/c) i
    0 ≤ F ∧ F ≤ geScales inv (exp (L/8)) i*(exp L/c)^gePhase (entry i) := by
  let h:ℝ:=2*n
  have hp : 0<h := by dsimp [h];positivity
  have dp : 0<δ := by linarith
  have eq0 : 4*((1-δ)*h/c)/(δ*h/c)=4*((1-δ)*h)/(δ*h) := by field_simp
  have eq1 : (exp L/c+h/c)/(π*(δ*h/c))=(exp L+h)/(π*(δ*h)) := by field_simp <;> ring
  let r:=4*((1-δ)*h)/(δ*h)
  obtain ⟨rlo,rhi⟩:=ratio_bounds dl dh hp
  change 4 ≤ r at rlo
  change r ≤ 324/19 at rhi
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
  have a0 : sqrt (51/100:ℝ)*((2+log r)/π) ≤ 1101/1000 := by
    have logCap:=div_le_div_of_nonneg_right (add_le_add (le_refl (2:ℝ)) (log_le_log rp rhi)) pi_pos.le
    exact (mul_le_mul_of_nonneg_left logCap (sqrt_nonneg _)).trans
      (le_of_lt (show sqrt (51/100:ℝ)*((2+log (324/19:ℝ))/π) < 1101/1000 by interval_cert 24 16))
  have low : 0 ≤ ((exp L+h)/(π*(δ*h)))^(1/4:ℝ) := Real.rpow_nonneg (by positivity) _
  have a2 := mul_le_mul_of_nonneg_right ic (inv_nonneg.mpr (sqrt_nonneg (exp L/c)))
  change (0 ≤ geFees (exp L/c) (h/c) D ((1-δ)*h/c) (δ*h/c) i) ∧
    geFees (exp L/c) (h/c) D ((1-δ)*h/c) (δ*h/c) i ≤ geScales inv (exp (L/8)) i*(exp L/c)^gePhase (entry i)
  fin_cases i <;> dsimp [geFees,geScales,entry,gePhase]
  · rw [eq0,Real.rpow_zero,mul_one];exact ⟨mul_nonneg (sqrt_nonneg _) ff,a0⟩
  · rw [eq0,Real.rpow_zero,mul_one];exact ⟨mul_nonneg (sqrt_nonneg _) ff,mid⟩
  · rw [show (-1/2:ℝ)=-(1/2) by ring,p,div_eq_mul_inv]
    exact ⟨by positivity,a2⟩
  · rw [eq0,eq1,Real.rpow_zero,mul_one]
    exact ⟨mul_nonneg (mul_nonneg (sqrt_nonneg _) cu) low,high⟩

#print axioms local_fees
end
end PrimeAlternative.SmoothSquares.Flexible.Range

namespace PrimeAlternative.SmoothSquares.Flexible.Range
open LegendreP2.Skeleton LegendreP2.Proofs H28 G28 Q6 Real Finset
open private primeProductMul from PrimeAlternative.H28Source.FreqGETransform
noncomputable section
set_option maxHeartbeats 1600000 in
theorem ge_lattice (Q : Finset ℕ) (M n : ℕ) (T R C G L D inv α recip : ℝ)
    {δ : ℝ} (dl : 19/100 ≤ δ) (dh : δ ≤ 1/2) (W cap : ℕ→ℕ→ℝ) (a : ℕ→ℝ) (np : 0<(n:ℝ)) (nlarge : 200 ≤ (n:ℝ))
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
      2*pairedFee W T R (exp L) α recip inv (exp (L/8)) := by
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
  let coef:=geScales inv (exp (L/8))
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
    have f := PrimeAlternative.SmoothSquares.Flexible.Range.local_fees dl dh np nlarge xe nlog iv ds cp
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
  unfold pairedFee
  apply sum_le_sum
  intro i _
  rw [←mul_sum]
  have ha : 1<aa i := by fin_cases i <;> norm_num [aa,entry,geA4]
  have hb : 1<bb i := by fin_cases i <;> norm_num [bb,entry,geB4]
  have cf : 0 ≤ coef i := by fin_cases i <;> dsimp [coef,geScales] <;> positivity
  have yy : 0<Y := exp_pos _
  exact mul_le_mul_of_nonneg_left (gePairDirichlet Good Tpr M (aa i) (bb i) (geShape W (entry i)) ha hb
    (posW (entry i)) prs cutoff) (by dsimp [C0];positivity)

#print axioms ge_lattice
end
end PrimeAlternative.SmoothSquares.Flexible.Range
namespace PrimeAlternative.SmoothSquares.Flexible.Range.GE
open PrimeAlternative.SmoothSquares.GE
open Finset Real LegendreP2.Skeleton LegendreP2.Proofs H28 G28 Q6 K1Next.Wide
open private restrictedGram from PrimeAlternative.LcmPhysicalCore
open private weight_pos adaptHead from PrimeAlternative.MovingGeometry
noncomputable section

def check (r : BandRow) (b : OuterBlock) (rad cut D g root inv : ℚ) : Bool := decide
   ((19/100 ≤ r.delta ∧ r.delta ≤ 1/2) ∧ r.hi=some D ∧ 50 ≤ r.lo ∧ 0<r.tau ∧ 0<b.lo ∧ b.lo ≤ b.hi ∧
    0<cut ∧ cut ≤ rad ∧ cut ≤ b.lo ∧ 23 ≤ r.tau*r.lo*b.lo ∧ 0<g ∧ g ≤ r.tau*r.lo*cut ∧
    0 ≤ root ∧ b.hi/b.lo-1+(42/100)/(r.tau*r.lo*b.lo)^3 ≤ root^2 ∧ 0 ≤ inv ∧
    2*(r.tau*rad*D+3) ≤ 3*inv^2 ∧ (∀i,0 ≤ PrimeAlternative.SmoothSquares.GE.fee g (oddAmplitude r b.lo) root inv i) ∧
    PrimeAlternative.SmoothSquares.GE.budget r.lo D r.tau b.hi rad g (oddAmplitude r b.lo) root inv ≤ (1-r.delta)*b.oscillation)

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
  have dl : 19/100 ≤ (r.delta:ℝ) := by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr delta.1
  have dh : (r.delta:ℝ) ≤ 1/2 := by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr delta.2
  have raw:=PrimeAlternative.SmoothSquares.Flexible.Range.ge_lattice Q ⌊R⌋₊ n (exp ((t*b.hi)*L)) R C g L Mlog inv A ((root:ℝ)^2)
    dl dh (geDataWeight g) K1Ray.frozen_mean.cap (squareWeight r n 1) npos nlarge xp nlog iv ds
    (exp_pos _) rr (Rat.cast_pos.mpr gp) ar (sq_nonneg _) mp grid
    (K1Ray.frozen_mean.receipt R C rr) ssub logcap qbig wgt qmass primes
    (weight_pos g gp) (adaptHead g gp) (fun _ _ hj=>if_neg (Nat.not_lt.mpr hj))
  have scalarFee:=PrimeAlternative.SmoothSquares.GE.scalar (t:=r.tau) (b:=b.hi) (rad:=rad) (L:=L) gp az rp inv0
  let v:ℚ:=(1-r.delta)*b.oscillation/(1-19/100)
  have scaled : (1-19/100:ℚ)*v=(1-r.delta)*b.oscillation := by dsimp [v];ring
  have moneyV : PrimeAlternative.SmoothSquares.GE.budget r.lo D r.tau b.hi rad g (oddAmplitude r b.lo) root inv ≤ (1-19/100)*v := scaled.symm ▸ money
  have payFee:=PrimeAlternative.SmoothSquares.GE.pay (A:=oddAmplitude r b.lo) (b:=b.hi) (rad:=rad) (price:=v) τ lp lb ld zero moneyV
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
end PrimeAlternative.SmoothSquares.Flexible.Range.GE
namespace PrimeAlternative.SmoothSquares.Flexible.Range.Swap
open LegendreP2.Skeleton LegendreP2.Proofs H28 G28 Q6 Real Finset MovingLcm S8SmoothMoments LegendreP2.Interval
open private restrictedGram log_cap from PrimeAlternative.LcmPhysicalCore
noncomputable section
def finiteCheck (p : Profile) (depth : ℕ) (r : BandRow) (b : OuterBlock) (rad cut B D g root inv : ℚ) : Bool :=
  let t:=r.tau
  let ρ:=lcmDensityQ b.lo b.hi (t*B*b.lo)
  let A:=oddAmplitude r b.lo
  verified p g (t*D*rad+1) (2*t*D*rad) && decide
    ((19/100 ≤ r.delta ∧ r.delta ≤ 1/2) ∧ t*D*(b.hi-b.lo)<69/100*depth ∧ 50 ≤ B ∧ B ≤ D ∧ 0<t ∧ 0<b.lo ∧ b.lo ≤ b.hi ∧
     0<cut ∧ cut ≤ rad ∧ t*b.hi ≤ 1/2 ∧ 2*t*rad ≤ 1/2 ∧ 23 ≤ t*B*b.lo-7/10 ∧
     0<g ∧ g ≤ t*B*cut ∧ 0 ≤ root ∧ 0 ≤ ρ ∧ ρ ≤ root^2 ∧ 0 ≤ inv ∧ 2*D ≤ 3*inv^2 ∧
     (∀i,0 ≤ finiteUnit p depth A root ρ inv i) ∧
     finiteBudget p depth B D t b.hi rad A root ρ inv ≤ (1-r.delta)*b.oscillation)


theorem finite_physical (p : Profile) (depth : ℕ) (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (ha : r.Admissible)
    (degree : r.DegreeOK) (b : OuterBlock) (rad cut B D g root inv : ℚ)
    (checked : finiteCheck p depth r b rad cut B D g root inv=true) :
    ∀ n,1 ≤ n → r.Contains (logX n) → (B:ℝ) ≤ logX n → logX n ≤ (D:ℝ) → (OuterKernel.square rad cut 1).paysOscillation r n b := by
  let t:=r.tau
  let ρ:=lcmDensityQ b.lo b.hi (t*B*b.lo)
  have ck := Bool.and_eq_true_iff.mp checked
  have profile : verified p g (t*D*rad+1) (2*t*D*rad)=true := ck.1
  obtain ⟨delta,width,Blo,BD,τ,alo,ab,cutp,cr,bup,radup,tier,gp,gb,rp,r0,qrt,iv0,ivs,zero,money⟩ := of_decide_eq_true ck.2
  intro n hn hc lb ld

  let L:=logX n
  let R:=r.cut n rad
  let C:=r.cut n cut
  let S:=gramSupport R C
  let Q:=blockPrimes r n b
  let T:=exp (((t:ℝ)*b.hi)*L)
  let U:=exp ((2*(t:ℝ)*rad)*L)
  let e:=(t:ℝ)*L
  have br : 50 ≤ (B:ℝ) := by exact_mod_cast Blo
  have bp : 0<(B:ℝ) := by linarith
  have big := br.trans lb
  have lp := bp.trans_le lb
  have tp := (Rat.cast_pos (K:=ℝ)).mpr τ
  have ap := (Rat.cast_pos (K:=ℝ)).mpr alo
  have cp := (Rat.cast_pos (K:=ℝ)).mpr cutp
  have radial := cp.trans_le ((Rat.cast_le (K:=ℝ)).mpr cr)
  have dz : 0<(D:ℝ) := lp.trans_le ld
  have ep : 0 < e := mul_pos tp lp
  have cutEq (q : ℚ) : r.cut n q=exp (((t:ℝ)*q)*L) := by
    change exp _^(q:ℝ)=_
    rw [rpow_def_of_pos (exp_pos _),log_exp];congr 1;dsimp [t,L];ring
  have ellEq (q : ℚ) : r.cut n q=exp (e*q) := by rw [cutEq];dsimp [e];congr 1;ring
  have c1 : 1 < C := by dsimp only [C];rw [cutEq];apply one_lt_exp_iff.mpr;positivity
  have rr : 1 < R := by dsimp only [R];rw [cutEq];apply one_lt_exp_iff.mpr;positivity
  have cR : C ≤ R := by dsimp only [C,R];rw [ellEq,ellEq];exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr cr) ep.le)
  have gramLo : (g:ℝ) ≤ gram S := by
    apply le_trans _ (restrictedGram c1 cR)
    rw [show C=r.cut n cut from rfl,cutEq,log_exp]
    have v := (Rat.cast_le (K:=ℝ)).mpr gb
    push_cast at v
    nlinarith only [v,mul_le_mul_of_nonneg_right lb (mul_nonneg tp.le cp.le)]
  have radExp : R^2=U := by dsimp [R,U];rw [cutEq,←exp_nat_mul];congr 1;push_cast;ring
  have xe : exp L=(n:ℝ)^2 := exp_log (sq_pos_of_pos (by exact_mod_cast hn : 0<(n:ℝ)))
  have nlarge : (200:ℝ) ≤ n := by
    have v:=(show (40000:ℝ) < exp 50 by interval_cert 30 16).trans_le (exp_le_exp.mpr big)
    rw [xe] at v
    by_contra! nn
    nlinarith only [mul_self_lt_mul_self (Nat.cast_nonneg n) nn,v]
  have length : 2*(n:ℝ) ≤ exp L/100 := by rw [xe];nlinarith only [mul_le_mul_of_nonneg_right nlarge (Nat.cast_nonneg n)]
  have up (q : ℕ) (hq : q∈Q) : q.Prime ∧ exp (e*b.lo) ≤ q ∧ (q:ℝ) < exp (e*b.hi) := by
    obtain ⟨qset,qL⟩ := mem_filter.mp hq
    obtain ⟨qt,pq⟩ := Nat.mem_primesBelow.mp qset
    exact ⟨pq,(ellEq _).symm.le.trans qL,(Nat.lt_ceil.mp qt).trans_eq (ellEq _)⟩
  have Tcut : exp (e*b.hi)=T := (ellEq _).symm.trans (cutEq _)
  have qa (q : ℕ) (hq : q∈Q) : 0 < q ∧ (q:ℝ) ≤ T := ⟨(up q hq).1.pos,(up q hq).2.2.le.trans Tcut.le⟩
  have qa0 : ((t*B*b.lo:ℚ):ℝ) ≤ e*b.lo := by
    push_cast;exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lb tp.le) ap.le
  have qm (i : ℕ) (hi : i∈Q.image (oddBin T)) : ((boxFiber Q (oddBin T) i).card:ℝ) ≤ ρ*oddBoxTop T i := by
    rw [←Tcut] at hi ⊢
    exact lcmPrimeCount pe Q e b.lo b.hi (t*B*b.lo) ρ ep alo ab tier qa0 le_rfl up i hi
  have size (m : ℕ) (hm : m∈S) : (m:ℝ) < R := Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hm).1)
  have ma (m : ℕ) (hm : m∈lcmSupport S) : 0 < m ∧ (m:ℝ) ≤ U := by
    rw [←radExp];exact lcmExtent S R (G12.support_divClosed rr) size m hm
  let A:=(oddAmplitude r b.lo:ℝ)
  have az : 0 ≤ oddAmplitude r b.lo := sub_nonneg.mpr (min_le_left _ _)
  have ar : 0 ≤ A := Rat.cast_nonneg.mpr az
  have wgt (q : ℕ) (hq : q∈Q) : |squareWeight r n 1 q| ≤ A := by
    have valid := (G21.band_geometry r n hn hc ha degree).1
    have bnd:=amplitude_le r n q ⟨b.lo,b.hi,0,0,0⟩ valid (qa q hq).1 alo.le (mem_filter.mp hq).2
    have nn : 0 ≤ (r.kernel n).W-(r.kernel n).w q := sub_nonneg.mpr (min_le_left _ _)
    simpa only [squareWeight,Rat.cast_one,mul_one,abs_of_nonneg nn] using bnd
  have dpos : 0 < D := (Rat.cast_pos (K:=ℝ)).mp dz
  have maxR : R^2 ≤ exp (1*((2*t*D*rad:ℚ):ℝ)) := by
    rw [radExp];dsimp only [U];push_cast
    apply exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right ld (show 0 ≤ 2*(t:ℝ)*rad by positivity)]
  have logR : log R+1 ≤ 1*((t*D*rad+1:ℚ):ℝ) := by
    rw [show R=r.cut n rad from rfl,cutEq,log_exp];push_cast
    nlinarith only [mul_le_mul_of_nonneg_right ld (mul_nonneg tp.le radial.le)]
  have bq : 0 < B := (Rat.cast_pos (K:=ℝ)).mp bp
  have radq : 0 < rad := cutp.trans_le cr
  have energies (j : ℕ) (hj : j∈(lcmSupport S).image (oddBin U)) :
      (∑ m∈boxFiber (lcmSupport S) (oddBin U) j,|lcmCoeff S (selbergCoeff S) m|^2) ≤ 
        ((p.bin j).2:ℝ)^2*oddBoxTop U j := by
    have box (m : ℕ) (hm : m∈boxFiber (lcmSupport S) (oddBin U) j) :
        m∈lcmSupport S ∧ R^2/2^j/2<(m:ℝ) ∧ (m:ℝ) ≤ R^2/2^j := by
      rw [radExp]
      exact ⟨(mem_filter.mp hm).1,geFiberBounds _ _ _ ma m hm⟩
    have en := MovingLcm.energy p R C rr 1 le_rfl g (t*D*rad+1) (2*t*D*rad) gp (by positivity) (by positivity)
      gramLo logR maxR profile j _ box
    rw [radExp] at en
    simpa only [one_pow,one_mul,sq_abs] using en
  have ρ0 : 0 ≤ (ρ:ℝ) := Rat.cast_nonneg.mpr r0
  have uu : sqrt (ρ:ℝ) ≤ root := Real.sqrt_le_iff.mpr ⟨Rat.cast_nonneg.mpr rp,by exact_mod_cast qrt⟩
  have upB := (Rat.cast_le (K:=ℝ)).mpr bup
  have upR := (Rat.cast_le (K:=ℝ)).mpr radup
  push_cast at upB upR
  have bhp := ap.trans_le ((Rat.cast_le (K:=ℝ)).mpr ab)
  have leftlog := log_cap big upB (mul_nonneg tp.le bhp.le)
  have rightlog := log_cap big upR (by positivity)
  have npos : 0<(n:ℝ) := by exact_mod_cast hn
  have dl : 19/100 ≤ (r.delta:ℝ) := by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr delta.1
  have dh : (r.delta:ℝ) ≤ 1/2 := by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr delta.2
  have dp : 0<(r.delta:ℝ) := by linarith
  have raw:=lattice Q (lcmSupport S) (squareWeight r n 1) (lcmCoeff S (selbergCoeff S)) true
    (x:=exp L) (len:=2*(n:ℝ)) (c:=1) (δ:=(r.delta:ℝ)) (θ:=0) (L:=(D:ℝ)) (A:=A) (ρ:=(ρ:ℝ))
    (fun j=>((p.bin j).2:ℝ)) (exp_pos _) (exp_pos _) (exp_pos _) (by positivity) one_pos
    dp dh dz.le ar ρ0 qa ma (leftlog.trans ld) (rightlog.trans ld) qm wgt
    (fun j hj=>⟨Rat.cast_nonneg.mpr (bin0 p profile j),energies j hj⟩)
  simp only [div_one] at raw
  have nlog : exp (L/2)=(n:ℝ) := by
    change exp (log ((n:ℝ)^2)/2)=n;rw [log_pow];norm_num;exact exp_log npos
  have intInv : 0 ≤ (inv:ℝ) := Rat.cast_nonneg.mpr iv0
  have dsq := (Rat.cast_le (K:=ℝ)).mpr ivs
  push_cast at dsq
  obtain ⟨flat,mid,inverse,hi⟩:=PrimeAlternative.SmoothSquares.Flexible.Range.tariff dl dh npos nlarge xe nlog intInv dsq
  have depthOK : Q.image (oddBin T) ⊆ range depth := by
    rw [←Tcut]
    apply window_depth Q _ _ _ depth _ up
    have w:=(Rat.cast_lt (K:=ℝ)).mpr width
    push_cast at w
    have order := (Rat.cast_le (K:=ℝ)).mpr ab
    dsimp only [e]
    apply lt_of_le_of_lt _ w
    nlinarith only [mul_le_mul_of_nonneg_right ld (mul_nonneg tp.le (sub_nonneg.mpr order))]
  have est:=finite_estimate p (Q.image (oddBin T)) ((lcmSupport S).image (oddBin U)) depth depthOK
    (T:=T) (R:=U) (X:=exp L) (len:=2*(n:ℝ)) (δ:=(r.delta:ℝ)) (A:=A) (ρ:=(ρ:ℝ)) (root:=(root:ℝ))
    (qrad:=(t:ℝ)*b.hi) (mrad:=2*(t:ℝ)*rad) (logcap:=(D:ℝ)) (f:=77/50) (m:=487/200) (inv:=(inv:ℝ)) (high:=108/25)
    lp rfl rfl rfl (by positivity) dp ar ρ0 uu
    (bin0 p profile) (of_decide_eq_true profile).1 flat mid inverse intInv
    (by norm_num) (by norm_num) (by norm_num) hi
  let v:ℚ:=(1-r.delta)*b.oscillation/(1-19/100)
  have scaled : (1-19/100:ℚ)*v=(1-r.delta)*b.oscillation := by dsimp [v];ring
  have moneyV : _ ≤ (1-19/100)*v := scaled.symm ▸ money
  have bill := finite_pay p depth (A:=oddAmplitude r b.lo) (root:=root) (ρ:=ρ) (inv:=inv) (rad:=rad) (b:=b.hi) (price:=v) τ lp lb ld zero moneyV
  have eqs (i : Fin 4) : (finiteUnit p depth (oddAmplitude r b.lo) root ρ inv i:ℝ)=
      A*tag root ρ (77/50) (487/200) inv (108/25) i*(finiteFactor p depth (entry i):ℝ) := by
    fin_cases i <;> norm_num [finiteUnit,qTag,A,tag]
  have exps (i : Fin 4) : (qPower r.tau b.hi rad i:ℝ)=
      (t:ℝ)*b.hi*((geQ4 (entry i):ℝ)/4)+(2*(t:ℝ)*rad)*((geP4 (entry i):ℝ)/4)+shift i := by
    fin_cases i <;> norm_num [qPower,qShift,shift,t]
  simp only [eqs,exps] at bill
  change (∑ q∈Q,(OuterKernel.square rad cut 1).remainderAt r n q) ≤ _
  rw [squareRemainder_eq_box]
  apply (le_abs_self _).trans
  rw [←xe]
  apply raw.trans ((mul_le_mul_of_nonneg_left est (by norm_num)).trans (bill.trans_eq _))
  rw [nlog]
  change _=(1-(r.delta:ℝ))*(2*n)/((t:ℝ)*L)*_
  dsimp [v];push_cast;ring

#print axioms finite_physical
end
end PrimeAlternative.SmoothSquares.Flexible.Range.Swap
namespace PrimeAlternative.SmoothSquares.Flexible.Range.Direct
open PrimeAlternative.SmoothSquares.Direct
open LegendreP2.Skeleton LegendreP2.Proofs H28 G28 Q6 Real Finset MovingLcm S8SmoothMoments LegendreP2.Interval
open private restrictedGram log_cap from PrimeAlternative.LcmPhysicalCore
noncomputable section
def finiteCheck (p : Profile) (depth : ℕ) (r : BandRow) (b : OuterBlock) (rad cut B D g root inv : ℚ) : Bool :=
  let t:=r.tau
  let ρ:=lcmDensityQ b.lo b.hi (t*B*b.lo)
  let A:=oddAmplitude r b.lo
  verified p g (t*D*rad+1) (2*t*D*rad) && decide
    ((19/100 ≤ r.delta ∧ r.delta ≤ 1/2) ∧ t*D*(b.hi-b.lo)<69/100*depth ∧ 50 ≤ B ∧ B ≤ D ∧ 0<t ∧ 0<b.lo ∧ b.lo ≤ b.hi ∧
     0<cut ∧ cut ≤ rad ∧ t*b.hi ≤ 1/2 ∧ 2*t*rad ≤ 1/2 ∧ 23 ≤ t*B*b.lo-7/10 ∧
     0<g ∧ g ≤ t*B*cut ∧ 0 ≤ root ∧ 0 ≤ ρ ∧ ρ ≤ root^2 ∧ 0 ≤ inv ∧ 2*D ≤ 3*inv^2 ∧
     (∀i,0 ≤ PrimeAlternative.SmoothSquares.Direct.finiteUnit p depth A root ρ inv i) ∧
     PrimeAlternative.SmoothSquares.Direct.finiteBudget p depth B D t b.hi rad A root ρ inv ≤ (1-r.delta)*b.oscillation)




theorem finite_physical (p : Profile) (depth : ℕ) (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (ha : r.Admissible)
    (degree : r.DegreeOK) (b : OuterBlock) (rad cut B D g root inv : ℚ)
    (checked : finiteCheck p depth r b rad cut B D g root inv=true) :
    ∀ n,1 ≤ n → r.Contains (logX n) → (B:ℝ) ≤ logX n → logX n ≤ (D:ℝ) → (OuterKernel.square rad cut 1).paysOscillation r n b := by
  let t:=r.tau
  let ρ:=lcmDensityQ b.lo b.hi (t*B*b.lo)
  have ck := Bool.and_eq_true_iff.mp checked
  have profile : verified p g (t*D*rad+1) (2*t*D*rad)=true := ck.1
  obtain ⟨delta,width,Blo,BD,τ,alo,ab,cutp,cr,bup,radup,tier,gp,gb,rp,r0,qrt,iv0,ivs,zero,money⟩ := of_decide_eq_true ck.2
  intro n hn hc lb ld

  let L:=logX n
  let R:=r.cut n rad
  let C:=r.cut n cut
  let S:=gramSupport R C
  let Q:=blockPrimes r n b
  let T:=exp (((t:ℝ)*b.hi)*L)
  let U:=exp ((2*(t:ℝ)*rad)*L)
  let e:=(t:ℝ)*L
  have br : 50 ≤ (B:ℝ) := by exact_mod_cast Blo
  have bp : 0<(B:ℝ) := by linarith
  have big := br.trans lb
  have lp := bp.trans_le lb
  have tp := (Rat.cast_pos (K:=ℝ)).mpr τ
  have ap := (Rat.cast_pos (K:=ℝ)).mpr alo
  have cp := (Rat.cast_pos (K:=ℝ)).mpr cutp
  have radial := cp.trans_le ((Rat.cast_le (K:=ℝ)).mpr cr)
  have dz : 0<(D:ℝ) := lp.trans_le ld
  have ep : 0 < e := mul_pos tp lp
  have cutEq (q : ℚ) : r.cut n q=exp (((t:ℝ)*q)*L) := by
    change exp _^(q:ℝ)=_
    rw [rpow_def_of_pos (exp_pos _),log_exp];congr 1;dsimp [t,L];ring
  have ellEq (q : ℚ) : r.cut n q=exp (e*q) := by rw [cutEq];dsimp [e];congr 1;ring
  have c1 : 1 < C := by dsimp only [C];rw [cutEq];apply one_lt_exp_iff.mpr;positivity
  have rr : 1 < R := by dsimp only [R];rw [cutEq];apply one_lt_exp_iff.mpr;positivity
  have cR : C ≤ R := by dsimp only [C,R];rw [ellEq,ellEq];exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr cr) ep.le)
  have gramLo : (g:ℝ) ≤ gram S := by
    apply le_trans _ (restrictedGram c1 cR)
    rw [show C=r.cut n cut from rfl,cutEq,log_exp]
    have v := (Rat.cast_le (K:=ℝ)).mpr gb
    push_cast at v
    nlinarith only [v,mul_le_mul_of_nonneg_right lb (mul_nonneg tp.le cp.le)]
  have radExp : R^2=U := by dsimp [R,U];rw [cutEq,←exp_nat_mul];congr 1;push_cast;ring
  have xe : exp L=(n:ℝ)^2 := exp_log (sq_pos_of_pos (by exact_mod_cast hn : 0<(n:ℝ)))
  have nlarge : (200:ℝ) ≤ n := by
    have v:=(show (40000:ℝ) < exp 50 by interval_cert 30 16).trans_le (exp_le_exp.mpr big)
    rw [xe] at v
    by_contra! nn
    nlinarith only [mul_self_lt_mul_self (Nat.cast_nonneg n) nn,v]
  have length : 2*(n:ℝ) ≤ exp L/100 := by rw [xe];nlinarith only [mul_le_mul_of_nonneg_right nlarge (Nat.cast_nonneg n)]
  have up (q : ℕ) (hq : q∈Q) : q.Prime ∧ exp (e*b.lo) ≤ q ∧ (q:ℝ) < exp (e*b.hi) := by
    obtain ⟨qset,qL⟩ := mem_filter.mp hq
    obtain ⟨qt,pq⟩ := Nat.mem_primesBelow.mp qset
    exact ⟨pq,(ellEq _).symm.le.trans qL,(Nat.lt_ceil.mp qt).trans_eq (ellEq _)⟩
  have Tcut : exp (e*b.hi)=T := (ellEq _).symm.trans (cutEq _)
  have qa (q : ℕ) (hq : q∈Q) : 0 < q ∧ (q:ℝ) ≤ T := ⟨(up q hq).1.pos,(up q hq).2.2.le.trans Tcut.le⟩
  have qa0 : ((t*B*b.lo:ℚ):ℝ) ≤ e*b.lo := by
    push_cast;exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lb tp.le) ap.le
  have qm (i : ℕ) (hi : i∈Q.image (oddBin T)) : ((boxFiber Q (oddBin T) i).card:ℝ) ≤ ρ*oddBoxTop T i := by
    rw [←Tcut] at hi ⊢
    exact lcmPrimeCount pe Q e b.lo b.hi (t*B*b.lo) ρ ep alo ab tier qa0 le_rfl up i hi
  have size (m : ℕ) (hm : m∈S) : (m:ℝ) < R := Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hm).1)
  have ma (m : ℕ) (hm : m∈lcmSupport S) : 0 < m ∧ (m:ℝ) ≤ U := by
    rw [←radExp];exact lcmExtent S R (G12.support_divClosed rr) size m hm
  let A:=(oddAmplitude r b.lo:ℝ)
  have az : 0 ≤ oddAmplitude r b.lo := sub_nonneg.mpr (min_le_left _ _)
  have ar : 0 ≤ A := Rat.cast_nonneg.mpr az
  have wgt (q : ℕ) (hq : q∈Q) : |squareWeight r n 1 q| ≤ A := by
    have valid := (G21.band_geometry r n hn hc ha degree).1
    have bnd:=amplitude_le r n q ⟨b.lo,b.hi,0,0,0⟩ valid (qa q hq).1 alo.le (mem_filter.mp hq).2
    have nn : 0 ≤ (r.kernel n).W-(r.kernel n).w q := sub_nonneg.mpr (min_le_left _ _)
    simpa only [squareWeight,Rat.cast_one,mul_one,abs_of_nonneg nn] using bnd
  have dpos : 0 < D := (Rat.cast_pos (K:=ℝ)).mp dz
  have maxR : R^2 ≤ exp (1*((2*t*D*rad:ℚ):ℝ)) := by
    rw [radExp];dsimp only [U];push_cast
    apply exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right ld (show 0 ≤ 2*(t:ℝ)*rad by positivity)]
  have logR : log R+1 ≤ 1*((t*D*rad+1:ℚ):ℝ) := by
    rw [show R=r.cut n rad from rfl,cutEq,log_exp];push_cast
    nlinarith only [mul_le_mul_of_nonneg_right ld (mul_nonneg tp.le radial.le)]
  have bq : 0 < B := (Rat.cast_pos (K:=ℝ)).mp bp
  have radq : 0 < rad := cutp.trans_le cr
  have energies (j : ℕ) (hj : j∈(lcmSupport S).image (oddBin U)) :
      (∑ m∈boxFiber (lcmSupport S) (oddBin U) j,|lcmCoeff S (selbergCoeff S) m|^2) ≤ 
        ((p.bin j).2:ℝ)^2*oddBoxTop U j := by
    have box (m : ℕ) (hm : m∈boxFiber (lcmSupport S) (oddBin U) j) :
        m∈lcmSupport S ∧ R^2/2^j/2<(m:ℝ) ∧ (m:ℝ) ≤ R^2/2^j := by
      rw [radExp]
      exact ⟨(mem_filter.mp hm).1,geFiberBounds _ _ _ ma m hm⟩
    have en := MovingLcm.energy p R C rr 1 le_rfl g (t*D*rad+1) (2*t*D*rad) gp (by positivity) (by positivity)
      gramLo logR maxR profile j _ box
    rw [radExp] at en
    simpa only [one_pow,one_mul,sq_abs] using en
  have ρ0 : 0 ≤ (ρ:ℝ) := Rat.cast_nonneg.mpr r0
  have uu : sqrt (ρ:ℝ) ≤ root := Real.sqrt_le_iff.mpr ⟨Rat.cast_nonneg.mpr rp,by exact_mod_cast qrt⟩
  have upB := (Rat.cast_le (K:=ℝ)).mpr bup
  have upR := (Rat.cast_le (K:=ℝ)).mpr radup
  push_cast at upB upR
  have bhp := ap.trans_le ((Rat.cast_le (K:=ℝ)).mpr ab)
  have leftlog := log_cap big upB (mul_nonneg tp.le bhp.le)
  have rightlog := log_cap big upR (by positivity)
  have npos : 0<(n:ℝ) := by exact_mod_cast hn
  have dl : 19/100 ≤ (r.delta:ℝ) := by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr delta.1
  have dh : (r.delta:ℝ) ≤ 1/2 := by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr delta.2
  have dp : 0<(r.delta:ℝ) := by linarith
  have raw:=lattice Q (lcmSupport S) (squareWeight r n 1) (lcmCoeff S (selbergCoeff S)) false
    (x:=exp L) (len:=2*(n:ℝ)) (c:=1) (δ:=(r.delta:ℝ)) (θ:=0) (L:=(D:ℝ)) (A:=A) (ρ:=(ρ:ℝ))
    (fun j=>((p.bin j).2:ℝ)) (exp_pos _) (exp_pos _) (exp_pos _) (by positivity) one_pos
    dp dh dz.le ar ρ0 qa ma (leftlog.trans ld) (rightlog.trans ld) qm wgt
    (fun j hj=>⟨Rat.cast_nonneg.mpr (bin0 p profile j),energies j hj⟩)
  simp only [div_one] at raw
  have nlog : exp (L/2)=(n:ℝ) := by
    change exp (log ((n:ℝ)^2)/2)=n;rw [log_pow];norm_num;exact exp_log npos
  have intInv : 0 ≤ (inv:ℝ) := Rat.cast_nonneg.mpr iv0
  have dsq := (Rat.cast_le (K:=ℝ)).mpr ivs
  push_cast at dsq
  obtain ⟨flat,mid,inverse,hi⟩:=PrimeAlternative.SmoothSquares.Flexible.Range.tariff dl dh npos nlarge xe nlog intInv dsq
  have depthOK : Q.image (oddBin T) ⊆ range depth := by
    rw [←Tcut]
    apply window_depth Q _ _ _ depth _ up
    have w:=(Rat.cast_lt (K:=ℝ)).mpr width
    push_cast at w
    have order := (Rat.cast_le (K:=ℝ)).mpr ab
    dsimp only [e]
    apply lt_of_le_of_lt _ w
    nlinarith only [mul_le_mul_of_nonneg_right ld (mul_nonneg tp.le (sub_nonneg.mpr order))]
  have est:=PrimeAlternative.SmoothSquares.Direct.finite_estimate p (Q.image (oddBin T)) ((lcmSupport S).image (oddBin U)) depth depthOK
    (T:=T) (R:=U) (X:=exp L) (len:=2*(n:ℝ)) (δ:=(r.delta:ℝ)) (A:=A) (ρ:=(ρ:ℝ)) (root:=(root:ℝ))
    (qrad:=(t:ℝ)*b.hi) (mrad:=2*(t:ℝ)*rad) (logcap:=(D:ℝ)) (f:=77/50) (m:=487/200) (inv:=(inv:ℝ)) (high:=108/25)
    lp rfl rfl rfl (by positivity) dp ar ρ0 uu
    (bin0 p profile) (of_decide_eq_true profile).1 flat mid inverse intInv
    (by norm_num) (by norm_num) (by norm_num) hi
  let v:ℚ:=(1-r.delta)*b.oscillation/(1-19/100)
  have scaled : (1-19/100:ℚ)*v=(1-r.delta)*b.oscillation := by dsimp [v];ring
  have moneyV : _ ≤ (1-19/100)*v := scaled.symm ▸ money
  have bill := PrimeAlternative.SmoothSquares.Direct.finite_pay p depth (A:=oddAmplitude r b.lo) (root:=root) (ρ:=ρ) (inv:=inv) (rad:=rad) (b:=b.hi) (price:=v) τ lp lb ld zero moneyV
  have eqs (i : Fin 4) : (PrimeAlternative.SmoothSquares.Direct.finiteUnit p depth (oddAmplitude r b.lo) root ρ inv i:ℝ)=
      A*tag root root (77/50) (487/200) inv (108/25) i*(PrimeAlternative.SmoothSquares.Direct.finiteFactor p depth (entry i):ℝ) := by
    fin_cases i <;> norm_num [PrimeAlternative.SmoothSquares.Direct.finiteUnit,qTag,A,tag]
  have exps (i : Fin 4) : (PrimeAlternative.SmoothSquares.Direct.qPower r.tau b.hi rad i:ℝ)=
      (t:ℝ)*b.hi*((geP4 (entry i):ℝ)/4)+(2*(t:ℝ)*rad)*((geQ4 (entry i):ℝ)/4)+shift i := by
    fin_cases i <;> norm_num [PrimeAlternative.SmoothSquares.Direct.qPower,qShift,shift,t]
  simp only [eqs,exps] at bill
  change (∑ q∈Q,(OuterKernel.square rad cut 1).remainderAt r n q) ≤ _
  rw [squareRemainder_eq_box]
  apply (le_abs_self _).trans
  rw [←xe]
  apply raw.trans ((mul_le_mul_of_nonneg_left est (by norm_num)).trans (bill.trans_eq _))
  rw [nlog]
  change _=(1-(r.delta:ℝ))*(2*n)/((t:ℝ)*L)*_
  dsimp [v];push_cast;ring

#print axioms finite_physical

end
end PrimeAlternative.SmoothSquares.Flexible.Range.Direct
