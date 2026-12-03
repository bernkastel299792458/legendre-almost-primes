import PrimeAlternative.SmoothSquares.GEFees
import GEWindow

namespace PrimeAlternative.SmoothSquares
open LegendreP2.Skeleton LegendreP2.Proofs H28 G28 Q6 Real Finset
open private primeProductMul from PrimeAlternative.H28Source.FreqGETransform
noncomputable section

def pairedFee (W : ℕ→ℕ→ℝ) (T R X α recip inv ep : ℝ) :=
  ∑ i : Fin 4, (α*sqrt recip*geScales inv ep i)*
    (T^firstPower i*R^(firstPower i+secondPower i)*X^gePhase (entry i))*
    gePairFactor ((geA4 (entry i):ℝ)/4) ((geB4 (entry i):ℝ)/4) (geShape W (entry i))

set_option maxHeartbeats 1600000 in
theorem ge_lattice (Q : Finset ℕ) (M n : ℕ) (T R C G L D inv α recip : ℝ)
    (W cap : ℕ→ℕ→ℝ) (a : ℕ→ℝ) (np : 0<(n:ℝ)) (nlarge : 200 ≤ (n:ℝ))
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
    |boxLattice Q (lcmSupport S) a (lcmCoeff S (selbergCoeff S)) (exp L) (2*n) 1 0 (19/100)| ≤
      2*pairedFee W T R (exp L) α recip inv (exp (L/8)) := by
  let S:=gramSupport R C
  let Y:=exp L
  let h:ℝ:=2*n
  let δ:ℝ:=19/100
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
      (fun i=>A*W d i) (fun j=>B*W d j) Upos Vpos (exp_pos _) hp cp (by norm_num [δ]) (by norm_num [δ])
      dpos axes.2 axes.1 big LL (fun i=>mul_nonneg ap (w0 d i)) (fun i=>mul_nonneg bp (w0 d i))
      (by simpa only [origWeight,I,b,J,S,P,d,N,Tpr,A,transformWeight,Bool.false_eq_true,ite_false,mul_assoc] using energies.2)
      (by simpa only [b,J,S,P,d,N,Tpr,B,transformWeight,Bool.false_eq_true,ite_false,mul_assoc] using energies.1)
    have f := local_fees np nlarge xe nlog iv ds cp
    have prg := profile_grid (I.image (oddBin U)) (J.image (oddBin V)) (U:=U) (V:=V) (X:=Y/c) (h:=h/c)
      (L:=D) (l:=(1-δ)*h/c) (s:=δ*h/c) (A:=A) (B:=B) (W d) Upos Vpos (by dsimp [δ];positivity)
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
end PrimeAlternative.SmoothSquares
