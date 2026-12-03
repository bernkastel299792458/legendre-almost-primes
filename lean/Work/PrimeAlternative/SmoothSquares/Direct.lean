import PrimeAlternative.SmoothSquares.FinitePhysical
import PrimeAlternative.SmoothSquares.Geometry
namespace PrimeAlternative.SmoothSquares.Direct
open LegendreP2.Skeleton LegendreP2.Proofs H28 G28 Q6 Real Finset MovingLcm S8SmoothMoments LegendreP2.Interval
open private restrictedGram log_cap from PrimeAlternative.LcmPhysicalCore
noncomputable section


def blend (F : ℝ→ℝ→ℝ) (X len L A ρ l s : ℝ) :=
  A*sqrt ρ*((2+log (4*l/s))/π)*F 1 (1/2) +
  A*sqrt ρ*sqrt (5/2)*((2+log (4*l/s))/π)*F (1/2) 1 +
  A*sqrt ρ*sqrt (2*L/π)*(3/π)/sqrt X*F (3/2) (3/2) +
  A*sqrt ρ*sqrt (20/sqrt 2)*cusp (4*l/s)*((X+len)/(π*s))^(1/4:ℝ)*F (1/2) 1

theorem box_blend {U V X len L A ρ h l s : ℝ} (u : 0<U) (v : 0<V) (sp : 0<s)
    (z : 0≤X+len) :
    boxCharge (geEndpointBill (rectCoeff false U V L A ρ h) X len) U V l s =
      blend (fun p q=>h*(U^p*V^q)) X len L A ρ l s := by
  have g:=quarter_geometry U V (X+len) s u v z sp
  dsimp [blend,boxCharge,geEndpointBill,rectCoeff,coeff]
  simp only [sqrt_one,mul_one,Real.rpow_one] at *
  linear_combination (A*sqrt ρ*h*sqrt (20/sqrt 2)*cusp (4*l/s))*g

theorem grid_blend (I J : Finset ℕ) (T R X len L A ρ l s : ℝ) (H : ℕ→ℝ)
    (tp : 0<T) (rp : 0<R) (sp : 0<s) (z : 0≤X+len) :
    gridBill false T R X len L A ρ l s H I J =
      blend (lcmGridMonomial false T R H I J) X len L A ρ l s := by
  have per (i j : ℕ) := box_blend (U:=oddBoxTop T i) (V:=oddBoxTop R j) (L:=L) (A:=A) (ρ:=ρ) (h:=H j) (l:=l) (div_pos tp (by positivity)) (div_pos rp (by positivity)) sp z
  dsimp only [gridBill]
  simp_rw [per]
  simp only [blend,lcmGridMonomial,lcmMonomial,Bool.false_eq_true,ite_false,ite_true,sum_add_distrib,mul_sum]

#print axioms grid_blend



def finiteFactor (p : Profile) (depth : ℕ) (i : Fin 4) :=
  p.fee (ge58Ratio (geQ4 i))*(∑ k∈range depth,ge58Ratio (geP4 i)^k)

theorem finite_moment (p : Profile) (I J : Finset ℕ) {T R : ℝ} (tp : 0 ≤ T) (rp : 0 ≤ R)
    (pos : ∀ j,0 ≤ (p.bin j).2) (tailpos : 0 ≤ p.tail) (depth : ℕ) (inside : I⊆range depth)
    (i : Fin 4) : lcmGridMonomial false T R (fun j=>((p.bin j).2:ℝ)) I J
      ((geP4 i:ℝ)/4) ((geQ4 i:ℝ)/4) ≤
      (T^((geP4 i:ℝ)/4)*R^((geQ4 i:ℝ)/4))*(finiteFactor p depth i:ℝ) := by
  obtain ⟨⟨qp,qr,q1⟩,⟨pp,pr,p1⟩⟩ := quarter i
  let P:ℝ:=(geQ4 i:ℝ)/4
  let Q:ℝ:=(geP4 i:ℝ)/4
  have b0 : 0≤dyadicRatio P := Real.rpow_nonneg (by norm_num) _
  have a0 : 0≤dyadicRatio Q := Real.rpow_nonneg (by norm_num) _
  have a1 : dyadicRatio Q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr qp)
  have cap := axis_sum p J _ _ (z:=1) zero_le_one pos tailpos b0 pr p1
  simp only [one_pow,one_mul] at cap
  have hh (j : ℕ) : 0≤((p.bin j).2:ℝ) := Rat.cast_nonneg.mpr (pos j)
  have non := (sum_nonneg (fun j (_ : j∈J)=>mul_nonneg (hh j) (pow_nonneg b0 j))).trans cap
  have gsum : primeGeom Q depth=∑k∈range depth,dyadicRatio Q^k :=
     ((eq_div_iff (sub_pos.mpr a1).ne').mpr (geom_sum_mul_neg _ _)).symm
  have prime : primeGeom Q depth ≤ ((∑ k∈range depth,ge58Ratio (geP4 i)^k:ℚ):ℝ) := by
    rw [gsum];push_cast
    exact sum_le_sum (fun k _=>pow_le_pow_left₀ a0 qr k)
  apply (lcmMonomialBound T R _ _ _ I J _ tp rp qp inside (fun j _=>hh j) _ cap).trans
  have right:=mul_le_mul_of_nonneg_right prime non
  have space : 0≤T^Q*R^P := mul_nonneg (Real.rpow_nonneg tp _) (Real.rpow_nonneg rp _)
  unfold finiteFactor
  push_cast only [Rat.cast_mul]
  linear_combination mul_le_mul_of_nonneg_left right space

#print axioms finite_moment



theorem finite_estimate (p : Profile) (I J : Finset ℕ) (depth : ℕ) (inside : I ⊆ range depth) {T R L X len δ A ρ root qrad mrad logcap
    f m inv high : ℝ} (lp : 0<L) (eqT : T=exp (qrad*L)) (eqR : R=exp (mrad*L))
    (eqX : X=exp L) (hp : 0<len) (dp : 0<δ)
    (ap : 0 ≤ A) (rp : 0 ≤ ρ) (qr : sqrt ρ ≤ root) (pos : ∀j,0 ≤ (p.bin j).2) (tailpos : 0 ≤ p.tail)
    (ff : (2+log (4*((1-δ)*len)/(δ*len)))/π  ≤  f)
    (mf : sqrt (5/2)*((2+log (4*((1-δ)*len)/(δ*len)))/π)  ≤  m)
    (iv : sqrt (2*logcap/π)*(3/π)  ≤  inv) (ip : 0 ≤ inv) (fp : 0 ≤ f) (mp : 0 ≤ m) (highp : 0 ≤ high)
    (hi : sqrt (20/sqrt 2)*cusp (4*((1-δ)*len)/(δ*len))*((X+len)/(π*(δ*len)))^(1/4:ℝ)  ≤  high*exp (L/8)) :
    gridBill false T R X len logcap A ρ ((1-δ)*len) (δ*len) (fun j=>(p.bin j).2) I J  ≤ 
       ∑ i : Fin 4,A*tag root root f m inv high i*(finiteFactor p depth (entry i):ℝ)*
           exp ((qrad*((geP4 (entry i):ℝ)/4)+mrad*((geQ4 (entry i):ℝ)/4)+shift i)*L) := by
  have T0 : 0<T := eqT ▸ exp_pos _
  have R0 : 0<R := eqR ▸ exp_pos _
  have X0 : 0<X := eqX ▸ exp_pos _
  have z : 0 ≤ X+len := by positivity
  rw [grid_blend _ _ _ _ _ _ _ _ _ _ _ _ T0 R0 (by positivity) z]
  let F:=lcmGridMonomial false T R (fun j=>((p.bin j).2:ℝ)) I J
  have poly (i : Fin 4) : F ((geP4 i:ℝ)/4) ((geQ4 i:ℝ)/4)  ≤ 
      (finiteFactor p depth i:ℝ)*exp ((qrad*((geP4 i:ℝ)/4)+mrad*((geQ4 i:ℝ)/4))*L) := by
    have v:=finite_moment p I J T0.le R0.le pos tailpos depth inside i
    rw [eqT,eqR,←Real.exp_mul,←Real.exp_mul,←Real.exp_add] at v
    dsimp only [F]
    rw [eqT,eqR]
    convert v using 1 <;> ring_nf
  have fn (x y : ℝ) : 0 ≤ F x y := by
    unfold F lcmGridMonomial lcmMonomial
    apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro j _
    exact mul_nonneg (Rat.cast_nonneg.mpr (pos j))
      (mul_nonneg (Real.rpow_nonneg (div_nonneg T0.le (by positivity)) _) (Real.rpow_nonneg (div_nonneg R0.le (by positivity)) _))
  let e := fun i : Fin 4=>exp ((qrad*((geP4 i:ℝ)/4)+mrad*((geQ4 i:ℝ)/4))*L)
  have p0 : F 1 (1/2)  ≤  (finiteFactor p depth 0:ℝ)*e 0 := by convert poly 0 using 1 <;> norm_num [geP4,geQ4,e]
  have p1 : F (1/2) 1  ≤  (finiteFactor p depth 1:ℝ)*e 1 := by convert poly 1 using 1 <;> norm_num [geP4,geQ4,e]
  have p2 : F (3/2) (3/2)  ≤  (finiteFactor p depth 2:ℝ)*e 2 := by convert poly 2 using 1 <;> norm_num [geP4,geQ4,e]
  have cmp {a b h t : ℝ} (w : a ≤ b) (ab : 0 ≤ b) (hb : 0 ≤ h) (ht : h ≤ t) :
      A*a*h  ≤  A*b*t := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (mul_le_mul w ht hb ab) ap
  have zroot := (sqrt_nonneg _).trans qr
  have e2 : 1 / sqrt X=exp (-(L/2)) := by
    rw [eqX,Real.sqrt_eq_rpow,←Real.exp_mul,Real.exp_neg,one_div];congr 2;ring
  have a0:=cmp (mul_le_mul ff qr (sqrt_nonneg _) fp)
    (mul_nonneg fp zroot) (fn _ _) p0
  have a1:=cmp (mul_le_mul mf qr (sqrt_nonneg _) mp) (mul_nonneg mp zroot) (fn _ _) p1
  have a2:=cmp (mul_le_mul iv qr (sqrt_nonneg _) ip)
    (mul_nonneg ip zroot) (fn _ _) p2
  have a3:=cmp (mul_le_mul hi qr (sqrt_nonneg _) (mul_nonneg highp (exp_pos _).le))
    (show 0 ≤ high*exp (L/8)*root by positivity) (fn _ _) p1
  have v2 := mul_le_mul_of_nonneg_right a2 (exp_pos (-(L/2))).le
  rw [←e2] at v2
  have exit (i : Fin 4) :
       exp ((qrad*((geP4 (entry i):ℝ)/4)+mrad*((geQ4 (entry i):ℝ)/4)+shift i)*L) =
         e (entry i)*exp (shift i*L) := by dsimp only [e];rw [add_mul,exp_add]
  simp_rw [exit]
  change blend F X len logcap A ρ ((1-δ)*len) (δ*len)  ≤  _
  simp only [Fin.sum_univ_succ]
  change _  ≤  A*(root*f)*(finiteFactor p depth 0:ℝ)*(e 0*exp (0*L))+
    (A*(root*m)*(finiteFactor p depth 1:ℝ)*(e 1*exp (0*L))+
    (A*(root*inv)*(finiteFactor p depth 2:ℝ)*(e 2*exp ((-1/2)*L))+
    (A*(root*high)*(finiteFactor p depth 1:ℝ)*(e 1*exp ((1/8)*L))+0)))
  rw [show (-1/2:ℝ)*L= -(L/2) by ring,←e2]
  simp only [zero_mul,exp_zero,mul_one,add_zero,blend]
  rw [show (1/8:ℝ)*L=L/8 by ring]
  linear_combination a0 + a1 + v2 + a3

#print axioms finite_estimate

def qPower (t b rad : ℚ) (i : Fin 4) :=
  t*b*((geP4 (entry i):ℚ)/4)+(2*t*rad)*((geQ4 (entry i):ℚ)/4)+qShift i

def finiteUnit (p : Profile) (depth : ℕ) (A root ρ inv : ℚ) (i : Fin 4) :=
  A*qTag root root (77/50) (487/200) inv (108/25) i*finiteFactor p depth (entry i)
def finiteBudget (p : Profile) (depth : ℕ) (B D t b rad A root ρ inv : ℚ) :=
  t*D*∑ i : Fin 4,finiteUnit p depth A root ρ inv i*ceilingExp B D (qPower t b rad i)

theorem finite_pay (p : Profile) (depth : ℕ) {B D t b rad A root ρ inv price : ℚ} {L : ℝ} (tp : 0<t) (lp : 0<L)
    (bl : (B:ℝ) ≤ L) (ld : L ≤ (D:ℝ)) (zp : ∀ i,0 ≤ finiteUnit p depth A root ρ inv i)
    (cash : finiteBudget p depth B D t b rad A root ρ inv ≤ (1-19/100)*price) :
    2*∑ i : Fin 4, (finiteUnit p depth A root ρ inv i:ℝ)*exp ((qPower t b rad i:ℝ)*L)  ≤ 
      (1-19/100:ℝ)*(2*exp (L/2))/((t:ℝ)*L)*price := by
  have tr := (Rat.cast_pos (K:=ℝ)).mpr tp
  have dp := lp.trans_le ld
  let Z:=fun i=>((finiteUnit p depth A root ρ inv i:ℚ):ℝ)
  have z (i) : 0 ≤ Z i := Rat.cast_nonneg.mpr (zp i)
  have eq (s : ℝ) : exp (s*L)=exp ((s-1/2)*L)*exp (L/2) := by rw [←exp_add];congr 1;ring
  let xx:=fun i=>exp (((qPower t b rad i:ℝ)-1/2)*L)
  have reduced : (t:ℝ)*L*(∑ i:Fin 4,Z i*xx i)  ≤  (1-19/100:ℝ)*price := by
    have s := sum_le_sum (s:=univ) (fun i _=>mul_le_mul_of_nonneg_left (ceiling (s:=qPower t b rad i) bl ld) (z i))
    have h0 : 0  ≤  ∑ i:Fin 4,Z i*xx i := sum_nonneg (fun i _=>mul_nonneg (z _) (exp_pos _).le)
    have mul := mul_le_mul (mul_le_mul_of_nonneg_left ld tr.le) s h0 (mul_nonneg tr.le dp.le)
    apply mul.trans
    have money := (Rat.cast_le (K:=ℝ)).mpr cash
    simpa only [finiteBudget,Z,Rat.cast_mul,Rat.cast_sum,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using money
  have scale := mul_le_mul_of_nonneg_right reduced (show 0 ≤ 2*exp (L/2) by positivity)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (mul_pos tr lp)).mpr
  have sumEq : (∑ i : Fin 4, (finiteUnit p depth A root ρ inv i:ℝ)*exp ((qPower t b rad i:ℝ)*L)) =
      (∑ i : Fin 4,Z i*xx i)*exp (L/2) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    dsimp only [Z,xx]
    rw [eq]
    ring
  rw [sumEq]
  linarith only [scale]

#print axioms finite_pay



def finiteCheck (p : Profile) (depth : ℕ) (r : BandRow) (b : OuterBlock) (rad cut B D g root inv : ℚ) : Bool :=
  let t:=r.tau
  let ρ:=lcmDensityQ b.lo b.hi (t*B*b.lo)
  let A:=oddAmplitude r b.lo
  verified p g (t*D*rad+1) (2*t*D*rad) && decide
    (r.delta=19/100 ∧ t*D*(b.hi-b.lo)<69/100*depth ∧ 50 ≤ B ∧ B ≤ D ∧ 0<t ∧ 0<b.lo ∧ b.lo ≤ b.hi ∧
     0<cut ∧ cut ≤ rad ∧ t*b.hi ≤ 1/2 ∧ 2*t*rad ≤ 1/2 ∧ 23 ≤ t*B*b.lo-7/10 ∧
     0<g ∧ g ≤ t*B*cut ∧ 0 ≤ root ∧ 0 ≤ ρ ∧ ρ ≤ root^2 ∧ 0 ≤ inv ∧ 2*D ≤ 3*inv^2 ∧
     (∀i,0 ≤ finiteUnit p depth A root ρ inv i) ∧
     finiteBudget p depth B D t b.hi rad A root ρ inv ≤ (1-19/100)*b.oscillation)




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
  have br : 50≤(B:ℝ) := by exact_mod_cast Blo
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
    have nn : 0≤(r.kernel n).W-(r.kernel n).w q := sub_nonneg.mpr (min_le_left _ _)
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
  have ρ0 : 0≤(ρ:ℝ) := Rat.cast_nonneg.mpr r0
  have uu : sqrt (ρ:ℝ) ≤ root := Real.sqrt_le_iff.mpr ⟨Rat.cast_nonneg.mpr rp,by exact_mod_cast qrt⟩
  have upB := (Rat.cast_le (K:=ℝ)).mpr bup
  have upR := (Rat.cast_le (K:=ℝ)).mpr radup
  push_cast at upB upR
  have bhp := ap.trans_le ((Rat.cast_le (K:=ℝ)).mpr ab)
  have leftlog := log_cap big upB (mul_nonneg tp.le bhp.le)
  have rightlog := log_cap big upR (by positivity)
  have npos : 0<(n:ℝ) := by exact_mod_cast hn
  have raw:=lattice Q (lcmSupport S) (squareWeight r n 1) (lcmCoeff S (selbergCoeff S)) false
    (x:=exp L) (len:=2*(n:ℝ)) (c:=1) (δ:=19/100) (θ:=0) (L:=(D:ℝ)) (A:=A) (ρ:=(ρ:ℝ))
    (fun j=>((p.bin j).2:ℝ)) (exp_pos _) (exp_pos _) (exp_pos _) (by positivity) one_pos
    (by norm_num) (by norm_num) dz.le ar ρ0 qa ma (leftlog.trans ld) (rightlog.trans ld) qm wgt
    (fun j hj=>⟨Rat.cast_nonneg.mpr (bin0 p profile j),energies j hj⟩)
  simp only [div_one] at raw
  have nlog : exp (L/2)=(n:ℝ) := by
    change exp (log ((n:ℝ)^2)/2)=n;rw [log_pow];norm_num;exact exp_log npos
  have intInv : 0 ≤ (inv:ℝ) := Rat.cast_nonneg.mpr iv0
  have dsq := (Rat.cast_le (K:=ℝ)).mpr ivs
  push_cast at dsq
  obtain ⟨flat,mid,inverse,hi⟩:=tight_tariff npos nlarge xe nlog intInv dsq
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
    (T:=T) (R:=U) (X:=exp L) (len:=2*(n:ℝ)) (δ:=19/100) (A:=A) (ρ:=(ρ:ℝ)) (root:=(root:ℝ))
    (qrad:=(t:ℝ)*b.hi) (mrad:=2*(t:ℝ)*rad) (logcap:=(D:ℝ)) (f:=77/50) (m:=487/200) (inv:=(inv:ℝ)) (high:=108/25)
    lp rfl rfl rfl (by positivity) (by norm_num) ar ρ0 uu
    (bin0 p profile) (of_decide_eq_true profile).1 flat mid inverse intInv
    (by norm_num) (by norm_num) (by norm_num) hi
  have bill := finite_pay p depth (A:=oddAmplitude r b.lo) (root:=root) (ρ:=ρ) (inv:=inv) (rad:=rad) (b:=b.hi) (price:=b.oscillation) τ lp lb ld zero money
  have eqs (i : Fin 4) : (finiteUnit p depth (oddAmplitude r b.lo) root ρ inv i:ℝ)=
      A*tag root root (77/50) (487/200) inv (108/25) i*(finiteFactor p depth (entry i):ℝ) := by
    fin_cases i <;> norm_num [finiteUnit,qTag,A,tag]
  have exps (i : Fin 4) : (qPower r.tau b.hi rad i:ℝ)=
      (t:ℝ)*b.hi*((geP4 (entry i):ℝ)/4)+(2*(t:ℝ)*rad)*((geQ4 (entry i):ℝ)/4)+shift i := by
    fin_cases i <;> norm_num [qPower,qShift,shift,t]
  simp only [eqs,exps] at bill
  change (∑ q∈Q,(OuterKernel.square rad cut 1).remainderAt r n q) ≤ _
  rw [squareRemainder_eq_box]
  apply (le_abs_self _).trans
  have dd : (r.delta:ℝ)=19/100 := by rw [delta];norm_num
  rw [dd,←xe]
  apply raw.trans ((mul_le_mul_of_nonneg_left est (by norm_num)).trans (bill.trans_eq _))
  rw [nlog]
  change _=(1-(r.delta:ℝ))*(2*n)/((t:ℝ)*L)*_
  rw [dd]

#print axioms finite_physical

end
end PrimeAlternative.SmoothSquares.Direct
