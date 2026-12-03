import PrimeAlternative.SmoothSquares.FiniteModel
import PrimeAlternative.SmoothSquares.TightConstants
import PrimeAlternative.LcmPhysical

namespace PrimeAlternative.SmoothSquares
open LegendreP2.Skeleton LegendreP2.Proofs H28 G28 Q6 Real Finset MovingLcm
open private restrictedGram log_cap from PrimeAlternative.LcmPhysicalCore
noncomputable section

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
  have raw:=lattice Q (lcmSupport S) (squareWeight r n 1) (lcmCoeff S (selbergCoeff S)) true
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
      A*tag root ρ (77/50) (487/200) inv (108/25) i*(finiteFactor p depth (entry i):ℝ) := by
    fin_cases i <;> norm_num [finiteUnit,qTag,A,tag]
  have exps (i : Fin 4) : (qPower r.tau b.hi rad i:ℝ)=
      (t:ℝ)*b.hi*((geQ4 (entry i):ℝ)/4)+(2*(t:ℝ)*rad)*((geP4 (entry i):ℝ)/4)+shift i := by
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
end PrimeAlternative.SmoothSquares



