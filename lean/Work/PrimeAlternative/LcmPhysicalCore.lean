import PrimeAlternative.LcmBin
import PrimeAlternative.LcmLedger
import PrimeAlternative.LcmGridPrice
import PrimeAlternative.LcmSource.LcmPhysical
import RestrictedMoving

namespace PrimeAlternative.MovingLcm
open Finset Real LegendreP2.Skeleton LegendreP2.Proofs H28 G28 K1Next.Wide
noncomputable section

private theorem restrictedGram {C R : ℝ} (c : 1 < C) (r : C ≤ R) : log C ≤ gram (gramSupport R C) := by
  apply (G13.full_gram_log_lower C c.le).trans
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => by positivity)
  intro i h
  obtain ⟨a,b⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp a).trans_le (Nat.ceil_mono r)),b⟩

private theorem log_cap {L a : ℝ} (lo : 50 ≤ L) (lt : a≤1/2) (pos : 0 ≤ a) :
    1+log (2*exp (a*L)+2) ≤ L := by
  have lp : 0 ≤ L := by linarith
  have e := one_le_exp_iff.mpr (mul_nonneg pos lp)
  have hi := log_le_log (by positivity : 0<2*exp (a*L)+2) (show 2*exp (a*L)+2≤4*exp (a*L) by linarith)
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at hi
  linarith only [hi,log_le_sub_one_of_pos (by norm_num : 0<(4:ℝ)),mul_le_mul_of_nonneg_right lt lp,lo]

theorem nonzero_of_energy (p : Profile) (hasEnergy : EnergyProperty p) (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (ha : r.Admissible)
    (degree : r.DegreeOK) (b : OuterBlock) (rad cut κ cap g root : ℚ)
    (checked : tests p r b rad cut κ cap g root=true) : RestrictedNonzero .lcm r b rad cut κ cap := by
  let B:=r.lo
  let t:=r.tau
  let ρ:=lcmDensityQ b.lo b.hi (t*B*b.lo)
  have ck := Bool.and_eq_true_iff.mp checked
  have profile : verified p g (t*B*rad+1) (2*t*B*rad)=true := ck.1
  obtain ⟨delta,Blo,τ,alo,ab,cutp,cr,bup,radup,tier,gp,gb,rp,r0,qrt,kp,kfive,slopes,cash⟩ := of_decide_eq_true ck.2
  intro n hn hc
  let L:=logX n
  let z:=L/(B:ℝ)
  let R:=r.cut n rad
  let C:=r.cut n cut
  let S:=gramSupport R C
  let Q:=blockPrimes r n b
  let T:=exp (((t:ℝ)*b.hi)*L)
  let U:=exp ((2*(t:ℝ)*rad)*L)
  let e:=(t:ℝ)*L
  have lb : (B:ℝ) ≤ L := hc.1
  have br : 50≤(B:ℝ) := by exact_mod_cast Blo
  have bp : 0<(B:ℝ) := by linarith
  have big := br.trans lb
  have lp := bp.trans_le lb
  have tp := (Rat.cast_pos (K:=ℝ)).mpr τ
  have ap := (Rat.cast_pos (K:=ℝ)).mpr alo
  have cp := (Rat.cast_pos (K:=ℝ)).mpr cutp
  have radial := cp.trans_le ((Rat.cast_le (K:=ℝ)).mpr cr)
  have origin : 1 ≤ z := (le_div_iff₀ bp).mpr (by simpa)
  have zp := zero_le_one.trans origin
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
  have cz : z*(B:ℝ)=L := div_mul_cancel₀ _ bp.ne'
  have maxR : R^2 ≤ exp (z*((2*t*B*rad:ℚ):ℝ)) := by
    rw [radExp];dsimp only [U];push_cast
    apply exp_le_exp.mpr;nlinarith only [show z*(B:ℝ)*(2*(t:ℝ)*rad)=L*(2*(t:ℝ)*rad) by rw [cz]]
  have logR : log R+1 ≤ z*((t*B*rad+1:ℚ):ℝ) := by
    rw [show R=r.cut n rad from rfl,cutEq,log_exp];push_cast
    nlinarith only [origin,show z*(B:ℝ)*((t:ℝ)*rad)=L*((t:ℝ)*rad) by rw [cz]]
  have bq : 0 < B := (Rat.cast_pos (K:=ℝ)).mp bp
  have radq : 0 < rad := cutp.trans_le cr
  have energies (j : ℕ) (hj : j∈(lcmSupport S).image (oddBin U)) :
      (∑ m∈boxFiber (lcmSupport S) (oddBin U) j,|lcmCoeff S (selbergCoeff S) m|^2) ≤
        (z^4*((p.bin j).2:ℝ))^2*oddBoxTop U j := by
    have box (m : ℕ) (hm : m∈boxFiber (lcmSupport S) (oddBin U) j) :
        m∈lcmSupport S ∧ R^2/2^j/2<(m:ℝ) ∧ (m:ℝ) ≤ R^2/2^j := by
      rw [radExp]
      exact ⟨(mem_filter.mp hm).1,geFiberBounds _ _ _ ma m hm⟩
    have en := hasEnergy R C rr z origin g (t*B*rad+1) (2*t*B*rad) gp (by positivity) (by positivity)
      gramLo logR maxR profile j _ box
    rw [radExp] at en
    simpa only [sq_abs] using en
  have ρ0 : 0≤(ρ:ℝ) := Rat.cast_nonneg.mpr r0
  have uu : sqrt (ρ:ℝ) ≤ root := Real.sqrt_le_iff.mpr ⟨Rat.cast_nonneg.mpr rp,by exact_mod_cast qrt⟩
  have upB := (Rat.cast_le (K:=ℝ)).mpr bup
  have upR := (Rat.cast_le (K:=ℝ)).mpr radup
  push_cast at upB upR
  have bhp := ap.trans_le ((Rat.cast_le (K:=ℝ)).mpr ab)
  have leftlog := log_cap big upB (mul_nonneg tp.le bhp.le)
  have rightlog := log_cap big upR (by positivity)
  have kk := (Rat.cast_nonneg (K:=ℝ)).mpr kp
  have f := (Rat.cast_le (K:=ℝ)).mpr kfive
  push_cast at f
  have acc := grid p (by linarith : 1 ≤ L) bp lb kk (f.trans (mul_le_mul_of_nonneg_left lb kk)) ρ0 uu ar zp
    (bin0 p profile) (of_decide_eq_true profile).1 (by positivity : 0≤2*(n:ℝ)) length Q S (squareWeight r n 1)
    (freqOrder κ n) rfl qa ma leftlog rightlog qm wgt energies
  have d0 (i : Fin 4) : 0 ≤ spatialQ p (oddAmplitude r b.lo) ρ root i := by
    apply (Rat.cast_nonneg (K:=ℝ)).mp
    rw [cast_spatial]
    have fp:=factor_pos p (bin0 p profile) (of_decide_eq_true profile).1 i
    have s0 : 0 ≤ sparse (ρ:ℝ) root i := by fin_cases i <;> norm_num [sparse,r0,rp] <;> positivity
    have c0 : 0 ≤ scales i := by fin_cases i <;> norm_num [scales]
    exact mul_nonneg (mul_nonneg (mul_nonneg ar c0) s0) fp
  have money:=rescale p bq τ lb kp d0 slopes cash
  rw [xe] at acc
  apply acc.trans (money.trans_eq _)
  have sq : exp (L/2)=n := by change exp (log ((n:ℝ)^2)/2)=n;rw [log_pow];norm_num;exact exp_log (by exact_mod_cast hn)
  rw [sq]
  change _ = (1-(r.delta:ℝ))*(2*n)/((r.tau:ℝ)*L)*_
  rw [delta];norm_num

#print axioms nonzero_of_energy
end
end PrimeAlternative.MovingLcm

