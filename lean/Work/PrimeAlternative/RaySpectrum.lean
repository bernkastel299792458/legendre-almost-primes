import PrimeAlternative.RayTerms
import PrimeAlternative.RoughMean

namespace PrimeAlternative.K1Ray
open Real Finset LegendreP2.Skeleton LegendreP2.Proofs G28 H28 K1Next.Wide DC950_0
noncomputable section

def extra (v : Entry) := decide (v.rad≤(B v).lo ∧
    (1/100000:ℚ) ≤ (B v).oscillation-cap v)
set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem extras : rows.all (fun v => if v.layout=.ge then extra v else true)=true := by decide +kernel

def spacing (L : ℝ) (h : 950≤L) : GESpacingLog :=
  ⟨L,L,by linarith,by linarith,by nlinarith only [sq_nonneg (L-1),h]⟩

theorem signal_bound (rate : Rate48) (v : Entry) (hv : v∈rows) (ly : v.layout=.ge) (n : ℕ)
    (hn : 1≤n) (onrow : r.Contains (logX n)) (k : ℕ) (hk : k∈Icc 1 (freqOrder v.kappa n))
    (y : ℝ) (hy : y∈Set.Icc ((n:ℝ)^2) ((n:ℝ)^2+2*n)) (s : Bool) :
    let sig := blockSignal v n
    ‖sig.transform (if s then (fun t => |sig.weight t|) else sig.weight) y k‖ ≤
      (8*2100:ℝ)*logX n*exp ((243/500)*logX n) := by
  obtain ⟨a0,ab,ratio,qlo,rad0,radmax,k0,kmax,amp⟩ := of_decide_eq_true
    ((by simpa [ly] using List.all_eq_true.mp shapes v hv) : shape v=true)
  obtain ⟨rlo,_⟩ := of_decide_eq_true ((by simpa [ly] using List.all_eq_true.mp extras v hv) : extra v=true)
  let L := logX n
  let ell := (r.tau:ℝ)*L
  let R := r.cut n v.rad
  let T := r.cut n (B v).hi
  let S := gramSupport R R
  let Q := blockPrimes r n (B v)
  let G := gram S
  have hL : 950 ≤ L := by exact_mod_cast onrow.1
  have lp : 0 < L := by linarith
  have tp : 0 < (r.tau:ℝ) := by change 0 < ((267/500:ℚ):ℝ);norm_num
  have ep : 0 < ell := mul_pos tp lp
  have cut (z : ℚ) : r.cut n z = exp (ell*(z:ℝ)) := by
    change exp _ ^ (z:ℝ) = _; rw [rpow_def_of_pos (exp_pos _),log_exp]
  have Rbig : 1<R := by rw [show R=r.cut n v.rad from rfl,cut]; exact one_lt_exp_iff.mpr (mul_pos ep (Rat.cast_pos.mpr rad0))
  have tc : 0<T := by rw [show T=r.cut n (B v).hi from rfl,cut];positivity
  have aPos := (Rat.cast_pos (K:=ℝ)).mpr a0
  have order := (Rat.cast_le (K:=ℝ)).mpr ab
  have q0 := (Rat.cast_le (K:=ℝ)).mpr qlo
  push_cast at q0
  have lowq : 48 ≤ ell*((B v).lo:ℝ) := q0.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL tp.le) aPos.le)
  have qmass : (∑ q∈Q,(q:ℝ)⁻¹) ≤ 1 := by
    have rat := (Rat.cast_le (K:=ℝ)).mpr ratio
    push_cast at rat
    have qo := log_le_log (div_pos (aPos.trans_le order) aPos) rat
    have num : log (10103/10000:ℝ)+(42/100)/(48:ℝ)^3 < 1 := by interval_cert 24 14
    apply le_trans _ ((add_le_add qo (le_refl _)).trans num.le)
    simpa only [Q,blockPrimes,cut] using rate ell (B v).lo (B v).hi ep aPos order lowq
  have ssub : S ⊆ Icc 1 ⌊R⌋₊ := by
    intro d hd
    obtain ⟨rg,d0,_,_⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨d0,Nat.le_floor (Nat.lt_ceil.mp (mem_range.mp rg)).le⟩
  have pp (q : ℕ) (hq : q∈Q) : q.Prime ∧ R ≤ (q:ℝ) ∧ (q:ℝ) ≤ T := by
    obtain ⟨inQ,qL⟩ := mem_filter.mp hq
    obtain ⟨qt,p⟩ := Nat.mem_primesBelow.mp inQ
    refine ⟨p,?_,(Nat.lt_ceil.mp qt).le⟩
    apply le_trans _ qL
    rw [show R=r.cut n v.rad from rfl,cut,cut]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr rlo) ep.le)
  have qbig (q : ℕ) (hq : q∈Q) : (100:ℝ)≤q := by
    have lo := (mem_filter.mp hq).2
    rw [cut] at lo
    exact (show (100:ℝ)<exp 48 by interval_cert 28 16).le.trans ((exp_le_exp.mpr lowq).trans lo)
  have valid := (G21.band_geometry r n hn onrow (by decide +kernel) K1Tail.Ray.degree).1
  have wgt (q : ℕ) (hq : q∈Q) : (squareWeight r n 1 q)^2 ≤ (1:ℝ)^2 := by
    obtain ⟨_,loq⟩ := mem_filter.mp hq
    have nonn : 0 ≤ (r.kernel n).W-(r.kernel n).w q := sub_nonneg.mpr (min_le_left _ _)
    have bound := (amplitude_le r n q ⟨(B v).lo,(B v).hi,0,0,0⟩ valid (pp q hq).1.pos a0.le loq).trans
      (by exact_mod_cast amp : (oddAmplitude r (B v).lo:ℝ)≤1)
    simpa only [squareWeight,Rat.cast_one,mul_one] using pow_le_pow_left₀ nonn bound 2
  have gp : 0 < G := by
    have cl := G12.support_divClosed (C:=R) Rbig
    simpa only [G,S,gram,LegendreP2.Selberg.gram,one_div] using
      LegendreP2.Selberg.gram_pos (gramSupport R R) cl.1
  have logbound : 1+log (2*R+2) ≤ L := by
    have le := log_le_log (by positivity : 0<2*R+2) (show 2*R+2≤4*R by linarith)
    rw [log_mul (by norm_num) (by linarith : R≠0),show log R = ell*(v.rad:ℝ) by
      rw [show R=r.cut n v.rad from rfl,cut,log_exp]] at le
    have rm := (Rat.cast_le (K:=ℝ)).mpr radmax
    push_cast at rm
    dsimp only [ell] at le
    linarith only [le,log_le_sub_one_of_pos (by norm_num : 0<(4:ℝ)),mul_le_mul_of_nonneg_right rm lp.le,hL]
  have nt : (1:ℝ) ≤ n := by exact_mod_cast hn
  have x : exp L = (n:ℝ)^2 := exp_log (sq_pos_of_pos (by linarith))
  have kk : (1:ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
  have yp := (exp_pos _).trans_le (x.trans_le hy.1)
  have ky : 0 < (k:ℝ)*y := mul_pos (by linarith) yp
  let PP := spacing L hL
  have key := geTransformBound PP Q ⌊R⌋₊ k T R R G y 1 1 RayTransform.coarseWeight
    (fun _ _ => G^2) (squareWeight r n 1) s ky tc Rbig gp (by norm_num) (by norm_num) le_rfl
    (RayTransform.roughMean R R Rbig) ssub logbound qbig wgt qmass pp RayTransform.w0
    (RayTransform.head G) (fun d j hj => if_neg (Nat.not_lt.mpr hj))
  apply key.trans
  have kNon := (Rat.cast_nonneg (K:=ℝ)).mpr k0
  have ek := one_le_exp_iff.mpr (mul_nonneg kNon lp.le)
  have kbound : (k:ℝ) ≤ 2*exp ((v.kappa:ℝ)*L) := by
    have c : (freqOrder v.kappa n:ℝ) < exp ((v.kappa:ℝ)*L)+1 := Nat.ceil_lt_add_one (exp_pos _).le
    linarith only [ek,c,(by exact_mod_cast (mem_Icc.mp hk).2 : (k:ℝ)≤freqOrder v.kappa n)]
  have yhi : y ≤ 3*exp L := by rw [x];nlinarith only [hy.2,nt,sq_nonneg ((n:ℝ)-1)]
  have hi : (k:ℝ)*y ≤ 6*exp ((1+(v.kappa:ℝ))*L) := by
    rw [add_mul,one_mul,exp_add]
    nlinarith only [mul_le_mul kbound yhi yp.le (by positivity)]
  have lo : exp L ≤ (k:ℝ)*y := (x.trans_le hy.1).trans (by nlinarith only [mul_le_mul_of_nonneg_right kk yp.le])
  have coef (i : Fin 4) : 0 ≤ geCoeff i PP ∧ geCoeff i PP ≤ L := by
    fin_cases i <;> norm_num [geCoeff,PP,spacing] <;> linarith
  have ce (z : ℚ) : r.cut n z = exp (((r.tau:ℝ)*z)*L) := by rw [cut];dsimp [ell]; congr 1;ring
  unfold geTransformRate
  calc
    _ ≤ ∑ _i : Fin 4, L*(2*exp ((243/500)*L))*2100 := by
      apply sum_le_sum
      intro i _
      have pw := phasePrice v hv ly lp.le lo hi i
      dsimp only at pw
      rw [←ce,←ce] at pw
      have a := RayTransform.spatial i
      simp only [Real.sqrt_one,one_mul] 
      apply (mul_le_mul_of_nonneg_left a (mul_nonneg (coef i).1 (by positivity))).trans
      exact mul_le_mul_of_nonneg_right (mul_le_mul (coef i).2 pw (by positivity) lp.le) (by norm_num)
    _ = _ := by simp;ring

#print axioms signal_bound
end
end PrimeAlternative.K1Ray

