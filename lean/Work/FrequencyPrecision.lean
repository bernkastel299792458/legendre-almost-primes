import FreqFiniteBridge
namespace K1Next.Wide.FrequencyPrecision
open LegendreP2.Skeleton LegendreP2.Proofs G28 H28 LegendreP2.Interval Finset
noncomputable section
set_option maxHeartbeats 0

def gridCheck (bits : ℕ) (d : OddIntervalData) (v : OddSpectrum) :=
  Expr.checkLT bits 14 (fun _=>⟨d.loL,d.hiL⟩) (oddPriceExp d v) (.lit v.ac)
def massCheck (bits : ℕ) (d : OddIntervalData) (v : OddSpectrum) (c : Bool) :=
  Expr.checkLT bits 14 (fun _=>⟨d.loL,d.hiL⟩) (oddWholeExp d v c) (.lit (if c then v.dc else v.small))

private theorem mono_denote (D : OddIntervalData) (φ p q : ℚ) (t : ℝ) :
    Expr.denote (fun _ => t) (monomial D φ p q) =
      normalizedAxis D.depth (D.tau*D.qhi) (D.tau*D.level) (10331/100000) t φ p q := by
  simp only [monomial,Expr.denote,normalizedAxis,primeGeom,modulusGeom,dyadicRatio,
    Rat.cast_neg,Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_one,
    Rat.cast_ofNat,zpow_natCast,one_div,Rat.cast_inv]

theorem scalar (bits : ℕ) (D : OddIntervalData) (v : OddSpectrum) (t : ℝ)
    (lo : (D.loL:ℝ) ≤ t) (hi : t ≤ (D.hiL:ℝ)) (ok : gridCheck bits D v = true) :
    oddNormalized v D.depth (D.tau*D.qhi) (D.tau*D.level) (10331/100000)
      (Expr.denote (fun _ => t) D.densityExp) D.hiL
      (Expr.denote (fun _ => t) (logCapExp D.hiL v.order))
      D.amplitude D.tau t (fun p => (D.moment p:ℝ)) < v.ac := by
  have bd := Expr.checkLT_sound bits 14 (v := fun _ => t) (env := fun _ => ⟨D.loL,D.hiL⟩)
    (fun _ => ⟨lo,hi⟩) _ _ ok
  have expArg : (-1/2:ℝ)*t = -(t/2) := by ring
  cases dir : v.primeOuter <;>
    simpa only [oddPriceExp,dir,Bool.false_eq_true,ite_false,ite_true,oriented,oddNormalized,
      product,List.foldl_cons,List.foldl_nil,Expr.denote,mono_denote,OddIntervalData.moment,
      Rat.cast_neg,Rat.cast_div,Rat.cast_one,Rat.cast_zero,Rat.cast_ofNat,one_mul,expArg]
        using bd

private theorem maxLogCap {t h : ℝ} (tp : 0 ≤ t) (th : t ≤ h) {K : ℕ} (hk : 1 ≤ K) :
    4+3/Real.pi*Real.log (2+12*((K:ℝ)*(Real.exp t/2+Real.exp (t/2)))) ≤
      4+3/Real.pi*(h+Real.log (34*K)) := by
  have hp := tp.trans th
  have e := Real.one_le_exp hp
  have Kp : 1 ≤ (K:ℝ) := by exact_mod_cast hk
  have one : 1 ≤ (K:ℝ)*Real.exp h := one_le_mul_of_one_le_of_one_le Kp e
  have e' := Real.exp_le_exp.mpr th
  have h' := Real.exp_le_exp.mpr (by linarith : t/2 ≤ h)
  have sumLe : Real.exp t/2+Real.exp (t/2) ≤ 2*Real.exp h := by linarith
  have le := mul_le_mul_of_nonneg_left sumLe (Nat.cast_nonneg K)
  have A : 2+12*((K:ℝ)*(Real.exp t/2+Real.exp (t/2))) ≤ 34*K*Real.exp h := by nlinarith only [one,le]
  have L := Real.log_le_log (by positivity) A
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp,add_comm _ h] at L
  gcongr

theorem gridPrice (bits : ℕ) (D : OddIntervalData) (v : OddSpectrum) (rs : RosserAPI)
    (t z : ℝ) (Q : Finset ℕ)
    (lo : (D.loL:ℝ) ≤ t) (hi : t ≤ (D.hiL:ℝ)) (tp : 0 < t)
    (tau : 0 < D.tau) (qp : 0 < D.qlo) (order : D.qlo ≤ D.qhi)
    (amp : 0 ≤ D.amplitude) (hk : 1 ≤ v.order)
    (width : D.tau*D.hiL*(D.qhi-D.qlo) < (69/100)*D.depth)
    (mem : ∀ q ∈ Q, 0 < q ∧ Real.exp ((D.tau:ℝ)*t*D.qlo) ≤ q ∧
      (q:ℝ) ≤ Real.exp ((D.tau:ℝ)*t*D.qhi))
    (level : 100 ≤ Real.exp ((D.tau:ℝ)*t*D.level))
    (dp : 0 ≤ oddPrimeDensity ((D.tau:ℝ)*t*D.qlo) ((D.tau:ℝ)*t*D.qhi)
      ((D.tau:ℝ)*D.loL*D.qlo-7/10) ((D.tau:ℝ)*D.loL*D.qlo))
    (mpos : ∀ p, 0 ≤ D.moment p)
    (mom : ∀ p, ∑ k ∈ Icc 1 v.order, gridTerm p v.order k ≤ (D.moment p:ℝ))
    (density : checkDensity D = true) (ok : gridCheck bits D v = true) :
    let ell := (D.tau:ℝ)*t
    let y := (D.tau:ℝ)*D.loL*D.qlo
    let d := oddPrimeDensity (ell*D.qlo) (ell*D.qhi) (y-7/10) y
    oddGridCharge Q (ell*D.qhi) z (Real.exp (ell*D.level)) v d D.hiL
      (Real.exp t/2) (Real.exp (t/2)) D.amplitude ≤
      (2*Real.exp (t/2)/ell)*v.ac := by
  let ell := (D.tau:ℝ)*t
  let x₀ := ell*(D.qlo:ℝ)
  let x₁ := ell*(D.qhi:ℝ)
  let y := (D.tau:ℝ)*D.loL*D.qlo
  let d := oddPrimeDensity x₀ x₁ (y-7/10) y
  let Y := Real.exp (ell*(D.level:ℝ))
  let P := Expr.denote (fun _ => t) (logCapExp D.hiL v.order)
  let M (p : FrequencyPower) := (D.moment p:ℝ)
  have tau' : (0:ℝ) < D.tau := by exact_mod_cast tau
  have qp' : (0:ℝ) < D.qlo := by exact_mod_cast qp
  have ord : (D.qlo:ℝ) ≤ D.qhi := by exact_mod_cast order
  have ep : 0 < ell := mul_pos tau' tp
  have amp' : (0:ℝ) ≤ D.amplitude := by exact_mod_cast amp
  have w : (D.tau:ℝ)*D.hiL*(D.qhi-D.qlo) < (69/100)*(D.depth:ℝ) := by
    simpa only [Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using
      (Rat.cast_lt (K:=ℝ)).mpr width
  have dep : Real.exp x₁ < Real.exp x₀ * (2:ℝ)^D.depth := by
    have lg : (69/100:ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have grow := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi tau'.le) (sub_nonneg.mpr ord)
    have e := (grow.trans_lt w).trans_le (mul_le_mul_of_nonneg_right lg.le (Nat.cast_nonneg _))
    rw [← Real.exp_log (show (0:ℝ) < 2 by norm_num),← Real.exp_nat_mul,← Real.exp_add,
      Real.exp_lt_exp]
    dsimp [x₀,x₁,ell]
    nlinarith only [e]
  have large (ij : ℕ × ℕ) (hi : ij ∈ gridIndices Q (Real.exp x₁) z Y) :
      1 ≤ oddBoxTop (Real.exp x₁) ij.1 ∧ 1 ≤ oddBoxTop (0.10331*Y) ij.2 := by
    obtain ⟨q,hq,eq⟩ := mem_image.mp (mem_product.mp hi).1
    obtain ⟨j,hj,ej⟩ := mem_image.mp (mem_product.mp hi).2
    obtain ⟨hj, sml, ne⟩ := mem_filter.mp hj
    have bound : (j:ℝ) ≤ 0.10331*Y := le_of_lt (lt_of_not_ge (fun big =>
      ne (oddAxis_support rs z Y level j hj big)))
    rw [← eq,← ej]
    exact ⟨(by exact_mod_cast (mem q hq).1 : (1:ℝ) ≤ q).trans
      (oddBin_mem _ q (mem q hq).1 (mem q hq).2.2).2,
      (by exact_mod_cast (show 1 ≤ j by omega) : (1:ℝ) ≤ j).trans
        (oddBin_mem _ j (by omega) bound).2⟩
  have logBound : 4+3/Real.pi*Real.log (2+12*((v.order:ℝ)*(Real.exp t/2+Real.exp (t/2)))) ≤ P := by
    simpa [P,logCapExp,Expr.denote] using maxLogCap tp.le hi hk
  have total := oddGrid_le_closed Q x₁ z Y v D.depth d D.hiL (Real.exp t/2) (Real.exp (t/2))
    P D.amplitude M (Real.exp_pos _) dp (by positivity) (Real.exp_pos _).le amp'
    (dyadic_depth Q _ _ D.depth dep mem) large logBound (fun p => Rat.cast_nonneg.mpr (mpos p)) mom
  have dec := checkedDensity D t lo hi ell ep.ne' qp'.ne' density
  have cert := scalar bits D v t lo hi ok
  have g := normalize_charge v D.depth ((D.tau:ℝ)*D.qhi) ((D.tau:ℝ)*D.level)
    (10331/100000) d D.hiL P D.amplitude D.tau t M (by norm_num)
  rw [show (D.tau:ℝ)*D.qhi*t = x₁ by dsimp [x₁,ell]; ring,
    show (D.tau:ℝ)*D.level*t = ell*D.level by dsimp [ell]; ring] at g
  change oddGridCharge _ _ _ _ _ _ _ _ _ _ ≤ _
  apply total.trans
  rw [show 2*Real.exp (t/2)/ell*(v.ac:ℝ) = (v.ac:ℝ)*(2*Real.exp (t/2))/ell by ring]
  apply (le_div_iff₀ ep).mpr
  apply (div_le_iff₀ (by positivity : 0 < 2*Real.exp (t/2))).mp
  rw [show (0.10331:ℝ) = 10331/100000 by norm_num,g]
  rw [show d = _ from dec]
  exact cert.le

theorem massPrice (bits : ℕ) (D : OddIntervalData) (v : OddSpectrum)
    (rs : RosserAPI) (Q : Finset ℕ) (w : ℕ → ℝ)
    (t z : ℝ) (lo : (D.loL:ℝ) ≤ t) (hi : t ≤ (D.hiL:ℝ))
    (lp : 0 < D.loL) (tau : 0 < D.tau) (ap : 0 ≤ D.amplitude)
    (count : (Q.card:ℝ) ≤ Real.exp ((D.tau:ℝ)*D.qhi*t)*(D.primeRate:ℝ))
    (aw : ∀ q ∈ Q, |w q| ≤ D.amplitude)
    (level : 1000 ≤ Real.exp ((D.tau:ℝ)*D.level*t))
    (small : massCheck bits D v false = true) (dc : massCheck bits D v true = true) :
    let Y := Real.exp ((D.tau:ℝ)*D.level*t)
    let mass := 2*Real.exp (t/2)/((D.tau:ℝ)*t)
    (∑ q ∈ Q, |w q|)*64 ≤ mass*v.small ∧
      (∑ q ∈ Q, |w q|)*(∑ d ∈ oddModuli z, |oddAxisCoeff 463181 z Y d|) /
        ((v.order:ℝ)+1) ≤ mass*v.dc := by
  let u := (D.tau:ℝ)*D.qhi
  let b := (D.tau:ℝ)*D.level
  have tp := (Rat.cast_pos.mpr lp).trans_le lo
  have ep := mul_pos (Rat.cast_pos.mpr tau) tp
  have ap' := (Rat.cast_nonneg (K:=ℝ)).mpr ap
  have wg : (∑ q ∈ Q, |w q|) ≤ Real.exp (u*t)*(D.primeRate:ℝ)*D.amplitude :=
    (sum_le_sum aw).trans (by simpa only [sum_const,nsmul_eq_mul] using
      mul_le_mul_of_nonneg_right count ap')
  have dm := oddAxis_mass rs z (Real.exp (b*t)) level
  have yc (c : Bool) (h : massCheck bits D v c = true) :=
    Expr.checkLT_sound bits 14 (v := fun _ => t) (env := fun _ => ⟨D.loL,D.hiL⟩)
      (fun _ => ⟨lo,hi⟩) (oddWholeExp D v c) (.lit (if c then v.dc else v.small)) h
  have sm := (yc false small).le
  have cm := (yc true dc).le
  simp only [oddWholeExp,Bool.false_eq_true,ite_false,ite_true,Expr.denote,
    Rat.cast_mul,Rat.cast_div,Rat.cast_add,Rat.cast_sub,Rat.cast_natCast,Rat.cast_zero,
    Rat.cast_one,Rat.cast_ofNat,add_zero] at sm cm
  have factor (a : ℝ) : Real.exp ((a-1/2)*t) = Real.exp (a*t)/Real.exp (t/2) := by
    rw [← Real.exp_sub]; congr 1; ring
  rw [factor] at sm cm
  rw [add_mul,Real.exp_add] at cm
  constructor
  · apply (mul_le_mul_of_nonneg_right wg (by norm_num : (0:ℝ) ≤ 64)).trans
    rw [show 2*Real.exp (t/2)/((D.tau:ℝ)*t)*(v.small:ℝ) =
      2*Real.exp (t/2)*v.small/((D.tau:ℝ)*t) by ring,le_div_iff₀ ep]
    dsimp only [u] at *
    convert mul_le_mul_of_nonneg_left sm (show 0 ≤ 2*Real.exp (t/2) by positivity) using 1 <;>
      field_simp <;> ring
  · have prod := mul_le_mul wg dm (sum_nonneg fun _ _ => abs_nonneg _)
      ((sum_nonneg fun _ _ => abs_nonneg _).trans wg)
    apply (div_le_div_of_nonneg_right prod (by positivity)).trans
    rw [show 2*Real.exp (t/2)/((D.tau:ℝ)*t)*(v.dc:ℝ) =
      2*Real.exp (t/2)*v.dc/((D.tau:ℝ)*t) by ring,le_div_iff₀ ep]
    dsimp only [u,b] at *
    convert mul_le_mul_of_nonneg_left cm (show 0 ≤ 2*Real.exp (t/2) by positivity) using 1 <;>
      field_simp <;> ring

theorem actualAt (bits : ℕ) (r : BandRow) (job : BlockJob) (lev cut : ℚ) (v : OddSpectrum)
    (D : OddIntervalData) (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI)
    (adm : r.Admissible) (degree : r.DegreeOK)
    (model : job.model = .oddTree lev cut 463181)
    (frame : D.localCheck r job.block lev v = true)
    (density : checkDensity D = true) (check : gridCheck bits D v = true)
    (shortFee : massCheck bits D v false = true) (baseFee : massCheck bits D v true = true)
    (mom : ∀ p, ∑ k ∈ Icc 1 v.order, gridTerm p v.order k ≤ (D.moment p:ℝ))
    (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n))
    (lo : (D.loL:ℝ) ≤ logX n) (hi : logX n ≤ (D.hiL:ℝ)) :
    job.model.paysOscillation r n job.block := by
  obtain ⟨rt,hard,jlo,jhi,levEq,ampEq,lo0,tau0,qlo0,order,amp0,hK,width,
    tier,lev0,ten,qLength,dLength,flat,inv,fourth,cap⟩ := of_decide_eq_true frame
  let t := logX n
  change (D.loL:ℝ) ≤ t at lo
  change t ≤ (D.hiL:ℝ) at hi
  let ell := (D.tau:ℝ)*t
  let y := (D.tau:ℝ)*D.loL*D.qlo
  let Q := blockPrimes r n job.block
  let w := fun q => (r.kernel n).W-(r.kernel n).w q
  let z := r.cut n cut
  let Y := r.cut n lev
  let b := oddAxisCoeff 463181 z Y
  let α := (D.amplitude:ℝ)
  let den := oddPrimeDensity (ell*D.qlo) (ell*D.qhi) (y-7/10) y
  have tp := (Rat.cast_pos.mpr lo0).trans_le lo
  have taup := (Rat.cast_pos (K:=ℝ)).mpr tau0
  have ep : 0 < ell := mul_pos taup tp
  have qs := (Rat.cast_pos (K:=ℝ)).mpr qlo0
  have ord := (Rat.cast_le (K:=ℝ)).mpr order
  have lp := (Rat.cast_nonneg (K:=ℝ)).mpr lev0
  have ap : 0 < α := Rat.cast_pos.mpr amp0
  have cutEq (c : ℚ) : r.cut n c = Real.exp (ell*c) := by
    change Real.exp ((r.tau:ℝ)*t) ^ (c:ℝ) = _
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,rt]
  have bounds (q : ℕ) (hq : q ∈ Q) :
      q.Prime ∧ Real.exp (ell*D.qlo) ≤ q ∧ (q:ℝ) < Real.exp (ell*D.qhi) := by
    obtain ⟨m,h⟩ := mem_filter.mp hq
    rw [← jlo,← cutEq,← jhi,← cutEq]
    exact ⟨(Nat.mem_primesBelow.mp m).2,h,Nat.lt_ceil.mp (Nat.mem_primesBelow.mp m).1⟩
  have hk := (G21.band_geometry _ n hn hc adm degree).1
  have aw (q : ℕ) (hq : q ∈ Q) : |w q| ≤ α := by
    obtain ⟨m,h⟩ := mem_filter.mp hq
    change |(r.kernel n).W - (r.kernel n).w q| ≤ (D.amplitude:ℝ)
    rw [← ampEq,abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
    exact amplitude_le r n q ⟨job.block.lo,job.block.hi,0,0,0⟩ hk
      (Nat.mem_primesBelow.mp m).2.pos (by simpa only [jlo] using qlo0.le) h
  have sL : 23 ≤ y-7/10 := by
    simpa only [y,Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat] using
      (Rat.cast_le (K:=ℝ)).mpr tier
  have y0 : y ≤ ell*D.qlo := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left lo taup.le) qs.le
  have ten' : (10:ℝ) ≤ (D.tau:ℝ)*D.loL*lev := by
    simpa only [Rat.cast_mul,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr ten
  have big : 1000 ≤ Y := (by interval_cert 24 8 : (1000:ℝ) < Real.exp 10).le.trans
    ((Real.exp_le_exp.mpr (ten'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left lo taup.le) lp))).trans_eq (cutEq lev).symm)
  have qL : (1:ℝ)+(D.tau:ℝ)*D.hiL*D.qhi ≤ D.hiL := by
    simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_one] using (Rat.cast_le (K:=ℝ)).mpr qLength
  have dL : (1:ℝ)+(D.tau:ℝ)*D.hiL*lev ≤ D.hiL := by
    simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_one] using (Rat.cast_le (K:=ℝ)).mpr dLength
  have nearQ : 1+ell*D.qhi ≤ D.hiL := by
    dsimp only [ell]
    linarith only [qL,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi taup.le) (qs.le.trans ord)]
  have nearD : 1+Real.log (0.10331*Y) ≤ D.hiL := by
    dsimp only [Y]
    rw [cutEq,Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp]
    dsimp only [ell]
    have neg := Real.log_nonpos (by norm_num : (0:ℝ) ≤ 0.10331) (by norm_num)
    linarith only [neg,dL,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi taup.le) lp]
  have ratio := Real.log_nonneg ((one_le_div (mul_pos ep qs)).mpr (mul_le_mul_of_nonneg_left ord ep.le))
  have den0 : 0 ≤ den := by
    change 0 ≤ min _ (min _ _)
    have yp : 0 < y := by linarith only [sL]
    have sp : 0 < y-7/10 := by linarith only [sL]
    exact le_min (by norm_num) (le_min (by positivity) (by positivity))
  have mp (p : FrequencyPower) : 0 ≤ D.moment p := by cases p <;> assumption
  have xEq : (n:ℝ)^2 = Real.exp t := (Real.exp_log (pow_pos (Nat.cast_pos.mpr hn) 2)).symm
  have nEq : (n:ℝ) = Real.exp (t/2) := by
    dsimp [t,logX]
    rw [Real.log_pow,Nat.cast_ofNat,show (2:ℝ)*Real.log n/2 = Real.log n by ring,
      Real.exp_log (Nat.cast_pos.mpr hn)]
  have massEq : r.unitMass n = 2*n/ell := by unfold BandRow.unitMass; rw [hard,rt]; push_cast; simp [ell,t]
  have eql : Real.exp (ell*D.level) = Y := by rw [← levEq,← cutEq]
  have cost := gridPrice bits D v rs t z Q lo hi tp tau0 qlo0 order amp0.le hK width
    (fun q hq => ⟨(bounds q hq).1.pos,(bounds q hq).2.1,(bounds q hq).2.2.le⟩)
    (by rw [eql]; linarith only [big]) den0 mp mom density check
  dsimp only at cost
  rw [← nEq,← xEq,eql] at cost
  obtain ⟨N,box,fee,part,major,acBound⟩ := oddGridAt pe rs f r job.block lev cut v n hn
    (ell*D.qlo) (ell*D.qhi) y (y-7/10) D.hiL α (by rw [jlo,cutEq]) (by rw [jhi,cutEq])
    (mul_le_mul_of_nonneg_left ord ep.le) (by linarith only [sL]) y0 sL
    (by linarith only [y0,Real.log_two_lt_d9]) (by linarith only [big]) nearQ nearD ap aw
    (by simpa only [massEq] using cost)
  have comm (q : ℚ) : (D.tau:ℝ)*q*t = ell*q := by dsimp [ell]; ring
  have count := rowPrimeRate D pe Q t lo hi lo0 tau0 qlo0 order width tier bounds
  have masses := massPrice bits D v rs Q w t z lo hi lo0 tau0 amp0.le count
    aw (by rw [comm,eql]; exact big) shortFee baseFee
  dsimp only at masses
  rw [comm D.level,eql,← nEq] at masses
  obtain ⟨short,dc⟩ := masses
  let red := (oddModuli z).filter (128 ≤ ·)
  have dsum : (∑ d ∈ red, |b d|) ≤ ∑ d ∈ oddModuli z, |b d| :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun d _ _ => abs_nonneg _)
  have prod (P M : Finset ℕ) : (∑ q ∈ P, |w q|)*(∑ d ∈ M, |b d|) =
      ∑ q ∈ P, ∑ d ∈ M, |w q| * |b d| := by rw [sum_mul]; simp only [mul_sum]
  have total : (∑ i : Fin N, (∑ q ∈ (box i).left, |w q|)*(∑ d ∈ (box i).right, |b d|)) =
      (∑ q ∈ Q, |w q|)*(∑ d ∈ red, |b d|) := by
    simpa only [prod] using
      (part (fun q d => |w q| * |b d|) (fun q d hb => by change b d = 0 at hb; simp [hb])).symm
  have dcBound : (∑ i : Fin N, (∑ q ∈ (box i).left, |w q|)*(∑ d ∈ (box i).right, |b d|) /
      ((v.order:ℝ)+1)) ≤ r.unitMass n*v.dc := by
    rw [← sum_div,total,massEq]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left dsum
      (sum_nonneg (fun _ _ => abs_nonneg _))) (by positivity)).trans dc
  rw [model]
  apply oddTree_block_of_boxes f _ _ _ _ _ _ _ hK hard univ box fee part
  · intro i _
    specialize major i
    split at major
    · exact major
    · exact frequencyMajorant_swap major
  · rw [sum_add_distrib]
    have remaining := add_le_add dcBound acBound
    rw [← massEq] at short
    apply (add_le_add short remaining).trans
    rw [← mul_add,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by rw [massEq]; positivity)
    simpa only [Rat.cast_add] using (Rat.cast_le (K:=ℝ)).mpr cap

#print axioms actualAt
open K1Next.Wide.Tiles
def fees (bits : ℕ) (t : Tile) : Bool :=
 (checkDensity t.data && gridCheck bits t.data t.price) &&
 (massCheck bits t.data t.price false && massCheck bits t.data t.price true)
theorem through (bits : ℕ) (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (ha : r.Admissible) (deg : r.DegreeOK)
    (job : BlockJob) (lev cut h : ℚ) (tiles : List Tile)
    (cover : coversSlabs (fun t:Tile=>t.data.loL) (fun t=>t.data.hiL) r.lo h tiles=true)
    (checked : ∀ t∈tiles,geometry r job lev cut t=true ∧ fees bits t=true ∧
      ∀ p, ∑ k∈Icc 1 t.price.order, gridTerm p t.price.order k ≤ (t.data.moment p:ℝ))
    (n : ℕ) (hn : 1≤n) (hc : r.Contains (logX n)) (upper : logX n≤(h:ℝ)) :
    job.model.paysOscillation r n job.block := by
  obtain ⟨t,mem,l,u⟩ := coversSlabs_sound _ _ _ _ _ cover _ hc.1 upper
  obtain ⟨g,f,m⟩ := checked t mem
  obtain ⟨model,frame⟩ := Bool.and_eq_true_iff.mp g
  simp only [fees,Bool.and_eq_true] at f
  exact actualAt bits r job lev cut t.price t.data pe rosser fourier ha deg (of_decide_eq_true model)
    frame f.1.1 f.1.2 f.2.1 f.2.2 m n hn hc l u
#print axioms through
end
end K1Next.Wide.FrequencyPrecision

