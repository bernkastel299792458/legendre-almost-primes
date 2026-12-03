import RayOddMasses
namespace K1Next.Wide.RayOdd
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Interval G28 H28 Finset Real
noncomputable section
set_option maxHeartbeats 1500000

def ratSlope (outer : Bool) (u s phi p q extra : ℚ) : ℚ :=
  if outer then u*p+s*q+phi-1/2+extra else u*q+s*p+phi-1/2+extra
theorem castSlope (outer : Bool) (u s phi p q extra : ℚ) :
    (ratSlope outer u s phi p q extra:ℝ)=slope outer u s phi p q extra := by
  cases outer <;> simp [ratSlope,slope]
def shape (r : BandRow) (j : BlockJob) (lev cut k : ℚ) (outer : Bool) : Bool :=
  let u:=r.tau*j.block.hi;let s:=r.tau*lev
  decide (j.model=.oddTree lev cut 463181 ∧ r.delta=0 ∧ r.tau ≤ 1 ∧
    0<j.block.lo ∧ j.block.lo ≤ j.block.hi ∧ 0 ≤ lev ∧ 0 ≤ k ∧ k ≤ 1 ∧
    0<oddAmplitude r j.block.lo ∧ oddAmplitude r j.block.lo ≤ 1 ∧
    24 ≤ r.tau*j.block.lo*4300 ∧ 10 ≤ s*4300 ∧ u ≤ 9/10 ∧ s ≤ 9/10 ∧
    u-1/2  ≤  -(1/100) ∧ u+s-k-1/2  ≤  -(3/500) ∧
    ratSlope outer u s 0 1 (1/2) 0  ≤  -(23/2000) ∧
    ratSlope outer u s 0 (1/2) 1 0  ≤  -(23/2000) ∧
    ratSlope outer u s (-1/2) (3/2) (3/2) 0  ≤  -(23/2000) ∧
    ratSlope outer u s (1/4) (1/4) (3/4) (k/4)  ≤  -(23/2000) ∧
    3/10000000 ≤ j.block.oscillation)

theorem oscillation (r : BandRow) (job : BlockJob) (lev cut k : ℚ) (outer : Bool)
    (pe : LegendreInputs.PrimeEstimates) (ha : r.Admissible) (dg : r.DegreeOK)
    (test : shape r job lev cut k outer=true) (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n))
    (tt : 4300 ≤ logX n) : job.model.paysOscillation r n job.block := by
  obtain ⟨model,hard,rt1,jlo,order,lp,kn,ko,a0,a1,tier,ten,lenQ,lenD,short,base,one,two,three,four,cap⟩ := of_decide_eq_true test
  let t := logX n
  let tau := (r.tau:ℝ)
  let u := tau*(job.block.hi:ℝ)
  let s := tau*(lev:ℝ)
  let ell := tau*t
  let x := ell*(job.block.lo:ℝ)
  let z := r.cut n cut
  let Y := r.cut n lev
  let alpha := (oddAmplitude r job.block.lo:ℝ)
  let Q := blockPrimes r n job.block
  let w := fun q=>(r.kernel n).W-(r.kernel n).w q
  let b := oddAxisCoeff 463181 z Y
  let v : OddSpectrum := ⟨outer,⌊exp ((k:ℝ)*t)⌋₊,1/10000000,1/10000000,1/10000000⟩
  have acFee : (v.ac:ℝ)=(1/10000000:ℝ) := by norm_num [v]
  have dcFee : (v.dc:ℝ)=(1/10000000:ℝ) := by norm_num [v]
  let den := oddPrimeDensity x (u*t) (x-7/10) x
  change 4300 ≤ t at tt
  have tp : 0<t := by linarith
  have taup : 0<tau := Rat.cast_pos.mpr ha.2.1
  have ta1 : tau ≤ 1 := by simpa only [u,s,tau,alpha,Rat.cast_mul,Rat.cast_sub,Rat.cast_add,Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using (Rat.cast_le (K:=ℝ)).mpr rt1
  have ep : 0<ell := mul_pos taup tp
  have j0 := (Rat.cast_pos (K:=ℝ)).mpr jlo
  have order' := (Rat.cast_le (K:=ℝ)).mpr order
  have lp' := (Rat.cast_nonneg (K:=ℝ)).mpr lp
  have kp := (Rat.cast_nonneg (K:=ℝ)).mpr kn
  have k1 : (k:ℝ) ≤ 1 := by exact_mod_cast ko
  have ap : 0<alpha := Rat.cast_pos.mpr a0
  have al : alpha ≤ 1 := by simpa only [u,s,tau,alpha,Rat.cast_mul,Rat.cast_sub,Rat.cast_add,Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using (Rat.cast_le (K:=ℝ)).mpr a1
  have hK : 1 ≤ v.order := Nat.le_floor (by simpa using one_le_exp (mul_nonneg kp tp.le))
  have nt : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have cutEq (c : ℚ) : r.cut n c=exp (ell*c) := by
    change exp ((r.tau:ℝ)*t)^(c:ℝ)=_;rw [rpow_def_of_pos (exp_pos _),log_exp]
  have hiEq : ell*(job.block.hi:ℝ)=u*t := by dsimp [u,ell];ring
  have leEq : ell*(lev:ℝ)=s*t := by dsimp [s,ell];ring
  have eql : exp (s*t)=Y := by rw [←leEq,←cutEq]
  have low : r.cut n job.block.lo = exp x := cutEq _
  have high : r.cut n job.block.hi = exp (u*t) := (cutEq _).trans (congrArg exp hiEq)
  have qrange : x ≤ u*t := by rw [←hiEq];exact mul_le_mul_of_nonneg_left order' ep.le
  have bounds (q : ℕ) (hq : q∈Q) : q.Prime ∧ exp x ≤ q ∧ (q:ℝ)<exp (u*t) := by
    obtain ⟨pq,lo⟩ := mem_filter.mp hq
    rw [←high,←low]
    exact ⟨(Nat.mem_primesBelow.mp pq).2,lo,Nat.lt_ceil.mp (Nat.mem_primesBelow.mp pq).1⟩
  have frame := (G21.band_geometry r n hn hc ha dg).1
  have aw (q : ℕ) (hq : q∈Q) : |w q| ≤ alpha := by
    obtain ⟨pq,lo⟩ := mem_filter.mp hq
    change |(r.kernel n).W-(r.kernel n).w q| ≤ _
    rw [abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
    exact amplitude_le r n q ⟨job.block.lo,job.block.hi,0,0,0⟩ frame (Nat.mem_primesBelow.mp pq).2.pos jlo.le lo
  have e0 : (24:ℝ) ≤ tau*(job.block.lo:ℝ)*4300 := by simpa only [u,s,tau,alpha,Rat.cast_mul,Rat.cast_sub,Rat.cast_add,Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using (Rat.cast_le (K:=ℝ)).mpr tier
  have x24 : 24 ≤ x := by
    dsimp only [x,ell]
    nlinarith only [e0,mul_le_mul_of_nonneg_left tt (mul_nonneg taup.le j0.le)]
  have s0 : 0 ≤ s := mul_nonneg taup.le lp'
  have u0 : 0 ≤ u := mul_nonneg taup.le (j0.le.trans order')
  have t10 : (10:ℝ) ≤ s*4300 := by simpa only [u,s,tau,alpha,Rat.cast_mul,Rat.cast_sub,Rat.cast_add,Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using (Rat.cast_le (K:=ℝ)).mpr ten
  have big : 1000 ≤ exp (s*t) := (by interval_cert 20 12 : (1000:ℝ)<exp 10).le.trans
    (exp_le_exp.mpr (t10.trans (mul_le_mul_of_nonneg_left tt s0)))
  have lh : u ≤ 9/10 := by simpa only [u,s,tau,alpha,Rat.cast_mul,Rat.cast_sub,Rat.cast_add,Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using (Rat.cast_le (K:=ℝ)).mpr lenQ
  have ld : s ≤ 9/10 := by simpa only [u,s,tau,alpha,Rat.cast_mul,Rat.cast_sub,Rat.cast_add,Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using (Rat.cast_le (K:=ℝ)).mpr lenD
  have nearQ : 1+u*t ≤ t := by nlinarith only [mul_le_mul_of_nonneg_right lh tp.le,tt]
  have nearD : 1+log (0.10331*Y) ≤ t := by
    rw [←eql,log_mul (by norm_num) (exp_pos _).ne',log_exp]
    nlinarith only [mul_le_mul_of_nonneg_right ld tp.le,tt,log_nonpos (by norm_num : (0:ℝ) ≤ 0.10331) (by norm_num)]
  have ratio := log_nonneg ((one_le_div (show 0<x by linarith only [x24])).mpr qrange)
  have sx : 0<x-7/10 := by linarith only [x24]
  have xp : 0<x := by linarith only [x24]
  have dn : 0 ≤ den := by
    change 0 ≤ min _ (min _ _)
    exact le_min (by norm_num) (le_min (by positivity) (by positivity))
  have du : den ≤ 1 := by
    change min (33/128:ℝ) _ ≤ 1
    exact (min_le_left ..).trans (by norm_num)
  have xEq : (n:ℝ)^2=exp t := (exp_log (pow_pos nt 2)).symm
  have nEq : (n:ℝ)=exp (t/2) := by
    dsimp [t,logX];rw [log_pow];norm_num;simpa using (exp_log nt).symm
  have massEq : r.unitMass n=2*n/ell := by unfold BandRow.unitMass;rw [hard]; push_cast;simp [ell,t,tau]
  have slopes (p q f e : ℚ) (cert : ratSlope outer (r.tau*job.block.hi) (r.tau*lev) f p q e ≤ -(23/2000)) :
      slope outer u s f p q e  ≤  -(23/2000) := by
    have c := (Rat.cast_le (K:=ℝ)).mpr cert
    simpa only [castSlope,Rat.cast_mul,Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat] using c
  have co := gridBound outer t u s k den alpha tau z Q LegendreP2.Assembly.rosserAPI tt kp k1 dn du ap.le al taup ta1
    (fun q hq=>⟨(bounds q hq).1.pos,(bounds q hq).2.2.le⟩) (by linarith only [big])
    (by simpa using slopes _ _ _ _ one) (by simpa using slopes _ _ _ _ two)
    (by simpa using slopes _ _ _ _ three) (by simpa using slopes _ _ _ _ four)
  dsimp only at co
  rw [←nEq,←xEq,eql] at co
  obtain ⟨N,box,fee,part,major,acBound⟩ := oddGridAt pe LegendreP2.Assembly.rosserAPI LegendreP2.Assembly.fourierAPI
    r job.block lev cut v n hn x (u*t) x (x-7/10) t alpha low high qrange (by linarith) le_rfl
    (by linarith) (by linarith only [log_two_lt_d9]) (by change 100≤Y;rw [←eql];linarith only [big]) nearQ nearD ap aw
    (by rw [massEq,acFee];exact co)
  have sm : u-1/2  ≤  -(1/100) := by simpa only [u,s,tau,alpha,Rat.cast_mul,Rat.cast_sub,Rat.cast_add,Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using (Rat.cast_le (K:=ℝ)).mpr short
  have bs : u+s-(k:ℝ)-1/2  ≤  -(3/500) := by simpa only [u,s,tau,alpha,Rat.cast_mul,Rat.cast_sub,Rat.cast_add,Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using (Rat.cast_le (K:=ℝ)).mpr base
  have ms := masses Q w t u s k tau z tt u0 taup ta1 LegendreP2.Assembly.rosserAPI (fun q hq=>(bounds q hq).2.2)
    (fun q hq=>(aw q hq).trans al) big sm bs
  dsimp only at ms
  rw [eql,←nEq] at ms
  obtain ⟨small,dc⟩ := ms
  let red := (oddModuli z).filter (128  ≤  ·)
  have dsum : (∑ d ∈ red, |b d|)  ≤  ∑ d ∈ oddModuli z, |b d| :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun d _ _ => abs_nonneg _)
  have prod (P M : Finset ℕ) : (∑ q ∈ P, |w q|)*(∑ d ∈ M, |b d|) =
      ∑ q ∈ P, ∑ d ∈ M, |w q| * |b d| := by rw [sum_mul];simp only [mul_sum]
  have total : (∑ i : Fin N, (∑ q ∈ (box i).left, |w q|)*(∑ d ∈ (box i).right, |b d|)) =
      (∑ q ∈ Q, |w q|)*(∑ d ∈ red, |b d|) := by
    simpa only [prod] using (part (fun q d=>|w q| * |b d|) (fun q d hb=>by change b d=0 at hb;simp [hb])).symm
  have dcBound : (∑ i : Fin N, (∑ q ∈ (box i).left, |w q|)*(∑ d ∈ (box i).right, |b d|) /
      ((v.order:ℝ)+1))  ≤  r.unitMass n*v.dc := by
    rw [←sum_div,total,massEq,dcFee]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left dsum (sum_nonneg (fun _ _=>abs_nonneg _))) (by positivity)).trans dc
  rw [model]
  apply oddTree_block_of_boxes LegendreP2.Assembly.fourierAPI _ _ _ _ _ _ _ hK hard univ box fee part
  · intro i _
    specialize major i
    split at major
    · exact major
    · exact frequencyMajorant_swap major
  · rw [sum_add_distrib]
    rw [acFee] at acBound
    rw [dcFee] at dcBound
    have first : (∑ q∈Q, |w q|)*64 ≤ r.unitMass n*(1/10000000) := by simpa only [massEq] using small
    have all := add_le_add first (add_le_add dcBound acBound)
    apply all.trans
    have c : (3/10000000:ℝ) ≤ job.block.oscillation := by simpa only [u,s,tau,alpha,Rat.cast_mul,Rat.cast_sub,Rat.cast_add,Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using (Rat.cast_le (K:=ℝ)).mpr cap
    have p : 0 ≤ r.unitMass n := by rw [massEq];positivity
    linarith only [mul_le_mul_of_nonneg_left c p]
#print axioms oscillation
end
end K1Next.Wide.RayOdd
