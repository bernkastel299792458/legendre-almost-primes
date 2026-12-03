import LegendreP2.Proofs.H28.FreqSpatialChecker
import LegendreP2.Proofs.H28.FreqWholeMass
import LegendreP2.Proofs.G21.Band

/-! Hard F-ROS checker for any bounded row with the common tagged tree.
Its data names the interval, amplitude, prime depth, three frequency
moments and the three portions of the original whole-block grant. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton LegendreP2.Proofs.G28 Finset
noncomputable section

def OddIntervalData.localCheck (D : OddIntervalData) (r : BandRow) (j : OuterBlock)
    (level : ℚ) (v : OddSpectrum) : Bool := decide
  (r.tau = D.tau ∧ r.delta = 0 ∧
   j.lo = D.qlo ∧ j.hi = D.qhi ∧ level = D.level ∧ oddAmplitude r j.lo = D.amplitude ∧
   0 < D.loL ∧ 0 < D.tau ∧ 0 < D.qlo ∧ D.qlo ≤ D.qhi ∧ 0 < D.amplitude ∧
   1 ≤ v.order ∧ D.tau*D.hiL*(D.qhi-D.qlo) < (69/100)*D.depth ∧
   23 ≤ D.tau*D.loL*D.qlo - 7/10 ∧ 0 ≤ level ∧ 10 ≤ D.tau*D.loL*level ∧
   1+D.tau*D.hiL*D.qhi ≤ D.hiL ∧ 1+D.tau*D.hiL*level ≤ D.hiL ∧
   0 ≤ D.flat ∧ 0 ≤ D.inverse ∧ 0 ≤ D.fourth ∧
   v.small+(v.dc+v.ac) ≤ j.oscillation)

def OddIntervalData.rowCheck (D : OddIntervalData) (r : BandRow) (j : OuterBlock)
    (level : ℚ) (v : OddSpectrum) : Bool :=
  decide (r.lo = D.loL ∧ r.hi = some D.hiL) && D.localCheck r j level v

theorem checkedOddAt (r : BandRow) (job : BlockJob) (lev cut : ℚ) (v : OddSpectrum)
    (D : OddIntervalData) (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI)
    (adm : r.Admissible) (degree : r.DegreeOK)
    (model : job.model = .oddTree lev cut 463181)
    (frame : D.localCheck r job.block lev v = true)
    (density : checkDensity D = true) (check : checkOddInterval D v = true)
    (shortFee : wholeFeeCheck D v false = true) (baseFee : wholeFeeCheck D v true = true)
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
  have cost := priceGridAt D v rs t z Q lo hi tp tau0 qlo0 order amp0.le hK width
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
  have masses := checkedWholeFees D v rs Q w t z lo hi lo0 tau0 amp0.le count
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

theorem checkedOddRowBlock (r : BandRow) (job : BlockJob) (lev cut : ℚ) (v : OddSpectrum)
    (D : OddIntervalData) (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI)
    (adm : r.Admissible) (degree : r.DegreeOK)
    (model : job.model = .oddTree lev cut 463181)
    (frame : D.rowCheck r job.block lev v = true)
    (density : checkDensity D = true) (check : checkOddInterval D v = true)
    (shortFee : wholeFeeCheck D v false = true) (baseFee : wholeFeeCheck D v true = true)
    (mom : ∀ p, ∑ k ∈ Icc 1 v.order, gridTerm p v.order k ≤ (D.moment p:ℝ)) :
    OscillationJob r job := by
  obtain ⟨ends,localFrame⟩ := Bool.and_eq_true_iff.mp frame
  obtain ⟨left,right⟩ := of_decide_eq_true ends
  intro n hn hc
  apply checkedOddAt r job lev cut v D pe rs f adm degree model localFrame density check
    shortFee baseFee mom n hn hc
  · rw [← left]; exact hc.1
  · exact hc.2 _ (by simp [right])

#print axioms checkedOddAt
#print axioms checkedOddRowBlock
end
end LegendreP2.Proofs.H28
