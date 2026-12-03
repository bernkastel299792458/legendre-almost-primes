import RestrictedMoving
namespace PrimeAlternative.SharpDC
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Interval G28 Finset Real K1Next.Wide
noncomputable section
set_option maxHeartbeats 2500000

theorem clean {R : ℝ} (large : 26 ≤ log R) (pos : 0<R) :
    9/4*R+30*sqrt R ≤ 2.2501*R := by
  have threshold : (90000000000:ℝ) ≤ exp 26 := by apply le_of_lt; interval_cert 28 18
  have rho : (90000000000:ℝ) ≤ R := (threshold.trans (exp_le_exp.mpr large)).trans_eq (exp_log pos)
  have sq := sq_sqrt pos.le
  have lo : 300000 ≤ sqrt R := (le_sqrt (by norm_num) pos.le).mpr (by linarith only [rho])
  nlinarith only [sq,mul_le_mul_of_nonneg_right lo (sqrt_nonneg R)]

theorem norm (layout : SquareLayout) {R C : ℝ} (c1 : 1<C) (cr : C ≤ R) (large : 26 ≤ log R) :
    normBy layout (gramSupport R C) ≤ (2.2501*R/log C)^2 := by
  let S := gramSupport R C
  have r1 := c1.trans_le cr
  have pos := zero_lt_one.trans r1
  have lg := log_pos c1
  have closed : divClosed S := Q7.support_divClosed r1
  have cap (m : ℕ) (mem : m∈S) : (m:ℝ) ≤ R :=
    (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp mem).1)).le
  have clean := clean large pos
  have subset : gramSupport C C ⊆ S := by
    intro m hm; obtain ⟨bound,rest⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr ((Nat.lt_ceil.mp (mem_range.mp bound)).trans_le cr)),rest⟩
  have G : log C ≤ gram S := (G13.full_gram C c1.le).1.trans
    (sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => by positivity))
  cases layout with
  | lcm =>
    change (∑ l∈lcmSupport S, |lcmCoeff S (selbergCoeff S) l|) ≤ _
    rw [div_pow,le_div_iff₀ (sq_pos_of_pos lg),mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ lg.le G 2) (sum_nonneg fun _ _ => abs_nonneg _)).trans
      ((K1Next.Parity.parityMoment S R closed pos.le cap).trans (pow_le_pow_left₀ (by positivity) clean 2))
  | ge =>
    change (∑ d∈S, |selbergCoeff S d|)^2 ≤ _
    apply pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) _ 2
    apply (le_div_iff₀ lg).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right G (sum_nonneg fun _ _ => abs_nonneg _)).trans
      ((coeffNorm S R pos.le closed cap).trans clean)

def sharpPrice (r : BandRow) (b : OuterBlock) (rad cut kappa : ℚ) : ℚ :=
  oddAmplitude r b.lo*qRate r b*(22501/10000)^2/(2*cut^2*(r.tau*r.lo))*
    (expPoint 20 (dcGap r b rad kappa*r.lo)).hi
def check (r : BandRow) (b : OuterBlock) (rad cut kappa cap : ℚ) : Bool :=
  decide (r.delta=0 ∧ 0<b.lo ∧ b.lo ≤ b.hi ∧ 23 ≤ r.tau*r.lo*b.lo ∧ 0<rad ∧ 0<cut ∧ cut ≤ rad ∧
    26 ≤ r.tau*r.lo*rad ∧ 0 ≤ kappa ∧ dcGap r b rad kappa ≤ 0 ∧ sharpPrice r b rad cut kappa ≤ cap)

private theorem normalizeRestricted (T L y v w k A P : ℝ) (e : 0<T*L) (vr : 0<w) :
    (exp ((T*L)*y)*P*A)*(2.2501*exp ((T*L)*v)/(w*(T*L)))^2/exp (k*L) =
      (2*exp (L/2)/(T*L))*(A*P*2.2501^2/(2*w^2*(T*L))*exp ((T*(y+2*v)-1/2-k)*L)) := by
  rw [show (T*(y+2*v)-1/2-k)*L = (T*L)*y+((T*L)*v+(T*L)*v)-L/2-k*L by ring]
  rw [exp_sub,exp_sub,exp_add,exp_add]
  field_simp [e.ne',vr.ne']
  <;> ring

theorem payment (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (ha : r.Admissible)
    (degree : r.DegreeOK) (b : OuterBlock) (rad cut kappa cap : ℚ) (checked : check r b rad cut kappa cap=true)
    (layout : SquareLayout) (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n)) :
    restrictedDC layout r n b rad cut (freqOrder kappa n) ≤ r.unitMass n*(cap:ℝ) := by
  obtain ⟨hard,blo,span,tier,rr,cpos,cr,large,kk,gap,fee⟩ := of_decide_eq_true checked
  let L := logX n
  let T := (r.tau:ℝ)
  let ell := T*L
  let R := r.cut n rad
  let C := r.cut n cut
  let S := gramSupport R C
  let A := (oddAmplitude r b.lo:ℝ)
  let P := (qRate r b:ℝ)
  let d := (dcGap r b rad kappa:ℝ)
  let ell0 := (r.tau:ℝ)*r.lo
  have nt : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have tp : 0<T := Rat.cast_pos.mpr ha.2.1
  have lp : 0<L := (Rat.cast_pos.mpr ha.1).trans_le hc.1
  have e0p : 0<ell0 := mul_pos tp (Rat.cast_pos.mpr ha.1)
  have ep : 0<ell := mul_pos tp lp
  have lower : ell0 ≤ ell := mul_le_mul_of_nonneg_left hc.1 tp.le
  have vr : 0<(rad:ℝ) := Rat.cast_pos.mpr rr
  have cutR : R=exp (ell*(rad:ℝ)) := by
    change exp _ ^ (rad:ℝ) = _; rw [rpow_def_of_pos (exp_pos _),log_exp]
  have rBig : 1<R := cutR ▸ one_lt_exp_iff.mpr (mul_pos ep vr)
  have lg : log R=(rad:ℝ)*ell := by rw [cutR,log_exp,mul_comm]
  have key := (Rat.cast_le (K:=ℝ)).mpr large
  push_cast at key
  have rlarge : 26 ≤ log R := by rw [lg,mul_comm]; exact key.trans (mul_le_mul_of_nonneg_right lower vr.le)
  have cp : 0<(cut:ℝ) := Rat.cast_pos.mpr cpos
  have cutC : C=exp (ell*(cut:ℝ)) := by
    change exp _ ^ (cut:ℝ) = _; rw [rpow_def_of_pos (exp_pos _),log_exp]
  have lgC : log C=(cut:ℝ)*ell := by rw [cutC,log_exp,mul_comm]
  have c1 : 1<C := cutC ▸ one_lt_exp_iff.mpr (mul_pos ep cp)
  have cR : C ≤ R := by rw [cutC,cutR];exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr cr) ep.le)
  have norm := norm layout c1 cR rlarge
  have hk := (G21.band_geometry r n hn hc ha degree).1
  have price := weightedPrimes pe r n b L ell hk rfl rfl ha hc.1 blo span tier
  let M := ∑ q∈blockPrimes r n b, |squareWeight r n 1 q|
  have massPositive : 0 ≤ M := sum_nonneg fun _ _ => abs_nonneg _
  have positive : 0 ≤ normBy layout S := by cases layout <;> first | exact sum_nonneg fun _ _ => abs_nonneg _ | exact sq_nonneg _
  have aw : 0 ≤ A := by dsimp [A,oddAmplitude];push_cast; exact sub_nonneg.mpr (min_le_left _ _)
  have qq : 0 ≤ P := by
    dsimp [P,qRate];push_cast
    have bl := (Rat.cast_pos (K:=ℝ)).mpr blo
    have bh := bl.trans_le (Rat.cast_le.mpr span)
    apply le_min
    · apply add_nonneg (sub_nonneg.mpr ((one_le_div bl).mpr (Rat.cast_le.mpr span))) (by positivity)
    · positivity
  have pk := (exp_pos ((kappa:ℝ)*L))
  have ord : exp ((kappa:ℝ)*L) ≤ (freqOrder kappa n:ℝ)+1 := by
    have v : exp ((kappa:ℝ)*L) ≤ (freqOrder kappa n:ℝ) := Nat.le_ceil _
    linarith only [v]
  have product := mul_le_mul price norm positive ((massPositive.trans price))
  have bounded := div_le_div_of_nonneg_right product (show 0 ≤ (freqOrder kappa n:ℝ)+1 by positivity)
  rw [← restrictedFactor] at bounded
  have comparison := div_le_div_of_nonneg_left (mul_nonneg (massPositive.trans price) (sq_nonneg (2.2501*R/log C))) pk ord
  have subs : restrictedDC layout r n b rad cut (freqOrder kappa n) ≤
      (2*exp (L/2)/ell)*(A*P*2.2501^2/(2*(cut:ℝ)^2*ell)*exp (d*L)) := by
    apply (bounded.trans comparison).trans_eq
    rw [lgC,cutR]
    rw [show d = T*((b.hi:ℝ)+2*(rad:ℝ))-1/2-kappa by dsimp [d,T,dcGap];push_cast;rfl]
    exact normalizeRestricted T L b.hi rad cut kappa A P ep cp
  have dneg : d ≤ 0 := Rat.cast_nonpos.mpr gap
  have ex := (expPoint_sound 20 (dcGap r b rad kappa*r.lo)).2
  push_cast at ex
  have Eg := (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hc.1 dneg)).trans ex
  have mult0 : 0 ≤ A*P*2.2501^2 := by positivity
  have reduced : A*P*2.2501^2/(2*(cut:ℝ)^2*ell) ≤ A*P*2.2501^2/(2*(cut:ℝ)^2*ell0) :=
    div_le_div_of_nonneg_left mult0 (by positivity) (mul_le_mul_of_nonneg_left lower (by positivity))
  have coeff := (Rat.cast_le (K:=ℝ)).mpr fee
  unfold sharpPrice at coeff
  push_cast at coeff
  rw [show (22501/10000:ℝ)=2.2501 by norm_num] at coeff
  have leFee : A*P*2.2501^2/(2*(cut:ℝ)^2*ell)*exp (d*L) ≤ (cap:ℝ) :=
    (mul_le_mul reduced Eg (exp_pos _).le (by positivity)).trans coeff
  have x : exp (L/2) = n := by
    change exp (log ((n:ℝ)^2)/2) = n
    rw [log_pow]; norm_num; simpa using exp_log nt
  exact subs.trans (by
    have h := mul_le_mul_of_nonneg_left leFee (show 0 ≤ 2*exp (L/2)/ell by positivity)
    rw [x] at h ⊢
    simpa only [BandRow.unitMass,hard,Rat.cast_zero,sub_zero,one_mul] using h)


theorem oscillation (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (ha : r.Admissible)
    (degree : r.DegreeOK) (j : BlockJob) (rad cut kappa cap : ℚ) (model : j.model = .square rad cut 1)
    (checked : check r j.block rad cut kappa cap=true) (layout : SquareLayout)
    (nonzero : RestrictedNonzero layout r j.block rad cut kappa cap) : OscillationJob r j := by
  intro n hn hc
  have dc := payment pe r ha degree j.block rad cut kappa cap checked layout n hn hc
  have ac := nonzero n hn hc
  obtain ⟨hard,_,_,_,_,_,_,_,kk,_⟩ := of_decide_eq_true checked
  have Lpos := ((Rat.cast_pos (K:=ℝ)).mpr ha.1).trans_le hc.1
  have big : 1 ≤ freqOrder kappa n := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (exp_pos _))
  let Q := blockPrimes r n j.block
  let S := gramSupport (r.cut n rad) (r.cut n cut)
  let w := squareWeight r n 1
  let K := freqOrder kappa n
  have finish {ι : Type} (sig : HardSignal ι) (e : ι ≃ ℕ)
      (d : sig.dc K ≤ r.unitMass n*cap)
      (a : sig.ac ((n:ℝ)^2) (2*n) K ≤ r.unitMass n*(j.block.oscillation-cap:ℚ)) :
      sig.error ((n:ℝ)^2) (2*n) ≤ r.unitMass n*j.block.oscillation := by
    apply (le_abs_self _).trans ((sig.original_bound e Assembly.fourierAPI _ _ _ big).trans _)
    push_cast at a
    linarith only [d,a]
  change (∑ q∈Q, j.model.remainderAt r n q) ≤ _
  rw [model,lcmSignal_error r n j.block rad cut 1 hard]
  cases layout
  · exact finish (lcmSignal Q S w) Nat.pairEquiv dc ac
  · rw [tripleSignal_error H25.squareAPI]
    exact finish (tripleSignal Q S w) (((Equiv.refl ℕ).prodCongr Nat.pairEquiv).trans Nat.pairEquiv) dc ac

#print axioms oscillation
end
end PrimeAlternative.SharpDC
