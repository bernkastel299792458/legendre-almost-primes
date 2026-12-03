import RestrictedNorm
import WideDC
namespace K1Next.Wide
open LegendreP2.Skeleton LegendreP2.Proofs G28 Finset Real LegendreP2.Interval
noncomputable section
set_option maxHeartbeats 2500000
def restrictedPrice (r : BandRow) (b : OuterBlock) (rad cut kappa : ℚ) : ℚ :=
  oddAmplitude r b.lo*qRate r b*(226/100)^2/(2*cut^2*(r.tau*r.lo))*
    (expPoint 20 (dcGap r b rad kappa*r.lo)).hi
def restrictedOK (r : BandRow) (b : OuterBlock) (rad cut kappa cap : ℚ) : Bool :=
  decide (r.delta=0 ∧ 0<b.lo ∧ b.lo ≤ b.hi ∧ 23 ≤ r.tau*r.lo*b.lo ∧ 0<rad ∧ 0<cut ∧ cut ≤ rad ∧
    18 ≤ r.tau*r.lo*rad ∧ 0 ≤ kappa ∧ dcGap r b rad kappa ≤ 0 ∧ restrictedPrice r b rad cut kappa ≤ cap)

private theorem normalizeRestricted (T L y v w k A P : ℝ) (e : 0<T*L) (vr : 0<w) :
    (exp ((T*L)*y)*P*A)*(2.26*exp ((T*L)*v)/(w*(T*L)))^2/exp (k*L) =
      (2*exp (L/2)/(T*L))*(A*P*2.26^2/(2*w^2*(T*L))*exp ((T*(y+2*v)-1/2-k)*L)) := by
  rw [show (T*(y+2*v)-1/2-k)*L = (T*L)*y+((T*L)*v+(T*L)*v)-L/2-k*L by ring]
  rw [exp_sub,exp_sub,exp_add,exp_add]
  field_simp [e.ne',vr.ne']
  <;> ring

theorem restrictedPayment (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (ha : r.Admissible)
    (degree : r.DegreeOK) (b : OuterBlock) (rad cut kappa cap : ℚ) (checked : restrictedOK r b rad cut kappa cap=true)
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
  have rlarge : 18 ≤ log R := by rw [lg,mul_comm]; exact key.trans (mul_le_mul_of_nonneg_right lower vr.le)
  have cp : 0<(cut:ℝ) := Rat.cast_pos.mpr cpos
  have cutC : C=exp (ell*(cut:ℝ)) := by
    change exp _ ^ (cut:ℝ) = _; rw [rpow_def_of_pos (exp_pos _),log_exp]
  have lgC : log C=(cut:ℝ)*ell := by rw [cutC,log_exp,mul_comm]
  have c1 : 1<C := cutC ▸ one_lt_exp_iff.mpr (mul_pos ep cp)
  have cR : C ≤ R := by rw [cutC,cutR];exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr cr) ep.le)
  have norm := restrictedNorm layout c1 cR rlarge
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
  have comparison := div_le_div_of_nonneg_left (mul_nonneg (massPositive.trans price) (sq_nonneg (2.26*R/log C))) pk ord
  have subs : restrictedDC layout r n b rad cut (freqOrder kappa n) ≤
      (2*exp (L/2)/ell)*(A*P*2.26^2/(2*(cut:ℝ)^2*ell)*exp (d*L)) := by
    apply (bounded.trans comparison).trans_eq
    rw [lgC,cutR]
    rw [show d = T*((b.hi:ℝ)+2*(rad:ℝ))-1/2-kappa by dsimp [d,T,dcGap];push_cast;rfl]
    exact normalizeRestricted T L b.hi rad cut kappa A P ep cp
  have dneg : d ≤ 0 := Rat.cast_nonpos.mpr gap
  have ex := (expPoint_sound 20 (dcGap r b rad kappa*r.lo)).2
  push_cast at ex
  have Eg := (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hc.1 dneg)).trans ex
  have mult0 : 0 ≤ A*P*2.26^2 := by positivity
  have reduced : A*P*2.26^2/(2*(cut:ℝ)^2*ell) ≤ A*P*2.26^2/(2*(cut:ℝ)^2*ell0) :=
    div_le_div_of_nonneg_left mult0 (by positivity) (mul_le_mul_of_nonneg_left lower (by positivity))
  have coeff := (Rat.cast_le (K:=ℝ)).mpr fee
  unfold restrictedPrice at coeff
  push_cast at coeff
  rw [show (226/100:ℝ)=2.26 by norm_num] at coeff
  have leFee : A*P*2.26^2/(2*(cut:ℝ)^2*ell)*exp (d*L) ≤ (cap:ℝ) :=
    (mul_le_mul reduced Eg (exp_pos _).le (by positivity)).trans coeff
  have x : exp (L/2) = n := by
    change exp (log ((n:ℝ)^2)/2) = n
    rw [log_pow]; norm_num; simpa using exp_log nt
  exact subs.trans (by
    have h := mul_le_mul_of_nonneg_left leFee (show 0 ≤ 2*exp (L/2)/ell by positivity)
    rw [x] at h ⊢
    simpa only [BandRow.unitMass,hard,Rat.cast_zero,sub_zero,one_mul] using h)


#print axioms restrictedPayment
end
end K1Next.Wide
