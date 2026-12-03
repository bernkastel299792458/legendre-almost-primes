import WideDCNorm
namespace K1Next.Wide
open LegendreP2.Skeleton LegendreP2.Proofs G28 Finset Real LegendreP2.Interval
noncomputable section
set_option maxHeartbeats 2500000

def qRate (r : BandRow) (b : OuterBlock) : ℚ :=
  min (b.hi/b.lo-1+(42/100)/(r.tau*r.lo*b.lo)^3) ((63/50)/(r.tau*r.lo*b.hi))
def dcGap (r : BandRow) (b : OuterBlock) (rad kappa : ℚ) : ℚ :=
  r.tau*(b.hi+2*rad)-1/2-kappa
def dcPrice (r : BandRow) (b : OuterBlock) (rad kappa : ℚ) : ℚ :=
  oddAmplitude r b.lo*qRate r b*(226/100)^2/(2*rad^2*(r.tau*r.lo))*
    (expPoint 20 (dcGap r b rad kappa*r.lo)).hi
def dcOK (r : BandRow) (b : OuterBlock) (rad kappa cap : ℚ) : Bool :=
  decide (r.delta=0 ∧ 0<b.lo ∧ b.lo ≤ b.hi ∧ 23 ≤ r.tau*r.lo*b.lo ∧ 0<rad ∧
    18 ≤ r.tau*r.lo*rad ∧ 0 ≤ kappa ∧ dcGap r b rad kappa ≤ 0 ∧ dcPrice r b rad kappa ≤ cap)

theorem weightedPrimes (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (n : ℕ)
    (b : OuterBlock) (L ell : ℝ) (hk : (r.kernel n).Valid) (el : ell=(r.tau:ℝ)*L)
    (wn : L=logX n) (ha : r.Admissible) (left : (r.lo:ℝ) ≤ L)
    (blo : 0<b.lo) (span : b.lo ≤ b.hi) (tier : 23 ≤ r.tau*r.lo*b.lo) :
    (∑ q∈blockPrimes r n b, |squareWeight r n 1 q|) ≤
      exp (ell*(b.hi:ℝ))*(qRate r b:ℝ)*(oddAmplitude r b.lo:ℝ) := by
  let lo := r.tau*r.lo
  have bl := (Rat.cast_pos (K:=ℝ)).mpr blo
  have ho := (Rat.cast_le (K:=ℝ)).mpr span
  have ep : 0<(lo:ℝ) := by dsimp [lo]; push_cast; exact mul_pos (Rat.cast_pos.mpr ha.2.1) (Rat.cast_pos.mpr ha.1)
  have ele : (lo:ℝ) ≤ ell := by dsimp [lo];push_cast;rw [el]; exact mul_le_mul_of_nonneg_left left (Rat.cast_nonneg.mpr ha.2.1.le)
  have large := (Rat.cast_le (K:=ℝ)).mpr tier
  have tier' : 23 ≤ (lo:ℝ)*(b.lo:ℝ) := by simpa only [Rat.cast_ofNat,Rat.cast_mul,lo] using large
  have counted := expBlock_qnorm pe lo ell b.lo b.hi ep ele bl ho tier'
  have ratio : log ((b.hi:ℝ)/b.lo) ≤ (b.hi:ℝ)/b.lo-1 :=
    log_le_sub_one_of_pos (div_pos (bl.trans_le ho) bl)
  have cut (v : ℚ) : r.cut n v = exp (ell*(v:ℝ)) := by
    change exp _ ^ (v:ℝ) = _; rw [rpow_def_of_pos (exp_pos _),log_exp,el,wn]
  have count : ((blockPrimes r n b).card:ℝ) ≤ exp (ell*(b.hi:ℝ))*(qRate r b:ℝ) := by
    unfold blockPrimes
    rw [cut,cut]
    apply counted.trans
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    unfold qRate; push_cast
    dsimp [lo]; push_cast
    apply min_le_min _ le_rfl
    exact add_le_add_left ratio _
  let A := (oddAmplitude r b.lo:ℝ)
  have aw (q : ℕ) (hq : q∈blockPrimes r n b) : |squareWeight r n 1 q| ≤ A := by
    obtain ⟨p,loq⟩ := mem_filter.mp hq
    have qp := (Nat.mem_primesBelow.mp p).2.pos
    have nonn : 0 ≤ (r.kernel n).W-(r.kernel n).w q := sub_nonneg.mpr (min_le_left _ _)
    simp only [squareWeight,Rat.cast_one,mul_one,abs_of_nonneg nonn]
    exact amplitude_le r n q ⟨b.lo,b.hi,0,0,0⟩ hk qp blo.le loq
  have Anon : 0 ≤ A := by
    dsimp [A,oddAmplitude];push_cast
    exact sub_nonneg.mpr (min_le_left _ _)
  calc _ ≤ ∑ _q∈blockPrimes r n b,A := sum_le_sum aw
       _ = ((blockPrimes r n b).card:ℝ)*A := by simp
       _ ≤ _ := mul_le_mul_of_nonneg_right count Anon

private theorem normalizeDC (T L y v k A P : ℝ) (e : 0<T*L) (vr : 0<v) :
    (exp ((T*L)*y)*P*A)*(2.26*exp ((T*L)*v)/(v*(T*L)))^2/exp (k*L) =
      (2*exp (L/2)/(T*L))*(A*P*2.26^2/(2*v^2*(T*L))*exp ((T*(y+2*v)-1/2-k)*L)) := by
  rw [show (T*(y+2*v)-1/2-k)*L = (T*L)*y+((T*L)*v+(T*L)*v)-L/2-k*L by ring]
  rw [exp_sub,exp_sub,exp_add,exp_add]
  field_simp [e.ne',vr.ne']
  <;> ring

theorem originalDC (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (ha : r.Admissible)
    (degree : r.DegreeOK) (b : OuterBlock) (rad kappa cap : ℚ) (checked : dcOK r b rad kappa cap=true)
    (layout : SquareLayout) (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n)) :
    squareDC layout r n b rad (freqOrder kappa n) ≤ r.unitMass n*(cap:ℝ) := by
  obtain ⟨hard,blo,span,tier,rr,large,kk,gap,fee⟩ := of_decide_eq_true checked
  let L := logX n
  let T := (r.tau:ℝ)
  let ell := T*L
  let R := r.cut n rad
  let S := gramSupport R R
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
  have cut : R=exp (ell*(rad:ℝ)) := by
    change exp _ ^ (rad:ℝ) = _; rw [rpow_def_of_pos (exp_pos _),log_exp]
  have rBig : 1<R := cut ▸ one_lt_exp_iff.mpr (mul_pos ep vr)
  have lg : log R=(rad:ℝ)*ell := by rw [cut,log_exp,mul_comm]
  have key := (Rat.cast_le (K:=ℝ)).mpr large
  push_cast at key
  have rlarge : 18 ≤ log R := by rw [lg,mul_comm]; exact key.trans (mul_le_mul_of_nonneg_right lower vr.le)
  have norm := bothNorm layout rBig rlarge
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
  rw [← dcFactor] at bounded
  have comparison := div_le_div_of_nonneg_left (mul_nonneg (massPositive.trans price) (sq_nonneg (2.26*R/log R))) pk ord
  have subs : squareDC layout r n b rad (freqOrder kappa n) ≤
      (2*exp (L/2)/ell)*(A*P*2.26^2/(2*(rad:ℝ)^2*ell)*exp (d*L)) := by
    apply (bounded.trans comparison).trans_eq
    rw [lg,cut]
    rw [show d = T*((b.hi:ℝ)+2*(rad:ℝ))-1/2-kappa by dsimp [d,T,dcGap];push_cast;rfl]
    exact normalizeDC T L b.hi rad kappa A P ep vr
  have dneg : d ≤ 0 := Rat.cast_nonpos.mpr gap
  have ex := (expPoint_sound 20 (dcGap r b rad kappa*r.lo)).2
  push_cast at ex
  have Eg := (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hc.1 dneg)).trans ex
  have mult0 : 0 ≤ A*P*2.26^2 := by positivity
  have reduced : A*P*2.26^2/(2*(rad:ℝ)^2*ell) ≤ A*P*2.26^2/(2*(rad:ℝ)^2*ell0) :=
    div_le_div_of_nonneg_left mult0 (by positivity) (mul_le_mul_of_nonneg_left lower (by positivity))
  have coeff := (Rat.cast_le (K:=ℝ)).mpr fee
  unfold dcPrice at coeff
  push_cast at coeff
  rw [show (226/100:ℝ)=2.26 by norm_num] at coeff
  have leFee : A*P*2.26^2/(2*(rad:ℝ)^2*ell)*exp (d*L) ≤ (cap:ℝ) :=
    (mul_le_mul reduced Eg (exp_pos _).le (by positivity)).trans coeff
  have x : exp (L/2) = n := by
    change exp (log ((n:ℝ)^2)/2) = n
    rw [log_pow]; norm_num; simpa using exp_log nt
  exact subs.trans (by
    have h := mul_le_mul_of_nonneg_left leFee (show 0 ≤ 2*exp (L/2)/ell by positivity)
    rw [x] at h ⊢
    simpa only [BandRow.unitMass,hard,Rat.cast_zero,sub_zero,one_mul] using h)

#print axioms originalDC
end
end K1Next.Wide
