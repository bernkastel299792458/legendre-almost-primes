import WideOddSignal
namespace K1Next.Wide
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs G28 Finset Real LegendreP2.Interval
noncomputable section
set_option maxHeartbeats 2500000

def oddGap (r : BandRow) (b : OuterBlock) (lev kappa : ℚ) : ℚ := r.tau*(b.hi+lev)-1/2-kappa
def oddDCPrice (r : BandRow) (b : OuterBlock) (lev kappa : ℚ) : ℚ :=
  oddAmplitude r b.lo*qRate r b*(51/100)*(10331/100000)*(r.tau*r.lo)/2*
    (expPoint 20 (oddGap r b lev kappa*r.lo)).hi
def oddDCOK (r : BandRow) (b : OuterBlock) (lev kappa cap : ℚ) : Bool :=
  decide (r.delta=0 ∧ 0<b.lo ∧ b.lo ≤ b.hi ∧ 23 ≤ r.tau*r.lo*b.lo ∧ 0<lev ∧
    10 ≤ r.tau*r.lo*lev ∧ 0 ≤ kappa ∧ 1 ≤ -(oddGap r b lev kappa)*r.lo ∧
    oddDCPrice r b lev kappa ≤ cap)

theorem oddDCpaid (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (ha : r.Admissible) (degree : r.DegreeOK)
    (b : OuterBlock) (lev cut kappa cap : ℚ) (ck : oddDCOK r b lev kappa cap=true)
    (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n)) :
    (oddSignal r n b lev cut).dc (freqOrder kappa n) ≤ r.unitMass n*(cap:ℝ) := by
  obtain ⟨hard,bl,span,tier,lp,large,kap,gap,fee⟩ := of_decide_eq_true ck
  let L := logX n
  let T := (r.tau:ℝ)
  let ell := T*L
  let g := (oddGap r b lev kappa:ℝ)
  let A := (oddAmplitude r b.lo:ℝ)
  let P := (qRate r b:ℝ)
  let Y := r.cut n lev
  let F := (51/100:ℝ)*(10331/100000)
  have nt : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have tpos : 0<T := Rat.cast_pos.mpr ha.2.1
  have lpos : 0<L := (Rat.cast_pos.mpr ha.1).trans_le hc.1
  have ep : 0<ell := mul_pos tpos lpos
  have vr : 0<(lev:ℝ) := Rat.cast_pos.mpr lp
  have yexp : Y=exp (ell*(lev:ℝ)) := by
    change exp _ ^ (lev:ℝ) = _;rw [rpow_def_of_pos (exp_pos _),log_exp]
  have qbound := weightedPrimes pe r n b L ell (G21.band_geometry r n hn hc ha degree).1 rfl rfl ha hc.1 bl span tier
  have qp : 0 ≤ exp (ell*(b.hi:ℝ))*P*A := (sum_nonneg fun _ _=>abs_nonneg _).trans qbound
  have ap : 0 ≤ P*A := nonneg_of_mul_nonneg_right (by simpa [mul_assoc] using qp) (exp_pos (ell*(b.hi:ℝ)))
  have l0 := (Rat.cast_le (K:=ℝ)).mpr large
  push_cast at l0
  have ybig : (1000:ℝ) ≤ Y := by
    rw [yexp]
    have thresh : (1000:ℝ)<exp 10 := by interval_cert 20 12
    exact thresh.le.trans (exp_le_exp.mpr (l0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc.1 tpos.le) vr.le)))
  have mass := oddAxis_mass Assembly.rosserAPI (r.cut n cut) Y ybig
  have inner : (∑ d∈oddModuli (r.cut n cut), |oddAxisCoeff 463181 (r.cut n cut) Y d|) ≤ F*Y := by
    apply mass.trans_eq; dsimp [F]; ring
  have mul := mul_le_mul qbound inner (sum_nonneg fun _ _=>abs_nonneg _) qp
  let K := freqOrder kappa n
  have ord : exp ((kappa:ℝ)*L) ≤ (K:ℝ)+1 := by
    have h : exp ((kappa:ℝ)*L) ≤ (K:ℝ) := Nat.le_ceil _
    linarith only [h]
  have mnn : 0 ≤ (exp (ell*(b.hi:ℝ))*P*A)*(F*Y) :=
    mul_nonneg qp (mul_nonneg (by norm_num [F]) (by rw [yexp];positivity))
  have pay := (div_le_div_of_nonneg_right mul (show 0 ≤ (K:ℝ)+1 by positivity)).trans
    (div_le_div_of_nonneg_left mnn (exp_pos _) ord)
  rw [←oddDCFactor] at pay
  have shape : (exp (ell*(b.hi:ℝ))*P*A)*(F*Y)/exp ((kappa:ℝ)*L) =
      2*exp (L/2)/ell*((P*A*F*T/2)*L*exp (g*L)) := by
    rw [yexp,show g*L=ell*(b.hi:ℝ)+ell*(lev:ℝ)-L/2-(kappa:ℝ)*L by dsimp [g,oddGap,ell,T];push_cast;ring,
      exp_sub,exp_sub,exp_add]
    dsimp [ell];field_simp
  rw [shape] at pay
  have line := (Rat.cast_le (K:=ℝ)).mpr gap
  push_cast at line
  have gn : 0 ≤ -g := nonneg_of_mul_nonneg_left (by linarith only [line] : 0≤(-g)*(r.lo:ℝ)) (Rat.cast_pos.mpr ha.1)
  have pn : 0 ≤ P*A*F*T/2 := by apply div_nonneg (mul_nonneg (mul_nonneg ap (by norm_num [F])) tpos.le) (by norm_num)
  have tail := G26.tail_power (P*A*F*T/2) (-g) r.lo L 1 pn gn (Rat.cast_pos.mpr ha.1) hc.1 (by simpa [g] using line)
  simp only [pow_one,neg_neg] at tail
  have upper := (expPoint_sound 20 (oddGap r b lev kappa*r.lo)).2
  push_cast at upper
  have pay0 := tail.trans (mul_le_mul_of_nonneg_left upper (mul_nonneg pn (Rat.cast_nonneg.mpr ha.1.le)))
  have rat := (Rat.cast_le (K:=ℝ)).mpr fee
  unfold oddDCPrice at rat;push_cast at rat
  have fee' : (P*A*F*T/2)*L*exp (g*L) ≤ (cap:ℝ) := by
    apply pay0.trans
    simpa only [P,A,F,T] using (show (P*A*F*T/2)*(r.lo:ℝ)*(expPoint 20 (oddGap r b lev kappa*r.lo)).hi ≤ (cap:ℝ) by
      calc _ = _ := by dsimp [P,A,F,T];ring
           _ ≤ _ := rat)
  have fe := mul_le_mul_of_nonneg_left fee' (show 0 ≤ 2*exp (L/2)/ell by positivity)
  have x : exp (L/2) = n := by change exp (log ((n:ℝ)^2)/2)=n;rw [log_pow];norm_num; simpa using exp_log nt
  have fin := pay.trans fe
  rw [x] at fin
  simpa only [BandRow.unitMass,hard,Rat.cast_zero,sub_zero,one_mul] using fin

def OddNonzero (r : BandRow) (b : OuterBlock) (lev cut kappa cap : ℚ) : Prop :=
  OnRow r fun n => shiftedAC (oddSignal r n b lev cut) ((n:ℝ)^2) (2*n) (1/2) (freqOrder kappa n)
    ≤ r.unitMass n*(b.oscillation-cap:ℚ)

theorem oddOsc (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (ha : r.Admissible) (degree : r.DegreeOK)
    (j : BlockJob) (lev cut kappa cap : ℚ) (m : j.model=.oddTree lev cut 463181)
    (ck : oddDCOK r j.block lev kappa cap=true) (ac : OddNonzero r j.block lev cut kappa cap) : OscillationJob r j := by
  intro n hn hc
  have main := oddDCpaid pe r ha degree j.block lev cut kappa cap ck n hn hc
  have rest := ac n hn hc
  have hnK : 1 ≤ freqOrder kappa n := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (exp_pos _))
  have four := shiftedBound (oddSignal r n j.block lev cut) Nat.pairEquiv ((n:ℝ)^2) (2*n) (1/2) _ hnK
  change (∑ q∈blockPrimes r n j.block, j.model.remainderAt r n q) ≤ _
  rw [m,oddError r n j.block lev cut (of_decide_eq_true ck).1]
  apply (le_abs_self _).trans (four.trans _)
  push_cast at rest
  linarith only [main,rest]
#print axioms oddDCpaid
#print axioms oddOsc
end
end K1Next.Wide
