import Direct
import WideTariff
namespace K1Next.Wide
open LegendreP2.Skeleton LegendreP2.Proofs G28 G25 H28 K1Tail.Ray Real Finset LegendreP2.Interval
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 200000

def localGap (r : BandRow) (rad : ℚ) (s : AbelStep) : ℚ := 1/2-r.tau*(2*rad+s.hi)

def bulkFee (r : BandRow) (start rad gain : ℚ) (s : AbelStep) : ℚ :=
  (5/2/(rad+gain))^2*(expPoint 20 (-(localGap r rad s)*start)).hi/(2*(r.tau*start))

def bulkTest (r : BandRow) (start rad gain : ℚ) (s : AbelStep) : Prop :=
  0<start ∧ 0<rad ∧ 0<rad+gain ∧ 10 ≤ (r.tau*start)*rad ∧ rad≤r.a ∧ 0≤localGap r rad s ∧ 0 ≤ s.lo ∧ r.a ≤ s.lo ∧ s.hi ≤ r.U ∧
   oddAmplitude r s.lo*(1/(rad+gain)+bulkFee r start rad gain s) ≤ s.height
instance (r : BandRow) (start rad gain : ℚ) (s : AbelStep) : Decidable (bulkTest r start rad gain s) := by unfold bulkTest;infer_instance

private theorem sharpQuotient (r : BandRow) (n q : ℕ) (hn : 1≤n) (hq : 0<q)
    (hard : r.delta=0) (R G : ℝ) (hR : 1<R) (hz : R ≤ (r.kernel n).z)
    (large : 10 ≤ log R) (hg : 0<G) (cap : G ≤ gram (gramSupport R R)) :
    quotientMass r n q (fun v => siftIndicator v (r.kernel n).z) ≤
      (2*n/q)*(1/G) + (R*(5/2)/G)^2 := by
  let S := gramSupport R R
  have closed : divClosed S := G12.support_divClosed hR
  have ct : ∀ e∈S, ∀ p∈e.primeFactors, (p:ℝ)<(r.kernel n).z := fun e he p hp =>
    ((mem_filter.mp he).2.2.2 p hp).trans_le hz
  have raw := pairSift_le_gram_norm H25.squareAPI r n q (r.kernel n).z S closed hn hq hard ct
  rw [K1Tail.Ray.quotient_eq r n q hq] at raw
  apply raw.trans
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hg cap) (by positivity)
  · have pos := zero_lt_one.trans hR
    have threshold : (14400:ℝ)<exp 10 := by interval_cert 24 16
    have capR : (14400:ℝ) ≤ R := (threshold.le.trans (exp_le_exp.mpr large)).trans_eq (exp_log pos)
    have lo : 120 ≤ sqrt R := (le_sqrt (by norm_num) pos.le).mpr (by linarith only [capR])
    have improvement : 9/4*R + 30*sqrt R ≤ (5/2)*R := by
      nlinarith only [mul_le_mul_of_nonneg_right lo (sqrt_nonneg R),sq_sqrt pos.le]
    have base := Parity.parityMoment S R closed pos.le (fun m hm =>
        (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hm).1)).le)
    have moment := base.trans (pow_le_pow_left₀ (by positivity) improvement 2)
    rw [div_pow,le_div_iff₀ (sq_pos_of_pos hg)]
    have top := pow_le_pow_left₀ hg.le cap 2
    calc _ = G^2*(∑ l ∈ lcmSupport S, |lcmCoeff S (selbergCoeff S) l|) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right top (sum_nonneg (fun _ _ => abs_nonneg _))
         _ ≤ _ := by simpa only [mul_comm R (5/2:ℝ)] using moment

theorem bulkCharge (r : BandRow) (admissible : r.Admissible) (degree : r.DegreeOK)
    (hard : r.delta=0) (s : AbelStep) (start rad gain : ℚ) (slope : GramSlope r rad gain)
    (ok : bulkTest r start rad gain s)
    (n q : ℕ) (hn : 1≤n) (hc : r.Contains (logX n)) (startL : (start:ℝ)≤logX n)
    (qm : q∈LegendreInputs.primesLT (r.cut n s.hi)) (qlo : r.cut n s.lo ≤ (q:ℝ)) :
    outerCharge r n q ≤ r.unitMass n*s.height/q := by
  obtain ⟨sp,rp,bpos,ten,radCut,gp,s0,sm,sx,price⟩ := ok
  let L := logX n
  let ell := (r.tau:ℝ)*L
  let R := exp ((rad:ℝ)*ell)
  let H : ℝ := 2*n/q
  let B : ℝ := (rad:ℝ)+gain
  let E : ℝ := (expPoint 20 (-(localGap r rad s)*start)).hi
  have bt : 0 < B := by simpa only [B,Rat.cast_add] using (Rat.cast_pos (K:=ℝ)).mpr bpos
  have tt : 0 < (r.tau:ℝ) := Rat.cast_pos.mpr admissible.2.1
  let startEll := (r.tau:ℝ)*(start:ℝ)
  have spR : 0 < (start:ℝ) := Rat.cast_pos.mpr sp
  have lo : 0 < startEll := mul_pos tt spR
  have el : startEll ≤ ell := mul_le_mul_of_nonneg_left startL tt.le
  have ep : 0<ell := lo.trans_le el
  have rbig : 1<R := one_lt_exp_iff.mpr (mul_pos (Rat.cast_pos.mpr rp) ep)
  have Rcut : R ≤ (r.kernel n).z := by
    change R ≤ r.cut n r.a
    rw [Q7.cut_eq_exp]
    apply Real.exp_le_exp.mpr
    change (rad:ℝ)*ell ≤ (r.tau:ℝ)*logX n*r.a
    rw [mul_comm (rad:ℝ)]
    exact mul_le_mul_of_nonneg_left (Rat.cast_le.mpr radCut) ep.le
  have cutEq : r.cut n rad=R := by rw [Q7.cut_eq_exp]; dsimp [R,ell,L];congr 1;ring
  have gram : B*ell ≤ gram (gramSupport R R) := by simpa only [cutEq] using slope n hn hc
  have lg : 10 ≤ log R := by
    rw [show log R=(rad:ℝ)*ell from log_exp _]
    have low := (Rat.cast_le (K:=ℝ)).mpr ten
    push_cast at low
    rw [mul_comm]; exact low.trans (mul_le_mul_of_nonneg_right el (Rat.cast_nonneg.mpr rp.le))
  obtain ⟨prime,hqu⟩ := G22.mem_primesLT_iff.mp qm
  have qp := prime.pos
  have qr : (0:ℝ)<q := Nat.cast_pos.mpr qp
  have np : (0:ℝ)<n := Nat.cast_pos.mpr (by omega)
  have hp : 0<H := by dsimp [H]; positivity
  have kp := (G21.band_geometry r n hn hc admissible degree).1
  have zq : (r.kernel n).z ≤ q := le_trans
    (Real.rpow_le_rpow_of_exponent_le kp.base.le (Rat.cast_le.mpr sm)) qlo
  have yq : (q:ℝ)<(r.kernel n).y := hqu.trans_le (Real.rpow_le_rpow_of_exponent_le kp.base.le (Rat.cast_le.mpr sx))
  have A := G28.amplitude_le r n q s kp qp s0 qlo
  have a0 := sub_nonneg.mpr (min_le_left _ _ : (r.kernel n).w q ≤ (r.kernel n).W)
  have charge := (G25.wheel_amplitude_bound r n q qp kp zq yq).trans
    (mul_le_mul_of_nonneg_left (sharpQuotient r n q hn qp hard R (B*ell)
      rbig Rcut lg (mul_pos bt ep) gram) a0)
  have expbound : R^2*(q:ℝ) ≤ n*E := by
    rw [Q7.cut_eq_exp] at hqu
    have ah := (le_of_lt hqu)
    have rn := Q7.exp_half_logX n hn
    have identity : R^2*exp ((r.tau:ℝ)*(logX n)*s.hi) = (n:ℝ)*exp (-(localGap r rad s:ℝ)*L) := by
      rw [←rn]
      dsimp [R,ell,L,localGap]; push_cast
      rw [pow_two,←Real.exp_add,←Real.exp_add,←Real.exp_add]
      congr 1; ring
    have ex := (expPoint_sound 20 (-(localGap r rad s)*start)).2
    push_cast at ex
    have neg : -(localGap r rad s:ℝ)*L ≤ -(localGap r rad s:ℝ)*(start:ℝ) :=
      mul_le_mul_of_nonpos_left startL (neg_nonpos.mpr (Rat.cast_nonneg.mpr gp))
    calc _ ≤ _ := mul_le_mul_of_nonneg_left ah (sq_nonneg R)
         _ = _ := identity
         _ ≤ _ := mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr neg).trans ex) np.le
  have E0 : 0≤E := by
    have v := (expPoint_sound 20 (-(localGap r rad s)*start)).2
    exact (exp_pos _).le.trans v
  have fee0 : 0≤(bulkFee r start rad gain s:ℝ) := by unfold bulkFee; push_cast; positivity
  have mainId : H*(1/(B*ell))*ell = H*(1/B) := by field_simp
  have feeId : (R*(5/2)/(B*ell))^2*ell ≤ H*(bulkFee r start rad gain s:ℝ) := by
    have a := mul_le_mul_of_nonneg_right expbound (show (0:ℝ)≤(5/2)^2 by norm_num)
    have en := mul_le_mul_of_nonneg_right el (mul_nonneg np.le E0)
    unfold bulkFee
    push_cast
    change _ ≤ 2*n/q * ((5/2/B)^2*E/(2*startEll))
    rw [show (R*(5/2)/(B*ell))^2*ell = R^2 * (5/2)^2/(B^2*ell) by field_simp]
    apply (div_le_iff₀ (mul_pos (sq_pos_of_pos bt) ep)).mpr
    field_simp [bt.ne',lo.ne'] at ⊢
    nlinarith only [mul_le_mul_of_nonneg_right a lo.le, mul_le_mul_of_nonneg_right en (show (0:ℝ)≤(5/2)^2 by norm_num)]
  have cash : (H*(1/(B*ell))+(R*(5/2)/(B*ell))^2)*ell ≤ H*(1/B+(bulkFee r start rad gain s:ℝ)) := by
    rw [add_mul,mainId,mul_add]; linarith only [feeId]
  have priceR := (Rat.cast_le (K:=ℝ)).mpr price
  push_cast at priceR
  have raw : outerCharge r n q * ell ≤ H*(s.height:ℝ) := by
    calc _ ≤ (((r.kernel n).W-(r.kernel n).w q)*
           (H*(1/(B*ell))+(R*(5/2)/(B*ell))^2))*ell := mul_le_mul_of_nonneg_right charge ep.le
         _ = _ := mul_assoc _ _ _
         _ ≤ ((r.kernel n).W-(r.kernel n).w q)*(H*(1/B+(bulkFee r start rad gain s:ℝ))) := mul_le_mul_of_nonneg_left cash a0
         _ ≤ (oddAmplitude r s.lo:ℝ)*(H*(1/B+(bulkFee r start rad gain s:ℝ))) := mul_le_mul_of_nonneg_right A (by positivity)
         _ = H*((oddAmplitude r s.lo:ℝ)*(1/B+(bulkFee r start rad gain s:ℝ))) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left priceR hp.le
  calc _ ≤ _ := (le_div_iff₀ ep).mpr raw
       _ = _ := by unfold BandRow.unitMass; rw [hard]; change _ = (1-(↑(0:ℚ):ℝ))*(2*n)/((r.tau:ℝ)*logX n)*s.height/q; push_cast; dsimp [H,ell,L]; ring


#print axioms bulkCharge
end
end K1Next.Wide

