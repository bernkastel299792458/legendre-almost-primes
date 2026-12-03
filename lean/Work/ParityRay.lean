import Direct
namespace K1Next.Parity
open LegendreP2.Skeleton LegendreP2.Proofs G28 G25 H28 K1Tail.Ray Real Finset LegendreP2.Interval
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 200000

def tailFee (start rad : ℚ) (s : AbelStep) : ℚ :=
  (18/5/rad)^2*(expPoint 20 (-(rhoGap rad s)*start)).hi/(2*(r.tau*start))

def tailTest (start rad : ℚ) (s : AbelStep) : Prop :=
  0<start ∧ 0<rad ∧ rad≤r.a ∧ 0≤rhoGap rad s ∧ 0 ≤ s.lo ∧ r.a ≤ s.lo ∧ s.hi ≤ r.U ∧
   oddAmplitude r s.lo*(1/rad+tailFee start rad s) ≤ s.height
instance (start rad : ℚ) (s : AbelStep) : Decidable (tailTest start rad s) := by unfold tailTest;infer_instance

theorem farCharge (s : AbelStep) (start rad : ℚ) (ok : tailTest start rad s)
    (n q : ℕ) (hn : 1≤n) (hc : r.Contains (logX n)) (startL : (start:ℝ)≤logX n)
    (qm : q∈LegendreInputs.primesLT (r.cut n s.hi)) (qlo : r.cut n s.lo ≤ (q:ℝ)) :
    outerCharge r n q ≤ r.unitMass n*s.height/q := by
  obtain ⟨sp,rp,radCut,gp,s0,sm,sx,price⟩ := ok
  let L := logX n
  let ell := (r.tau:ℝ)*L
  let R := exp ((rad:ℝ)*ell)
  let H : ℝ := 2*n/q
  let B : ℝ := rad
  let E : ℝ := (expPoint 20 (-(rhoGap rad s)*start)).hi
  have bt : 0 < B := Rat.cast_pos.mpr rp
  have tt : 0 < (r.tau:ℝ) := Rat.cast_pos.mpr (by decide +kernel)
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
  have gram : B*ell ≤ gram (gramSupport R R) := by
    have g := (G13.full_gram R rbig.le).1
    simpa [R,B] using g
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
    (mul_le_mul_of_nonneg_left (sharpRestricted r n q hn qp rfl R R (B*ell)
      rbig Rcut (mul_pos bt ep) gram) a0)
  have expbound : R^2*(q:ℝ) ≤ n*E := by
    rw [Q7.cut_eq_exp] at hqu
    have ah := (le_of_lt hqu)
    have rn := Q7.exp_half_logX n hn
    have identity : R^2*exp ((r.tau:ℝ)*(logX n)*s.hi) = (n:ℝ)*exp (-(rhoGap rad s:ℝ)*L) := by
      rw [←rn]
      dsimp [R,ell,L,rhoGap]; push_cast
      rw [pow_two,←Real.exp_add,←Real.exp_add,←Real.exp_add]
      congr 1; ring
    have ex := (expPoint_sound 20 (-(rhoGap rad s)*start)).2
    push_cast at ex
    have neg : -(rhoGap rad s:ℝ)*L ≤ -(rhoGap rad s:ℝ)*(start:ℝ) :=
      mul_le_mul_of_nonpos_left startL (neg_nonpos.mpr (Rat.cast_nonneg.mpr gp))
    calc _ ≤ _ := mul_le_mul_of_nonneg_left ah (sq_nonneg R)
         _ = _ := identity
         _ ≤ _ := mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr neg).trans ex) np.le
  have E0 : 0≤E := by
    have v := (expPoint_sound 20 (-(rhoGap rad s)*start)).2
    exact (exp_pos _).le.trans v
  have fee0 : 0≤(tailFee start rad s:ℝ) := by unfold tailFee; push_cast; positivity
  have mainId : H*(1/(B*ell))*ell = H*(1/B) := by field_simp
  have feeId : (R*(18/5)/(B*ell))^2*ell ≤ H*(tailFee start rad s:ℝ) := by
    have a := mul_le_mul_of_nonneg_right expbound (show (0:ℝ)≤(18/5)^2 by norm_num)
    have en := mul_le_mul_of_nonneg_right el (mul_nonneg np.le E0)
    unfold tailFee
    push_cast
    change _ ≤ 2*n/q * ((18/5/B)^2*E/(2*startEll))
    rw [show (R*(18/5)/(B*ell))^2*ell = R^2 * (18/5)^2/(B^2*ell) by field_simp]
    apply (div_le_iff₀ (mul_pos (sq_pos_of_pos bt) ep)).mpr
    field_simp [bt.ne',lo.ne'] at ⊢
    nlinarith only [mul_le_mul_of_nonneg_right a lo.le, mul_le_mul_of_nonneg_right en (show (0:ℝ)≤(18/5)^2 by norm_num)]
  have cash : (H*(1/(B*ell))+(R*(18/5)/(B*ell))^2)*ell ≤ H*(1/B+(tailFee start rad s:ℝ)) := by
    rw [add_mul,mainId,mul_add]; linarith only [feeId]
  have priceR := (Rat.cast_le (K:=ℝ)).mpr price
  push_cast at priceR
  have raw : outerCharge r n q * ell ≤ H*(s.height:ℝ) := by
    calc _ ≤ (((r.kernel n).W-(r.kernel n).w q)*
           (H*(1/(B*ell))+(R*(18/5)/(B*ell))^2))*ell := mul_le_mul_of_nonneg_right charge ep.le
         _ = _ := mul_assoc _ _ _
         _ ≤ ((r.kernel n).W-(r.kernel n).w q)*(H*(1/B+(tailFee start rad s:ℝ))) := mul_le_mul_of_nonneg_left cash a0
         _ ≤ (oddAmplitude r s.lo:ℝ)*(H*(1/B+(tailFee start rad s:ℝ))) := mul_le_mul_of_nonneg_right A (by positivity)
         _ = H*((oddAmplitude r s.lo:ℝ)*(1/B+(tailFee start rad s:ℝ))) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left priceR hp.le
  calc _ ≤ _ := (le_div_iff₀ ep).mpr raw
       _ = _ := by unfold BandRow.unitMass; change _ = (1-(↑(0:ℚ):ℝ))*(2*n)/((r.tau:ℝ)*logX n)*s.height/q; push_cast; dsimp [H,ell,L]; ring


#print axioms farCharge
end
end K1Next.Parity
