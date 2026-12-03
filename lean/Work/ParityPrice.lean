import ParityMoment
import HardPrice
namespace K1Next.Parity
open LegendreP2.Skeleton LegendreP2.Proofs G28 G25 H28 Real Finset LegendreP2.Interval
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 200000

def pointCoef (k : ℕ) : ℚ := 9/4+30/(2:ℚ)^(k/2)
def pointFee (k : ℕ) (K : ℚ) : ℚ := ((2:ℚ)^k*K/gramQ k)^2

theorem dyadicMoment (k : ℕ) (hk : 0<k) :
    let R := (2:ℝ)^k
    let S := gramSupport R R
    (gram S)^2*(∑ l ∈ lcmSupport S, |lcmCoeff S (selbergCoeff S) l|) ≤ (R*(pointCoef k:ℝ))^2 := by
  let R := (2:ℝ)^k
  let S := gramSupport R R
  let q := (2:ℝ)^(k/2)
  have qpos : 0<q := by dsimp [q];positivity
  have Rpos : 0<R := by dsimp [R];positivity
  have q2 : q^2≤R := by
    dsimp [q,R]
    rw [←pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    omega
  have qlo : q≤Real.sqrt R := (Real.le_sqrt qpos.le Rpos.le).mpr q2
  have div : Real.sqrt R ≤ R/q := by
    apply (le_div_iff₀ qpos).mpr
    calc _ ≤ Real.sqrt R*Real.sqrt R := mul_le_mul_of_nonneg_left qlo (Real.sqrt_nonneg R)
         _ = R := Real.mul_self_sqrt Rpos.le
  have closed : divClosed S := Q7.support_divClosed (one_lt_pow₀ (by norm_num) hk.ne')
  have mom := parityMoment S R closed Rpos.le (fun m hm =>
    (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hm).1)).le)
  apply mom.trans
  apply pow_le_pow_left₀ (by positivity)
  unfold pointCoef; push_cast
  change 9/4*R+30*Real.sqrt R ≤ R*(9/4+30/q)
  calc _ ≤ 9/4*R+30*(R/q) := by linarith only [div]
       _ = _ := by ring

theorem sharpQuote (r : BandRow) (n q k : ℕ) (hn : 1≤n) (hq : 0<q)
    (hard : r.delta=0) (hk : 0<k) (hz : (2:ℝ)^k ≤ (r.kernel n).z)
    (good : 0<gramQ k) (K : ℚ)
    (budget : let R := (2:ℝ)^k; let S := gramSupport R R
              (gram S)^2*(∑ l ∈ lcmSupport S, |lcmCoeff S (selbergCoeff S) l|) ≤ (R*(K:ℝ))^2) :
    quotientMass r n q (fun v => siftIndicator v (r.kernel n).z) ≤
      (2*n/q)*((rate k):ℝ) + ((pointFee k K):ℝ) := by
  let R := (2:ℝ)^k
  let S := gramSupport R R
  have closed : divClosed S := Q7.support_divClosed (one_lt_pow₀ (by norm_num) hk.ne')
  have ct : ∀ e∈S, ∀ p∈e.primeFactors, (p:ℝ)<(r.kernel n).z := fun e he p hp =>
    ((mem_filter.mp he).2.2.2 p hp).trans_le hz
  have raw := pairSift_le_gram_norm H25.squareAPI r n q (r.kernel n).z S closed hn hq hard ct
  rw [K1Tail.Ray.quotient_eq r n q hq] at raw
  apply raw.trans
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa [rate] using one_div_le_one_div_of_le (Rat.cast_pos.mpr good) (gramDyadic k hk)
  · unfold pointFee; push_cast
    rw [div_pow,le_div_iff₀ (sq_pos_of_pos (Rat.cast_pos.mpr good))]
    have bound := pow_le_pow_left₀ (Rat.cast_nonneg.mpr good.le) (gramDyadic k hk) 2
    calc _ = (gramQ k:ℝ)^2*(∑ l ∈ lcmSupport S, |lcmCoeff S (selbergCoeff S) l|) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right bound (sum_nonneg (fun _ _ => abs_nonneg _))
         _ ≤ _ := budget

theorem checkedMomentPrice (r : BandRow) (j : BlockJob) (s : AbelStep) (top lower : ℚ)
    (k : ℕ) (K : ℚ) (moment : let R := (2:ℝ)^k; let S := gramSupport R R
        (gram S)^2*(∑ l ∈ lcmSupport S, |lcmCoeff S (selbergCoeff S) l|) ≤ (R*(K:ℝ))^2) (up : s.hi ≤ r.U) (hk : 0<k) (good : 0<gramQ k)
    (model : j.model = .pointwise) (valid : r.Admissible) (degree : r.DegreeOK)
    (check : WheelCellOK r s top lower (2^k) (rate k) (pointFee k K)) : PrimeHeightJob r j s := by
  obtain ⟨stop, hard, ht, hl, ha, has, hs, gap, ztest, length, hlow, hmain, herr, price⟩ := check
  intro n hn hc q hq hstart
  obtain ⟨last, prime⟩ := Nat.mem_primesBelow.mp hq
  have hstop : (q : ℝ) < r.cut n s.hi := Nat.lt_ceil.mp last
  have hkGeom := (G21.band_geometry r n hn hc valid degree).1
  have ht' : 0 < (r.tau : ℝ) := by exact_mod_cast ht
  have hq' : 0 < (q : ℝ) := by exact_mod_cast prime.pos
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let ell := (r.tau : ℝ)*logX n
  have ellPos : 0 < ell := mul_pos ht' ((by exact_mod_cast hl : 0 < (r.lo : ℝ)).trans_le hc.1)
  have ellMax : ell ≤ (r.tau : ℝ)*top := mul_le_mul_of_nonneg_left
    (hc.2 top (by simp [stop])) ht'.le
  have cutExp (t : ℚ) : r.cut n t = Real.exp (ell*t) := by
    change Real.exp _ ^ (t : ℝ) = _
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  have hsmall : (2:ℝ)^k < (r.kernel n).z := by
    change (2:ℝ)^k < r.cut n r.a
    rw [cutExp]
    have t := (Rat.cast_lt (K:=ℝ)).mpr ztest
    have e := (expPoint_sound 32 (r.tau*r.lo*r.a)).1
    push_cast at t e
    exact (t.trans_le e).trans_le (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc.1 ht'.le) (by exact_mod_cast ha)))
  have hzq : (r.kernel n).z ≤ q := le_trans
    (Real.rpow_le_rpow_of_exponent_le hkGeom.base.le (by exact_mod_cast has)) hstart
  let H := 2*(n : ℝ)/q
  have Hpos : 0 < H := div_pos (by positivity) hq'
  have Hmin : (lower : ℝ) ≤ H := by
    have k := Real.log_lt_log hq' hstop
    rw [cutExp, Real.log_exp] at k
    have L : logX n = 2*Real.log n := by simp [logX, Real.log_pow]
    have gap' := (Rat.cast_le (K:=ℝ)).mpr gap
    push_cast at gap'
    have step : (r.lo : ℝ)*(1/2 - (r.tau : ℝ)*s.hi) ≤ Real.log n - Real.log q := by
      have t := mul_le_mul_of_nonneg_right hc.1 gap'
      dsimp [ell] at k
      linarith only [t,k,L]
    have x := (Rat.cast_le (K:=ℝ)).mpr length
    have expLo := (expPoint_sound 32 (r.lo*(1/2-r.tau*s.hi))).1
    push_cast at x expLo
    have le := mul_le_mul_of_nonneg_left (expLo.trans (Real.exp_le_exp.mpr step)) (by norm_num : (0:ℝ) ≤ 2)
    rw [Real.exp_sub, Real.exp_log hn', Real.exp_log hq'] at le
    exact x.trans (le.trans_eq (by dsimp [H]; ring))
  have htail : (q:ℝ) < (r.kernel n).y := hstop.trans_le
    (Real.rpow_le_rpow_of_exponent_le hkGeom.base.le (Rat.cast_le.mpr up))
  have g := sharpQuote r n q k hn prime.pos hard hk hsmall.le good K moment
  have raw : outerCharge r n q ≤ ((r.kernel n).W-(r.kernel n).w q) *
      (((rate k):ℝ)*H+((pointFee k K):ℝ)) := by
    apply (wheel_amplitude_bound r n q prime.pos hkGeom hzq htail).trans
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (min_le_left _ _))
    simpa only [H,mul_comm ((2*(n:ℝ)/q))] using g
  let C := (r.kernel n).W - (r.kernel n).w q
  let A := (oddAmplitude r s.lo : ℝ)
  let D := ((rate k):ℝ)+((pointFee k K):ℝ)/lower
  have amp : C ≤ A := amplitude_le r n q s hkGeom prime.pos hs hstart
  have cp : 0 ≤ C := sub_nonneg.mpr (min_le_left _ _)
  have ap : 0 ≤ A := cp.trans amp
  have mass : 0 ≤ ((rate k):ℝ) := by exact_mod_cast hmain
  have ep : 0 ≤ ((pointFee k K):ℝ) := by exact_mod_cast herr
  have lp : 0 < (lower : ℝ) := by exact_mod_cast hlow
  have dp : 0 ≤ D := add_nonneg mass (div_nonneg ep lp.le)
  have re : ((rate k):ℝ)*H + (pointFee k K:ℝ) ≤ D*H := by
    rw [show D*H = ((rate k):ℝ)*H + (((pointFee k K):ℝ)/lower)*H by dsimp [D]; ring]
    apply add_le_add_right
    calc
      ((pointFee k K):ℝ) = (((pointFee k K):ℝ)/lower)*lower := (div_mul_cancel₀ _ lp.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left Hmin (div_nonneg ep lp.le)
  have debit : outerCharge r n q ≤ A * D * H :=
    (raw.trans (mul_le_mul_of_nonneg_left re cp)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right amp (mul_nonneg dp Hpos.le))
  have p := (Rat.cast_le (K:=ℝ)).mpr price
  push_cast at p
  have budget : A*D*ell ≤ (s.height:ℝ) := by
    apply le_trans (mul_le_mul_of_nonneg_left ellMax (mul_nonneg ap dp))
    calc A * D * ((r.tau:ℝ)*top) = A*((r.tau:ℝ)*top)*D := by ring
         _ ≤ _ := p
  have finish : outerCharge r n q * ell ≤ (s.height:ℝ)*H := by
    calc
      _ ≤ A*D*H*ell := mul_le_mul_of_nonneg_right debit ellPos.le
      _ = (A*D*ell)*H := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right budget Hpos.le
  rw [model]
  change outerCharge r n q ≤ r.unitMass n * s.height / q + 0
  rw [add_zero]
  have unit : r.unitMass n = 2*n/ell := by simp [BandRow.unitMass, hard, ell]
  rw [unit]
  convert (le_div_iff₀ ellPos).mpr finish using 1
  dsimp [H]
  ring



#print axioms dyadicMoment
#print axioms checkedMomentPrice
end
end K1Next.Parity
