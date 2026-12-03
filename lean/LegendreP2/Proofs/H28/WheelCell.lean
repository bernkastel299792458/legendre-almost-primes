import LegendreP2.Proofs.H28.WheelSquare
import LegendreP2.Proofs.G28.OddRates
import LegendreP2.Proofs.G21.Band

/-! U2t, finite hard rows, S7 §§I–II. A lower bound on the real quotient
length amortizes a constant wheel discrepancy uniformly in the window.
The same rational test is used for every fine cell. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton LegendreP2.Proofs.G28 LegendreP2.Interval

def WheelCellOK (r : BandRow) (s : AbelStep) (top lower : ℚ) (B : ℕ)
    (main err : ℚ) : Prop :=
  r.hi = some top ∧ r.delta = 0 ∧ 0 < r.tau ∧ 0 < r.lo ∧ 0 ≤ r.a ∧
  r.a ≤ s.lo ∧ 0 ≤ s.lo ∧ 0 ≤ 1/2-r.tau*s.hi ∧
  (B : ℚ) < (expPoint 32 (r.tau*r.lo*r.a)).lo ∧
  lower ≤ 2 * (expPoint 32 (r.lo*(1/2-r.tau*s.hi))).lo ∧
  0 < lower ∧ 0 ≤ main ∧ 0 ≤ err ∧
  oddAmplitude r s.lo * (r.tau*top) * (main + err/lower) ≤ s.height

instance (r : BandRow) (s : AbelStep) (top lower : ℚ) (B : ℕ)
    (main err : ℚ) : Decidable (WheelCellOK r s top lower B main err) := by
  unfold WheelCellOK
  infer_instance

theorem wheelSquare_price (r : BandRow) (j : BlockJob) (s : AbelStep) (top lower : ℚ)
    (B M phi : ℕ) (a b : ℤ) (S : Finset ℕ) (w : ℕ → ℚ) (main err : ℚ)
    (model : j.model = .pointwise) (valid : r.Admissible) (degree : r.DegreeOK)
    (period : WheelPrefixBounds M phi a b) (rates : WheelRates M phi a b S w B main err)
    (check : WheelCellOK r s top lower B main err) : PrimeHeightJob r j s := by
  obtain ⟨stop, hard, ht, hl, ha, has, hs, gap, ztest, length, hlow, hmain, herr, price⟩ := check
  intro n hn hc q hq hstart
  obtain ⟨last, prime⟩ := Nat.mem_primesBelow.mp hq
  have hstop : (q : ℝ) < r.cut n s.hi := Nat.lt_ceil.mp last
  have hk := (G21.band_geometry r n hn hc valid degree).1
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
  have hsmall : (B : ℝ) < (r.kernel n).z := by
    change (B : ℝ) < r.cut n r.a
    rw [cutExp]
    have t := (Rat.cast_lt (K:=ℝ)).mpr ztest
    have e := (expPoint_sound 32 (r.tau*r.lo*r.a)).1
    push_cast at t e
    exact (t.trans_le e).trans_le (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc.1 ht'.le) (by exact_mod_cast ha)))
  have hzq : (r.kernel n).z ≤ q := le_trans
    (Real.rpow_le_rpow_of_exponent_le hk.base.le (by exact_mod_cast has)) hstart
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
  have raw := wheelSquare_charge r n q M phi a b S w B main err hk.base hard prime.pos hzq
    hsmall period rates
  let C := (r.kernel n).W - (r.kernel n).w q
  let A := (oddAmplitude r s.lo : ℝ)
  let D := (main : ℝ)+(err : ℝ)/lower
  have amp : C ≤ A := amplitude_le r n q s hk prime.pos hs hstart
  have cp : 0 ≤ C := sub_nonneg.mpr (min_le_left _ _)
  have ap : 0 ≤ A := cp.trans amp
  have mass : 0 ≤ (main : ℝ) := by exact_mod_cast hmain
  have ep : 0 ≤ (err : ℝ) := by exact_mod_cast herr
  have lp : 0 < (lower : ℝ) := by exact_mod_cast hlow
  have dp : 0 ≤ D := add_nonneg mass (div_nonneg ep lp.le)
  have re : (main : ℝ)*H + err ≤ D*H := by
    rw [show D*H = (main:ℝ)*H + ((err:ℝ)/lower)*H by dsimp [D]; ring]
    apply add_le_add_right
    calc
      (err:ℝ) = ((err:ℝ)/lower)*lower := (div_mul_cancel₀ _ lp.ne').symm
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

#print axioms wheelSquare_price
end LegendreP2.Proofs.H28
