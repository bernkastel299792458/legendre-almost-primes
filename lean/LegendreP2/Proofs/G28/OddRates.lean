import LegendreP2.Proofs.G28.OddPrice
import LegendreP2.Proofs.G28.OddRateData

/-! V6 independent_slabs.negative, odd-tree branch. Reassemble the 28
fixed pairs of rates into the 308 frozen cell heights. Each primary quote
is independent of the exterior prime and each remaining mark budget is
uniform on the full block. -/

namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton Finset
noncomputable section

def oddAmplitude (r : BandRow) (u : ℚ) : ℚ :=
  r.U-r.V - min (r.U-r.V) (min (u-r.V) (r.curve*9*(r.U-1/3)*u^2))

private def blockCheck (i : ℕ) (j : BlockJob) : Bool :=
  match j.model, tightOddRates i with
  | .oddTree _ _ _, some (J,P) =>
    decide (0 ≤ J ∧ 0 ≤ P) && j.block.steps.all (fun s =>
      decide (j.block.lo ≤ s.lo ∧ s.hi ≤ j.block.hi ∧ 0 ≤ s.lo ∧
        oddAmplitude tightRow s.lo * J + P ≤ s.height))
  | .oddTree _ _ _, none => false
  | _, none => true
  | _, some _ => false

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cells_checked : ∀ i : Fin tightPlan.jobs.length,
    blockCheck i.val tightPlan.jobs[i] = true := by decide +kernel

def OddMainRate (r : BandRow) (lev cut J : ℚ) : Prop :=
  OnRow r fun n =>
    ((r.tau:ℝ)*logX n/2) * tagMean hybridC 463181 (r.cut n cut)
      (fun t => densityMain .upper (oddPrimes (r.cut n cut)) t (r.cut n lev)) ≤ J

def OddPairRate (r : BandRow) (j : BlockJob) (lev cut P : ℚ) : Prop :=
  OnRow r fun n => ∀ q ∈ LegendreInputs.primesLT (r.cut n j.block.hi),
    r.cut n j.block.lo ≤ (q:ℝ) →
    quotientTotal r n q (oddRemainingMarks (r.kernel n) q (r.cut n (min cut (lev/3)))) ≤
      r.unitMass n * P / q

theorem amplitude_le (r : BandRow) (n q : ℕ) (s : AbelStep)
    (hk : (r.kernel n).Valid) (hq : 0 < q) (hl : 0 ≤ s.lo) (hlo : r.cut n s.lo ≤ q) :
    (r.kernel n).W - (r.kernel n).w q ≤ (oddAmplitude r s.lo : ℝ) := by
  let k := r.kernel n
  have hlog : 0 < Real.log k.D := Real.log_pos hk.base
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have he : (s.lo:ℝ) ≤ Real.log q / Real.log k.D := by
    apply (le_div_iff₀ hlog).mpr
    have l := Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans hk.base) _) hlo
    simpa only [BandRow.cut, Real.log_rpow (zero_lt_one.trans hk.base), k] using l
  have hcoeff : 0 ≤ k.curve*9*(k.U-1/3) :=
    mul_nonneg (mul_nonneg hk.curvature (by norm_num)) (sub_nonneg.mpr hk.u_third.le)
  have hu : 0 ≤ (s.lo:ℝ) := by exact_mod_cast hl
  have mono := min_le_min (le_refl k.W) (min_le_min (sub_le_sub_right he k.V)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu he 2) hcoeff))
  unfold oddAmplitude
  push_cast
  change k.W - k.w q ≤ k.W - min k.W
    (min ((s.lo:ℝ)-k.V) (k.curve*9*(k.U-1/3)*(s.lo:ℝ)^2))
  exact sub_le_sub_left mono _

theorem tightOddTariff_of_rates (i : Fin tightPlan.jobs.length) (lev cut J P : ℚ)
    (model : tightPlan.jobs[i].model = .oddTree lev cut 463181)
    (rates : tightOddRates i.val = some (J,P)) (s : AbelStep) (hs : s ∈ tightPlan.jobs[i].block.steps)
    (valid : OnRow tightRow fun n => (tightRow.kernel n).Valid)
    (main : OddMainRate tightRow lev cut J) (pair : OddPairRate tightRow tightPlan.jobs[i] lev cut P) :
    OddTariff tightRow s lev cut := by
  have ck := cells_checked i
  simp only [blockCheck, model, rates, Bool.and_eq_true, decide_eq_true_eq] at ck
  obtain ⟨hlo, hhi, h0, hnum⟩ := of_decide_eq_true (List.all_eq_true.mp ck.2 s hs)
  have hJ : 0 ≤ (J:ℝ) := by exact_mod_cast ck.1.1
  have num := (Rat.cast_le (K := ℝ)).mpr hnum
  push_cast only [Rat.cast_mul, Rat.cast_add] at num
  intro n hn hc q hq hqlo
  let k := tightRow.kernel n
  let ell := (tightRow.tau:ℝ) * logX n
  let u := tightRow.unitMass n
  let C := k.W-k.w q
  let d := tagMean hybridC 463181 (tightRow.cut n cut)
    (fun t => densityMain .upper (oddPrimes (tightRow.cut n cut)) t (tightRow.cut n lev))
  have hC : 0 ≤ C := sub_nonneg.mpr (min_le_left _ _)
  have hτ : (0:ℝ) < tightRow.tau := by exact_mod_cast (show 0 < tightRow.tau by decide +kernel)
  have hL : 0 < logX n := (show (0:ℝ) < (tightRow.lo:ℝ) by
    exact_mod_cast (show 0 < tightRow.lo by decide +kernel)).trans_le hc.1
  have he : 0 < ell := mul_pos hτ hL
  have hu : u = (2*n)/ell := by
    unfold u BandRow.unitMass
    rw [show tightRow.delta = 0 by decide +kernel, Rat.cast_zero, sub_zero, one_mul]
  have hu' : 0 ≤ u := by rw [hu]; positivity
  have hk := valid n hn hc
  have mono (a b : ℚ) (h : a ≤ b) : tightRow.cut n a ≤ tightRow.cut n b :=
    Real.rpow_le_rpow_of_exponent_le hk.base.le (by exact_mod_cast h)
  obtain ⟨hstop, hp⟩ := Nat.mem_primesBelow.mp hq
  have hqr : 0 < (q:ℝ) := by exact_mod_cast hp.pos
  have hmem : q ∈ LegendreInputs.primesLT (tightRow.cut n tightPlan.jobs[i].block.hi) :=
    Nat.mem_primesBelow.mpr ⟨Nat.lt_ceil.mpr ((Nat.lt_ceil.mp hstop).trans_le (mono _ _ hhi)), hp⟩
  have hpair := pair n hn hc q hmem ((mono _ _ hlo).trans hqlo)
  have hamp := amplitude_le tightRow n q s hk hp.pos h0 hqlo
  have hmain : C*(ell/2*d) ≤ (oddAmplitude tightRow s.lo:ℝ) * J :=
    (mul_le_mul_of_nonneg_left (main n hn hc) hC).trans (mul_le_mul_of_nonneg_right hamp hJ)
  let R := quotientTotal tightRow n q (oddRemainingMarks k q (tightRow.cut n (min cut (lev/3))))
  change C * (((1-(tightRow.delta:ℝ))*(2*n)/(2*(q:ℝ)))*d) + R ≤ u*s.height/q
  rw [show tightRow.delta = 0 by decide +kernel, Rat.cast_zero, sub_zero, one_mul]
  have hmul : 0 ≤ u/q := div_nonneg hu' hqr.le
  calc
    _ = (u/q)*(C*(ell/2*d)) + R := by rw [hu]; field_simp [he.ne', hqr.ne'] <;> ring
    _ ≤ (u/q)*((oddAmplitude tightRow s.lo:ℝ)*J) + (u*P/q) :=
      add_le_add (mul_le_mul_of_nonneg_left hmain hmul) hpair
    _ = (u/q)*((oddAmplitude tightRow s.lo:ℝ)*J + P) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left num hmul).trans_eq (by ring)

theorem tightOddZeroPairRate (i : Fin tightPlan.jobs.length)
    (hi : 119 ≤ i.val ∧ i.val ≤ 121) (lev cut : ℚ)
    (model : tightPlan.jobs[i].model = .oddTree lev cut 463181)
    (valid : OnRow tightRow fun n => (tightRow.kernel n).Valid) :
    OddPairRate tightRow tightPlan.jobs[i] lev cut 0 := by
  intro n hn hc q _ _
  have h := tightTreeMarks_zero i hi lev cut model n q
  have hz : oddRemainingMarks (tightRow.kernel n) q (tightRow.cut n (min cut (lev/3))) =
      (fun _ => 0) := funext fun b => h b (valid n hn hc).base.le
  simp [hz, quotientTotal, weightedTotal]

#print axioms tightOddTariff_of_rates
#print axioms tightOddZeroPairRate

end
end LegendreP2.Proofs.G28
