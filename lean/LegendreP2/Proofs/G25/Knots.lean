import LegendreP2.Proofs.G25.DataRounding
import LegendreP2.Primes.SmallEndpoints

/-! S9, audit9 §2. The increase in log-log on each step has a uniform rational
upper bound. Above log cutoff 7, the three strict prime-prefix bounds pay each
knot throughout the row. Below 7 the finite F8 jump envelope suffices. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton

theorem le_knotRound (q : ℚ) : q ≤ knotRound q := by
  unfold knotRound
  rw [le_div_iff₀ (by norm_num)]
  simpa only [mul_comm q] using (Int.le_ceil ((10^20 : ℚ)*q))

theorem knotLogUpper_sound (lo hi : ℚ) (hlo : 0 < lo) (hhi : lo ≤ hi) :
    Real.log ((hi : ℝ)/lo) ≤ knotLogUpper lo hi := by
  let t : ℚ := (hi-lo)/(hi+lo)
  have hden : 0 < hi+lo := by linarith
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hhi) hden.le
  have ht1 : t < 1 := (div_lt_one hden).mpr (by linarith)
  have hr1 : (t : ℝ) < 1 := by exact_mod_cast ht1
  have h := Real.log_div_le_sum_range_add (Rat.cast_nonneg.mpr ht) hr1 3
  have hx : (1+(t:ℝ))/(1-t) = (hi:ℝ)/lo := by
    have hl : (0:ℝ) < lo := by exact_mod_cast hlo
    have hd : (0:ℝ) < (hi:ℝ)+lo := by exact_mod_cast hden
    apply (div_eq_iff (by linarith : (1:ℝ)-(t:ℝ) ≠ 0)).mpr
    dsimp only [t]
    push_cast
    field_simp [hl.ne', hd.ne']
    <;> ring
  rw [hx] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  refine le_trans ?_ (Rat.cast_le.mpr (le_knotRound _))
  change Real.log ((hi:ℝ)/lo) ≤ ((2*(t+t^3/3+t^5/5+t^7/(1-t^2)):ℚ):ℝ)
  push_cast
  linarith only [h]

theorem cut_exponential (r : BandRow) (n : ℕ) (e : ℚ) :
    r.cut n e = Real.exp ((r.tau:ℝ) * logX n * e) := by
  change Real.exp _ ^ (e : ℝ) = _
  rw [← Real.exp_mul]

theorem log_cut_lower (r : BandRow) (n : ℕ) (hc : r.Contains (logX n))
    (htau : 0 ≤ r.tau) (e : ℚ) (he : 0 ≤ e) :
    ((r.lo*r.tau*e : ℚ):ℝ) ≤ Real.log (r.cut n e) := by
  rw [cut_exponential, Real.log_exp]
  simpa only [Rat.cast_mul, mul_comm (r.lo:ℝ)] using
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc.1 (Rat.cast_nonneg.mpr htau))
      (Rat.cast_nonneg.mpr he)

theorem knotTierError_sound (pe : LegendreInputs.PrimeEstimates)
    (r : BandRow) (n : ℕ) (hc : r.Contains (logX n)) (htau : 0 ≤ r.tau)
    (e : ℚ) (he : 0 ≤ e) (ht : 7 ≤ r.lo*r.tau*e) :
    knotOK (r.cut n e) (knotTierError (r.lo*r.tau*e)) := by
  let t := r.lo*r.tau*e
  have hlog := log_cut_lower r n hc htau e he
  have ht0 : (0:ℝ) < (t:ℝ) := Rat.cast_pos.mpr (show 0 < t by dsimp [t]; linarith)
  have pay (k c : ℚ) (hk : k ≤ t) (hcn : 0 ≤ c)
      (tier : LegendreInputs.endpointBudget (k : ℝ) c) :
      knotOK (r.cut n e) (knotRound (c/t^3)) := by
    have hk' : (k:ℝ) ≤ Real.log (r.cut n e) := (Rat.cast_le.mpr hk).trans hlog
    have hx : Real.exp (k:ℝ) ≤ r.cut n e := by
      rw [cut_exponential, Real.exp_le_exp]
      simpa only [cut_exponential, Real.log_exp] using hk'
    have hh := (tier _ hx).trans (div_le_div_of_nonneg_left (Rat.cast_nonneg.mpr hcn)
      (pow_pos ht0 3) (pow_le_pow_left₀ ht0.le hlog 3))
    have hu := Rat.cast_le (K := ℝ) |>.2 (le_knotRound (c/t^3))
    simp only [Rat.cast_div, Rat.cast_pow] at hu
    simpa only [knotOK, LegendreInputs.center, sub_add_eq_sub_sub] using hh.trans hu
  change knotOK _ (knotTierError t)
  unfold knotTierError
  split_ifs with h23 h11
  · exact pay 23 (21/100) h23 (by norm_num) (by simpa using pe.h23)
  · exact pay 11 1 h11 (by norm_num) (by simpa using pe.h11)
  · exact pay 7 (5/2) ht (by norm_num) (by simpa using pe.h7)

theorem hleft_eq_F8 (x : ℝ) (hx : 0 ≤ x) : LegendreInputs.Hleft x = LegendreP2.Hleft x := by
  unfold LegendreInputs.Hleft LegendreP2.Hleft
  congr 1
  ext p
  rw [Primes.mem_primesLT_real hx]
  simp only [LegendreInputs.primesLT, Nat.mem_primesBelow, Nat.lt_ceil]

/-- A small endpoint can be dispatched with one prime and the rational bound
on the F8 suffix maximum at that prime; no value of M is an input. -/
def SmallKnotCertificate (t err : ℚ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ (p:ℝ) ≤ Real.exp t ∧ Primes.smallEndpointSuffix p ≤ (err:ℝ)

theorem smallKnot_sound (pe : LegendreInputs.PrimeEstimates) (r : BandRow)
    (n : ℕ) (hc : r.Contains (logX n)) (htau : 0 ≤ r.tau)
    (e err : ℚ) (he : 0 ≤ e) (h : SmallKnotCertificate (r.lo*r.tau*e) err) :
    knotOK (r.cut n e) err := by
  obtain ⟨p, hp, hmin, hprice⟩ := h
  have h11 : LegendreP2.endpointBudget 11 1 := by
    intro x hx
    have hz := (Real.exp_pos 11).le.trans hx
    simpa only [hleft_eq_F8 x hz, LegendreInputs.center, sub_add_eq_sub_sub,
      LegendreInputs.mertensConstant, LegendreP2.mertensConstant] using pe.h11 x hx
  have hx := Real.exp_le_exp.mpr (log_cut_lower r n hc htau e he)
  have hz : 0 < r.cut n e := by rw [cut_exponential]; exact Real.exp_pos _
  rw [Real.exp_log hz] at hx
  have H := (Primes.smallEndpointSuffix_bound h11 hp (hmin.trans hx)).trans hprice
  simpa only [knotOK, hleft_eq_F8 _ hz.le, LegendreInputs.mertensConstant,
    LegendreP2.mertensConstant] using H

end LegendreP2.Proofs.G25
