import LegendreP2.Proofs.G03.Bridge
import LegendreP2.Proofs.G03.Gamma
import LegendreP2.Primes.DimensionRows11
import LegendreP2.Primes.FiniteThreshold
import LegendreP2.Interval.Tactic

/-! G03 I1, L0b §3 step 1. Bound M directly from its defining series, using
the validated strict Euler product and inclusive reciprocal sum at the last
integer of the finite sieve. Apply this independent enclosure on both closed
endpoint grids, including their common boundary and their final endpoint. -/

namespace LegendreP2.Proofs.G03
open Primes

private theorem successor_prefix (n : ℕ) : Hleft ((n+1 : ℕ) : ℝ) = primeH (n : ℝ) := by
  unfold Hleft primeH
  congr 1
  ext p
  rw [mem_primesLT_real (by positivity), mem_primesLE_real (by positivity)]
  exact and_congr_left fun _ => by exact_mod_cast (Nat.lt_succ_iff : p < n+1 ↔ p ≤ n)

/-- An enclosure of the prime Mertens constant independent of Dusart 5.6. -/
theorem mertens_bounds : (261496 : ℝ)/1000000 ≤ mertensConstant ∧
    mertensConstant ≤ (261626 : ℝ)/1000000 := by
  have v₁ : (43179719797932 : ℝ) ≤ 1125899906842624 * V 2278384 :=
    DimensionScan.through_2278383.prodlo
  have v₂ : (1125899906842624 : ℝ) * V 2278384 ≤ 43179719953476 :=
    DimensionScan.through_2278383.prodhi
  have lv₁ : -(3260967/1000000 : ℝ) ≤ Real.log (V 2278384) :=
    (show -(3260967/1000000 : ℝ) < Real.log (43179719797932/1125899906842624) by
      interval_cert 48 14).le.trans (Real.log_le_log (by norm_num) (by linarith only [v₁]))
  have lv₂ : Real.log (V 2278384) ≤ -(3260966/1000000 : ℝ) :=
    (Real.log_le_log (V_pos _) (show V 2278384 ≤ 43179719953476/1125899906842624 by
      linarith only [v₂])).trans (show Real.log (43179719953476/1125899906842624) <
        -(3260966/1000000 : ℝ) by interval_cert 48 14).le
  have hid := log_productNorm (x := (2278384 : ℝ)) (by norm_num)
  have hlog := Real.log_pos (show (1 : ℝ) < 2278384 by norm_num)
  rw [productNorm, Real.log_mul (mul_pos (Real.exp_pos _) hlog).ne' (V_pos _).ne',
    Real.log_mul (Real.exp_pos _).ne' hlog.ne', Real.log_exp] at hid
  have hp : Hleft 2278384 = primeH 2278383 := successor_prefix 2278383
  rw [hp] at hid
  obtain ⟨q₁,q₂⟩ := primeCorrectionTail_bounds (x := (2278384 : ℝ)) (by norm_num)
  obtain ⟨r₁,r₂⟩ := primeH_threshold
  constructor
  · linarith only [hid, q₂, r₁, lv₁, gamma_lower]
  · linarith only [hid, q₁, r₂, lv₂, gamma_upper]

/-- The full, closed reciprocal-sum field of I1. -/
theorem finiteRecip (x s c : ℝ) (tier : s = 7 ∧ c = 5/2 ∨ s = 11 ∧ c = 1)
    (hx : Real.exp s ≤ x) (hT : x ≤ 2278383) :
    |LegendreInputs.Hleft x - LegendreInputs.center x| ≤ c / (Real.log x)^3 := by
  rw [error_eq]
  obtain ⟨st,g₇⟩ := coversSeven state1000
  obtain ⟨_,g₁₁⟩ := coversEleven st
  have hm₁ : (gridMLo : ℝ) ≤ mertensConstant := by
    simpa [gridMLo] using mertens_bounds.1
  have hm₂ : mertensConstant ≤ (gridMHi : ℝ) := by
    simpa [gridMHi] using mertens_bounds.2
  have h₇ : (1000 : ℝ) < Real.exp 7 := by interval_cert 32 14
  have h₁₁ : (59874 : ℝ) < Real.exp 11 := by interval_cert 40 18
  rcases tier with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · by_cases hb : x ≤ 59874
    · have h := g₇ x (h₇.le.trans hx) hb hm₁ hm₂
      norm_num at h ⊢
      exact h
    · have h := g₁₁ x (le_of_not_ge hb) hT hm₁ hm₂
      have hlog : 0 < Real.log x := Real.log_pos (by linarith only [h₇,hx])
      exact h.trans (div_le_div_of_nonneg_right (by norm_num) (pow_nonneg hlog.le _))
  · exact_mod_cast g₁₁ x (h₁₁.le.trans hx) hT hm₁ hm₂

end LegendreP2.Proofs.G03
