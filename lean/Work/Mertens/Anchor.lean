import Mertens.CorrectionTail
import Mertens.GammaNumeric
import LegendreP2.Proofs.G03.FiniteRecip

namespace DusartWork
open LegendreP2 LegendreP2.Primes

/-- Absolute enclosure obtained from the certified finite product, without a reciprocal-prime asymptotic. -/
theorem mertensNumerical :
    (261497200:ℝ)/1000000000 ≤ mertensConstant ∧
    mertensConstant ≤ (261497232:ℝ)/1000000000 := by
  have v₁ : (43179719797932 : ℝ) ≤ 1125899906842624 * V 2278384 :=
    DimensionScan.through_2278383.prodlo
  have v₂ : (1125899906842624 : ℝ) * V 2278384 ≤ 43179719953476 :=
    DimensionScan.through_2278383.prodhi
  have lv₁ : -(3260966976167/1000000000000 : ℝ) ≤ Real.log (V 2278384) :=
    (show -(3260966976167/1000000000000 : ℝ) < Real.log (43179719797932/1125899906842624) by
      interval_cert 64 24).le.trans (Real.log_le_log (by norm_num) (by linarith only [v₁]))
  have lv₂ : Real.log (V 2278384) ≤ -(3260966972564/1000000000000 : ℝ) :=
    (Real.log_le_log (V_pos _) (show V 2278384 ≤ 43179719953476/1125899906842624 by
      linarith only [v₂])).trans (show Real.log (43179719953476/1125899906842624) <
        -(3260966972564/1000000000000 : ℝ) by interval_cert 64 24).le
  have h := log_productNorm (x := (2278384 : ℝ)) (by norm_num)
  have hlog := Real.log_pos (show (1 : ℝ) < 2278384 by norm_num)
  rw [productNorm, Real.log_mul (mul_pos (Real.exp_pos _) hlog).ne' (V_pos _).ne',
    Real.log_mul (Real.exp_pos _).ne' hlog.ne', Real.log_exp] at h
  have hp (n : ℕ) : Hleft ((n+1:ℕ):ℝ) = primeH (n:ℝ) := by
    unfold Hleft primeH
    congr 1
    ext p
    rw [mem_primesLT_real (by positivity), mem_primesLE_real (by positivity)]
    exact and_congr_left fun _ => by exact_mod_cast (Nat.lt_succ_iff : p < n+1 ↔ p ≤ n)
  have he : Hleft 2278384 = primeH 2278383 := hp 2278383
  rw [he] at h
  have q₁ := (primeCorrectionTail_bounds (x := (2278384:ℝ)) (by norm_num)).1
  constructor
  · linarith only [h,thresholdCorrection,primeH_threshold.1,lv₁,gammaNumerical.1]
  · linarith only [h,q₁,primeH_threshold.2,lv₂,gammaNumerical.2]

/-- The inclusive endpoint of Dusart 5.6, using the actual interval ledger constant. -/
theorem threshold : LegendreInputs.reciprocalBound (1/5) 2278383 := by
  apply (LegendreP2.Proofs.G03.reciprocalBound_iff _ _).mpr
  unfold LegendreP2.reciprocalBound
  have lo : (2683687597537:ℝ)/1000000000000 < Real.log (Real.log 2278383) := by
    interval_cert 64 24
  have hi : Real.log (Real.log 2278383) < (2683687597538:ℝ)/1000000000000 := by
    interval_cert 64 24
  have margin : (6375259:ℝ)/100000000000 < (1/5:ℝ)/(Real.log 2278383)^3 := by
    interval_cert 64 24
  apply abs_le.mpr
  constructor
  · linarith only [hi, margin, mertensNumerical.2, primeH_threshold.1]
  · linarith only [lo, margin, mertensNumerical.1, primeH_threshold.2]

#print axioms mertensNumerical
#print axioms threshold
end DusartWork


