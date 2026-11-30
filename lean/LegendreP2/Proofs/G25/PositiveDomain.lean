import LegendreP2.Proofs.G25.Positive
import LegendreP2.Interval.Exp

/-! S9 smooth9_proof. Verify the true hybrid boundary at Z and the marked
Rosser level on every real window in the seven rows, including endpoints.
Here t is the right edge of a marked cell in D-exponents. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton LegendreP2.Interval
noncomputable section

private theorem exp_anchor : (463181 : ℝ) < Real.exp ((653/50 : ℚ) : ℝ) := by
  have h : (463181 : ℚ) < (expPoint 16 (653/50)).lo := by decide +kernel
  exact (by exact_mod_cast h : (463181 : ℝ) < ((expPoint 16 (653/50)).lo : ℝ)).trans_le
    (expPoint_sound 16 (653/50)).1

private theorem hybridExponents : ∀ i : Fin 7,
    let r := (hybridRow i).band
    0 < r.tau ∧ 0 < r.lo ∧ 0 < r.b ∧ 0 < 1/2-r.tau*r.b ∧
    653/50 ≤ r.tau*r.b*r.lo ∧ 653/50 ≤ (1/2-r.tau*r.b)*r.lo := by decide +kernel

theorem hybridDomain (i : Fin 7) (n : ℕ) (hc : (hybridRow i).band.Contains (logX n))
    (t : ℝ) (ht : t ≤ ((hybridRow i).band.b : ℝ)) :
    let r := (hybridRow i).band
    463181 < (r.kernel n).Z ∧
      100000 < Real.exp ((1/2-(r.tau:ℝ)*t)*logX n) := by
  let r := (hybridRow i).band
  change 463181 < (r.kernel n).Z ∧ 100000 < Real.exp ((1/2-(r.tau:ℝ)*t)*logX n)
  obtain ⟨hta,hlo,hb,hcpos,hZ,hY⟩ := hybridExponents i
  have htau : 0 ≤ (r.tau : ℝ) := by exact_mod_cast hta.le
  have hL : 0 ≤ logX n := (by exact_mod_cast hlo.le : (0:ℝ) ≤ r.lo).trans hc.1
  have hb' : 0 ≤ (r.b : ℝ) := by exact_mod_cast hb.le
  have hz : ((653/50 : ℚ) : ℝ) ≤ (r.tau:ℝ)*r.b*r.lo := by exact_mod_cast hZ
  have hy : ((653/50 : ℚ) : ℝ) ≤ (1/2-(r.tau:ℝ)*r.b)*r.lo := by
    simpa only [Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr hY
  have hc' : 0 ≤ 1/2-(r.tau:ℝ)*r.b := by
    simpa only [Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
      Rat.cast_zero] using (Rat.cast_le (K := ℝ)).mpr hcpos.le
  constructor
  · change 463181 < Real.exp ((r.tau:ℝ)*logX n) ^ (r.b:ℝ)
    rw [← Real.exp_mul, mul_right_comm]
    exact exp_anchor.trans_le (Real.exp_le_exp.mpr
      (hz.trans (mul_le_mul_of_nonneg_left hc.1 (mul_nonneg htau hb'))))
  · apply lt_trans (by norm_num : (100000:ℝ) < 463181)
    apply exp_anchor.trans_le
    apply Real.exp_le_exp.mpr
    exact hy.trans ((mul_le_mul_of_nonneg_left hc.1 hc').trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left (mul_le_mul_of_nonneg_left ht htau) _) hL))

end
end LegendreP2.Proofs.G25
