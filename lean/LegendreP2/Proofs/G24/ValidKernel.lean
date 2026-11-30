import LegendreP2.Skeleton.Low

/-! S9 PROOF §1. Extract the Greaves admissibility hypotheses needed by the
bad-square split directly from the checked rational data of a low row. -/

namespace LegendreP2.Proofs.G24

open LegendreP2.Skeleton

theorem validKernel_of_row (s : LowRow) (hs : s ∈ lowRows) (n : ℕ)
    (hc : s.band.Contains (logX n)) : (s.band.kernel n).Valid := by
  let r := s.band
  have ha : r.Admissible := (lowTableChecks s hs).1
  obtain ⟨hlo, ht, _, _, _, hcurve, hv, hva, hab, hb, hu, hu1, _, _⟩ := ha
  let D := Real.exp ((r.tau : ℝ) * logX n)
  have hlog : 0 < logX n := lt_of_lt_of_le (Rat.cast_pos.mpr hlo) hc.1
  have hD : 1 < D := Real.one_lt_exp_iff.mpr (mul_pos (Rat.cast_pos.mpr ht) hlog)
  have degree : r.g = 2 * r.U + r.V := by unfold BandRow.V BandRow.U; ring
  have balance : 1 = r.U + 2 * r.V := by unfold BandRow.V; ring
  refine ⟨hD, Rat.cast_pos.mpr hv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Rat.cast_nonneg.mpr hcurve⟩
  · change (r.V : ℝ) < (r.U : ℝ)
    exact_mod_cast (hva.trans (hab.trans_lt (hb.trans hu)))
  · change (r.U : ℝ) < 1
    exact_mod_cast hu1
  · change 1 / 3 < (r.U : ℝ)
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hu
  · change (r.g : ℝ) = 2 * (r.U : ℝ) + (r.V : ℝ)
    exact_mod_cast degree
  · change 1 = (r.U : ℝ) + 2 * (r.V : ℝ)
    exact_mod_cast balance
  · exact Real.rpow_le_rpow_of_exponent_le hD.le (Rat.cast_le.mpr hva.le)
  · exact Real.rpow_le_rpow_of_exponent_le hD.le (Rat.cast_le.mpr hab)
  · change (D ^ (r.b : ℝ)) ^ (3 : ℕ) < D
    rw [← Real.rpow_natCast, ← Real.rpow_mul ((Real.exp_pos _).le)]
    apply Real.rpow_lt_self_of_one_lt hD
    have hbr : (r.b : ℝ) < 1 / 3 := by
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hb
    norm_num
    linarith
  · exact Real.rpow_le_rpow_of_exponent_le hD.le (Rat.cast_le.mpr (hb.trans hu).le)

end LegendreP2.Proofs.G24
