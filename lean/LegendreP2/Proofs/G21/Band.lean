import LegendreP2.Skeleton.Band

/-! T2a, S5 ASSEMBLY §1 and S9 PROOF §1. Row geometry, the strict degree
bound at the last integer of the square window, and positive unit mass. -/

namespace LegendreP2.Proofs.G21

open LegendreP2.Skeleton

private theorem window_degree (r : BandRow) (n : ℕ) (hn : 0 < (n : ℝ))
    (hlo : (r.lo : ℝ) ≤ logX n) (heps : 0 < (r.eps : ℝ))
    (htau : 0 < (r.tau : ℝ)) (hd : r.DegreeOK) :
    ((n^2 + 2*n : ℕ) : ℝ) < (r.kernel n).D ^ (r.kernel n).g := by
  have hx : Real.exp (logX n) = (n : ℝ)^2 :=
    Real.exp_log (sq_pos_of_pos hn)
  have hhalf : Real.exp (logX n / 2) = n := by
    rw [Real.exp_half, hx, Real.sqrt_sq hn.le]
  have hslack : 2 / (n : ℝ) < (r.eps : ℝ) * logX n := calc
    2 / (n : ℝ) = 2 * Real.exp (-(logX n) / 2) := by
      rw [neg_div, Real.exp_neg, hhalf, div_eq_mul_inv]
    _ ≤ 2 * Real.exp (-(r.lo : ℝ) / 2) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Real.exp_le_exp.mpr (by linarith)
    _ < (r.eps : ℝ) * r.lo := hd
    _ ≤ (r.eps : ℝ) * logX n := mul_le_mul_of_nonneg_left hlo heps.le
  have hfactor : 2 / (n : ℝ) + 1 < Real.exp ((r.eps : ℝ) * logX n) :=
    (add_lt_add_left hslack 1).trans_le (Real.add_one_le_exp _)
  have hg : (r.tau : ℝ) * (r.g : ℝ) = 1 + (r.eps : ℝ) := by
    simp only [BandRow.g, Rat.cast_div, Rat.cast_add, Rat.cast_one]
    field_simp [htau.ne']
  push_cast
  calc
    (n : ℝ)^2 + 2*n = (n : ℝ)^2 * (2 / n + 1) := by field_simp; ring
    _ < (n : ℝ)^2 * Real.exp ((r.eps : ℝ) * logX n) :=
      mul_lt_mul_of_pos_left hfactor (sq_pos_of_pos hn)
    _ = Real.exp (logX n + (r.eps : ℝ) * logX n) := by rw [Real.exp_add, hx]
    _ = (r.kernel n).D ^ (r.kernel n).g := by
      change _ = Real.exp ((r.tau : ℝ) * logX n) ^ (r.g : ℝ)
      rw [← Real.exp_mul, mul_right_comm, hg, add_mul, one_mul]

theorem band_geometry (r : BandRow) (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n))
    (ha : r.Admissible) (hd : r.DegreeOK) :
    (r.kernel n).Valid ∧ ((n^2 + 2*n : ℕ) : ℝ) < (r.kernel n).D ^ (r.kernel n).g ∧
    0 < r.unitMass n := by
  obtain ⟨hlo, htau, heps, _, hδ, hcurve, hV, hVa, hab, hb, hU, hU1, _, _⟩ := ha
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hL : 0 < logX n := (Rat.cast_pos.mpr hlo).trans_le hc.1
  have ht : 0 < (r.tau : ℝ) := Rat.cast_pos.mpr htau
  let D := Real.exp ((r.tau : ℝ) * logX n)
  have hD : 1 < D := Real.one_lt_exp_iff.mpr (mul_pos ht hL)
  refine ⟨?_, window_degree r n hn' hc.1 (Rat.cast_pos.mpr heps) ht hd, ?_⟩
  · refine ⟨hD, Rat.cast_pos.mpr hV, Rat.cast_lt.mpr ((hVa.trans_le hab).trans (hb.trans hU)),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Rat.cast_nonneg.mpr hcurve⟩
    · change (r.U : ℝ) < 1
      exact_mod_cast hU1
    · change (1 : ℝ) / 3 < (r.U : ℝ)
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
        (Rat.cast_lt (K := ℝ)).mpr hU
    · change (r.g : ℝ) = 2 * (r.U : ℝ) + (r.V : ℝ)
      exact_mod_cast (show r.g = 2 * r.U + r.V by unfold BandRow.V BandRow.U; ring)
    · change (1 : ℝ) = (r.U : ℝ) + 2 * (r.V : ℝ)
      exact_mod_cast (show 1 = r.U + 2 * r.V by unfold BandRow.V; ring)
    · exact Real.rpow_le_rpow_of_exponent_le hD.le (Rat.cast_le.mpr hVa.le)
    · exact Real.rpow_le_rpow_of_exponent_le hD.le (Rat.cast_le.mpr hab)
    · change (D ^ (r.b : ℝ)) ^ 3 < D
      have hb3 : (r.b : ℝ) * (3 : ℕ) < 1 := by
        exact_mod_cast (show r.b * 3 < 1 by linarith)
      calc
        (D ^ (r.b : ℝ)) ^ 3 = D ^ ((r.b : ℝ) * (3 : ℕ)) :=
          (Real.rpow_mul_natCast (zero_lt_one.trans hD).le _ 3).symm
        _ < D ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hD hb3
        _ = D := Real.rpow_one _
    · exact Real.rpow_le_rpow_of_exponent_le hD.le (Rat.cast_le.mpr (hb.trans hU).le)
  · have hδ' : (r.delta : ℝ) < 1 := by
      exact_mod_cast (show r.delta < 1 by linarith)
    exact div_pos (mul_pos (sub_pos.mpr hδ') (mul_pos (by norm_num) hn')) (mul_pos ht hL)

end LegendreP2.Proofs.G21
