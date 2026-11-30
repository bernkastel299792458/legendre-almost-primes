import LegendreP2.Skeleton.SieveWeight

/-! W0, S1 WEIGHTS §1 and S8 CERT_S8. The Greaves weight is nonnegative
at or above the initial cutoff, for every admissible curvature. -/

namespace LegendreP2.Proofs.G06

open LegendreP2.Skeleton

theorem greaves_nonneg (k : Greaves) (hk : k.Valid) (p : ℕ)
    (hp : k.z ≤ (p : ℝ)) : 0 ≤ k.w p := by
  have hD : 0 < k.D := zero_lt_one.trans hk.base
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hD k.V) (hk.initial.trans hp)
  rw [Real.log_rpow hD] at hlog
  have ht : k.V ≤ Real.log p / Real.log k.D := (le_div_iff₀ (Real.log_pos hk.base)).mpr hlog
  exact le_min (sub_nonneg.mpr hk.ordered.le)
    (le_min (sub_nonneg.mpr ht)
      (mul_nonneg (mul_nonneg (mul_nonneg hk.curvature (by norm_num))
        (sub_nonneg.mpr hk.u_third.le)) (sq_nonneg _)))

end LegendreP2.Proofs.G06
