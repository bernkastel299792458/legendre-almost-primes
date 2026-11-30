import LegendreP2.Skeleton.Low

/-! S9 §3, L2. On the positive axis the product of the tag potential
and its argument is the increasing function `min t c`. -/

namespace LegendreP2.Proofs.G23
open LegendreP2.Skeleton

theorem continuousTagRatio (c top : ℝ) (hc : 0 < c) :
    PositiveRatio (fun t => min 1 (c/t)) 1 top := by
  intro u v hu huv _
  have hv := hu.trans_le huv
  have h (t : ℝ) (ht : 0 < t) : t * min 1 (c/t) = min t c := by
    have he : t * (c/t) = c := by field_simp
    rw [mul_min_of_nonneg _ _ ht.le, mul_one, he]
  refine ⟨lt_min zero_lt_one (div_pos hc hv), ?_⟩
  rw [one_mul, div_mul_eq_mul_div, le_div_iff₀ hu, mul_comm _ u, h u hu, h v hv]
  exact min_le_min_right c huv

end LegendreP2.Proofs.G23
