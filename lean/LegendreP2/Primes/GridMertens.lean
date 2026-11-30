import LegendreP2.Primes.FiniteThreshold
import LegendreP2.Primes.FiniteGridLog

/-! F8 / P3. Anchor the M interval at Dusart's own first valid point.
The finite sum and both logarithms have separate kernel certificates. -/
namespace LegendreP2.Primes

theorem mertens_grid_bounds (h : Dusart56) :
    (261496 : ℝ)/1000000 ≤ mertensConstant ∧ mertensConstant ≤ (261626 : ℝ)/1000000 := by
  obtain ⟨hp₁,hp₂⟩ := primeH_threshold
  obtain ⟨hl₁,_,hll₁,hll₂⟩ := log_threshold_boxes
  obtain ⟨he₁,he₂⟩ := abs_le.mp (h 2278383 le_rfl)
  have hb : (1/5 : ℝ)/(Real.log 2278383)^3 ≤ 64/10^6 := by
    calc
      _ ≤ (1/5 : ℝ)/((146389764 : ℝ)/10^7)^3 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by gcongr)
      _ ≤ _ := by norm_num
  constructor <;> linarith

end LegendreP2.Primes
