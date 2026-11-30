import LegendreP2.Proofs.G20.SmoothBoxSeries
import LegendreP2.Proofs.G20.SmoothFrequency

/-! B6, the trapezoidal Fourier estimate in S8/CERT_S8.md §1.
The integrated box series and the summable single-frequency prices
are compared before dividing by the averaging length. -/

namespace LegendreP2.Proofs.G20
open LegendreP2.Skeleton
noncomputable section

theorem smoothFourier_bound : SmoothBound := by
  intro r a b X l s θ price hs hl hp term hsum
  have hseries := hasSum_sawBox_diff r a b X l s θ
  have hprice := hsum.hasSum.mul_left (2*s)
  have hbound := hseries.norm_le_of_bounded hprice (by
    intro i
    have hπ : 0 < Real.pi * ((i+1 : ℕ) : ℝ) := by positivity
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hπ.le]
    calc
      _ ≤ _ := div_le_div_of_nonneg_right
        (smooth_sin_bound r a b X l s θ price hs hl hp (i+1) (by omega)) hπ.le
      _ = _ := by dsimp only [term, smoothPrice]; ring)
  apply (div_le_iff₀ hs).2
  calc
    _ ≤ _ := hbound
    _ = _ := by ring

end
end LegendreP2.Proofs.G20
