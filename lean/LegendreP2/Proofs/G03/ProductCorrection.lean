import LegendreP2.Proofs.G03.Bridge
import LegendreP2.Primes.Product

/-! I3 (L0b/INPUTS.md §3, step 4). The logarithm of the normalized strict
Euler product plus the reciprocal-sum error equals F8's positive tail. -/

namespace LegendreP2.Proofs.G03
open scoped Real

theorem productCorrection (x : ℝ) (hx : 1 < x) :
    let q := Real.log (LegendreInputs.productNorm x) + (LegendreInputs.Hleft x - LegendreInputs.center x)
    0 ≤ q ∧ q ≤ 1 / (2 * (x-1)) := by
  dsimp only
  rw [productNorm_eq, error_eq, Primes.log_productNorm hx]
  obtain ⟨hl, hu⟩ := Primes.primeCorrectionTail_bounds hx
  constructor <;> linarith

end LegendreP2.Proofs.G03
