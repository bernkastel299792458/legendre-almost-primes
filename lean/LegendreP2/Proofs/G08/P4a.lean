import LegendreP2.Proofs.G08.EulerBridge
import LegendreP2.Primes.DimensionData

/-! Certify the odd-prime record and the lower bound on its height at the hybrid
cutoff. This is the finite tag comparison in R1 `audit_hybrid` §1 used by S5/S7/S8. -/

namespace LegendreP2.Proofs.G08
open LegendreP2.Skeleton
open LegendreP2.Primes LegendreP2.Primes.DimensionScan

/-- The row ending at `463180` encloses the product with strict cutoff `463181`.
The logarithm comes from a separate outward-rounded check at the cutoff itself. -/
private theorem hybridC_lower : (1.12288 : ℝ) ≤ hybridC := by
  let z : Point := ⟨463181,18,130458729,130458733,0,0,0⟩
  have hlog : (130458729 : ℝ) ≤ 10000000 * Real.log 463181 :=
    (logOK_sound (s := z) (by decide +kernel)).1
  have hprod : (48454162715839 : ℝ) ≤ 1125899906842624 * V 463181 :=
    through_463180.prodlo
  have hpos := Real.log_pos (by norm_num : (1:ℝ) < 463181)
  have h := mul_le_mul hlog hprod (by norm_num) (by positivity)
  rw [hybridC, oddEuler_eq_two_mul_V (by norm_num)]
  linarith only [h]

theorem hybrid_record :
    (1.12288:ℝ) ≤ hybridC ∧
      ∀ p : ℕ, p ∈ oddPrimes 463181 → Real.log p ≤ hybridC / oddEuler p := by
  refine ⟨hybridC_lower, ?_⟩
  intro p hp
  obtain ⟨hr, _, ho⟩ := Finset.mem_filter.mp hp
  have hpB : p < 463181 := by simpa using Finset.mem_range.mp hr
  rw [le_div_iff₀ (oddEuler_pos p), hybridC, oddEuler_eq_oddV, oddEuler_eq_oddV]
  exact tag463181 (by omega) hpB

end LegendreP2.Proofs.G08
