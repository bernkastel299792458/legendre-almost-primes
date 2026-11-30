import LegendreP2.Proofs.G08.EulerBridge

/-! P4b. The internal-endpoint bound for the hybrid odd-prime potential,
from R1 `audit_hybrid` §2 and L0b `INPUTS` §2. -/

namespace LegendreP2.Proofs.G08
open Skeleton

private theorem tagPotential_eq_mixed (t : ℝ) :
    tagPotential hybridC 463181 t = Primes.mixedPotential 463181 t := by
  simp only [tagPotential, hybridC, Primes.mixedPotential, oddEuler_eq_oddV]

theorem hybrid_ratio (dim : LegendreInputs.dimension 463181 (100027/100000))
    (top : ℝ) : PositiveRatio (tagPotential hybridC 463181) (100027/100000) top := by
  have hdim : LegendreP2.dimension 463181 (100027/100000) := by
    intro a b ha hab hb
    simpa only [LegendreInputs.productNorm, LegendreInputs.V, primesLT_eq, productNorm, V]
      using dim a b ha hab hb
  intro u v hu huv _
  have hv := hu.trans_le huv
  constructor
  · unfold tagPotential
    split_ifs
    · have hc : 0 < hybridC :=
        mul_pos (Real.log_pos (by norm_num)) (oddEuler_pos _)
      exact lt_min zero_lt_one (div_pos hc hv)
    · exact oddEuler_pos _
  · have h := Primes.mixed_dimension (by norm_num : (3 : ℝ) ≤ 463181)
        (by norm_num : (1 : ℝ) ≤ 100027/100000) hdim hu huv
    simp only [tagPotential_eq_mixed]
    calc
      _ ≤ ((100027/100000) * (v * Primes.mixedPotential 463181 v)) / u :=
        (le_div_iff₀ hu).2 (by simpa only [mul_comm (Primes.mixedPotential 463181 u) u] using h)
      _ = _ := by ring

end LegendreP2.Proofs.G08
