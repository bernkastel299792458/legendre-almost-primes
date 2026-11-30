import LegendreP2.Skeleton.Low
import LegendreP2.Primes.DimensionRows01
import LegendreP2.Primes.Normalization
import LegendreP2.Primes.Endpoints

/-! S9 PROOF §3 (L1). Transfer the F8 certificate for the strict prime
product at every real cutoff up to 90233 to the odd-prime tag potential. -/
namespace LegendreP2.Proofs.G23
open LegendreP2.Skeleton LegendreP2.Primes
noncomputable section

/-- Both products exclude the cutoff itself. Removing the factor for 2
therefore doubles the full product throughout the range used by L1. -/
theorem oddEuler_eq_twice_V {t : ℝ} (ht : 2 < t) : oddEuler t = 2 * V t := by
  have he : oddPrimes t = (primesLT t).erase 2 := by
    ext q
    simp only [oddPrimes, Finset.mem_filter, Finset.mem_range, Nat.lt_ceil,
      Finset.mem_erase, mem_primesLT_real (show 0 ≤ t by linarith)]
    constructor
    · rintro ⟨hlt, hq, hodd⟩
      exact ⟨ne_of_gt hodd, hlt, hq⟩
    · rintro ⟨hne, hlt, hq⟩
      exact ⟨hlt, hq, lt_of_le_of_ne hq.two_le (Ne.symm hne)⟩
  rw [← oddV_eq ht]
  simp only [oddEuler, oddV, he, one_div]

theorem finiteTagDomain (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) (hu : p ≤ 65536) :
    Real.log p * oddEuler p < (1123/1000 : ℝ) := by
  have h := DimensionScan.through_90233.past (p : ℝ) (by exact_mod_cast h3)
    (by change (p : ℝ) ≤ 90233; exact_mod_cast (show p ≤ 90233 by omega))
  change (10000000 * Real.log p) * (1125899906842624 * V p) ≤ 6320780443053460006350 at h
  rw [oddEuler_eq_twice_V (by exact_mod_cast (show 2 < p by omega))]
  linarith only [h]

end
end LegendreP2.Proofs.G23
