import LegendreP2.Proofs.G03.FiniteProducts
import LegendreP2.Proofs.G03.FiniteRecip
import LegendreP2.Proofs.G03.ThresholdCountRows
import LegendreP2.Primes.Count

/-! I1, L0b §3. Assemble the two closed reciprocal tiers, the finite
product and dimension estimates, and the inclusive counting certificate. -/
namespace LegendreP2.Proofs.G03

theorem finitePrimeChecks : LegendreInputs.FinitePrimeChecks where
  recip := finiteRecip
  upper := finiteProductUpper
  lower := finiteProductLower (fun x hx hT => finiteRecip x 7 (5/2) (Or.inl ⟨rfl,rfl⟩) hx hT)
  maxF := finiteProductMax
  ratio := finiteProductRatio
  count := fun x hx _ => (countUpper_iff.mpr Primes.primeCountUpper) x hx
  countT := thresholdPrimeCount

end LegendreP2.Proofs.G03
