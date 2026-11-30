import LegendreP2.Proofs.G03.Seam
import LegendreP2.Proofs.G03.Finite
import LegendreP2.Proofs.G03.Estimates
import LegendreP2.Proofs.G03.ProductCorrection
import LegendreP2.Proofs.G03.HalfBox

/-! G03, L0b §§2–3. Assemble the skeleton's nine prime estimates from
its inclusive formulation of Dusart 5.6. -/
namespace LegendreP2.Proofs.G03

theorem derive (h : LegendreInputs.Dusart56) : LegendreInputs.PrimeEstimates := by
  obtain ⟨h7, h11, h23⟩ := endpointTiers h finitePrimeChecks
  obtain ⟨upper, lower, expLower, dim⟩ := productEstimates h finitePrimeChecks productCorrection
  exact ⟨h7, h11, h23, upper, lower, expLower, dim,
    globalPrimeCount h finitePrimeChecks, halfBoxEstimate h23⟩

end LegendreP2.Proofs.G03
