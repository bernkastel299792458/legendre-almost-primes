import LegendreP2.Proofs.G28.Packed163
import LegendreP2.Proofs.G28.Mask164
import LegendreP2.Proofs.G28.Mask165
import LegendreP2.Proofs.G28.Mask166
import LegendreP2.Proofs.G28.Mask167
import LegendreP2.Proofs.G28.TightWheel

/-! S7 EXTENSION_PROOF §V. Assemble the twelve terminal wheel blocks of the
frozen tight row from their uniform estimates on the actual quotient window. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton

set_option maxRecDepth 10000 in
theorem tightVerifiedWheel_prices (i : Fin tightPlan.jobs.length) (hi : 163 ≤ i.val) :
    ∀ s ∈ tightPlan.jobs[i].block.steps, PrimeHeightJob tightRow tightPlan.jobs[i] s := by
  by_cases late : 168 ≤ i.val
  · exact tightLateWheel_prices i late
  obtain ⟨k, hk⟩ := i
  change 163 ≤ k at hi
  change ¬ 168 ≤ k at late
  have hk' : k = 163 ∨ k = 164 ∨ k = 165 ∨ k = 166 ∨ k = 167 := by omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl
  · exact tightBlock163_prices
  · exact tightBlock164_prices
  · exact tightBlock165_prices
  · exact tightBlock166_prices
  · exact tightBlock167_prices

#print axioms tightVerifiedWheel_prices
end LegendreP2.Proofs.G28
