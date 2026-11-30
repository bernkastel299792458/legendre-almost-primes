import LegendreP2.Proofs.G28.TightData
import LegendreP2.Proofs.G28.AnalyticTight
import LegendreP2.Proofs.G28.Short168
import LegendreP2.Proofs.G28.Short169
import LegendreP2.Proofs.G28.Short170
import LegendreP2.Proofs.G28.Short171
import LegendreP2.Proofs.G28.Short172
import LegendreP2.Proofs.G28.Short173

/-! S7 EXTENSION_PROOF §§I,V. The seven terminal wheel blocks of the
original [339,340] plan, for all eligible integer windows and outer primes. -/

namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton

set_option maxRecDepth 10000 in
theorem tightLateWheel_prices (i : Fin tightPlan.jobs.length) (hi : 168 ≤ i.val) :
    ∀ s ∈ tightPlan.jobs[i].block.steps, PrimeHeightJob tightRow tightPlan.jobs[i] s := by
  obtain ⟨k, hk⟩ := i
  change 168 ≤ k at hi
  have upper : k < 175 := by simpa only [show tightPlan.jobs.length = 175 by decide +kernel] using hk
  have cases_k : k = 168 ∨ k = 169 ∨ k = 170 ∨ k = 171 ∨ k = 172 ∨ k = 173 ∨ k = 174 := by omega
  rcases cases_k with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tightBlock168_prices
  · exact tightBlock169_prices
  · exact tightBlock170_prices
  · exact tightBlock171_prices
  · exact tightBlock172_prices
  · exact tightBlock173_prices
  · exact tightBlock174_prices

#print axioms tightLateWheel_prices

end LegendreP2.Proofs.G28
