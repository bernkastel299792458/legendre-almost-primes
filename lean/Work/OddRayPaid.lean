import OddRay112
import OddRay113
import OddRay114
import OddRay115
import OddRay116
import FinalK1Tail

namespace K1Next.OddRay
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 K1Tail K1Assembly
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000

theorem suffix {j : ℕ} {b : BlockJob} (pos : 112≤j) (hj : plan.jobs[j]?=some b) :
    (∀ s∈b.block.steps, PrimeHeightJob Ray.r b s) ∧ OscillationJob Ray.r b := by
  obtain ⟨lim,_⟩ := List.getElem?_eq_some_iff.mp hj
  have size : plan.jobs.length=118 := by decide +kernel
  rw [size] at lim
  have loc : j=112 ∨ j=113 ∨ j=114 ∨ j=115 ∨ j=116 ∨ j=117 := by omega
  rcases loc with rfl | rfl | rfl | rfl | rfl | rfl
  · have e : b112=b := Option.some.inj (by exact hj)
    exact e ▸ complete112
  · have e : b113=b := Option.some.inj (by exact hj)
    exact e ▸ complete113
  · have e : b114=b := Option.some.inj (by exact hj)
    exact e ▸ complete114
  · have e : b115=b := Option.some.inj (by exact hj)
    exact e ▸ complete115
  · have e : b116=b := Option.some.inj (by exact hj)
    exact e ▸ complete116
  · have e : Ray.terminalJob=b := Option.some.inj (by exact hj)
    exact e ▸ Ray.terminal_block.2


#print axioms suffix
end
end K1Next.OddRay
