import Odd625Part165
import Odd625Part168
import Odd625Part171
import Odd625Part175
namespace K1Next
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
open K1Tail G25
namespace Odd625

theorem suffix {j : ℕ} {b : BlockJob} (pos : 165≤j) (hj : plan.jobs[j]?=some b) :
    (∀ s∈b.block.steps, PrimeHeightJob r625 b s) ∧ OscillationJob r625 b := by
  obtain ⟨lim,_⟩ := List.getElem?_eq_some_iff.mp hj
  have hl : plan.jobs.length=180 := by decide +kernel
  rw [hl] at lim
  have loc : j=165 ∨ j=166 ∨ j=167 ∨ j=168 ∨ j=169 ∨ j=170 ∨ j=171 ∨ j=172 ∨ j=173 ∨ j=174 ∨ j=175 ∨ j=176 ∨ j=177 ∨ j=178 ∨ j=179 := by omega
  rcases loc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : b165=b := Option.some.inj (by exact hj)
    exact eq ▸ complete165
  · have eq : b166=b := Option.some.inj (by exact hj)
    exact eq ▸ complete166
  · have eq : b167=b := Option.some.inj (by exact hj)
    exact eq ▸ complete167
  · have eq : b168=b := Option.some.inj (by exact hj)
    exact eq ▸ complete168
  · have eq : b169=b := Option.some.inj (by exact hj)
    exact eq ▸ complete169
  · have eq : b170=b := Option.some.inj (by exact hj)
    exact eq ▸ complete170
  · have eq : b171=b := Option.some.inj (by exact hj)
    exact eq ▸ complete171
  · have eq : b172=b := Option.some.inj (by exact hj)
    exact eq ▸ complete172
  · have eq : b173=b := Option.some.inj (by exact hj)
    exact eq ▸ complete173
  · have eq : b174=b := Option.some.inj (by exact hj)
    exact eq ▸ complete174
  · have eq : b175=b := Option.some.inj (by exact hj)
    exact eq ▸ complete175
  · have eq : b176=b := Option.some.inj (by exact hj)
    exact eq ▸ complete176
  · have eq : b177=b := Option.some.inj (by exact hj)
    exact eq ▸ complete177
  · have eq : b178=b := Option.some.inj (by exact hj)
    exact eq ▸ complete178
  · have eq : b179=b := Option.some.inj (by exact hj)
    exact eq ▸ complete179
#print axioms suffix
end Odd625
end
end K1Next
