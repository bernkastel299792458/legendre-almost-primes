import Odd565Part168
import Odd565Part172
import Odd565Part178
import Odd565Part184
import Odd565Part190
namespace K1Next
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
open K1Tail G25
namespace Odd565

theorem suffix {j : ℕ} {b : BlockJob} (pos : 168≤j) (hj : plan.jobs[j]?=some b) :
    (∀ s∈b.block.steps, PrimeHeightJob r565 b s) ∧ OscillationJob r565 b := by
  obtain ⟨lim,_⟩ := List.getElem?_eq_some_iff.mp hj
  have hl : plan.jobs.length=196 := by decide +kernel
  rw [hl] at lim
  have loc : j=168 ∨ j=169 ∨ j=170 ∨ j=171 ∨ j=172 ∨ j=173 ∨ j=174 ∨ j=175 ∨ j=176 ∨ j=177 ∨ j=178 ∨ j=179 ∨ j=180 ∨ j=181 ∨ j=182 ∨ j=183 ∨ j=184 ∨ j=185 ∨ j=186 ∨ j=187 ∨ j=188 ∨ j=189 ∨ j=190 ∨ j=191 ∨ j=192 ∨ j=193 ∨ j=194 ∨ j=195 := by omega
  rcases loc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · have eq : b180=b := Option.some.inj (by exact hj)
    exact eq ▸ complete180
  · have eq : b181=b := Option.some.inj (by exact hj)
    exact eq ▸ complete181
  · have eq : b182=b := Option.some.inj (by exact hj)
    exact eq ▸ complete182
  · have eq : b183=b := Option.some.inj (by exact hj)
    exact eq ▸ complete183
  · have eq : b184=b := Option.some.inj (by exact hj)
    exact eq ▸ complete184
  · have eq : b185=b := Option.some.inj (by exact hj)
    exact eq ▸ complete185
  · have eq : b186=b := Option.some.inj (by exact hj)
    exact eq ▸ complete186
  · have eq : b187=b := Option.some.inj (by exact hj)
    exact eq ▸ complete187
  · have eq : b188=b := Option.some.inj (by exact hj)
    exact eq ▸ complete188
  · have eq : b189=b := Option.some.inj (by exact hj)
    exact eq ▸ complete189
  · have eq : b190=b := Option.some.inj (by exact hj)
    exact eq ▸ complete190
  · have eq : b191=b := Option.some.inj (by exact hj)
    exact eq ▸ complete191
  · have eq : b192=b := Option.some.inj (by exact hj)
    exact eq ▸ complete192
  · have eq : b193=b := Option.some.inj (by exact hj)
    exact eq ▸ complete193
  · have eq : b194=b := Option.some.inj (by exact hj)
    exact eq ▸ complete194
  · have eq : b195=b := Option.some.inj (by exact hj)
    exact eq ▸ complete195
#print axioms suffix
end Odd565
end
end K1Next
