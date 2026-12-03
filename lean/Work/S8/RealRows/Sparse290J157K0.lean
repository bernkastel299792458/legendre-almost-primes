import SmoothPrices.S8SparseWheel
import S8.RealRows.Sparse290Plan
namespace ClosedCusp.Sparse290.J157K0
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def q0 : List (ℕ×ℕ) := [(36,10),(40,11),(41,11),(42,11),(43,12),(44,12)]
theorem q0_ok : p127.wheel.CapTable q0 := SparseWheel.capTable p127 q0 (by decide +kernel)
def q6 : List (ℕ×ℕ) := [(45,12),(46,12),(47,12)]
theorem q6_ok : p127.wheel.CapTable q6 := SparseWheel.capTable p127 q6 (by decide +kernel)
def caps := [q0,q6].flatten
theorem sound : p127.wheel.CapTable caps := by
  intro e he
  obtain ⟨g,hg,h⟩ := List.mem_flatten.mp he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | hg
  · exact q0_ok e h
  subst g
  exact q6_ok e h
theorem paid : PrimeHeightJob r job157 (job157.block.steps[0]'(by decide +kernel)) :=
  RowWheel.cap_paid sound r context.adm context.deg 306 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paid
end
end ClosedCusp.Sparse290.J157K0
