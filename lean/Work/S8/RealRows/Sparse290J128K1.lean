import SmoothPrices.S8HybridBoth
import S8.RealRows.Sparse290Plan
namespace ClosedCusp.Sparse290.J128K1
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def q0 : List (ℕ×ℕ) := [(12818,1905),(13018,1931),(13206,1961),(13478,1989),(13734,2029),(14004,2069)]
theorem q0_ok : p127.wheel.CapTable q0 := SparseWheel.caps127 p127 rfl q0 (by decide +kernel)
def q6 : List (ℕ×ℕ) := [(14334,2109),(14662,2159),(15024,2208),(15432,2263),(15876,2324),(16296,2376)]
theorem q6_ok : p127.wheel.CapTable q6 := SparseWheel.caps127 p127 rfl q6 (by decide +kernel)
def q12 : List (ℕ×ℕ) := [(16382,2390),(16386,2391),(16464,2403),(16562,2415),(16652,2428),(16766,2442)]
theorem q12_ok : p127.wheel.CapTable q12 := SparseWheel.caps127 p127 rfl q12 (by decide +kernel)
def q18 : List (ℕ×ℕ) := [(16890,2459),(16956,2468),(17046,2478),(17254,2500),(17436,2531),(17612,2554)]
theorem q18_ok : p127.wheel.CapTable q18 := SparseWheel.caps127 p127 rfl q18 (by decide +kernel)
def q24 : List (ℕ×ℕ) := [(17642,2558),(17892,2588),(18152,2625),(18376,2653),(18436,2663),(18738,2704)]
theorem q24_ok : p127.wheel.CapTable q24 := SparseWheel.caps127 p127 rfl q24 (by decide +kernel)
def q30 : List (ℕ×ℕ) := [(19052,2748),(19208,2768),(19416,2795),(19844,2848),(20162,2893),(20252,2911)]
theorem q30_ok : p127.wheel.CapTable q30 := SparseWheel.caps127 p127 rfl q30 (by decide +kernel)
def q36 : List (ℕ×ℕ) := [(20754,2971),(21260,3037),(21308,3045),(21924,3126),(22437,3193),(22626,3216)]
theorem q36_ok : p127.wheel.CapTable q36 := SparseWheel.caps127 p127 rfl q36 (by decide +kernel)
def q42 : List (ℕ×ℕ) := [(23404,3318),(24294,3433),(25236,3564),(26340,3702),(27570,3864),(28982,4045)]
theorem q42_ok : p127.wheel.CapTable q42 := SparseWheel.caps127 p127 rfl q42 (by decide +kernel)
def caps := [q0,q6,q12,q18,q24,q30,q36,q42].flatten
theorem sound : p127.wheel.CapTable caps := by
  intro e he
  obtain ⟨g,hg,h⟩ := List.mem_flatten.mp he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | hg
  · exact q0_ok e h
  rcases hg with rfl | hg
  · exact q6_ok e h
  rcases hg with rfl | hg
  · exact q12_ok e h
  rcases hg with rfl | hg
  · exact q18_ok e h
  rcases hg with rfl | hg
  · exact q24_ok e h
  rcases hg with rfl | hg
  · exact q30_ok e h
  rcases hg with rfl | hg
  · exact q36_ok e h
  subst g
  exact q42_ok e h
theorem paid : PrimeHeightJob r job128 (job128.block.steps[1]'(by decide +kernel)) :=
  RowWheel.cap_paid sound r context.adm context.deg 306 rfl (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paid
end
end ClosedCusp.Sparse290.J128K1
