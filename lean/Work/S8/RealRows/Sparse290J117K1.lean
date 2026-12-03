import SmoothPrices.S8HybridBoth
import S8.RealRows.Sparse290Plan
namespace ClosedCusp.Sparse290.J117K1
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def q0 : List (ℕ×ℕ) := [(366610,44261),(379412,45775),(393268,47373),(408038,49103),(423786,50947),(440720,52914)]
theorem q0_ok : p127.wheel.CapTable q0 := SparseWheel.caps127 p127 rfl q0 (by decide +kernel)
def q6 : List (ℕ×ℕ) := [(458882,55028),(478314,57296),(499280,59722),(506070,60510),(514790,61536),(521682,62339)]
theorem q6_ok : p127.wheel.CapTable q6 := SparseWheel.caps127 p127 rfl q6 (by decide +kernel)
def q12 : List (ℕ×ℕ) := [(523978,62595),(533444,63713),(543380,64864),(545716,65137),(553696,66072),(564612,67327)]
theorem q12_ok : p127.wheel.CapTable q12 := SparseWheel.caps127 p127 rfl q12 (by decide +kernel)
def q18 : List (ℕ×ℕ) := [(571602,68138),(575996,68654),(587934,70038),(599402,71370),(600366,71490),(613336,73002)]
theorem q18_ok : p127.wheel.CapTable q18 := SparseWheel.caps127 p127 rfl q18 (by decide +kernel)
def q24 : List (ℕ×ℕ) := [(626948,74579),(629270,74841),(641264,76234),(656230,77975),(661452,78570),(671956,79794)]
theorem q24_ok : p127.wheel.CapTable q24 := SparseWheel.caps127 p127 rfl q24 (by decide +kernel)
def q30 : List (ℕ×ℕ) := [(688400,81707),(695960,82589),(705606,83706),(723626,85798),(733092,86880),(742594,87990)]
theorem q30_ok : p127.wheel.CapTable q30 := SparseWheel.caps127 p127 rfl q30 (by decide +kernel)
def q36 : List (ℕ×ℕ) := [(762468,90296),(783286,92713),(805182,95244),(828128,97906),(852186,100697),(877454,103622)]
theorem q36_ok : p127.wheel.CapTable q36 := SparseWheel.caps127 p127 rfl q36 (by decide +kernel)
def q42 : List (ℕ×ℕ) := [(904110,106694),(931910,109936),(961176,113316),(991996,116874),(1024262,120622),(1039891,122425)]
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
theorem paid : PrimeHeightJob r job117 (job117.block.steps[1]'(by decide +kernel)) :=
  RowWheel.cap_paid sound r context.adm context.deg 306 rfl (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paid
end
end ClosedCusp.Sparse290.J117K1
