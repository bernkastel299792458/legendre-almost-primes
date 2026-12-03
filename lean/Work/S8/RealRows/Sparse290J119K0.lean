import SmoothPrices.S8HybridBoth
import S8.RealRows.Sparse290Plan
namespace ClosedCusp.Sparse290.J119K0
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def q0 : List (ℕ×ℕ) := [(117336,14883),(120602,15266),(124134,15691),(127926,16150),(132200,16644),(136142,17128)]
theorem q0_ok : p127.wheel.CapTable q0 := SparseWheel.caps127 p127 rfl q0 (by decide +kernel)
def q6 : List (ℕ×ℕ) := [(136808,17200),(139092,17475),(141878,17799),(142286,17854),(143457,17987),(145726,18264)]
theorem q6_ok : p127.wheel.CapTable q6 := SparseWheel.caps127 p127 rfl q6 (by decide +kernel)
def q12 : List (ℕ×ℕ) := [(149492,18705),(153536,19189),(157808,19708),(157880,19716),(160326,19997),(162476,20256)]
theorem q12_ok : p127.wheel.CapTable q12 := SparseWheel.caps127 p127 rfl q12 (by decide +kernel)
def q18 : List (ℕ×ℕ) := [(162958,20307),(165774,20640),(167506,20852),(168812,20997),(171984,21382),(175314,21783)]
theorem q18_ok : p127.wheel.CapTable q18 := SparseWheel.caps127 p127 rfl q18 (by decide +kernel)
def q24 : List (ℕ×ℕ) := [(178950,22205),(182830,22666),(183128,22698),(184718,22892),(186384,23090),(187020,23157)]
theorem q24_ok : p127.wheel.CapTable q24 := SparseWheel.caps127 p127 rfl q24 (by decide +kernel)
def q30 : List (ℕ×ℕ) := [(188262,23299),(190206,23533),(191488,23688),(192260,23776),(194380,24033),(195586,24173)]
theorem q30_ok : p127.wheel.CapTable q30 := SparseWheel.caps127 p127 rfl q30 (by decide +kernel)
def q36 : List (ℕ×ℕ) := [(196646,24298),(198980,24581),(201394,24873),(204036,25175),(206918,25505),(209892,25866)]
theorem q36_ok : p127.wheel.CapTable q36 := SparseWheel.caps127 p127 rfl q36 (by decide +kernel)
def q42 : List (ℕ×ℕ) := [(213108,26236),(216394,26639),(219914,27050),(223580,27490),(227444,27948),(228374,28053)]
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
theorem paid : PrimeHeightJob r job119 (job119.block.steps[0]'(by decide +kernel)) :=
  RowWheel.cap_paid sound r context.adm context.deg 306 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paid
end
end ClosedCusp.Sparse290.J119K0
