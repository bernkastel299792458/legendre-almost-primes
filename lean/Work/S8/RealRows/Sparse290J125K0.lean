import SmoothPrices.S8HybridBoth
import S8.RealRows.Sparse290Plan
namespace ClosedCusp.Sparse290.J125K0
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def q0 : List (ℕ×ℕ) := [(29706,4138),(30576,4252),(31532,4376),(32628,4513),(33842,4670),(33870,4673)]
theorem q0_ok : p127.wheel.CapTable q0 := SparseWheel.caps127 p127 rfl q0 (by decide +kernel)
def q6 : List (ℕ×ℕ) := [(34706,4783),(35200,4844),(35586,4900),(36608,5025),(36706,5037),(37758,5169)]
theorem q6_ok : p127.wheel.CapTable q6 := SparseWheel.caps127 p127 rfl q6 (by decide +kernel)
def q12 : List (ℕ×ℕ) := [(38408,5254),(38604,5277),(39020,5332),(39384,5379),(40236,5488),(40330,5497)]
theorem q12_ok : p127.wheel.CapTable q12 := SparseWheel.caps127 p127 rfl q12 (by decide +kernel)
def q18 : List (ℕ×ℕ) := [(40412,5510),(40804,5562),(41146,5606),(41976,5707),(42156,5733),(43314,5874)]
theorem q18_ok : p127.wheel.CapTable q18 := SparseWheel.caps127 p127 rfl q18 (by decide +kernel)
def q24 : List (ℕ×ℕ) := [(43722,5927),(44018,5961),(44604,6035),(44742,6053),(45500,6153),(45692,6174)]
theorem q24_ok : p127.wheel.CapTable q24 := SparseWheel.caps127 p127 rfl q24 (by decide +kernel)
def q30 : List (ℕ×ℕ) := [(46016,6215),(46344,6257),(46837,6317),(47284,6373),(47606,6412),(48320,6503)]
theorem q30_ok : p127.wheel.CapTable q30 := SparseWheel.caps127 p127 rfl q30 (by decide +kernel)
def q36 : List (ℕ×ℕ) := [(49362,6634),(49424,6645),(50640,6797),(51326,6878),(52010,6964),(53526,7152)]
theorem q36_ok : p127.wheel.CapTable q36 := SparseWheel.caps127 p127 rfl q36 (by decide +kernel)
def q42 : List (ℕ×ℕ) := [(53761,7183),(55164,7361),(57052,7586),(59184,7845),(61536,8139),(61708,8156)]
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
theorem paid : PrimeHeightJob r job125 (job125.block.steps[0]'(by decide +kernel)) :=
  RowWheel.cap_paid sound r context.adm context.deg 306 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paid
end
end ClosedCusp.Sparse290.J125K0
