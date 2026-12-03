import SmoothPrices.S8HybridBoth
import S8.RealRows.Sparse290Plan
namespace ClosedCusp.Sparse290.J117K2
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def q0 : List (ℕ×ℕ) := [(288580,35138),(296882,36105),(305806,37144),(315288,38260),(325420,39447),(336282,40714)]
theorem q0_ok : p127.wheel.CapTable q0 := SparseWheel.caps127 p127 rfl q0 (by decide +kernel)
def q6 : List (ℕ×ℕ) := [(347912,42073),(360248,43528),(373540,45072),(387730,46735),(396278,47730),(401046,48284)]
theorem q6_ok : p127.wheel.CapTable q6 := SparseWheel.caps127 p127 rfl q6 (by decide +kernel)
def q12 : List (ℕ×ℕ) := [(403024,48510),(406010,48865),(411102,49469),(416528,50090),(419346,50424),(422116,50751)]
theorem q12_ok : p127.wheel.CapTable q12 := SparseWheel.caps127 p127 rfl q12 (by decide +kernel)
def q18 : List (ℕ×ℕ) := [(427998,51432),(434208,52148),(436854,52466),(440640,52905),(447316,53689),(454386,54502)]
theorem q18_ok : p127.wheel.CapTable q18 := SparseWheel.caps127 p127 rfl q18 (by decide +kernel)
def q24 : List (ℕ×ℕ) := [(455658,54656),(461766,55364),(469502,56263),(475868,57009),(477560,57205),(485950,58187)]
theorem q24_ok : p127.wheel.CapTable q24 := SparseWheel.caps127 p127 rfl q24 (by decide +kernel)
def q30 : List (ℕ×ℕ) := [(494854,59210),(497637,59534),(504216,60294),(513956,61434),(524186,62622),(534828,63868)]
theorem q30_ok : p127.wheel.CapTable q30 := SparseWheel.caps127 p127 rfl q30 (by decide +kernel)
def q36 : List (ℕ×ℕ) := [(545936,65165),(557598,66518),(569912,67939),(582876,69439),(596402,71019),(610554,72667)]
theorem q36_ok : p127.wheel.CapTable q36 := SparseWheel.caps127 p127 rfl q36 (by decide +kernel)
def q42 : List (ℕ×ℕ) := [(625314,74392),(640862,76190),(657220,78085),(674494,80078),(692432,82182),(698595,82903)]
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
theorem paid : PrimeHeightJob r job117 (job117.block.steps[2]'(by decide +kernel)) :=
  RowWheel.cap_paid sound r context.adm context.deg 306 rfl (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms paid
end
end ClosedCusp.Sparse290.J117K2
