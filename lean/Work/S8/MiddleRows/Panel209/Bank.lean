import S8.MiddleGram.Through1613
import S8.BucketOracle
namespace ClosedCusp.Panel209Oracle
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA BucketOracle
set_option maxHeartbeats 0
set_option maxRecDepth 300000
def bank : List Bound := [⟨16384,1619,(517450123/50000000)⟩,⟨65536,1619,(277493121/25000000)⟩,⟨262144,1619,(11691173/1000000)⟩,⟨1048576,1619,(1214792893/100000000)⟩,⟨4194304,1619,(624024497/50000000)⟩,⟨16777216,1619,(158927291/12500000)⟩,⟨67108864,1619,(257586783/20000000)⟩,⟨268435456,1619,(1299442139/100000000)⟩,⟨1073741824,1619,(653632119/50000000)⟩,⟨4294967296,1619,(262488659/20000000)⟩,⟨17179869184,1619,(1315828949/100000000)⟩,⟨68719476736,1619,(329507019/25000000)⟩,⟨274877906944,1619,(659717849/50000000)⟩,⟨1099511627776,1619,(1320321351/100000000)⟩,⟨4398046511104,1619,(165108847/12500000)⟩,⟨17592186044416,1619,(1321208569/100000000)⟩]
theorem sound : ∀ b∈bank, Sound b := by
  intro b hb
  simp only [bank,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact MiddleGram.Through1613.fee14
  · exact MiddleGram.Through1613.fee16
  · exact MiddleGram.Through1613.fee18
  · exact MiddleGram.Through1613.fee20
  · exact MiddleGram.Through1613.fee22
  · exact MiddleGram.Through1613.fee24
  · exact MiddleGram.Through1613.fee26
  · exact MiddleGram.Through1613.fee28
  · exact MiddleGram.Through1613.fee30
  · exact MiddleGram.Through1613.fee32
  · exact MiddleGram.Through1613.fee34
  · exact MiddleGram.Through1613.fee36
  · exact MiddleGram.Through1613.fee38
  · exact MiddleGram.Through1613.fee40
  · exact MiddleGram.Through1613.fee42
  · exact MiddleGram.Through1613.fee44
#print axioms sound
end ClosedCusp.Panel209Oracle
