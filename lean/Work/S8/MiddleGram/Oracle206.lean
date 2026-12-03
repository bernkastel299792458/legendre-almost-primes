import S8.BucketOracle
import S8.MiddleGram.Through1451
namespace ClosedCusp.AuxOracle206
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
open BucketOracle
def bank : List Bound := [⟨65536,1453,(550932047/50000000)⟩,⟨262144,1453,(579405819/50000000)⟩,⟨1048576,1453,(150280073/12500000)⟩,⟨4194304,1453,(1233344571/100000000)⟩,⟨16777216,1453,(627523263/50000000)⟩,⟨67108864,1453,(1270275721/100000000)⟩,⟨268435456,1453,(32018931/2500000)⟩,⟨1073741824,1453,(1287784147/100000000)⟩,⟨4294967296,1453,(161547079/12500000)⟩,⟨17179869184,1453,(647675273/50000000)⟩,⟨68719476736,1453,(1297259863/100000000)⟩,⟨274877906944,1453,(1298465267/100000000)⟩,⟨1099511627776,1453,(1299213227/100000000)⟩]
theorem sound : ∀ b∈bank, Sound b := by
  intro b hb
  simp only [bank,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact MiddleGram.Through1451.fee16
  · exact MiddleGram.Through1451.fee18
  · exact MiddleGram.Through1451.fee20
  · exact MiddleGram.Through1451.fee22
  · exact MiddleGram.Through1451.fee24
  · exact MiddleGram.Through1451.fee26
  · exact MiddleGram.Through1451.fee28
  · exact MiddleGram.Through1451.fee30
  · exact MiddleGram.Through1451.fee32
  · exact MiddleGram.Through1451.fee34
  · exact MiddleGram.Through1451.fee36
  · exact MiddleGram.Through1451.fee38
  · exact MiddleGram.Through1451.fee40
#print axioms sound
end ClosedCusp.AuxOracle206
