import S8.BucketOracle
import S8.MiddleGram.Through461
namespace ClosedCusp.AuxOracle211
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
open BucketOracle
def bank : List Bound := [⟨65536,463,(1009298279/100000000)⟩,⟨262144,463,(521758983/50000000)⟩,⟨1048576,463,(532790817/50000000)⟩,⟨4194304,463,(269967193/25000000)⟩,⟨16777216,463,(272233019/25000000)⟩,⟨67108864,463,(273615521/25000000)⟩,⟨268435456,463,(548865691/50000000)⟩,⟨1073741824,463,(109964751/10000000)⟩,⟨4294967296,463,(1100748557/100000000)⟩,⟨17179869184,463,(1101365281/100000000)⟩,⟨68719476736,463,(275426061/25000000)⟩,⟨274877906944,463,(1101888373/100000000)⟩,⟨1099511627776,463,(1101986717/100000000)⟩]
theorem sound : ∀ b∈bank, Sound b := by
  intro b hb
  simp only [bank,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact MiddleGram.Through461.fee16
  · exact MiddleGram.Through461.fee18
  · exact MiddleGram.Through461.fee20
  · exact MiddleGram.Through461.fee22
  · exact MiddleGram.Through461.fee24
  · exact MiddleGram.Through461.fee26
  · exact MiddleGram.Through461.fee28
  · exact MiddleGram.Through461.fee30
  · exact MiddleGram.Through461.fee32
  · exact MiddleGram.Through461.fee34
  · exact MiddleGram.Through461.fee36
  · exact MiddleGram.Through461.fee38
  · exact MiddleGram.Through461.fee40
#print axioms sound
end ClosedCusp.AuxOracle211
