import S8.BucketOracle
import S8.MiddleGram.Through277
namespace ClosedCusp.AuxOracle217
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
open BucketOracle
def bank : List Bound := [⟨262144,281,(980646809/100000000)⟩,⟨1048576,281,(99522849/10000000)⟩,⟨4194304,281,(251015943/25000000)⟩,⟨16777216,281,(1009181221/100000000)⟩,⟨67108864,281,(1012032261/100000000)⟩,⟨268435456,281,(40544199/4000000)⟩,⟨1073741824,281,(31701557/3125000)⟩,⟨4294967296,281,(507445131/50000000)⟩,⟨17179869184,281,(101511559/10000000)⟩,⟨68719476736,281,(507614539/50000000)⟩,⟨274877906944,281,(507642467/50000000)⟩]
theorem sound : ∀ b∈bank, Sound b := by
  intro b hb
  simp only [bank,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact MiddleGram.Through277.fee18
  · exact MiddleGram.Through277.fee20
  · exact MiddleGram.Through277.fee22
  · exact MiddleGram.Through277.fee24
  · exact MiddleGram.Through277.fee26
  · exact MiddleGram.Through277.fee28
  · exact MiddleGram.Through277.fee30
  · exact MiddleGram.Through277.fee32
  · exact MiddleGram.Through277.fee34
  · exact MiddleGram.Through277.fee36
  · exact MiddleGram.Through277.fee38
#print axioms sound
end ClosedCusp.AuxOracle217
