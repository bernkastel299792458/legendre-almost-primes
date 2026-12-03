import S8.BucketOracle
import S8.MiddleGram.Through499
namespace ClosedCusp.AuxOracle214
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
open BucketOracle
def bank : List Bound := [⟨262144,503,(131610979/12500000)⟩,⟨1048576,503,(538134809/50000000)⟩,⟨4194304,503,(1091534981/100000000)⟩,⟨16777216,503,(550661151/50000000)⟩,⟨67108864,503,(1107377427/100000000)⟩,⟨268435456,503,(1110996209/100000000)⟩,⟨1073741824,503,(1113138187/100000000)⟩,⟨4294967296,503,(557192593/50000000)⟩,⟨17179869184,503,(27877329/2500000)⟩,⟨68719476736,503,(557743519/50000000)⟩,⟨274877906944,503,(223140719/20000000)⟩]
theorem sound : ∀ b∈bank, Sound b := by
  intro b hb
  simp only [bank,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact MiddleGram.Through499.fee18
  · exact MiddleGram.Through499.fee20
  · exact MiddleGram.Through499.fee22
  · exact MiddleGram.Through499.fee24
  · exact MiddleGram.Through499.fee26
  · exact MiddleGram.Through499.fee28
  · exact MiddleGram.Through499.fee30
  · exact MiddleGram.Through499.fee32
  · exact MiddleGram.Through499.fee34
  · exact MiddleGram.Through499.fee36
  · exact MiddleGram.Through499.fee38
#print axioms sound
end ClosedCusp.AuxOracle214
