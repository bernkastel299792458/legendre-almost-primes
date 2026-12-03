import S8.BucketOracle
import S8.MiddleGram.Through487
import S8.MiddleGram.Through499
namespace ClosedCusp.AuxOracle213
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
open BucketOracle
def bank : List Bound := [⟨65536,491,(792569/78125)⟩,⟨262144,491,(262465847/25000000)⟩,⟨1048576,491,(1072814221/100000000)⟩,⟨4194304,491,(543878747/50000000)⟩,⟨16777216,491,(274326719/25000000)⟩,⟨67108864,491,(220637653/20000000)⟩,⟨268435456,491,(1106690663/100000000)⟩,⟨1073741824,491,(55437867/5000000)⟩,⟨1073741824,503,(1113138187/100000000)⟩,⟨4294967296,491,(554977743/50000000)⟩,⟨4294967296,503,(557192593/50000000)⟩,⟨17179869184,491,(555316383/50000000)⟩,⟨17179869184,503,(27877329/2500000)⟩,⟨68719476736,491,(555504039/50000000)⟩,⟨68719476736,503,(557743519/50000000)⟩,⟨274877906944,491,(277803409/25000000)⟩,⟨274877906944,503,(223140719/20000000)⟩,⟨1099511627776,503,(1115820879/100000000)⟩]
theorem sound : ∀ b∈bank, Sound b := by
  intro b hb
  simp only [bank,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact MiddleGram.Through487.fee16
  · exact MiddleGram.Through487.fee18
  · exact MiddleGram.Through487.fee20
  · exact MiddleGram.Through487.fee22
  · exact MiddleGram.Through487.fee24
  · exact MiddleGram.Through487.fee26
  · exact MiddleGram.Through487.fee28
  · exact MiddleGram.Through487.fee30
  · exact MiddleGram.Through499.fee30
  · exact MiddleGram.Through487.fee32
  · exact MiddleGram.Through499.fee32
  · exact MiddleGram.Through487.fee34
  · exact MiddleGram.Through499.fee34
  · exact MiddleGram.Through487.fee36
  · exact MiddleGram.Through499.fee36
  · exact MiddleGram.Through487.fee38
  · exact MiddleGram.Through499.fee38
  · exact MiddleGram.Through499.fee40
#print axioms sound
end ClosedCusp.AuxOracle213
