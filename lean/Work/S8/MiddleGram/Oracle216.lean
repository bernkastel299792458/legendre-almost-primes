import S8.BucketOracle
import S8.MiddleGram.Through269
namespace ClosedCusp.AuxOracle216
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
open BucketOracle
def bank : List Bound := [⟨262144,271,(974925231/100000000)⟩,⟨1048576,271,(988942697/100000000)⟩,⟨4194304,271,(498686327/50000000)⟩,⟨16777216,271,(1002210069/100000000)⟩,⟨67108864,271,(125610867/12500000)⟩,⟨268435456,271,(503176337/50000000)⟩,⟨1073741824,271,(1007132949/100000000)⟩,⟨4294967296,271,(503768053/50000000)⟩,⟨17179869184,271,(503870377/50000000)⟩,⟨68719476736,271,(503921441/50000000)⟩]
theorem sound : ∀ b∈bank, Sound b := by
  intro b hb
  simp only [bank,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact MiddleGram.Through269.fee18
  · exact MiddleGram.Through269.fee20
  · exact MiddleGram.Through269.fee22
  · exact MiddleGram.Through269.fee24
  · exact MiddleGram.Through269.fee26
  · exact MiddleGram.Through269.fee28
  · exact MiddleGram.Through269.fee30
  · exact MiddleGram.Through269.fee32
  · exact MiddleGram.Through269.fee34
  · exact MiddleGram.Through269.fee36
#print axioms sound
end ClosedCusp.AuxOracle216
