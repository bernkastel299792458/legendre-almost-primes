import S8.BucketOracle
import S8.MiddleGram.Through443
namespace ClosedCusp.AuxOracle210
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
open BucketOracle
def bank : List Bound := [⟨65536,449,(1005225303/100000000)⟩,⟨262144,449,(8308421/800000)⟩,⟨1048576,449,(264983289/25000000)⟩,⟨4194304,449,(1073723353/100000000)⟩,⟨16777216,449,(270604269/25000000)⟩,⟨67108864,449,(543841603/50000000)⟩,⟨268435456,449,(1090779279/100000000)⟩,⟨1073741824,449,(546291899/50000000)⟩,⟨4294967296,449,(273403349/25000000)⟩,⟨17179869184,449,(21883719/2000000)⟩,⟨68719476736,449,(1094498637/100000000)⟩,⟨274877906944,449,(218933473/20000000)⟩,⟨1099511627776,449,(547378403/50000000)⟩]
theorem sound : ∀ b∈bank, Sound b := by
  intro b hb
  simp only [bank,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact MiddleGram.Through443.fee16
  · exact MiddleGram.Through443.fee18
  · exact MiddleGram.Through443.fee20
  · exact MiddleGram.Through443.fee22
  · exact MiddleGram.Through443.fee24
  · exact MiddleGram.Through443.fee26
  · exact MiddleGram.Through443.fee28
  · exact MiddleGram.Through443.fee30
  · exact MiddleGram.Through443.fee32
  · exact MiddleGram.Through443.fee34
  · exact MiddleGram.Through443.fee36
  · exact MiddleGram.Through443.fee38
  · exact MiddleGram.Through443.fee40
#print axioms sound
end ClosedCusp.AuxOracle210
