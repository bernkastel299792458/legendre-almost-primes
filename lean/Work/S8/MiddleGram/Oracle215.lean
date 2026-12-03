import S8.BucketOracle
import S8.MiddleGram.Through521
namespace ClosedCusp.AuxOracle215
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
open BucketOracle
def bank : List Bound := [⟨262144,523,(1057263509/100000000)⟩,⟨1048576,523,(1081289101/100000000)⟩,⟨4194304,523,(219405439/20000000)⟩,⟨16777216,523,(1107167023/100000000)⟩,⟨67108864,523,(1113480473/100000000)⟩,⟨268435456,523,(223454727/20000000)⟩,⟨1073741824,523,(559764379/50000000)⟩,⟨4294967296,523,(280212351/25000000)⟩,⟨17179869184,523,(1121603937/100000000)⟩,⟨68719476736,523,(1122026149/100000000)⟩,⟨274877906944,523,(561129777/50000000)⟩]
theorem sound : ∀ b∈bank, Sound b := by
  intro b hb
  simp only [bank,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact MiddleGram.Through521.fee18
  · exact MiddleGram.Through521.fee20
  · exact MiddleGram.Through521.fee22
  · exact MiddleGram.Through521.fee24
  · exact MiddleGram.Through521.fee26
  · exact MiddleGram.Through521.fee28
  · exact MiddleGram.Through521.fee30
  · exact MiddleGram.Through521.fee32
  · exact MiddleGram.Through521.fee34
  · exact MiddleGram.Through521.fee36
  · exact MiddleGram.Through521.fee38
#print axioms sound
end ClosedCusp.AuxOracle215
