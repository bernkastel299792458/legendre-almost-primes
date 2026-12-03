import S8.BucketOracle
import S8.MiddleGram.Through1129
import S8.MiddleGram.Through1291
namespace ClosedCusp.AuxOracle202
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
open BucketOracle
def bank : List Bound := [⟨65536,1137,(1085455917/100000000)⟩,⟨262144,1137,(1138150909/100000000)⟩,⟨1048576,1137,(588580173/50000000)⟩,⟨4194304,1137,(1204277289/100000000)⟩,⟨16777216,1137,(1223012017/100000000)⟩,⟨67108864,1137,(1235904791/100000000)⟩,⟨268435456,1137,(622280367/50000000)⟩,⟨1073741824,1137,(312549813/25000000)⟩,⟨4294967296,1137,(50152071/4000000)⟩,⟨17179869184,1137,(1256088881/100000000)⟩,⟨17179869184,1297,(1277236469/100000000)⟩,⟨68719476736,1137,(628760023/50000000)⟩,⟨68719476736,1297,(255782749/20000000)⟩,⟨274877906944,1137,(314599657/25000000)⟩,⟨274877906944,1297,(159994921/12500000)⟩,⟨1099511627776,1137,(629464639/50000000)⟩,⟨1099511627776,1297,(1280600209/100000000)⟩,⟨4398046511104,1137,(314811647/25000000)⟩,⟨4398046511104,1297,(160123559/12500000)⟩]
theorem sound : ∀ b∈bank, Sound b := by
  intro b hb
  simp only [bank,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact MiddleGram.Through1129.fee16
  · exact MiddleGram.Through1129.fee18
  · exact MiddleGram.Through1129.fee20
  · exact MiddleGram.Through1129.fee22
  · exact MiddleGram.Through1129.fee24
  · exact MiddleGram.Through1129.fee26
  · exact MiddleGram.Through1129.fee28
  · exact MiddleGram.Through1129.fee30
  · exact MiddleGram.Through1129.fee32
  · exact MiddleGram.Through1129.fee34
  · exact MiddleGram.Through1291.fee34
  · exact MiddleGram.Through1129.fee36
  · exact MiddleGram.Through1291.fee36
  · exact MiddleGram.Through1129.fee38
  · exact MiddleGram.Through1291.fee38
  · exact MiddleGram.Through1129.fee40
  · exact MiddleGram.Through1291.fee40
  · exact MiddleGram.Through1129.fee42
  · exact MiddleGram.Through1291.fee42
#print axioms sound
end ClosedCusp.AuxOracle202
