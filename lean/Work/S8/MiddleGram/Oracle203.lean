import S8.BucketOracle
import S8.MiddleGram.Through1291
namespace ClosedCusp.AuxOracle203
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
open BucketOracle
def bank : List Bound := [⟨65536,1297,(218884753/20000000)⟩,⟨262144,1297,(143678863/12500000)⟩,⟨1048576,1297,(595409101/50000000)⟩,⟨4194304,1297,(152506979/12500000)⟩,⟨16777216,1297,(124036417/10000000)⟩,⟨67108864,1297,(1254494833/100000000)⟩,⟨268435456,1297,(632056713/50000000)⟩,⟨1073741824,1297,(1985123/156250)⟩,⟨4294967296,1297,(637297227/50000000)⟩,⟨17179869184,1297,(1277236469/100000000)⟩,⟨68719476736,1297,(255782749/20000000)⟩,⟨274877906944,1297,(159994921/12500000)⟩,⟨1099511627776,1297,(1280600209/100000000)⟩,⟨4398046511104,1297,(160123559/12500000)⟩,⟨17592186044416,1297,(1281221663/100000000)⟩]
theorem sound : ∀ b∈bank, Sound b := by
  intro b hb
  simp only [bank,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact MiddleGram.Through1291.fee16
  · exact MiddleGram.Through1291.fee18
  · exact MiddleGram.Through1291.fee20
  · exact MiddleGram.Through1291.fee22
  · exact MiddleGram.Through1291.fee24
  · exact MiddleGram.Through1291.fee26
  · exact MiddleGram.Through1291.fee28
  · exact MiddleGram.Through1291.fee30
  · exact MiddleGram.Through1291.fee32
  · exact MiddleGram.Through1291.fee34
  · exact MiddleGram.Through1291.fee36
  · exact MiddleGram.Through1291.fee38
  · exact MiddleGram.Through1291.fee40
  · exact MiddleGram.Through1291.fee42
  · exact MiddleGram.Through1291.fee44
#print axioms sound
end ClosedCusp.AuxOracle203
