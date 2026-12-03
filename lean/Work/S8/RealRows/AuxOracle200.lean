import S8.BucketOracle
import S8.BucketReceipts.C1137

-- S8.RealRows.AuxOracle200
section
namespace ClosedCusp.AuxOracle200
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
open BucketOracle
def bank : List Bound := [⟨16384,1137,(254367283/25000000)⟩,⟨65536,1137,(1085455917/100000000)⟩,⟨262144,1137,(1138150909/100000000)⟩,⟨1048576,1137,(588580173/50000000)⟩,⟨4194304,1137,(1204277289/100000000)⟩,⟨16777216,1137,(1223012017/100000000)⟩,⟨67108864,1137,(1235904791/100000000)⟩,⟨268435456,1137,(622280367/50000000)⟩,⟨1073741824,1137,(312549813/25000000)⟩,⟨4294967296,1137,(50152071/4000000)⟩,⟨17179869184,1137,(1256088881/100000000)⟩,⟨68719476736,1137,(628760023/50000000)⟩,⟨274877906944,1137,(314599657/25000000)⟩,⟨1099511627776,1137,(629464639/50000000)⟩,⟨4398046511104,1137,(314811647/25000000)⟩]
theorem sound : ∀ b∈bank, Sound b := by
  intro b hb
  simp only [bank,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BucketReceipts.C1137.fee14
  · exact BucketReceipts.C1137.fee16
  · exact BucketReceipts.C1137.fee18
  · exact BucketReceipts.C1137.fee20
  · exact BucketReceipts.C1137.fee22
  · exact BucketReceipts.C1137.fee24
  · exact BucketReceipts.C1137.fee26
  · exact BucketReceipts.C1137.fee28
  · exact BucketReceipts.C1137.fee30
  · exact BucketReceipts.C1137.fee32
  · exact BucketReceipts.C1137.fee34
  · exact BucketReceipts.C1137.fee36
  · exact BucketReceipts.C1137.fee38
  · exact BucketReceipts.C1137.fee40
  · exact BucketReceipts.C1137.fee42
#print axioms sound
end ClosedCusp.AuxOracle200
end
