import S8.BucketOracle
import S8.MiddleGram.Through467
namespace ClosedCusp.AuxOracle212
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
open BucketOracle
def bank : List Bound := [⟨65536,479,(505979353/50000000)⟩,⟨262144,479,(1046763637/100000000)⟩,⟨1048576,479,(213855413/20000000)⟩,⟨4194304,479,(1083892823/100000000)⟩,⟨16777216,479,(27330017/2500000)⟩,⟨67108864,479,(1373633/125000)⟩,⟨268435456,479,(551145847/50000000)⟩,⟨1073741824,479,(55214137/5000000)⟩,⟨4294967296,479,(276357993/25000000)⟩,⟨17179869184,479,(1106078651/100000000)⟩,⟨68719476736,479,(221287107/20000000)⟩,⟨274877906944,479,(1106630209/100000000)⟩,⟨1099511627776,479,(1106734683/100000000)⟩]
theorem sound : ∀ b∈bank, Sound b := by
  intro b hb
  simp only [bank,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact MiddleGram.Through467.fee16
  · exact MiddleGram.Through467.fee18
  · exact MiddleGram.Through467.fee20
  · exact MiddleGram.Through467.fee22
  · exact MiddleGram.Through467.fee24
  · exact MiddleGram.Through467.fee26
  · exact MiddleGram.Through467.fee28
  · exact MiddleGram.Through467.fee30
  · exact MiddleGram.Through467.fee32
  · exact MiddleGram.Through467.fee34
  · exact MiddleGram.Through467.fee36
  · exact MiddleGram.Through467.fee38
  · exact MiddleGram.Through467.fee40
#print axioms sound
end ClosedCusp.AuxOracle212
