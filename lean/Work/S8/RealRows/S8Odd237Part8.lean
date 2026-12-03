import S8.SmoothOriginal
import S8.RealRows.ActualS8Row237
namespace ClosedCusp.S8Odd237Part8
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 S8SmoothMoments
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def t68_0 : Tile := ⟨⟨237,(951/4),(13/25),ActualS8Row237.job68.block.lo,ActualS8Row237.job68.block.hi,(270309055555555555555556041/1113994074074074074074076000),oddAmplitude ActualS8Row237.row ActualS8Row237.job68.block.lo,1,true,0,0,0⟩,true⟩
private theorem check68_0 : tileCheck ActualS8Row237.row ActualS8Row237.job68 (270309055555555555555556041/1113994074074074074074076000) (246743796296296296296296741/2227988148148148148148152000) t68_0 160=true := by decide +kernel
noncomputable def t68_1 : Tile := ⟨⟨(951/4),(477/2),(13/25),ActualS8Row237.job68.block.lo,ActualS8Row237.job68.block.hi,(270309055555555555555556041/1113994074074074074074076000),oddAmplitude ActualS8Row237.row ActualS8Row237.job68.block.lo,1,true,0,0,0⟩,true⟩
private theorem check68_1 : tileCheck ActualS8Row237.row ActualS8Row237.job68 (270309055555555555555556041/1113994074074074074074076000) (246743796296296296296296741/2227988148148148148148152000) t68_1 160=true := by decide +kernel
noncomputable def t68_2 : Tile := ⟨⟨(477/2),(957/4),(13/25),ActualS8Row237.job68.block.lo,ActualS8Row237.job68.block.hi,(270309055555555555555556041/1113994074074074074074076000),oddAmplitude ActualS8Row237.row ActualS8Row237.job68.block.lo,1,true,0,0,0⟩,true⟩
private theorem check68_2 : tileCheck ActualS8Row237.row ActualS8Row237.job68 (270309055555555555555556041/1113994074074074074074076000) (246743796296296296296296741/2227988148148148148148152000) t68_2 160=true := by decide +kernel
noncomputable def t68_3 : Tile := ⟨⟨(957/4),240,(13/25),ActualS8Row237.job68.block.lo,ActualS8Row237.job68.block.hi,(270309055555555555555556041/1113994074074074074074076000),oddAmplitude ActualS8Row237.row ActualS8Row237.job68.block.lo,1,true,0,0,0⟩,true⟩
private theorem check68_3 : tileCheck ActualS8Row237.row ActualS8Row237.job68 (270309055555555555555556041/1113994074074074074074076000) (246743796296296296296296741/2227988148148148148148152000) t68_3 160=true := by decide +kernel
theorem paid68 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row237.row ActualS8Row237.job68 := by
  apply paid_list pe rosser ActualS8Row237.row (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2 ActualS8Row237.job68 (270309055555555555555556041/1113994074074074074074076000) (246743796296296296296296741/2227988148148148148148152000) 240 [t68_0, t68_1, t68_2, t68_3] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check68_0
  rcases hs with rfl | hs
  · exact check68_1
  rcases hs with rfl | hs
  · exact check68_2
  subst s
  exact check68_3
#print axioms paid68
end ClosedCusp.S8Odd237Part8
