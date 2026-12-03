import S8.SmoothOriginal
import S8.RealRows.ActualS8Row247
namespace ClosedCusp.S8Odd247Part8
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 S8SmoothMoments
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def t68_0 : Tile := ⟨⟨247,(991/4),(13/25),ActualS8Row247.job68.block.lo,ActualS8Row247.job68.block.hi,(270309055555555555555556041/1113994074074074074074076000),oddAmplitude ActualS8Row247.row ActualS8Row247.job68.block.lo,2,true,0,0,0⟩,true⟩
private theorem check68_0 : tileCheck ActualS8Row247.row ActualS8Row247.job68 (270309055555555555555556041/1113994074074074074074076000) (246743796296296296296296741/2227988148148148148148152000) t68_0 160=true := by decide +kernel
noncomputable def t68_1 : Tile := ⟨⟨(991/4),(497/2),(13/25),ActualS8Row247.job68.block.lo,ActualS8Row247.job68.block.hi,(270309055555555555555556041/1113994074074074074074076000),oddAmplitude ActualS8Row247.row ActualS8Row247.job68.block.lo,2,true,0,0,0⟩,true⟩
private theorem check68_1 : tileCheck ActualS8Row247.row ActualS8Row247.job68 (270309055555555555555556041/1113994074074074074074076000) (246743796296296296296296741/2227988148148148148148152000) t68_1 160=true := by decide +kernel
noncomputable def t68_2 : Tile := ⟨⟨(497/2),(997/4),(13/25),ActualS8Row247.job68.block.lo,ActualS8Row247.job68.block.hi,(270309055555555555555556041/1113994074074074074074076000),oddAmplitude ActualS8Row247.row ActualS8Row247.job68.block.lo,2,true,0,0,0⟩,true⟩
private theorem check68_2 : tileCheck ActualS8Row247.row ActualS8Row247.job68 (270309055555555555555556041/1113994074074074074074076000) (246743796296296296296296741/2227988148148148148148152000) t68_2 160=true := by decide +kernel
noncomputable def t68_3 : Tile := ⟨⟨(997/4),250,(13/25),ActualS8Row247.job68.block.lo,ActualS8Row247.job68.block.hi,(270309055555555555555556041/1113994074074074074074076000),oddAmplitude ActualS8Row247.row ActualS8Row247.job68.block.lo,2,true,0,0,0⟩,true⟩
private theorem check68_3 : tileCheck ActualS8Row247.row ActualS8Row247.job68 (270309055555555555555556041/1113994074074074074074076000) (246743796296296296296296741/2227988148148148148148152000) t68_3 160=true := by decide +kernel
theorem paid68 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row247.row ActualS8Row247.job68 := by
  apply paid_list pe rosser ActualS8Row247.row (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2 ActualS8Row247.job68 (270309055555555555555556041/1113994074074074074074076000) (246743796296296296296296741/2227988148148148148148152000) 250 [t68_0, t68_1, t68_2, t68_3] 160 rfl (by decide +kernel)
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
noncomputable def t69_0 : Tile := ⟨⟨247,(991/4),(13/25),ActualS8Row247.job69.block.lo,ActualS8Row247.job69.block.hi,(53914757833333333333333430531/240622720000000000000000416000),oddAmplitude ActualS8Row247.row ActualS8Row247.job69.block.lo,3,true,0,0,0⟩,true⟩
private theorem check69_0 : tileCheck ActualS8Row247.row ActualS8Row247.job69 (53914757833333333333333430531/240622720000000000000000416000) (50675605833333333333333424931/481245440000000000000000832000) t69_0 160=true := by decide +kernel
noncomputable def t69_1 : Tile := ⟨⟨(991/4),(497/2),(13/25),ActualS8Row247.job69.block.lo,ActualS8Row247.job69.block.hi,(53914757833333333333333430531/240622720000000000000000416000),oddAmplitude ActualS8Row247.row ActualS8Row247.job69.block.lo,3,true,0,0,0⟩,true⟩
private theorem check69_1 : tileCheck ActualS8Row247.row ActualS8Row247.job69 (53914757833333333333333430531/240622720000000000000000416000) (50675605833333333333333424931/481245440000000000000000832000) t69_1 160=true := by decide +kernel
noncomputable def t69_2 : Tile := ⟨⟨(497/2),(997/4),(13/25),ActualS8Row247.job69.block.lo,ActualS8Row247.job69.block.hi,(53914757833333333333333430531/240622720000000000000000416000),oddAmplitude ActualS8Row247.row ActualS8Row247.job69.block.lo,3,true,0,0,0⟩,true⟩
private theorem check69_2 : tileCheck ActualS8Row247.row ActualS8Row247.job69 (53914757833333333333333430531/240622720000000000000000416000) (50675605833333333333333424931/481245440000000000000000832000) t69_2 160=true := by decide +kernel
noncomputable def t69_3 : Tile := ⟨⟨(997/4),250,(13/25),ActualS8Row247.job69.block.lo,ActualS8Row247.job69.block.hi,(53914757833333333333333430531/240622720000000000000000416000),oddAmplitude ActualS8Row247.row ActualS8Row247.job69.block.lo,3,true,0,0,0⟩,true⟩
private theorem check69_3 : tileCheck ActualS8Row247.row ActualS8Row247.job69 (53914757833333333333333430531/240622720000000000000000416000) (50675605833333333333333424931/481245440000000000000000832000) t69_3 160=true := by decide +kernel
theorem paid69 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row247.row ActualS8Row247.job69 := by
  apply paid_list pe rosser ActualS8Row247.row (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2 ActualS8Row247.job69 (53914757833333333333333430531/240622720000000000000000416000) (50675605833333333333333424931/481245440000000000000000832000) 250 [t69_0, t69_1, t69_2, t69_3] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check69_0
  rcases hs with rfl | hs
  · exact check69_1
  rcases hs with rfl | hs
  · exact check69_2
  subst s
  exact check69_3
#print axioms paid69
end ClosedCusp.S8Odd247Part8
