import S8.SmoothOriginal
import S8.RealRows.ActualS8Row265
namespace ClosedCusp.S8Odd265Part16
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 S8SmoothMoments
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def t104_0 : Tile := ⟨⟨265,(1063/4),(13/25),ActualS8Row265.job104.block.lo,ActualS8Row265.job104.block.hi,(16143150333333333333333363187/80207573333333333333333472000),oddAmplitude ActualS8Row265.row ActualS8Row265.job104.block.lo,3,true,0,0,0⟩,true⟩
private theorem check104_0 : tileCheck ActualS8Row265.row ActualS8Row265.job104 (16143150333333333333333363187/80207573333333333333333472000) (15217678333333333333333361587/160415146666666666666666944000) t104_0 160=true := by decide +kernel
noncomputable def t104_1 : Tile := ⟨⟨(1063/4),(533/2),(13/25),ActualS8Row265.job104.block.lo,ActualS8Row265.job104.block.hi,(16143150333333333333333363187/80207573333333333333333472000),oddAmplitude ActualS8Row265.row ActualS8Row265.job104.block.lo,3,true,0,0,0⟩,true⟩
private theorem check104_1 : tileCheck ActualS8Row265.row ActualS8Row265.job104 (16143150333333333333333363187/80207573333333333333333472000) (15217678333333333333333361587/160415146666666666666666944000) t104_1 160=true := by decide +kernel
noncomputable def t104_2 : Tile := ⟨⟨(533/2),(1069/4),(13/25),ActualS8Row265.job104.block.lo,ActualS8Row265.job104.block.hi,(16143150333333333333333363187/80207573333333333333333472000),oddAmplitude ActualS8Row265.row ActualS8Row265.job104.block.lo,3,true,0,0,0⟩,true⟩
private theorem check104_2 : tileCheck ActualS8Row265.row ActualS8Row265.job104 (16143150333333333333333363187/80207573333333333333333472000) (15217678333333333333333361587/160415146666666666666666944000) t104_2 160=true := by decide +kernel
noncomputable def t104_3 : Tile := ⟨⟨(1069/4),268,(13/25),ActualS8Row265.job104.block.lo,ActualS8Row265.job104.block.hi,(16143150333333333333333363187/80207573333333333333333472000),oddAmplitude ActualS8Row265.row ActualS8Row265.job104.block.lo,3,true,0,0,0⟩,true⟩
private theorem check104_3 : tileCheck ActualS8Row265.row ActualS8Row265.job104 (16143150333333333333333363187/80207573333333333333333472000) (15217678333333333333333361587/160415146666666666666666944000) t104_3 160=true := by decide +kernel
theorem paid104 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row265.row ActualS8Row265.job104 := by
  apply paid_list pe rosser ActualS8Row265.row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 ActualS8Row265.job104 (16143150333333333333333363187/80207573333333333333333472000) (15217678333333333333333361587/160415146666666666666666944000) 268 [t104_0, t104_1, t104_2, t104_3] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check104_0
  rcases hs with rfl | hs
  · exact check104_1
  rcases hs with rfl | hs
  · exact check104_2
  subst s
  exact check104_3
#print axioms paid104
end ClosedCusp.S8Odd265Part16
