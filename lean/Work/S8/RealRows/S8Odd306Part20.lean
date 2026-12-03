import S8.SmoothOriginal
import S8.RealRows.ActualS8Row306
namespace ClosedCusp.S8Odd306Part20
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 S8SmoothMoments
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def t113_0 : Tile := ⟨⟨306,(631/2),(13/25),ActualS8Row306.job113.block.lo,ActualS8Row306.job113.block.hi,(41764359666666666666666744911/240622720000000000000000416000),oddAmplitude ActualS8Row306.row ActualS8Row306.job113.block.lo,3,true,0,0,0⟩,true⟩
private theorem check113_0 : tileCheck ActualS8Row306.row ActualS8Row306.job113 (41764359666666666666666744911/240622720000000000000000416000) (40376151666666666666666742511/481245440000000000000000832000) t113_0 160=true := by decide +kernel
noncomputable def t113_1 : Tile := ⟨⟨(631/2),325,(13/25),ActualS8Row306.job113.block.lo,ActualS8Row306.job113.block.hi,(41764359666666666666666744911/240622720000000000000000416000),oddAmplitude ActualS8Row306.row ActualS8Row306.job113.block.lo,3,true,0,0,0⟩,true⟩
private theorem check113_1 : tileCheck ActualS8Row306.row ActualS8Row306.job113 (41764359666666666666666744911/240622720000000000000000416000) (40376151666666666666666742511/481245440000000000000000832000) t113_1 160=true := by decide +kernel
theorem paid113 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row306.row ActualS8Row306.job113 := by
  apply paid_list pe rosser ActualS8Row306.row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 ActualS8Row306.job113 (41764359666666666666666744911/240622720000000000000000416000) (40376151666666666666666742511/481245440000000000000000832000) 325 [t113_0, t113_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check113_0
  subst s
  exact check113_1
#print axioms paid113
end ClosedCusp.S8Odd306Part20
