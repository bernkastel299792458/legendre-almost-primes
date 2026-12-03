import S8.SmoothOriginal
import S8.RealRows.ActualS8Row279
namespace ClosedCusp.S8Odd279Part16
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 S8SmoothMoments
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def t105_0 : Tile := ⟨⟨279,(569/2),(13/25),ActualS8Row279.job105.block.lo,ActualS8Row279.job105.block.hi,(2035339871794871794871798611/9254720000000000000000016000),oddAmplitude ActualS8Row279.row ActualS8Row279.job105.block.lo,3,true,0,0,0⟩,true⟩
private theorem check105_0 : tileCheck ActualS8Row279.row ActualS8Row279.job105 (2035339871794871794871798611/9254720000000000000000016000) (24145738333333333333333377943/240622720000000000000000416000) t105_0 160=true := by decide +kernel
noncomputable def t105_1 : Tile := ⟨⟨(569/2),290,(13/25),ActualS8Row279.job105.block.lo,ActualS8Row279.job105.block.hi,(2035339871794871794871798611/9254720000000000000000016000),oddAmplitude ActualS8Row279.row ActualS8Row279.job105.block.lo,3,true,0,0,0⟩,true⟩
private theorem check105_1 : tileCheck ActualS8Row279.row ActualS8Row279.job105 (2035339871794871794871798611/9254720000000000000000016000) (24145738333333333333333377943/240622720000000000000000416000) t105_1 160=true := by decide +kernel
theorem paid105 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row279.row ActualS8Row279.job105 := by
  apply paid_list pe rosser ActualS8Row279.row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 ActualS8Row279.job105 (2035339871794871794871798611/9254720000000000000000016000) (24145738333333333333333377943/240622720000000000000000416000) 290 [t105_0, t105_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check105_0
  subst s
  exact check105_1
#print axioms paid105
noncomputable def t106_0 : Tile := ⟨⟨279,(569/2),(13/25),ActualS8Row279.job106.block.lo,ActualS8Row279.job106.block.hi,(16143150333333333333333363187/80207573333333333333333472000),oddAmplitude ActualS8Row279.row ActualS8Row279.job106.block.lo,3,true,0,0,0⟩,true⟩
private theorem check106_0 : tileCheck ActualS8Row279.row ActualS8Row279.job106 (16143150333333333333333363187/80207573333333333333333472000) (15217678333333333333333361587/160415146666666666666666944000) t106_0 160=true := by decide +kernel
noncomputable def t106_1 : Tile := ⟨⟨(569/2),290,(13/25),ActualS8Row279.job106.block.lo,ActualS8Row279.job106.block.hi,(16143150333333333333333363187/80207573333333333333333472000),oddAmplitude ActualS8Row279.row ActualS8Row279.job106.block.lo,3,true,0,0,0⟩,true⟩
private theorem check106_1 : tileCheck ActualS8Row279.row ActualS8Row279.job106 (16143150333333333333333363187/80207573333333333333333472000) (15217678333333333333333361587/160415146666666666666666944000) t106_1 160=true := by decide +kernel
theorem paid106 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row279.row ActualS8Row279.job106 := by
  apply paid_list pe rosser ActualS8Row279.row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 ActualS8Row279.job106 (16143150333333333333333363187/80207573333333333333333472000) (15217678333333333333333361587/160415146666666666666666944000) 290 [t106_0, t106_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check106_0
  subst s
  exact check106_1
#print axioms paid106
end ClosedCusp.S8Odd279Part16
