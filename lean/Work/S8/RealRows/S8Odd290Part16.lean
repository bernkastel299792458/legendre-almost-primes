import S8.SmoothOriginal
import S8.RealRows.ActualS8Row290
namespace ClosedCusp.S8Odd290Part16
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 S8SmoothMoments
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def t106_0 : Tile := ⟨⟨290,298,(13/25),ActualS8Row290.job106.block.lo,ActualS8Row290.job106.block.hi,(57870958333333333333333439011/240622720000000000000000416000),oddAmplitude ActualS8Row290.row ActualS8Row290.job106.block.lo,3,true,0,0,0⟩,true⟩
private theorem check106_0 : tileCheck ActualS8Row290.row ActualS8Row290.job106 (57870958333333333333333439011/240622720000000000000000416000) (50929918333333333333333427011/481245440000000000000000832000) t106_0 160=true := by decide +kernel
noncomputable def t106_1 : Tile := ⟨⟨298,306,(13/25),ActualS8Row290.job106.block.lo,ActualS8Row290.job106.block.hi,(57870958333333333333333439011/240622720000000000000000416000),oddAmplitude ActualS8Row290.row ActualS8Row290.job106.block.lo,3,true,0,0,0⟩,true⟩
private theorem check106_1 : tileCheck ActualS8Row290.row ActualS8Row290.job106 (57870958333333333333333439011/240622720000000000000000416000) (50929918333333333333333427011/481245440000000000000000832000) t106_1 160=true := by decide +kernel
theorem paid106 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row290.row ActualS8Row290.job106 := by
  apply paid_list pe rosser ActualS8Row290.row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 ActualS8Row290.job106 (57870958333333333333333439011/240622720000000000000000416000) (50929918333333333333333427011/481245440000000000000000832000) 306 [t106_0, t106_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check106_0
  subst s
  exact check106_1
#print axioms paid106
noncomputable def t107_0 : Tile := ⟨⟨290,298,(13/25),ActualS8Row290.job107.block.lo,ActualS8Row290.job107.block.hi,(2035339871794871794871798611/9254720000000000000000016000),oddAmplitude ActualS8Row290.row ActualS8Row290.job107.block.lo,3,true,0,0,0⟩,true⟩
private theorem check107_0 : tileCheck ActualS8Row290.row ActualS8Row290.job107 (2035339871794871794871798611/9254720000000000000000016000) (24145738333333333333333377943/240622720000000000000000416000) t107_0 160=true := by decide +kernel
noncomputable def t107_1 : Tile := ⟨⟨298,306,(13/25),ActualS8Row290.job107.block.lo,ActualS8Row290.job107.block.hi,(2035339871794871794871798611/9254720000000000000000016000),oddAmplitude ActualS8Row290.row ActualS8Row290.job107.block.lo,3,true,0,0,0⟩,true⟩
private theorem check107_1 : tileCheck ActualS8Row290.row ActualS8Row290.job107 (2035339871794871794871798611/9254720000000000000000016000) (24145738333333333333333377943/240622720000000000000000416000) t107_1 160=true := by decide +kernel
theorem paid107 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row290.row ActualS8Row290.job107 := by
  apply paid_list pe rosser ActualS8Row290.row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 ActualS8Row290.job107 (2035339871794871794871798611/9254720000000000000000016000) (24145738333333333333333377943/240622720000000000000000416000) 306 [t107_0, t107_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check107_0
  subst s
  exact check107_1
#print axioms paid107
noncomputable def t108_0 : Tile := ⟨⟨290,298,(13/25),ActualS8Row290.job108.block.lo,ActualS8Row290.job108.block.hi,(16143150333333333333333363187/80207573333333333333333472000),oddAmplitude ActualS8Row290.row ActualS8Row290.job108.block.lo,3,true,0,0,0⟩,true⟩
private theorem check108_0 : tileCheck ActualS8Row290.row ActualS8Row290.job108 (16143150333333333333333363187/80207573333333333333333472000) (15217678333333333333333361587/160415146666666666666666944000) t108_0 160=true := by decide +kernel
noncomputable def t108_1 : Tile := ⟨⟨298,306,(13/25),ActualS8Row290.job108.block.lo,ActualS8Row290.job108.block.hi,(16143150333333333333333363187/80207573333333333333333472000),oddAmplitude ActualS8Row290.row ActualS8Row290.job108.block.lo,3,true,0,0,0⟩,true⟩
private theorem check108_1 : tileCheck ActualS8Row290.row ActualS8Row290.job108 (16143150333333333333333363187/80207573333333333333333472000) (15217678333333333333333361587/160415146666666666666666944000) t108_1 160=true := by decide +kernel
theorem paid108 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row290.row ActualS8Row290.job108 := by
  apply paid_list pe rosser ActualS8Row290.row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 ActualS8Row290.job108 (16143150333333333333333363187/80207573333333333333333472000) (15217678333333333333333361587/160415146666666666666666944000) 306 [t108_0, t108_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check108_0
  subst s
  exact check108_1
#print axioms paid108
noncomputable def t109_0 : Tile := ⟨⟨290,298,(13/25),ActualS8Row290.job109.block.lo,ActualS8Row290.job109.block.hi,(11332068333333333333333354409/60155680000000000000000104000),oddAmplitude ActualS8Row290.row ActualS8Row290.job109.block.lo,3,true,0,0,0⟩,true⟩
private theorem check109_0 : tileCheck ActualS8Row290.row ActualS8Row290.job109 (11332068333333333333333354409/60155680000000000000000104000) (10753648333333333333333353409/120311360000000000000000208000) t109_0 160=true := by decide +kernel
noncomputable def t109_1 : Tile := ⟨⟨298,306,(13/25),ActualS8Row290.job109.block.lo,ActualS8Row290.job109.block.hi,(11332068333333333333333354409/60155680000000000000000104000),oddAmplitude ActualS8Row290.row ActualS8Row290.job109.block.lo,3,true,0,0,0⟩,true⟩
private theorem check109_1 : tileCheck ActualS8Row290.row ActualS8Row290.job109 (11332068333333333333333354409/60155680000000000000000104000) (10753648333333333333333353409/120311360000000000000000208000) t109_1 160=true := by decide +kernel
theorem paid109 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row290.row ActualS8Row290.job109 := by
  apply paid_list pe rosser ActualS8Row290.row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 ActualS8Row290.job109 (11332068333333333333333354409/60155680000000000000000104000) (10753648333333333333333353409/120311360000000000000000208000) 306 [t109_0, t109_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check109_0
  subst s
  exact check109_1
#print axioms paid109
end ClosedCusp.S8Odd290Part16
