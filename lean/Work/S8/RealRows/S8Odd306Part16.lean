import S8.SmoothOriginal
import S8.RealRows.ActualS8Row306
namespace ClosedCusp.S8Odd306Part16
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 S8SmoothMoments
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def t109_0 : Tile := ⟨⟨306,(631/2),(13/25),ActualS8Row306.job109.block.lo,ActualS8Row306.job109.block.hi,(58796430333333333333333440611/240622720000000000000000416000),oddAmplitude ActualS8Row306.row ActualS8Row306.job109.block.lo,3,true,0,0,0⟩,true⟩
private theorem check109_0 : tileCheck ActualS8Row306.row ActualS8Row306.job109 (58796430333333333333333440611/240622720000000000000000416000) (50929918333333333333333427011/481245440000000000000000832000) t109_0 160=true := by decide +kernel
noncomputable def t109_1 : Tile := ⟨⟨(631/2),325,(13/25),ActualS8Row306.job109.block.lo,ActualS8Row306.job109.block.hi,(58796430333333333333333440611/240622720000000000000000416000),oddAmplitude ActualS8Row306.row ActualS8Row306.job109.block.lo,3,true,0,0,0⟩,true⟩
private theorem check109_1 : tileCheck ActualS8Row306.row ActualS8Row306.job109 (58796430333333333333333440611/240622720000000000000000416000) (50929918333333333333333427011/481245440000000000000000832000) t109_1 160=true := by decide +kernel
theorem paid109 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row306.row ActualS8Row306.job109 := by
  apply paid_list pe rosser ActualS8Row306.row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 ActualS8Row306.job109 (58796430333333333333333440611/240622720000000000000000416000) (50929918333333333333333427011/481245440000000000000000832000) 325 [t109_0, t109_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check109_0
  subst s
  exact check109_1
#print axioms paid109
noncomputable def t110_0 : Tile := ⟨⟨306,(631/2),(13/25),ActualS8Row306.job110.block.lo,ActualS8Row306.job110.block.hi,(26922154333333333333333382743/120311360000000000000000208000),oddAmplitude ActualS8Row306.row ActualS8Row306.job110.block.lo,3,true,0,0,0⟩,true⟩
private theorem check110_0 : tileCheck ActualS8Row306.row ActualS8Row306.job110 (26922154333333333333333382743/120311360000000000000000208000) (24145738333333333333333377943/240622720000000000000000416000) t110_0 160=true := by decide +kernel
noncomputable def t110_1 : Tile := ⟨⟨(631/2),325,(13/25),ActualS8Row306.job110.block.lo,ActualS8Row306.job110.block.hi,(26922154333333333333333382743/120311360000000000000000208000),oddAmplitude ActualS8Row306.row ActualS8Row306.job110.block.lo,3,true,0,0,0⟩,true⟩
private theorem check110_1 : tileCheck ActualS8Row306.row ActualS8Row306.job110 (26922154333333333333333382743/120311360000000000000000208000) (24145738333333333333333377943/240622720000000000000000416000) t110_1 160=true := by decide +kernel
theorem paid110 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row306.row ActualS8Row306.job110 := by
  apply paid_list pe rosser ActualS8Row306.row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 ActualS8Row306.job110 (26922154333333333333333382743/120311360000000000000000208000) (24145738333333333333333377943/240622720000000000000000416000) 325 [t110_0, t110_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check110_0
  subst s
  exact check110_1
#print axioms paid110
noncomputable def t111_0 : Tile := ⟨⟨306,(631/2),(13/25),ActualS8Row306.job111.block.lo,ActualS8Row306.job111.block.hi,(16451641000000000000000030387/80207573333333333333333472000),oddAmplitude ActualS8Row306.row ActualS8Row306.job111.block.lo,3,true,0,0,0⟩,true⟩
private theorem check111_0 : tileCheck ActualS8Row306.row ActualS8Row306.job111 (16451641000000000000000030387/80207573333333333333333472000) (15217678333333333333333361587/160415146666666666666666944000) t111_0 160=true := by decide +kernel
noncomputable def t111_1 : Tile := ⟨⟨(631/2),325,(13/25),ActualS8Row306.job111.block.lo,ActualS8Row306.job111.block.hi,(16451641000000000000000030387/80207573333333333333333472000),oddAmplitude ActualS8Row306.row ActualS8Row306.job111.block.lo,3,true,0,0,0⟩,true⟩
private theorem check111_1 : tileCheck ActualS8Row306.row ActualS8Row306.job111 (16451641000000000000000030387/80207573333333333333333472000) (15217678333333333333333361587/160415146666666666666666944000) t111_1 160=true := by decide +kernel
theorem paid111 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row306.row ActualS8Row306.job111 := by
  apply paid_list pe rosser ActualS8Row306.row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 ActualS8Row306.job111 (16451641000000000000000030387/80207573333333333333333472000) (15217678333333333333333361587/160415146666666666666666944000) 325 [t111_0, t111_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check111_0
  subst s
  exact check111_1
#print axioms paid111
noncomputable def t112_0 : Tile := ⟨⟨306,(631/2),(13/25),ActualS8Row306.job112.block.lo,ActualS8Row306.job112.block.hi,(11563436333333333333333354809/60155680000000000000000104000),oddAmplitude ActualS8Row306.row ActualS8Row306.job112.block.lo,3,true,0,0,0⟩,true⟩
private theorem check112_0 : tileCheck ActualS8Row306.row ActualS8Row306.job112 (11563436333333333333333354809/60155680000000000000000104000) (10753648333333333333333353409/120311360000000000000000208000) t112_0 160=true := by decide +kernel
noncomputable def t112_1 : Tile := ⟨⟨(631/2),325,(13/25),ActualS8Row306.job112.block.lo,ActualS8Row306.job112.block.hi,(11563436333333333333333354809/60155680000000000000000104000),oddAmplitude ActualS8Row306.row ActualS8Row306.job112.block.lo,3,true,0,0,0⟩,true⟩
private theorem check112_1 : tileCheck ActualS8Row306.row ActualS8Row306.job112 (11563436333333333333333354809/60155680000000000000000104000) (10753648333333333333333353409/120311360000000000000000208000) t112_1 160=true := by decide +kernel
theorem paid112 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row306.row ActualS8Row306.job112 := by
  apply paid_list pe rosser ActualS8Row306.row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 ActualS8Row306.job112 (11563436333333333333333354809/60155680000000000000000104000) (10753648333333333333333353409/120311360000000000000000208000) 325 [t112_0, t112_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check112_0
  subst s
  exact check112_1
#print axioms paid112
end ClosedCusp.S8Odd306Part16
