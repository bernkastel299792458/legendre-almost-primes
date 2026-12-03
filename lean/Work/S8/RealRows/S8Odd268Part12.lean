import S8.SmoothOriginal
import S8.RealRows.ActualS8Row268
namespace ClosedCusp.S8Odd268Part12
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 S8SmoothMoments
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def t99_0 : Tile := ⟨⟨268,269,(13/25),ActualS8Row268.job99.block.lo,ActualS8Row268.job99.block.hi,(66849729666666666666666787661/240622720000000000000000416000),oddAmplitude ActualS8Row268.row ActualS8Row268.job99.block.lo,6,true,0,0,0⟩,true⟩
private theorem check99_0 : tileCheck ActualS8Row268.row ActualS8Row268.job99 (66849729666666666666666787661/240622720000000000000000416000) (56206801666666666666666769261/481245440000000000000000832000) t99_0 160=true := by decide +kernel
noncomputable def t99_1 : Tile := ⟨⟨269,270,(13/25),ActualS8Row268.job99.block.lo,ActualS8Row268.job99.block.hi,(66849729666666666666666787661/240622720000000000000000416000),oddAmplitude ActualS8Row268.row ActualS8Row268.job99.block.lo,6,true,0,0,0⟩,true⟩
private theorem check99_1 : tileCheck ActualS8Row268.row ActualS8Row268.job99 (66849729666666666666666787661/240622720000000000000000416000) (56206801666666666666666769261/481245440000000000000000832000) t99_1 160=true := by decide +kernel
noncomputable def t99_2 : Tile := ⟨⟨270,271,(13/25),ActualS8Row268.job99.block.lo,ActualS8Row268.job99.block.hi,(66849729666666666666666787661/240622720000000000000000416000),oddAmplitude ActualS8Row268.row ActualS8Row268.job99.block.lo,6,true,0,0,0⟩,true⟩
private theorem check99_2 : tileCheck ActualS8Row268.row ActualS8Row268.job99 (66849729666666666666666787661/240622720000000000000000416000) (56206801666666666666666769261/481245440000000000000000832000) t99_2 160=true := by decide +kernel
noncomputable def t99_3 : Tile := ⟨⟨271,272,(13/25),ActualS8Row268.job99.block.lo,ActualS8Row268.job99.block.hi,(66849729666666666666666787661/240622720000000000000000416000),oddAmplitude ActualS8Row268.row ActualS8Row268.job99.block.lo,6,true,0,0,0⟩,true⟩
private theorem check99_3 : tileCheck ActualS8Row268.row ActualS8Row268.job99 (66849729666666666666666787661/240622720000000000000000416000) (56206801666666666666666769261/481245440000000000000000832000) t99_3 160=true := by decide +kernel
theorem paid99 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row268.row ActualS8Row268.job99 := by
  apply paid_list pe rosser ActualS8Row268.row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 ActualS8Row268.job99 (66849729666666666666666787661/240622720000000000000000416000) (56206801666666666666666769261/481245440000000000000000832000) 272 [t99_0, t99_1, t99_2, t99_3] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check99_0
  rcases hs with rfl | hs
  · exact check99_1
  rcases hs with rfl | hs
  · exact check99_2
  subst s
  exact check99_3
#print axioms paid99
noncomputable def t100_0 : Tile := ⟨⟨268,269,(13/25),ActualS8Row268.job100.block.lo,ActualS8Row268.job100.block.hi,(280136111111111111111111621/1113994074074074074074076000),oddAmplitude ActualS8Row268.row ActualS8Row268.job100.block.lo,3,true,0,0,0⟩,true⟩
private theorem check100_0 : tileCheck ActualS8Row268.row ActualS8Row268.job100 (280136111111111111111111621/1113994074074074074074076000) (248001666666666666666667121/2227988148148148148148152000) t100_0 160=true := by decide +kernel
noncomputable def t100_1 : Tile := ⟨⟨269,270,(13/25),ActualS8Row268.job100.block.lo,ActualS8Row268.job100.block.hi,(280136111111111111111111621/1113994074074074074074076000),oddAmplitude ActualS8Row268.row ActualS8Row268.job100.block.lo,3,true,0,0,0⟩,true⟩
private theorem check100_1 : tileCheck ActualS8Row268.row ActualS8Row268.job100 (280136111111111111111111621/1113994074074074074074076000) (248001666666666666666667121/2227988148148148148148152000) t100_1 160=true := by decide +kernel
noncomputable def t100_2 : Tile := ⟨⟨270,271,(13/25),ActualS8Row268.job100.block.lo,ActualS8Row268.job100.block.hi,(280136111111111111111111621/1113994074074074074074076000),oddAmplitude ActualS8Row268.row ActualS8Row268.job100.block.lo,3,true,0,0,0⟩,true⟩
private theorem check100_2 : tileCheck ActualS8Row268.row ActualS8Row268.job100 (280136111111111111111111621/1113994074074074074074076000) (248001666666666666666667121/2227988148148148148148152000) t100_2 160=true := by decide +kernel
noncomputable def t100_3 : Tile := ⟨⟨271,272,(13/25),ActualS8Row268.job100.block.lo,ActualS8Row268.job100.block.hi,(280136111111111111111111621/1113994074074074074074076000),oddAmplitude ActualS8Row268.row ActualS8Row268.job100.block.lo,3,true,0,0,0⟩,true⟩
private theorem check100_3 : tileCheck ActualS8Row268.row ActualS8Row268.job100 (280136111111111111111111621/1113994074074074074074076000) (248001666666666666666667121/2227988148148148148148152000) t100_3 160=true := by decide +kernel
theorem paid100 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row268.row ActualS8Row268.job100 := by
  apply paid_list pe rosser ActualS8Row268.row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 ActualS8Row268.job100 (280136111111111111111111621/1113994074074074074074076000) (248001666666666666666667121/2227988148148148148148152000) 272 [t100_0, t100_1, t100_2, t100_3] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check100_0
  rcases hs with rfl | hs
  · exact check100_1
  rcases hs with rfl | hs
  · exact check100_2
  subst s
  exact check100_3
#print axioms paid100
noncomputable def t101_0 : Tile := ⟨⟨268,269,(13/25),ActualS8Row268.job101.block.lo,ActualS8Row268.job101.block.hi,(56945486333333333333333437411/240622720000000000000000416000),oddAmplitude ActualS8Row268.row ActualS8Row268.job101.block.lo,3,true,0,0,0⟩,true⟩
private theorem check101_0 : tileCheck ActualS8Row268.row ActualS8Row268.job101 (56945486333333333333333437411/240622720000000000000000416000) (50929918333333333333333427011/481245440000000000000000832000) t101_0 160=true := by decide +kernel
noncomputable def t101_1 : Tile := ⟨⟨269,270,(13/25),ActualS8Row268.job101.block.lo,ActualS8Row268.job101.block.hi,(56945486333333333333333437411/240622720000000000000000416000),oddAmplitude ActualS8Row268.row ActualS8Row268.job101.block.lo,3,true,0,0,0⟩,true⟩
private theorem check101_1 : tileCheck ActualS8Row268.row ActualS8Row268.job101 (56945486333333333333333437411/240622720000000000000000416000) (50929918333333333333333427011/481245440000000000000000832000) t101_1 160=true := by decide +kernel
noncomputable def t101_2 : Tile := ⟨⟨270,271,(13/25),ActualS8Row268.job101.block.lo,ActualS8Row268.job101.block.hi,(56945486333333333333333437411/240622720000000000000000416000),oddAmplitude ActualS8Row268.row ActualS8Row268.job101.block.lo,3,true,0,0,0⟩,true⟩
private theorem check101_2 : tileCheck ActualS8Row268.row ActualS8Row268.job101 (56945486333333333333333437411/240622720000000000000000416000) (50929918333333333333333427011/481245440000000000000000832000) t101_2 160=true := by decide +kernel
noncomputable def t101_3 : Tile := ⟨⟨271,272,(13/25),ActualS8Row268.job101.block.lo,ActualS8Row268.job101.block.hi,(56945486333333333333333437411/240622720000000000000000416000),oddAmplitude ActualS8Row268.row ActualS8Row268.job101.block.lo,3,true,0,0,0⟩,true⟩
private theorem check101_3 : tileCheck ActualS8Row268.row ActualS8Row268.job101 (56945486333333333333333437411/240622720000000000000000416000) (50929918333333333333333427011/481245440000000000000000832000) t101_3 160=true := by decide +kernel
theorem paid101 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row268.row ActualS8Row268.job101 := by
  apply paid_list pe rosser ActualS8Row268.row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 ActualS8Row268.job101 (56945486333333333333333437411/240622720000000000000000416000) (50929918333333333333333427011/481245440000000000000000832000) 272 [t101_0, t101_1, t101_2, t101_3] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check101_0
  rcases hs with rfl | hs
  · exact check101_1
  rcases hs with rfl | hs
  · exact check101_2
  subst s
  exact check101_3
#print axioms paid101
noncomputable def t102_0 : Tile := ⟨⟨268,269,(13/25),ActualS8Row268.job102.block.lo,ActualS8Row268.job102.block.hi,(25996682333333333333333381143/120311360000000000000000208000),oddAmplitude ActualS8Row268.row ActualS8Row268.job102.block.lo,3,true,0,0,0⟩,true⟩
private theorem check102_0 : tileCheck ActualS8Row268.row ActualS8Row268.job102 (25996682333333333333333381143/120311360000000000000000208000) (24145738333333333333333377943/240622720000000000000000416000) t102_0 160=true := by decide +kernel
noncomputable def t102_1 : Tile := ⟨⟨269,270,(13/25),ActualS8Row268.job102.block.lo,ActualS8Row268.job102.block.hi,(25996682333333333333333381143/120311360000000000000000208000),oddAmplitude ActualS8Row268.row ActualS8Row268.job102.block.lo,3,true,0,0,0⟩,true⟩
private theorem check102_1 : tileCheck ActualS8Row268.row ActualS8Row268.job102 (25996682333333333333333381143/120311360000000000000000208000) (24145738333333333333333377943/240622720000000000000000416000) t102_1 160=true := by decide +kernel
noncomputable def t102_2 : Tile := ⟨⟨270,271,(13/25),ActualS8Row268.job102.block.lo,ActualS8Row268.job102.block.hi,(25996682333333333333333381143/120311360000000000000000208000),oddAmplitude ActualS8Row268.row ActualS8Row268.job102.block.lo,3,true,0,0,0⟩,true⟩
private theorem check102_2 : tileCheck ActualS8Row268.row ActualS8Row268.job102 (25996682333333333333333381143/120311360000000000000000208000) (24145738333333333333333377943/240622720000000000000000416000) t102_2 160=true := by decide +kernel
noncomputable def t102_3 : Tile := ⟨⟨271,272,(13/25),ActualS8Row268.job102.block.lo,ActualS8Row268.job102.block.hi,(25996682333333333333333381143/120311360000000000000000208000),oddAmplitude ActualS8Row268.row ActualS8Row268.job102.block.lo,3,true,0,0,0⟩,true⟩
private theorem check102_3 : tileCheck ActualS8Row268.row ActualS8Row268.job102 (25996682333333333333333381143/120311360000000000000000208000) (24145738333333333333333377943/240622720000000000000000416000) t102_3 160=true := by decide +kernel
theorem paid102 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row268.row ActualS8Row268.job102 := by
  apply paid_list pe rosser ActualS8Row268.row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 ActualS8Row268.job102 (25996682333333333333333381143/120311360000000000000000208000) (24145738333333333333333377943/240622720000000000000000416000) 272 [t102_0, t102_1, t102_2, t102_3] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check102_0
  rcases hs with rfl | hs
  · exact check102_1
  rcases hs with rfl | hs
  · exact check102_2
  subst s
  exact check102_3
#print axioms paid102
end ClosedCusp.S8Odd268Part12
