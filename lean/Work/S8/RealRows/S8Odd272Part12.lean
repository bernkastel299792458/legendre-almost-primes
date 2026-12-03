import S8.SmoothOriginal
import S8.RealRows.ActualS8Row272
namespace ClosedCusp.S8Odd272Part12
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 S8SmoothMoments
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def t101_0 : Tile := ⟨⟨272,(2183/8),(13/25),ActualS8Row272.job101.block.lo,ActualS8Row272.job101.block.hi,(33818613666666666666666727793/120311360000000000000000208000),oddAmplitude ActualS8Row272.row ActualS8Row272.job101.block.lo,2,true,0,0,0⟩,true⟩
private theorem check101_0 : tileCheck ActualS8Row272.row ActualS8Row272.job101 (33818613666666666666666727793/120311360000000000000000208000) (655/7072) t101_0 160=true := by decide +kernel
noncomputable def t101_1 : Tile := ⟨⟨(2183/8),(1095/4),(13/25),ActualS8Row272.job101.block.lo,ActualS8Row272.job101.block.hi,(33818613666666666666666727793/120311360000000000000000208000),oddAmplitude ActualS8Row272.row ActualS8Row272.job101.block.lo,2,true,0,0,0⟩,true⟩
private theorem check101_1 : tileCheck ActualS8Row272.row ActualS8Row272.job101 (33818613666666666666666727793/120311360000000000000000208000) (655/7072) t101_1 160=true := by decide +kernel
noncomputable def t101_2 : Tile := ⟨⟨(1095/4),(2197/8),(13/25),ActualS8Row272.job101.block.lo,ActualS8Row272.job101.block.hi,(33818613666666666666666727793/120311360000000000000000208000),oddAmplitude ActualS8Row272.row ActualS8Row272.job101.block.lo,2,true,0,0,0⟩,true⟩
private theorem check101_2 : tileCheck ActualS8Row272.row ActualS8Row272.job101 (33818613666666666666666727793/120311360000000000000000208000) (655/7072) t101_2 160=true := by decide +kernel
noncomputable def t101_3 : Tile := ⟨⟨(2197/8),(551/2),(13/25),ActualS8Row272.job101.block.lo,ActualS8Row272.job101.block.hi,(33818613666666666666666727793/120311360000000000000000208000),oddAmplitude ActualS8Row272.row ActualS8Row272.job101.block.lo,2,true,0,0,0⟩,true⟩
private theorem check101_3 : tileCheck ActualS8Row272.row ActualS8Row272.job101 (33818613666666666666666727793/120311360000000000000000208000) (655/7072) t101_3 160=true := by decide +kernel
noncomputable def t101_4 : Tile := ⟨⟨(551/2),(2211/8),(13/25),ActualS8Row272.job101.block.lo,ActualS8Row272.job101.block.hi,(33818613666666666666666727793/120311360000000000000000208000),oddAmplitude ActualS8Row272.row ActualS8Row272.job101.block.lo,2,true,0,0,0⟩,true⟩
private theorem check101_4 : tileCheck ActualS8Row272.row ActualS8Row272.job101 (33818613666666666666666727793/120311360000000000000000208000) (655/7072) t101_4 160=true := by decide +kernel
noncomputable def t101_5 : Tile := ⟨⟨(2211/8),(1109/4),(13/25),ActualS8Row272.job101.block.lo,ActualS8Row272.job101.block.hi,(33818613666666666666666727793/120311360000000000000000208000),oddAmplitude ActualS8Row272.row ActualS8Row272.job101.block.lo,2,true,0,0,0⟩,true⟩
private theorem check101_5 : tileCheck ActualS8Row272.row ActualS8Row272.job101 (33818613666666666666666727793/120311360000000000000000208000) (655/7072) t101_5 160=true := by decide +kernel
noncomputable def t101_6 : Tile := ⟨⟨(1109/4),(2225/8),(13/25),ActualS8Row272.job101.block.lo,ActualS8Row272.job101.block.hi,(33818613666666666666666727793/120311360000000000000000208000),oddAmplitude ActualS8Row272.row ActualS8Row272.job101.block.lo,2,true,0,0,0⟩,true⟩
private theorem check101_6 : tileCheck ActualS8Row272.row ActualS8Row272.job101 (33818613666666666666666727793/120311360000000000000000208000) (655/7072) t101_6 160=true := by decide +kernel
noncomputable def t101_7 : Tile := ⟨⟨(2225/8),279,(13/25),ActualS8Row272.job101.block.lo,ActualS8Row272.job101.block.hi,(33818613666666666666666727793/120311360000000000000000208000),oddAmplitude ActualS8Row272.row ActualS8Row272.job101.block.lo,2,true,0,0,0⟩,true⟩
private theorem check101_7 : tileCheck ActualS8Row272.row ActualS8Row272.job101 (33818613666666666666666727793/120311360000000000000000208000) (655/7072) t101_7 160=true := by decide +kernel
theorem paid101 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row272.row ActualS8Row272.job101 := by
  apply paid_list pe rosser ActualS8Row272.row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 ActualS8Row272.job101 (33818613666666666666666727793/120311360000000000000000208000) (655/7072) 279 [t101_0, t101_1, t101_2, t101_3, t101_4, t101_5, t101_6, t101_7] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check101_0
  rcases hs with rfl | hs
  · exact check101_1
  rcases hs with rfl | hs
  · exact check101_2
  rcases hs with rfl | hs
  · exact check101_3
  rcases hs with rfl | hs
  · exact check101_4
  rcases hs with rfl | hs
  · exact check101_5
  rcases hs with rfl | hs
  · exact check101_6
  subst s
  exact check101_7
#print axioms paid101
noncomputable def t102_0 : Tile := ⟨⟨272,(2183/8),(13/25),ActualS8Row272.job102.block.lo,ActualS8Row272.job102.block.hi,(64998785666666666666666784461/240622720000000000000000416000),oddAmplitude ActualS8Row272.row ActualS8Row272.job102.block.lo,3,true,0,0,0⟩,true⟩
private theorem check102_0 : tileCheck ActualS8Row272.row ActualS8Row272.job102 (64998785666666666666666784461/240622720000000000000000416000) (56206801666666666666666769261/481245440000000000000000832000) t102_0 160=true := by decide +kernel
noncomputable def t102_1 : Tile := ⟨⟨(2183/8),(1095/4),(13/25),ActualS8Row272.job102.block.lo,ActualS8Row272.job102.block.hi,(64998785666666666666666784461/240622720000000000000000416000),oddAmplitude ActualS8Row272.row ActualS8Row272.job102.block.lo,3,true,0,0,0⟩,true⟩
private theorem check102_1 : tileCheck ActualS8Row272.row ActualS8Row272.job102 (64998785666666666666666784461/240622720000000000000000416000) (56206801666666666666666769261/481245440000000000000000832000) t102_1 160=true := by decide +kernel
noncomputable def t102_2 : Tile := ⟨⟨(1095/4),(2197/8),(13/25),ActualS8Row272.job102.block.lo,ActualS8Row272.job102.block.hi,(64998785666666666666666784461/240622720000000000000000416000),oddAmplitude ActualS8Row272.row ActualS8Row272.job102.block.lo,3,true,0,0,0⟩,true⟩
private theorem check102_2 : tileCheck ActualS8Row272.row ActualS8Row272.job102 (64998785666666666666666784461/240622720000000000000000416000) (56206801666666666666666769261/481245440000000000000000832000) t102_2 160=true := by decide +kernel
noncomputable def t102_3 : Tile := ⟨⟨(2197/8),(551/2),(13/25),ActualS8Row272.job102.block.lo,ActualS8Row272.job102.block.hi,(64998785666666666666666784461/240622720000000000000000416000),oddAmplitude ActualS8Row272.row ActualS8Row272.job102.block.lo,3,true,0,0,0⟩,true⟩
private theorem check102_3 : tileCheck ActualS8Row272.row ActualS8Row272.job102 (64998785666666666666666784461/240622720000000000000000416000) (56206801666666666666666769261/481245440000000000000000832000) t102_3 160=true := by decide +kernel
noncomputable def t102_4 : Tile := ⟨⟨(551/2),(2211/8),(13/25),ActualS8Row272.job102.block.lo,ActualS8Row272.job102.block.hi,(64998785666666666666666784461/240622720000000000000000416000),oddAmplitude ActualS8Row272.row ActualS8Row272.job102.block.lo,3,true,0,0,0⟩,true⟩
private theorem check102_4 : tileCheck ActualS8Row272.row ActualS8Row272.job102 (64998785666666666666666784461/240622720000000000000000416000) (56206801666666666666666769261/481245440000000000000000832000) t102_4 160=true := by decide +kernel
noncomputable def t102_5 : Tile := ⟨⟨(2211/8),(1109/4),(13/25),ActualS8Row272.job102.block.lo,ActualS8Row272.job102.block.hi,(64998785666666666666666784461/240622720000000000000000416000),oddAmplitude ActualS8Row272.row ActualS8Row272.job102.block.lo,3,true,0,0,0⟩,true⟩
private theorem check102_5 : tileCheck ActualS8Row272.row ActualS8Row272.job102 (64998785666666666666666784461/240622720000000000000000416000) (56206801666666666666666769261/481245440000000000000000832000) t102_5 160=true := by decide +kernel
noncomputable def t102_6 : Tile := ⟨⟨(1109/4),(2225/8),(13/25),ActualS8Row272.job102.block.lo,ActualS8Row272.job102.block.hi,(64998785666666666666666784461/240622720000000000000000416000),oddAmplitude ActualS8Row272.row ActualS8Row272.job102.block.lo,3,true,0,0,0⟩,true⟩
private theorem check102_6 : tileCheck ActualS8Row272.row ActualS8Row272.job102 (64998785666666666666666784461/240622720000000000000000416000) (56206801666666666666666769261/481245440000000000000000832000) t102_6 160=true := by decide +kernel
noncomputable def t102_7 : Tile := ⟨⟨(2225/8),279,(13/25),ActualS8Row272.job102.block.lo,ActualS8Row272.job102.block.hi,(64998785666666666666666784461/240622720000000000000000416000),oddAmplitude ActualS8Row272.row ActualS8Row272.job102.block.lo,3,true,0,0,0⟩,true⟩
private theorem check102_7 : tileCheck ActualS8Row272.row ActualS8Row272.job102 (64998785666666666666666784461/240622720000000000000000416000) (56206801666666666666666769261/481245440000000000000000832000) t102_7 160=true := by decide +kernel
theorem paid102 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row272.row ActualS8Row272.job102 := by
  apply paid_list pe rosser ActualS8Row272.row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 ActualS8Row272.job102 (64998785666666666666666784461/240622720000000000000000416000) (56206801666666666666666769261/481245440000000000000000832000) 279 [t102_0, t102_1, t102_2, t102_3, t102_4, t102_5, t102_6, t102_7] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check102_0
  rcases hs with rfl | hs
  · exact check102_1
  rcases hs with rfl | hs
  · exact check102_2
  rcases hs with rfl | hs
  · exact check102_3
  rcases hs with rfl | hs
  · exact check102_4
  rcases hs with rfl | hs
  · exact check102_5
  rcases hs with rfl | hs
  · exact check102_6
  subst s
  exact check102_7
#print axioms paid102
noncomputable def t103_0 : Tile := ⟨⟨272,(2183/8),(13/25),ActualS8Row272.job103.block.lo,ActualS8Row272.job103.block.hi,(284420703703703703703704221/1113994074074074074074076000),oddAmplitude ActualS8Row272.row ActualS8Row272.job103.block.lo,3,true,0,0,0⟩,true⟩
private theorem check103_0 : tileCheck ActualS8Row272.row ActualS8Row272.job103 (284420703703703703703704221/1113994074074074074074076000) (248001666666666666666667121/2227988148148148148148152000) t103_0 160=true := by decide +kernel
noncomputable def t103_1 : Tile := ⟨⟨(2183/8),(1095/4),(13/25),ActualS8Row272.job103.block.lo,ActualS8Row272.job103.block.hi,(284420703703703703703704221/1113994074074074074074076000),oddAmplitude ActualS8Row272.row ActualS8Row272.job103.block.lo,3,true,0,0,0⟩,true⟩
private theorem check103_1 : tileCheck ActualS8Row272.row ActualS8Row272.job103 (284420703703703703703704221/1113994074074074074074076000) (248001666666666666666667121/2227988148148148148148152000) t103_1 160=true := by decide +kernel
noncomputable def t103_2 : Tile := ⟨⟨(1095/4),(2197/8),(13/25),ActualS8Row272.job103.block.lo,ActualS8Row272.job103.block.hi,(284420703703703703703704221/1113994074074074074074076000),oddAmplitude ActualS8Row272.row ActualS8Row272.job103.block.lo,3,true,0,0,0⟩,true⟩
private theorem check103_2 : tileCheck ActualS8Row272.row ActualS8Row272.job103 (284420703703703703703704221/1113994074074074074074076000) (248001666666666666666667121/2227988148148148148148152000) t103_2 160=true := by decide +kernel
noncomputable def t103_3 : Tile := ⟨⟨(2197/8),(551/2),(13/25),ActualS8Row272.job103.block.lo,ActualS8Row272.job103.block.hi,(284420703703703703703704221/1113994074074074074074076000),oddAmplitude ActualS8Row272.row ActualS8Row272.job103.block.lo,3,true,0,0,0⟩,true⟩
private theorem check103_3 : tileCheck ActualS8Row272.row ActualS8Row272.job103 (284420703703703703703704221/1113994074074074074074076000) (248001666666666666666667121/2227988148148148148148152000) t103_3 160=true := by decide +kernel
noncomputable def t103_4 : Tile := ⟨⟨(551/2),(2211/8),(13/25),ActualS8Row272.job103.block.lo,ActualS8Row272.job103.block.hi,(284420703703703703703704221/1113994074074074074074076000),oddAmplitude ActualS8Row272.row ActualS8Row272.job103.block.lo,3,true,0,0,0⟩,true⟩
private theorem check103_4 : tileCheck ActualS8Row272.row ActualS8Row272.job103 (284420703703703703703704221/1113994074074074074074076000) (248001666666666666666667121/2227988148148148148148152000) t103_4 160=true := by decide +kernel
noncomputable def t103_5 : Tile := ⟨⟨(2211/8),(1109/4),(13/25),ActualS8Row272.job103.block.lo,ActualS8Row272.job103.block.hi,(284420703703703703703704221/1113994074074074074074076000),oddAmplitude ActualS8Row272.row ActualS8Row272.job103.block.lo,3,true,0,0,0⟩,true⟩
private theorem check103_5 : tileCheck ActualS8Row272.row ActualS8Row272.job103 (284420703703703703703704221/1113994074074074074074076000) (248001666666666666666667121/2227988148148148148148152000) t103_5 160=true := by decide +kernel
noncomputable def t103_6 : Tile := ⟨⟨(1109/4),(2225/8),(13/25),ActualS8Row272.job103.block.lo,ActualS8Row272.job103.block.hi,(284420703703703703703704221/1113994074074074074074076000),oddAmplitude ActualS8Row272.row ActualS8Row272.job103.block.lo,3,true,0,0,0⟩,true⟩
private theorem check103_6 : tileCheck ActualS8Row272.row ActualS8Row272.job103 (284420703703703703703704221/1113994074074074074074076000) (248001666666666666666667121/2227988148148148148148152000) t103_6 160=true := by decide +kernel
noncomputable def t103_7 : Tile := ⟨⟨(2225/8),279,(13/25),ActualS8Row272.job103.block.lo,ActualS8Row272.job103.block.hi,(284420703703703703703704221/1113994074074074074074076000),oddAmplitude ActualS8Row272.row ActualS8Row272.job103.block.lo,3,true,0,0,0⟩,true⟩
private theorem check103_7 : tileCheck ActualS8Row272.row ActualS8Row272.job103 (284420703703703703703704221/1113994074074074074074076000) (248001666666666666666667121/2227988148148148148148152000) t103_7 160=true := by decide +kernel
theorem paid103 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row272.row ActualS8Row272.job103 := by
  apply paid_list pe rosser ActualS8Row272.row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 ActualS8Row272.job103 (284420703703703703703704221/1113994074074074074074076000) (248001666666666666666667121/2227988148148148148148152000) 279 [t103_0, t103_1, t103_2, t103_3, t103_4, t103_5, t103_6, t103_7] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check103_0
  rcases hs with rfl | hs
  · exact check103_1
  rcases hs with rfl | hs
  · exact check103_2
  rcases hs with rfl | hs
  · exact check103_3
  rcases hs with rfl | hs
  · exact check103_4
  rcases hs with rfl | hs
  · exact check103_5
  rcases hs with rfl | hs
  · exact check103_6
  subst s
  exact check103_7
#print axioms paid103
noncomputable def t104_0 : Tile := ⟨⟨272,(551/2),(13/25),ActualS8Row272.job104.block.lo,ActualS8Row272.job104.block.hi,(56945486333333333333333437411/240622720000000000000000416000),oddAmplitude ActualS8Row272.row ActualS8Row272.job104.block.lo,3,true,0,0,0⟩,true⟩
private theorem check104_0 : tileCheck ActualS8Row272.row ActualS8Row272.job104 (56945486333333333333333437411/240622720000000000000000416000) (50929918333333333333333427011/481245440000000000000000832000) t104_0 160=true := by decide +kernel
noncomputable def t104_1 : Tile := ⟨⟨(551/2),279,(13/25),ActualS8Row272.job104.block.lo,ActualS8Row272.job104.block.hi,(56945486333333333333333437411/240622720000000000000000416000),oddAmplitude ActualS8Row272.row ActualS8Row272.job104.block.lo,3,true,0,0,0⟩,true⟩
private theorem check104_1 : tileCheck ActualS8Row272.row ActualS8Row272.job104 (56945486333333333333333437411/240622720000000000000000416000) (50929918333333333333333427011/481245440000000000000000832000) t104_1 160=true := by decide +kernel
theorem paid104 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row272.row ActualS8Row272.job104 := by
  apply paid_list pe rosser ActualS8Row272.row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 ActualS8Row272.job104 (56945486333333333333333437411/240622720000000000000000416000) (50929918333333333333333427011/481245440000000000000000832000) 279 [t104_0, t104_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check104_0
  subst s
  exact check104_1
#print axioms paid104
end ClosedCusp.S8Odd272Part12
