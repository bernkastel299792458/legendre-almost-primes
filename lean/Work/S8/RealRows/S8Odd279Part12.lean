import S8.SmoothOriginal
import S8.RealRows.ActualS8Row279
namespace ClosedCusp.S8Odd279Part12
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 S8SmoothMoments
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def t12_0 : Tile := ⟨⟨279,(569/2),(13/25),ActualS8Row279.job12.block.lo,ActualS8Row279.job12.block.hi,(62863873666666666666666775437/80207573333333333333333472000),oddAmplitude ActualS8Row279.row ActualS8Row279.job12.block.lo,1,false,0,0,0⟩,false⟩
private theorem check12_0 : tileCheck ActualS8Row279.row ActualS8Row279.job12 (62863873666666666666666775437/80207573333333333333333472000) (207336898333333333333333690831/962490880000000000000001664000) t12_0 160=true := by decide +kernel
noncomputable def t12_1 : Tile := ⟨⟨(569/2),290,(13/25),ActualS8Row279.job12.block.lo,ActualS8Row279.job12.block.hi,(62863873666666666666666775437/80207573333333333333333472000),oddAmplitude ActualS8Row279.row ActualS8Row279.job12.block.lo,1,false,0,0,0⟩,false⟩
private theorem check12_1 : tileCheck ActualS8Row279.row ActualS8Row279.job12 (62863873666666666666666775437/80207573333333333333333472000) (207336898333333333333333690831/962490880000000000000001664000) t12_1 160=true := by decide +kernel
theorem paid12 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row279.row ActualS8Row279.job12 := by
  apply paid_list pe rosser ActualS8Row279.row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 ActualS8Row279.job12 (62863873666666666666666775437/80207573333333333333333472000) (207336898333333333333333690831/962490880000000000000001664000) 290 [t12_0, t12_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check12_0
  subst s
  exact check12_1
#print axioms paid12
noncomputable def t102_0 : Tile := ⟨⟨279,(2243/8),(13/25),ActualS8Row279.job102.block.lo,ActualS8Row279.job102.block.hi,(66849729666666666666666787661/240622720000000000000000416000),oddAmplitude ActualS8Row279.row ActualS8Row279.job102.block.lo,6,true,0,0,0⟩,true⟩
private theorem check102_0 : tileCheck ActualS8Row279.row ActualS8Row279.job102 (66849729666666666666666787661/240622720000000000000000416000) (655/7254) t102_0 160=true := by decide +kernel
noncomputable def t102_1 : Tile := ⟨⟨(2243/8),(1127/4),(13/25),ActualS8Row279.job102.block.lo,ActualS8Row279.job102.block.hi,(66849729666666666666666787661/240622720000000000000000416000),oddAmplitude ActualS8Row279.row ActualS8Row279.job102.block.lo,6,true,0,0,0⟩,true⟩
private theorem check102_1 : tileCheck ActualS8Row279.row ActualS8Row279.job102 (66849729666666666666666787661/240622720000000000000000416000) (655/7254) t102_1 160=true := by decide +kernel
noncomputable def t102_2 : Tile := ⟨⟨(1127/4),(2265/8),(13/25),ActualS8Row279.job102.block.lo,ActualS8Row279.job102.block.hi,(66849729666666666666666787661/240622720000000000000000416000),oddAmplitude ActualS8Row279.row ActualS8Row279.job102.block.lo,6,true,0,0,0⟩,true⟩
private theorem check102_2 : tileCheck ActualS8Row279.row ActualS8Row279.job102 (66849729666666666666666787661/240622720000000000000000416000) (655/7254) t102_2 160=true := by decide +kernel
noncomputable def t102_3 : Tile := ⟨⟨(2265/8),(569/2),(13/25),ActualS8Row279.job102.block.lo,ActualS8Row279.job102.block.hi,(66849729666666666666666787661/240622720000000000000000416000),oddAmplitude ActualS8Row279.row ActualS8Row279.job102.block.lo,6,true,0,0,0⟩,true⟩
private theorem check102_3 : tileCheck ActualS8Row279.row ActualS8Row279.job102 (66849729666666666666666787661/240622720000000000000000416000) (655/7254) t102_3 160=true := by decide +kernel
noncomputable def t102_4 : Tile := ⟨⟨(569/2),(2287/8),(13/25),ActualS8Row279.job102.block.lo,ActualS8Row279.job102.block.hi,(66849729666666666666666787661/240622720000000000000000416000),oddAmplitude ActualS8Row279.row ActualS8Row279.job102.block.lo,6,true,0,0,0⟩,true⟩
private theorem check102_4 : tileCheck ActualS8Row279.row ActualS8Row279.job102 (66849729666666666666666787661/240622720000000000000000416000) (655/7254) t102_4 160=true := by decide +kernel
noncomputable def t102_5 : Tile := ⟨⟨(2287/8),(1149/4),(13/25),ActualS8Row279.job102.block.lo,ActualS8Row279.job102.block.hi,(66849729666666666666666787661/240622720000000000000000416000),oddAmplitude ActualS8Row279.row ActualS8Row279.job102.block.lo,6,true,0,0,0⟩,true⟩
private theorem check102_5 : tileCheck ActualS8Row279.row ActualS8Row279.job102 (66849729666666666666666787661/240622720000000000000000416000) (655/7254) t102_5 160=true := by decide +kernel
noncomputable def t102_6 : Tile := ⟨⟨(1149/4),(2309/8),(13/25),ActualS8Row279.job102.block.lo,ActualS8Row279.job102.block.hi,(66849729666666666666666787661/240622720000000000000000416000),oddAmplitude ActualS8Row279.row ActualS8Row279.job102.block.lo,6,true,0,0,0⟩,true⟩
private theorem check102_6 : tileCheck ActualS8Row279.row ActualS8Row279.job102 (66849729666666666666666787661/240622720000000000000000416000) (655/7254) t102_6 160=true := by decide +kernel
noncomputable def t102_7 : Tile := ⟨⟨(2309/8),290,(13/25),ActualS8Row279.job102.block.lo,ActualS8Row279.job102.block.hi,(66849729666666666666666787661/240622720000000000000000416000),oddAmplitude ActualS8Row279.row ActualS8Row279.job102.block.lo,6,true,0,0,0⟩,true⟩
private theorem check102_7 : tileCheck ActualS8Row279.row ActualS8Row279.job102 (66849729666666666666666787661/240622720000000000000000416000) (655/7254) t102_7 160=true := by decide +kernel
theorem paid102 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row279.row ActualS8Row279.job102 := by
  apply paid_list pe rosser ActualS8Row279.row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 ActualS8Row279.job102 (66849729666666666666666787661/240622720000000000000000416000) (655/7254) 290 [t102_0, t102_1, t102_2, t102_3, t102_4, t102_5, t102_6, t102_7] 160 rfl (by decide +kernel)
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
noncomputable def t103_0 : Tile := ⟨⟨279,(1127/4),(13/25),ActualS8Row279.job103.block.lo,ActualS8Row279.job103.block.hi,(284420703703703703703704221/1113994074074074074074076000),oddAmplitude ActualS8Row279.row ActualS8Row279.job103.block.lo,3,true,0,0,0⟩,true⟩
private theorem check103_0 : tileCheck ActualS8Row279.row ActualS8Row279.job103 (284420703703703703703704221/1113994074074074074074076000) (248001666666666666666667121/2227988148148148148148152000) t103_0 160=true := by decide +kernel
noncomputable def t103_1 : Tile := ⟨⟨(1127/4),(569/2),(13/25),ActualS8Row279.job103.block.lo,ActualS8Row279.job103.block.hi,(284420703703703703703704221/1113994074074074074074076000),oddAmplitude ActualS8Row279.row ActualS8Row279.job103.block.lo,3,true,0,0,0⟩,true⟩
private theorem check103_1 : tileCheck ActualS8Row279.row ActualS8Row279.job103 (284420703703703703703704221/1113994074074074074074076000) (248001666666666666666667121/2227988148148148148148152000) t103_1 160=true := by decide +kernel
noncomputable def t103_2 : Tile := ⟨⟨(569/2),(1149/4),(13/25),ActualS8Row279.job103.block.lo,ActualS8Row279.job103.block.hi,(284420703703703703703704221/1113994074074074074074076000),oddAmplitude ActualS8Row279.row ActualS8Row279.job103.block.lo,3,true,0,0,0⟩,true⟩
private theorem check103_2 : tileCheck ActualS8Row279.row ActualS8Row279.job103 (284420703703703703703704221/1113994074074074074074076000) (248001666666666666666667121/2227988148148148148148152000) t103_2 160=true := by decide +kernel
noncomputable def t103_3 : Tile := ⟨⟨(1149/4),290,(13/25),ActualS8Row279.job103.block.lo,ActualS8Row279.job103.block.hi,(284420703703703703703704221/1113994074074074074074076000),oddAmplitude ActualS8Row279.row ActualS8Row279.job103.block.lo,3,true,0,0,0⟩,true⟩
private theorem check103_3 : tileCheck ActualS8Row279.row ActualS8Row279.job103 (284420703703703703703704221/1113994074074074074074076000) (248001666666666666666667121/2227988148148148148148152000) t103_3 160=true := by decide +kernel
theorem paid103 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row279.row ActualS8Row279.job103 := by
  apply paid_list pe rosser ActualS8Row279.row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 ActualS8Row279.job103 (284420703703703703703704221/1113994074074074074074076000) (248001666666666666666667121/2227988148148148148148152000) 290 [t103_0, t103_1, t103_2, t103_3] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check103_0
  rcases hs with rfl | hs
  · exact check103_1
  rcases hs with rfl | hs
  · exact check103_2
  subst s
  exact check103_3
#print axioms paid103
noncomputable def t104_0 : Tile := ⟨⟨279,(569/2),(13/25),ActualS8Row279.job104.block.lo,ActualS8Row279.job104.block.hi,(56945486333333333333333437411/240622720000000000000000416000),oddAmplitude ActualS8Row279.row ActualS8Row279.job104.block.lo,3,true,0,0,0⟩,true⟩
private theorem check104_0 : tileCheck ActualS8Row279.row ActualS8Row279.job104 (56945486333333333333333437411/240622720000000000000000416000) (50929918333333333333333427011/481245440000000000000000832000) t104_0 160=true := by decide +kernel
noncomputable def t104_1 : Tile := ⟨⟨(569/2),290,(13/25),ActualS8Row279.job104.block.lo,ActualS8Row279.job104.block.hi,(56945486333333333333333437411/240622720000000000000000416000),oddAmplitude ActualS8Row279.row ActualS8Row279.job104.block.lo,3,true,0,0,0⟩,true⟩
private theorem check104_1 : tileCheck ActualS8Row279.row ActualS8Row279.job104 (56945486333333333333333437411/240622720000000000000000416000) (50929918333333333333333427011/481245440000000000000000832000) t104_1 160=true := by decide +kernel
theorem paid104 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row279.row ActualS8Row279.job104 := by
  apply paid_list pe rosser ActualS8Row279.row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 ActualS8Row279.job104 (56945486333333333333333437411/240622720000000000000000416000) (50929918333333333333333427011/481245440000000000000000832000) 290 [t104_0, t104_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check104_0
  subst s
  exact check104_1
#print axioms paid104
end ClosedCusp.S8Odd279Part12
