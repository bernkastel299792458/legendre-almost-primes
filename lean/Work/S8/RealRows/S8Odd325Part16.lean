import S8.SmoothOriginal
import S8.RealRows.ActualS8Row325
namespace ClosedCusp.S8Odd325Part16
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 S8SmoothMoments
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def t108_0 : Tile := ⟨⟨325,(1307/4),(13/25),ActualS8Row325.job108.block.lo,ActualS8Row325.job108.block.hi,(66849729666666666666666787661/240622720000000000000000416000),oddAmplitude ActualS8Row325.row ActualS8Row325.job108.block.lo,2,true,0,0,0⟩,true⟩
private theorem check108_0 : tileCheck ActualS8Row325.row ActualS8Row325.job108 (66849729666666666666666787661/240622720000000000000000416000) (131/1690) t108_0 160=true := by decide +kernel
noncomputable def t108_1 : Tile := ⟨⟨(1307/4),(657/2),(13/25),ActualS8Row325.job108.block.lo,ActualS8Row325.job108.block.hi,(66849729666666666666666787661/240622720000000000000000416000),oddAmplitude ActualS8Row325.row ActualS8Row325.job108.block.lo,2,true,0,0,0⟩,true⟩
private theorem check108_1 : tileCheck ActualS8Row325.row ActualS8Row325.job108 (66849729666666666666666787661/240622720000000000000000416000) (131/1690) t108_1 160=true := by decide +kernel
noncomputable def t108_2 : Tile := ⟨⟨(657/2),(1321/4),(13/25),ActualS8Row325.job108.block.lo,ActualS8Row325.job108.block.hi,(66849729666666666666666787661/240622720000000000000000416000),oddAmplitude ActualS8Row325.row ActualS8Row325.job108.block.lo,2,true,0,0,0⟩,true⟩
private theorem check108_2 : tileCheck ActualS8Row325.row ActualS8Row325.job108 (66849729666666666666666787661/240622720000000000000000416000) (131/1690) t108_2 160=true := by decide +kernel
noncomputable def t108_3 : Tile := ⟨⟨(1321/4),332,(13/25),ActualS8Row325.job108.block.lo,ActualS8Row325.job108.block.hi,(66849729666666666666666787661/240622720000000000000000416000),oddAmplitude ActualS8Row325.row ActualS8Row325.job108.block.lo,2,true,0,0,0⟩,true⟩
private theorem check108_3 : tileCheck ActualS8Row325.row ActualS8Row325.job108 (66849729666666666666666787661/240622720000000000000000416000) (131/1690) t108_3 160=true := by decide +kernel
noncomputable def t108_4 : Tile := ⟨⟨332,(1335/4),(13/25),ActualS8Row325.job108.block.lo,ActualS8Row325.job108.block.hi,(66849729666666666666666787661/240622720000000000000000416000),oddAmplitude ActualS8Row325.row ActualS8Row325.job108.block.lo,2,true,0,0,0⟩,true⟩
private theorem check108_4 : tileCheck ActualS8Row325.row ActualS8Row325.job108 (66849729666666666666666787661/240622720000000000000000416000) (131/1690) t108_4 160=true := by decide +kernel
noncomputable def t108_5 : Tile := ⟨⟨(1335/4),(671/2),(13/25),ActualS8Row325.job108.block.lo,ActualS8Row325.job108.block.hi,(66849729666666666666666787661/240622720000000000000000416000),oddAmplitude ActualS8Row325.row ActualS8Row325.job108.block.lo,2,true,0,0,0⟩,true⟩
private theorem check108_5 : tileCheck ActualS8Row325.row ActualS8Row325.job108 (66849729666666666666666787661/240622720000000000000000416000) (131/1690) t108_5 160=true := by decide +kernel
noncomputable def t108_6 : Tile := ⟨⟨(671/2),(1349/4),(13/25),ActualS8Row325.job108.block.lo,ActualS8Row325.job108.block.hi,(66849729666666666666666787661/240622720000000000000000416000),oddAmplitude ActualS8Row325.row ActualS8Row325.job108.block.lo,2,true,0,0,0⟩,true⟩
private theorem check108_6 : tileCheck ActualS8Row325.row ActualS8Row325.job108 (66849729666666666666666787661/240622720000000000000000416000) (131/1690) t108_6 160=true := by decide +kernel
noncomputable def t108_7 : Tile := ⟨⟨(1349/4),339,(13/25),ActualS8Row325.job108.block.lo,ActualS8Row325.job108.block.hi,(66849729666666666666666787661/240622720000000000000000416000),oddAmplitude ActualS8Row325.row ActualS8Row325.job108.block.lo,2,true,0,0,0⟩,true⟩
private theorem check108_7 : tileCheck ActualS8Row325.row ActualS8Row325.job108 (66849729666666666666666787661/240622720000000000000000416000) (131/1690) t108_7 160=true := by decide +kernel
theorem paid108 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row325.row ActualS8Row325.job108 := by
  apply paid_list pe rosser ActualS8Row325.row (S8RowBasis.geometry 53).1 (S8RowBasis.geometry 53).2 ActualS8Row325.job108 (66849729666666666666666787661/240622720000000000000000416000) (131/1690) 339 [t108_0, t108_1, t108_2, t108_3, t108_4, t108_5, t108_6, t108_7] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check108_0
  rcases hs with rfl | hs
  · exact check108_1
  rcases hs with rfl | hs
  · exact check108_2
  rcases hs with rfl | hs
  · exact check108_3
  rcases hs with rfl | hs
  · exact check108_4
  rcases hs with rfl | hs
  · exact check108_5
  rcases hs with rfl | hs
  · exact check108_6
  subst s
  exact check108_7
#print axioms paid108
noncomputable def t109_0 : Tile := ⟨⟨325,(657/2),(13/25),ActualS8Row325.job109.block.lo,ActualS8Row325.job109.block.hi,(297274481481481481481482021/1113994074074074074074076000),oddAmplitude ActualS8Row325.row ActualS8Row325.job109.block.lo,3,true,0,0,0⟩,true⟩
private theorem check109_0 : tileCheck ActualS8Row325.row ActualS8Row325.job109 (297274481481481481481482021/1113994074074074074074076000) (131/1690) t109_0 160=true := by decide +kernel
noncomputable def t109_1 : Tile := ⟨⟨(657/2),332,(13/25),ActualS8Row325.job109.block.lo,ActualS8Row325.job109.block.hi,(297274481481481481481482021/1113994074074074074074076000),oddAmplitude ActualS8Row325.row ActualS8Row325.job109.block.lo,3,true,0,0,0⟩,true⟩
private theorem check109_1 : tileCheck ActualS8Row325.row ActualS8Row325.job109 (297274481481481481481482021/1113994074074074074074076000) (131/1690) t109_1 160=true := by decide +kernel
noncomputable def t109_2 : Tile := ⟨⟨332,(671/2),(13/25),ActualS8Row325.job109.block.lo,ActualS8Row325.job109.block.hi,(297274481481481481481482021/1113994074074074074074076000),oddAmplitude ActualS8Row325.row ActualS8Row325.job109.block.lo,3,true,0,0,0⟩,true⟩
private theorem check109_2 : tileCheck ActualS8Row325.row ActualS8Row325.job109 (297274481481481481481482021/1113994074074074074074076000) (131/1690) t109_2 160=true := by decide +kernel
noncomputable def t109_3 : Tile := ⟨⟨(671/2),339,(13/25),ActualS8Row325.job109.block.lo,ActualS8Row325.job109.block.hi,(297274481481481481481482021/1113994074074074074074076000),oddAmplitude ActualS8Row325.row ActualS8Row325.job109.block.lo,3,true,0,0,0⟩,true⟩
private theorem check109_3 : tileCheck ActualS8Row325.row ActualS8Row325.job109 (297274481481481481481482021/1113994074074074074074076000) (131/1690) t109_3 160=true := by decide +kernel
theorem paid109 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row325.row ActualS8Row325.job109 := by
  apply paid_list pe rosser ActualS8Row325.row (S8RowBasis.geometry 53).1 (S8RowBasis.geometry 53).2 ActualS8Row325.job109 (297274481481481481481482021/1113994074074074074074076000) (131/1690) 339 [t109_0, t109_1, t109_2, t109_3] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check109_0
  rcases hs with rfl | hs
  · exact check109_1
  rcases hs with rfl | hs
  · exact check109_2
  subst s
  exact check109_3
#print axioms paid109
noncomputable def t110_0 : Tile := ⟨⟨325,332,(13/25),ActualS8Row325.job110.block.lo,ActualS8Row325.job110.block.hi,(59721902333333333333333442211/240622720000000000000000416000),oddAmplitude ActualS8Row325.row ActualS8Row325.job110.block.lo,3,true,0,0,0⟩,true⟩
private theorem check110_0 : tileCheck ActualS8Row325.row ActualS8Row325.job110 (59721902333333333333333442211/240622720000000000000000416000) (131/1690) t110_0 160=true := by decide +kernel
noncomputable def t110_1 : Tile := ⟨⟨332,339,(13/25),ActualS8Row325.job110.block.lo,ActualS8Row325.job110.block.hi,(59721902333333333333333442211/240622720000000000000000416000),oddAmplitude ActualS8Row325.row ActualS8Row325.job110.block.lo,3,true,0,0,0⟩,true⟩
private theorem check110_1 : tileCheck ActualS8Row325.row ActualS8Row325.job110 (59721902333333333333333442211/240622720000000000000000416000) (131/1690) t110_1 160=true := by decide +kernel
theorem paid110 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row325.row ActualS8Row325.job110 := by
  apply paid_list pe rosser ActualS8Row325.row (S8RowBasis.geometry 53).1 (S8RowBasis.geometry 53).2 ActualS8Row325.job110 (59721902333333333333333442211/240622720000000000000000416000) (131/1690) 339 [t110_0, t110_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check110_0
  subst s
  exact check110_1
#print axioms paid110
noncomputable def t111_0 : Tile := ⟨⟨325,332,(13/25),ActualS8Row325.job111.block.lo,ActualS8Row325.job111.block.hi,(27384890333333333333333383543/120311360000000000000000208000),oddAmplitude ActualS8Row325.row ActualS8Row325.job111.block.lo,3,true,0,0,0⟩,true⟩
private theorem check111_0 : tileCheck ActualS8Row325.row ActualS8Row325.job111 (27384890333333333333333383543/120311360000000000000000208000) (24145738333333333333333377943/240622720000000000000000416000) t111_0 160=true := by decide +kernel
noncomputable def t111_1 : Tile := ⟨⟨332,339,(13/25),ActualS8Row325.job111.block.lo,ActualS8Row325.job111.block.hi,(27384890333333333333333383543/120311360000000000000000208000),oddAmplitude ActualS8Row325.row ActualS8Row325.job111.block.lo,3,true,0,0,0⟩,true⟩
private theorem check111_1 : tileCheck ActualS8Row325.row ActualS8Row325.job111 (27384890333333333333333383543/120311360000000000000000208000) (24145738333333333333333377943/240622720000000000000000416000) t111_1 160=true := by decide +kernel
theorem paid111 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row325.row ActualS8Row325.job111 := by
  apply paid_list pe rosser ActualS8Row325.row (S8RowBasis.geometry 53).1 (S8RowBasis.geometry 53).2 ActualS8Row325.job111 (27384890333333333333333383543/120311360000000000000000208000) (24145738333333333333333377943/240622720000000000000000416000) 339 [t111_0, t111_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check111_0
  subst s
  exact check111_1
#print axioms paid111
end ClosedCusp.S8Odd325Part16
