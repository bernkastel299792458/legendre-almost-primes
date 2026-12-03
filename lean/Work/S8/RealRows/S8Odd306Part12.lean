import S8.SmoothOriginal
import S8.RealRows.ActualS8Row306
namespace ClosedCusp.S8Odd306Part12
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 S8SmoothMoments
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def t12_0 : Tile := ⟨⟨306,(631/2),(13/25),ActualS8Row306.job12.block.lo,ActualS8Row306.job12.block.hi,(63480855000000000000000109837/80207573333333333333333472000),oddAmplitude ActualS8Row306.row ActualS8Row306.job12.block.lo,1,false,0,0,0⟩,false⟩
private theorem check12_0 : tileCheck ActualS8Row306.row ActualS8Row306.job12 (63480855000000000000000109837/80207573333333333333333472000) (207336898333333333333333690831/962490880000000000000001664000) t12_0 160=true := by decide +kernel
noncomputable def t12_1 : Tile := ⟨⟨(631/2),325,(13/25),ActualS8Row306.job12.block.lo,ActualS8Row306.job12.block.hi,(63480855000000000000000109837/80207573333333333333333472000),oddAmplitude ActualS8Row306.row ActualS8Row306.job12.block.lo,1,false,0,0,0⟩,false⟩
private theorem check12_1 : tileCheck ActualS8Row306.row ActualS8Row306.job12 (63480855000000000000000109837/80207573333333333333333472000) (207336898333333333333333690831/962490880000000000000001664000) t12_1 160=true := by decide +kernel
theorem paid12 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row306.row ActualS8Row306.job12 := by
  apply paid_list pe rosser ActualS8Row306.row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 ActualS8Row306.job12 (63480855000000000000000109837/80207573333333333333333472000) (207336898333333333333333690831/962490880000000000000001664000) 325 [t12_0, t12_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check12_0
  subst s
  exact check12_1
#print axioms paid12
noncomputable def t106_0 : Tile := ⟨⟨306,(2467/8),(13/25),ActualS8Row306.job106.block.lo,ActualS8Row306.job106.block.hi,(33818613666666666666666727793/120311360000000000000000208000),oddAmplitude ActualS8Row306.row ActualS8Row306.job106.block.lo,2,true,0,0,0⟩,true⟩
private theorem check106_0 : tileCheck ActualS8Row306.row ActualS8Row306.job106 (33818613666666666666666727793/120311360000000000000000208000) (655/7956) t106_0 160=true := by decide +kernel
noncomputable def t106_1 : Tile := ⟨⟨(2467/8),(1243/4),(13/25),ActualS8Row306.job106.block.lo,ActualS8Row306.job106.block.hi,(33818613666666666666666727793/120311360000000000000000208000),oddAmplitude ActualS8Row306.row ActualS8Row306.job106.block.lo,2,true,0,0,0⟩,true⟩
private theorem check106_1 : tileCheck ActualS8Row306.row ActualS8Row306.job106 (33818613666666666666666727793/120311360000000000000000208000) (655/7956) t106_1 160=true := by decide +kernel
noncomputable def t106_2 : Tile := ⟨⟨(1243/4),(2505/8),(13/25),ActualS8Row306.job106.block.lo,ActualS8Row306.job106.block.hi,(33818613666666666666666727793/120311360000000000000000208000),oddAmplitude ActualS8Row306.row ActualS8Row306.job106.block.lo,2,true,0,0,0⟩,true⟩
private theorem check106_2 : tileCheck ActualS8Row306.row ActualS8Row306.job106 (33818613666666666666666727793/120311360000000000000000208000) (655/7956) t106_2 160=true := by decide +kernel
noncomputable def t106_3 : Tile := ⟨⟨(2505/8),(631/2),(13/25),ActualS8Row306.job106.block.lo,ActualS8Row306.job106.block.hi,(33818613666666666666666727793/120311360000000000000000208000),oddAmplitude ActualS8Row306.row ActualS8Row306.job106.block.lo,2,true,0,0,0⟩,true⟩
private theorem check106_3 : tileCheck ActualS8Row306.row ActualS8Row306.job106 (33818613666666666666666727793/120311360000000000000000208000) (655/7956) t106_3 160=true := by decide +kernel
noncomputable def t106_4 : Tile := ⟨⟨(631/2),(2543/8),(13/25),ActualS8Row306.job106.block.lo,ActualS8Row306.job106.block.hi,(33818613666666666666666727793/120311360000000000000000208000),oddAmplitude ActualS8Row306.row ActualS8Row306.job106.block.lo,2,true,0,0,0⟩,true⟩
private theorem check106_4 : tileCheck ActualS8Row306.row ActualS8Row306.job106 (33818613666666666666666727793/120311360000000000000000208000) (655/7956) t106_4 160=true := by decide +kernel
noncomputable def t106_5 : Tile := ⟨⟨(2543/8),(1281/4),(13/25),ActualS8Row306.job106.block.lo,ActualS8Row306.job106.block.hi,(33818613666666666666666727793/120311360000000000000000208000),oddAmplitude ActualS8Row306.row ActualS8Row306.job106.block.lo,2,true,0,0,0⟩,true⟩
private theorem check106_5 : tileCheck ActualS8Row306.row ActualS8Row306.job106 (33818613666666666666666727793/120311360000000000000000208000) (655/7956) t106_5 160=true := by decide +kernel
noncomputable def t106_6 : Tile := ⟨⟨(1281/4),(2581/8),(13/25),ActualS8Row306.job106.block.lo,ActualS8Row306.job106.block.hi,(33818613666666666666666727793/120311360000000000000000208000),oddAmplitude ActualS8Row306.row ActualS8Row306.job106.block.lo,2,true,0,0,0⟩,true⟩
private theorem check106_6 : tileCheck ActualS8Row306.row ActualS8Row306.job106 (33818613666666666666666727793/120311360000000000000000208000) (655/7956) t106_6 160=true := by decide +kernel
noncomputable def t106_7 : Tile := ⟨⟨(2581/8),325,(13/25),ActualS8Row306.job106.block.lo,ActualS8Row306.job106.block.hi,(33818613666666666666666727793/120311360000000000000000208000),oddAmplitude ActualS8Row306.row ActualS8Row306.job106.block.lo,2,true,0,0,0⟩,true⟩
private theorem check106_7 : tileCheck ActualS8Row306.row ActualS8Row306.job106 (33818613666666666666666727793/120311360000000000000000208000) (655/7956) t106_7 160=true := by decide +kernel
theorem paid106 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row306.row ActualS8Row306.job106 := by
  apply paid_list pe rosser ActualS8Row306.row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 ActualS8Row306.job106 (33818613666666666666666727793/120311360000000000000000208000) (655/7956) 325 [t106_0, t106_1, t106_2, t106_3, t106_4, t106_5, t106_6, t106_7] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check106_0
  rcases hs with rfl | hs
  · exact check106_1
  rcases hs with rfl | hs
  · exact check106_2
  rcases hs with rfl | hs
  · exact check106_3
  rcases hs with rfl | hs
  · exact check106_4
  rcases hs with rfl | hs
  · exact check106_5
  rcases hs with rfl | hs
  · exact check106_6
  subst s
  exact check106_7
#print axioms paid106
noncomputable def t107_0 : Tile := ⟨⟨306,(2467/8),(13/25),ActualS8Row306.job107.block.lo,ActualS8Row306.job107.block.hi,(66849729666666666666666787661/240622720000000000000000416000),oddAmplitude ActualS8Row306.row ActualS8Row306.job107.block.lo,3,true,0,0,0⟩,true⟩
private theorem check107_0 : tileCheck ActualS8Row306.row ActualS8Row306.job107 (66849729666666666666666787661/240622720000000000000000416000) (655/7956) t107_0 160=true := by decide +kernel
noncomputable def t107_1 : Tile := ⟨⟨(2467/8),(1243/4),(13/25),ActualS8Row306.job107.block.lo,ActualS8Row306.job107.block.hi,(66849729666666666666666787661/240622720000000000000000416000),oddAmplitude ActualS8Row306.row ActualS8Row306.job107.block.lo,3,true,0,0,0⟩,true⟩
private theorem check107_1 : tileCheck ActualS8Row306.row ActualS8Row306.job107 (66849729666666666666666787661/240622720000000000000000416000) (655/7956) t107_1 160=true := by decide +kernel
noncomputable def t107_2 : Tile := ⟨⟨(1243/4),(2505/8),(13/25),ActualS8Row306.job107.block.lo,ActualS8Row306.job107.block.hi,(66849729666666666666666787661/240622720000000000000000416000),oddAmplitude ActualS8Row306.row ActualS8Row306.job107.block.lo,3,true,0,0,0⟩,true⟩
private theorem check107_2 : tileCheck ActualS8Row306.row ActualS8Row306.job107 (66849729666666666666666787661/240622720000000000000000416000) (655/7956) t107_2 160=true := by decide +kernel
noncomputable def t107_3 : Tile := ⟨⟨(2505/8),(631/2),(13/25),ActualS8Row306.job107.block.lo,ActualS8Row306.job107.block.hi,(66849729666666666666666787661/240622720000000000000000416000),oddAmplitude ActualS8Row306.row ActualS8Row306.job107.block.lo,3,true,0,0,0⟩,true⟩
private theorem check107_3 : tileCheck ActualS8Row306.row ActualS8Row306.job107 (66849729666666666666666787661/240622720000000000000000416000) (655/7956) t107_3 160=true := by decide +kernel
noncomputable def t107_4 : Tile := ⟨⟨(631/2),(2543/8),(13/25),ActualS8Row306.job107.block.lo,ActualS8Row306.job107.block.hi,(66849729666666666666666787661/240622720000000000000000416000),oddAmplitude ActualS8Row306.row ActualS8Row306.job107.block.lo,3,true,0,0,0⟩,true⟩
private theorem check107_4 : tileCheck ActualS8Row306.row ActualS8Row306.job107 (66849729666666666666666787661/240622720000000000000000416000) (655/7956) t107_4 160=true := by decide +kernel
noncomputable def t107_5 : Tile := ⟨⟨(2543/8),(1281/4),(13/25),ActualS8Row306.job107.block.lo,ActualS8Row306.job107.block.hi,(66849729666666666666666787661/240622720000000000000000416000),oddAmplitude ActualS8Row306.row ActualS8Row306.job107.block.lo,3,true,0,0,0⟩,true⟩
private theorem check107_5 : tileCheck ActualS8Row306.row ActualS8Row306.job107 (66849729666666666666666787661/240622720000000000000000416000) (655/7956) t107_5 160=true := by decide +kernel
noncomputable def t107_6 : Tile := ⟨⟨(1281/4),(2581/8),(13/25),ActualS8Row306.job107.block.lo,ActualS8Row306.job107.block.hi,(66849729666666666666666787661/240622720000000000000000416000),oddAmplitude ActualS8Row306.row ActualS8Row306.job107.block.lo,3,true,0,0,0⟩,true⟩
private theorem check107_6 : tileCheck ActualS8Row306.row ActualS8Row306.job107 (66849729666666666666666787661/240622720000000000000000416000) (655/7956) t107_6 160=true := by decide +kernel
noncomputable def t107_7 : Tile := ⟨⟨(2581/8),325,(13/25),ActualS8Row306.job107.block.lo,ActualS8Row306.job107.block.hi,(66849729666666666666666787661/240622720000000000000000416000),oddAmplitude ActualS8Row306.row ActualS8Row306.job107.block.lo,3,true,0,0,0⟩,true⟩
private theorem check107_7 : tileCheck ActualS8Row306.row ActualS8Row306.job107 (66849729666666666666666787661/240622720000000000000000416000) (655/7956) t107_7 160=true := by decide +kernel
theorem paid107 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row306.row ActualS8Row306.job107 := by
  apply paid_list pe rosser ActualS8Row306.row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 ActualS8Row306.job107 (66849729666666666666666787661/240622720000000000000000416000) (655/7956) 325 [t107_0, t107_1, t107_2, t107_3, t107_4, t107_5, t107_6, t107_7] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check107_0
  rcases hs with rfl | hs
  · exact check107_1
  rcases hs with rfl | hs
  · exact check107_2
  rcases hs with rfl | hs
  · exact check107_3
  rcases hs with rfl | hs
  · exact check107_4
  rcases hs with rfl | hs
  · exact check107_5
  rcases hs with rfl | hs
  · exact check107_6
  subst s
  exact check107_7
#print axioms paid107
noncomputable def t108_0 : Tile := ⟨⟨306,(631/2),(13/25),ActualS8Row306.job108.block.lo,ActualS8Row306.job108.block.hi,(297274481481481481481482021/1113994074074074074074076000),oddAmplitude ActualS8Row306.row ActualS8Row306.job108.block.lo,3,true,0,0,0⟩,true⟩
private theorem check108_0 : tileCheck ActualS8Row306.row ActualS8Row306.job108 (297274481481481481481482021/1113994074074074074074076000) (655/7956) t108_0 160=true := by decide +kernel
noncomputable def t108_1 : Tile := ⟨⟨(631/2),325,(13/25),ActualS8Row306.job108.block.lo,ActualS8Row306.job108.block.hi,(297274481481481481481482021/1113994074074074074074076000),oddAmplitude ActualS8Row306.row ActualS8Row306.job108.block.lo,3,true,0,0,0⟩,true⟩
private theorem check108_1 : tileCheck ActualS8Row306.row ActualS8Row306.job108 (297274481481481481481482021/1113994074074074074074076000) (655/7956) t108_1 160=true := by decide +kernel
theorem paid108 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row306.row ActualS8Row306.job108 := by
  apply paid_list pe rosser ActualS8Row306.row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 ActualS8Row306.job108 (297274481481481481481482021/1113994074074074074074076000) (655/7956) 325 [t108_0, t108_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check108_0
  subst s
  exact check108_1
#print axioms paid108
end ClosedCusp.S8Odd306Part12
