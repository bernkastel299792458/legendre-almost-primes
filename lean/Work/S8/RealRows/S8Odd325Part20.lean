import S8.SmoothOriginal
import S8.RealRows.ActualS8Row325
namespace ClosedCusp.S8Odd325Part20
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 S8SmoothMoments
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def t112_0 : Tile := ⟨⟨325,332,(13/25),ActualS8Row325.job112.block.lo,ActualS8Row325.job112.block.hi,(16760131666666666666666697587/80207573333333333333333472000),oddAmplitude ActualS8Row325.row ActualS8Row325.job112.block.lo,3,true,0,0,0⟩,true⟩
private theorem check112_0 : tileCheck ActualS8Row325.row ActualS8Row325.job112 (16760131666666666666666697587/80207573333333333333333472000) (15217678333333333333333361587/160415146666666666666666944000) t112_0 160=true := by decide +kernel
noncomputable def t112_1 : Tile := ⟨⟨332,339,(13/25),ActualS8Row325.job112.block.lo,ActualS8Row325.job112.block.hi,(16760131666666666666666697587/80207573333333333333333472000),oddAmplitude ActualS8Row325.row ActualS8Row325.job112.block.lo,3,true,0,0,0⟩,true⟩
private theorem check112_1 : tileCheck ActualS8Row325.row ActualS8Row325.job112 (16760131666666666666666697587/80207573333333333333333472000) (15217678333333333333333361587/160415146666666666666666944000) t112_1 160=true := by decide +kernel
theorem paid112 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row325.row ActualS8Row325.job112 := by
  apply paid_list pe rosser ActualS8Row325.row (S8RowBasis.geometry 53).1 (S8RowBasis.geometry 53).2 ActualS8Row325.job112 (16760131666666666666666697587/80207573333333333333333472000) (15217678333333333333333361587/160415146666666666666666944000) 339 [t112_0, t112_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check112_0
  subst s
  exact check112_1
#print axioms paid112
noncomputable def t113_0 : Tile := ⟨⟨325,332,(13/25),ActualS8Row325.job113.block.lo,ActualS8Row325.job113.block.hi,(11794804333333333333333355209/60155680000000000000000104000),oddAmplitude ActualS8Row325.row ActualS8Row325.job113.block.lo,3,true,0,0,0⟩,true⟩
private theorem check113_0 : tileCheck ActualS8Row325.row ActualS8Row325.job113 (11794804333333333333333355209/60155680000000000000000104000) (10753648333333333333333353409/120311360000000000000000208000) t113_0 160=true := by decide +kernel
noncomputable def t113_1 : Tile := ⟨⟨332,339,(13/25),ActualS8Row325.job113.block.lo,ActualS8Row325.job113.block.hi,(11794804333333333333333355209/60155680000000000000000104000),oddAmplitude ActualS8Row325.row ActualS8Row325.job113.block.lo,3,true,0,0,0⟩,true⟩
private theorem check113_1 : tileCheck ActualS8Row325.row ActualS8Row325.job113 (11794804333333333333333355209/60155680000000000000000104000) (10753648333333333333333353409/120311360000000000000000208000) t113_1 160=true := by decide +kernel
theorem paid113 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row325.row ActualS8Row325.job113 := by
  apply paid_list pe rosser ActualS8Row325.row (S8RowBasis.geometry 53).1 (S8RowBasis.geometry 53).2 ActualS8Row325.job113 (11794804333333333333333355209/60155680000000000000000104000) (10753648333333333333333353409/120311360000000000000000208000) 339 [t113_0, t113_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check113_0
  subst s
  exact check113_1
#print axioms paid113
noncomputable def t114_0 : Tile := ⟨⟨325,332,(13/25),ActualS8Row325.job114.block.lo,ActualS8Row325.job114.block.hi,(6520986333333333333333345631/40103786666666666666666736000),oddAmplitude ActualS8Row325.row ActualS8Row325.job114.block.lo,6,true,0,0,0⟩,true⟩
private theorem check114_0 : tileCheck ActualS8Row325.row ActualS8Row325.job114 (6520986333333333333333345631/40103786666666666666666736000) (131/1690) t114_0 160=true := by decide +kernel
noncomputable def t114_1 : Tile := ⟨⟨332,339,(13/25),ActualS8Row325.job114.block.lo,ActualS8Row325.job114.block.hi,(6520986333333333333333345631/40103786666666666666666736000),oddAmplitude ActualS8Row325.row ActualS8Row325.job114.block.lo,6,true,0,0,0⟩,true⟩
private theorem check114_1 : tileCheck ActualS8Row325.row ActualS8Row325.job114 (6520986333333333333333345631/40103786666666666666666736000) (131/1690) t114_1 160=true := by decide +kernel
theorem paid114 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row325.row ActualS8Row325.job114 := by
  apply paid_list pe rosser ActualS8Row325.row (S8RowBasis.geometry 53).1 (S8RowBasis.geometry 53).2 ActualS8Row325.job114 (6520986333333333333333345631/40103786666666666666666736000) (131/1690) 339 [t114_0, t114_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check114_0
  subst s
  exact check114_1
#print axioms paid114
end ClosedCusp.S8Odd325Part20
