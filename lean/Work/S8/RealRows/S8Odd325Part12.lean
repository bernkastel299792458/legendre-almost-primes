import S8.SmoothOriginal
import S8.RealRows.ActualS8Row325
namespace ClosedCusp.S8Odd325Part12
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 S8SmoothMoments
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def t12_0 : Tile := ⟨⟨325,332,(13/25),ActualS8Row325.job12.block.lo,ActualS8Row325.job12.block.hi,(762557757666666666666667985969/962490880000000000000001664000),oddAmplitude ActualS8Row325.row ActualS8Row325.job12.block.lo,1,false,0,0,0⟩,false⟩
private theorem check12_0 : tileCheck ActualS8Row325.row ActualS8Row325.job12 (762557757666666666666667985969/962490880000000000000001664000) (102349228333333333333333509853/481245440000000000000000832000) t12_0 160=true := by decide +kernel
noncomputable def t12_1 : Tile := ⟨⟨332,339,(13/25),ActualS8Row325.job12.block.lo,ActualS8Row325.job12.block.hi,(762557757666666666666667985969/962490880000000000000001664000),oddAmplitude ActualS8Row325.row ActualS8Row325.job12.block.lo,1,false,0,0,0⟩,false⟩
private theorem check12_1 : tileCheck ActualS8Row325.row ActualS8Row325.job12 (762557757666666666666667985969/962490880000000000000001664000) (102349228333333333333333509853/481245440000000000000000832000) t12_1 160=true := by decide +kernel
theorem paid12 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row325.row ActualS8Row325.job12 := by
  apply paid_list pe rosser ActualS8Row325.row (S8RowBasis.geometry 53).1 (S8RowBasis.geometry 53).2 ActualS8Row325.job12 (762557757666666666666667985969/962490880000000000000001664000) (102349228333333333333333509853/481245440000000000000000832000) 339 [t12_0, t12_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check12_0
  subst s
  exact check12_1
#print axioms paid12
noncomputable def t13_0 : Tile := ⟨⟨325,332,(13/25),ActualS8Row325.job13.block.lo,ActualS8Row325.job13.block.hi,(63480855000000000000000109837/80207573333333333333333472000),oddAmplitude ActualS8Row325.row ActualS8Row325.job13.block.lo,1,false,0,0,0⟩,false⟩
private theorem check13_0 : tileCheck ActualS8Row325.row ActualS8Row325.job13 (63480855000000000000000109837/80207573333333333333333472000) (207336898333333333333333690831/962490880000000000000001664000) t13_0 160=true := by decide +kernel
noncomputable def t13_1 : Tile := ⟨⟨332,339,(13/25),ActualS8Row325.job13.block.lo,ActualS8Row325.job13.block.hi,(63480855000000000000000109837/80207573333333333333333472000),oddAmplitude ActualS8Row325.row ActualS8Row325.job13.block.lo,1,false,0,0,0⟩,false⟩
private theorem check13_1 : tileCheck ActualS8Row325.row ActualS8Row325.job13 (63480855000000000000000109837/80207573333333333333333472000) (207336898333333333333333690831/962490880000000000000001664000) t13_1 160=true := by decide +kernel
theorem paid13 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row325.row ActualS8Row325.job13 := by
  apply paid_list pe rosser ActualS8Row325.row (S8RowBasis.geometry 53).1 (S8RowBasis.geometry 53).2 ActualS8Row325.job13 (63480855000000000000000109837/80207573333333333333333472000) (207336898333333333333333690831/962490880000000000000001664000) 339 [t13_0, t13_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check13_0
  subst s
  exact check13_1
#print axioms paid13
noncomputable def t14_0 : Tile := ⟨⟨325,332,(13/25),ActualS8Row325.job14.block.lo,ActualS8Row325.job14.block.hi,(762833706333333333333334653319/962490880000000000000001664000),oddAmplitude ActualS8Row325.row ActualS8Row325.job14.block.lo,1,false,0,0,0⟩,false⟩
private theorem check14_0 : tileCheck ActualS8Row325.row ActualS8Row325.job14 (762833706333333333333334653319/962490880000000000000001664000) (17497945000000000000000030163/80207573333333333333333472000) t14_0 160=true := by decide +kernel
noncomputable def t14_1 : Tile := ⟨⟨332,339,(13/25),ActualS8Row325.job14.block.lo,ActualS8Row325.job14.block.hi,(762833706333333333333334653319/962490880000000000000001664000),oddAmplitude ActualS8Row325.row ActualS8Row325.job14.block.lo,1,false,0,0,0⟩,false⟩
private theorem check14_1 : tileCheck ActualS8Row325.row ActualS8Row325.job14 (762833706333333333333334653319/962490880000000000000001664000) (17497945000000000000000030163/80207573333333333333333472000) t14_1 160=true := by decide +kernel
theorem paid14 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row325.row ActualS8Row325.job14 := by
  apply paid_list pe rosser ActualS8Row325.row (S8RowBasis.geometry 53).1 (S8RowBasis.geometry 53).2 ActualS8Row325.job14 (762833706333333333333334653319/962490880000000000000001664000) (17497945000000000000000030163/80207573333333333333333472000) 339 [t14_0, t14_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check14_0
  subst s
  exact check14_1
#print axioms paid14
noncomputable def t107_0 : Tile := ⟨⟨325,(1307/4),(13/25),ActualS8Row325.job107.block.lo,ActualS8Row325.job107.block.hi,(45445967000000000000000082149/160415146666666666666666944000),oddAmplitude ActualS8Row325.row ActualS8Row325.job107.block.lo,3,true,0,0,0⟩,true⟩
private theorem check107_0 : tileCheck ActualS8Row325.row ActualS8Row325.job107 (45445967000000000000000082149/160415146666666666666666944000) (131/1690) t107_0 160=true := by decide +kernel
noncomputable def t107_1 : Tile := ⟨⟨(1307/4),(657/2),(13/25),ActualS8Row325.job107.block.lo,ActualS8Row325.job107.block.hi,(45445967000000000000000082149/160415146666666666666666944000),oddAmplitude ActualS8Row325.row ActualS8Row325.job107.block.lo,3,true,0,0,0⟩,true⟩
private theorem check107_1 : tileCheck ActualS8Row325.row ActualS8Row325.job107 (45445967000000000000000082149/160415146666666666666666944000) (131/1690) t107_1 160=true := by decide +kernel
noncomputable def t107_2 : Tile := ⟨⟨(657/2),(1321/4),(13/25),ActualS8Row325.job107.block.lo,ActualS8Row325.job107.block.hi,(45445967000000000000000082149/160415146666666666666666944000),oddAmplitude ActualS8Row325.row ActualS8Row325.job107.block.lo,3,true,0,0,0⟩,true⟩
private theorem check107_2 : tileCheck ActualS8Row325.row ActualS8Row325.job107 (45445967000000000000000082149/160415146666666666666666944000) (131/1690) t107_2 160=true := by decide +kernel
noncomputable def t107_3 : Tile := ⟨⟨(1321/4),332,(13/25),ActualS8Row325.job107.block.lo,ActualS8Row325.job107.block.hi,(45445967000000000000000082149/160415146666666666666666944000),oddAmplitude ActualS8Row325.row ActualS8Row325.job107.block.lo,3,true,0,0,0⟩,true⟩
private theorem check107_3 : tileCheck ActualS8Row325.row ActualS8Row325.job107 (45445967000000000000000082149/160415146666666666666666944000) (131/1690) t107_3 160=true := by decide +kernel
noncomputable def t107_4 : Tile := ⟨⟨332,(1335/4),(13/25),ActualS8Row325.job107.block.lo,ActualS8Row325.job107.block.hi,(45445967000000000000000082149/160415146666666666666666944000),oddAmplitude ActualS8Row325.row ActualS8Row325.job107.block.lo,3,true,0,0,0⟩,true⟩
private theorem check107_4 : tileCheck ActualS8Row325.row ActualS8Row325.job107 (45445967000000000000000082149/160415146666666666666666944000) (131/1690) t107_4 160=true := by decide +kernel
noncomputable def t107_5 : Tile := ⟨⟨(1335/4),(671/2),(13/25),ActualS8Row325.job107.block.lo,ActualS8Row325.job107.block.hi,(45445967000000000000000082149/160415146666666666666666944000),oddAmplitude ActualS8Row325.row ActualS8Row325.job107.block.lo,3,true,0,0,0⟩,true⟩
private theorem check107_5 : tileCheck ActualS8Row325.row ActualS8Row325.job107 (45445967000000000000000082149/160415146666666666666666944000) (131/1690) t107_5 160=true := by decide +kernel
noncomputable def t107_6 : Tile := ⟨⟨(671/2),(1349/4),(13/25),ActualS8Row325.job107.block.lo,ActualS8Row325.job107.block.hi,(45445967000000000000000082149/160415146666666666666666944000),oddAmplitude ActualS8Row325.row ActualS8Row325.job107.block.lo,3,true,0,0,0⟩,true⟩
private theorem check107_6 : tileCheck ActualS8Row325.row ActualS8Row325.job107 (45445967000000000000000082149/160415146666666666666666944000) (131/1690) t107_6 160=true := by decide +kernel
noncomputable def t107_7 : Tile := ⟨⟨(1349/4),339,(13/25),ActualS8Row325.job107.block.lo,ActualS8Row325.job107.block.hi,(45445967000000000000000082149/160415146666666666666666944000),oddAmplitude ActualS8Row325.row ActualS8Row325.job107.block.lo,3,true,0,0,0⟩,true⟩
private theorem check107_7 : tileCheck ActualS8Row325.row ActualS8Row325.job107 (45445967000000000000000082149/160415146666666666666666944000) (131/1690) t107_7 160=true := by decide +kernel
theorem paid107 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row325.row ActualS8Row325.job107 := by
  apply paid_list pe rosser ActualS8Row325.row (S8RowBasis.geometry 53).1 (S8RowBasis.geometry 53).2 ActualS8Row325.job107 (45445967000000000000000082149/160415146666666666666666944000) (131/1690) 339 [t107_0, t107_1, t107_2, t107_3, t107_4, t107_5, t107_6, t107_7] 160 rfl (by decide +kernel)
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
end ClosedCusp.S8Odd325Part12
