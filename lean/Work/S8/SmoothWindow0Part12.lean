import S8.SmoothOriginal
namespace ClosedCusp.SmoothWindow0Part12
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 S8SmoothMoments
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def t12_0 : Tile := ⟨⟨339,(711/2),13/25,Q4.job00_12.block.lo,Q4.job00_12.block.hi,(762557757666666666666667985969/962490880000000000000001664000),oddAmplitude (Q4.k1Row 0) Q4.job00_12.block.lo,1,false,0,0,0⟩,false⟩
private theorem check12_0 : tileCheck (Q4.k1Row 0) Q4.job00_12 (762557757666666666666667985969/962490880000000000000001664000) (102349228333333333333333509853/481245440000000000000000832000) t12_0 160=true := by decide +kernel
def t12_1 : Tile := ⟨⟨(711/2),372,13/25,Q4.job00_12.block.lo,Q4.job00_12.block.hi,(762557757666666666666667985969/962490880000000000000001664000),oddAmplitude (Q4.k1Row 0) Q4.job00_12.block.lo,1,false,0,0,0⟩,false⟩
private theorem check12_1 : tileCheck (Q4.k1Row 0) Q4.job00_12 (762557757666666666666667985969/962490880000000000000001664000) (102349228333333333333333509853/481245440000000000000000832000) t12_1 160=true := by decide +kernel
theorem paid12 (pe : LegendreInputs.PrimeEstimates) : OscillationJob (Q4.k1Row 0) Q4.job00_12 := by
  apply SmoothOriginal.frozen pe 0 (by decide) Q4.job00_12 (762557757666666666666667985969/962490880000000000000001664000) (102349228333333333333333509853/481245440000000000000000832000) 372 [t12_0, t12_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check12_0
  subst s
  exact check12_1
#print axioms paid12
def t13_0 : Tile := ⟨⟨339,(711/2),13/25,Q4.job00_13.block.lo,Q4.job00_13.block.hi,(63480855000000000000000109837/80207573333333333333333472000),oddAmplitude (Q4.k1Row 0) Q4.job00_13.block.lo,1,false,0,0,0⟩,false⟩
private theorem check13_0 : tileCheck (Q4.k1Row 0) Q4.job00_13 (63480855000000000000000109837/80207573333333333333333472000) (207336898333333333333333690831/962490880000000000000001664000) t13_0 160=true := by decide +kernel
def t13_1 : Tile := ⟨⟨(711/2),372,13/25,Q4.job00_13.block.lo,Q4.job00_13.block.hi,(63480855000000000000000109837/80207573333333333333333472000),oddAmplitude (Q4.k1Row 0) Q4.job00_13.block.lo,1,false,0,0,0⟩,false⟩
private theorem check13_1 : tileCheck (Q4.k1Row 0) Q4.job00_13 (63480855000000000000000109837/80207573333333333333333472000) (207336898333333333333333690831/962490880000000000000001664000) t13_1 160=true := by decide +kernel
theorem paid13 (pe : LegendreInputs.PrimeEstimates) : OscillationJob (Q4.k1Row 0) Q4.job00_13 := by
  apply SmoothOriginal.frozen pe 0 (by decide) Q4.job00_13 (63480855000000000000000109837/80207573333333333333333472000) (207336898333333333333333690831/962490880000000000000001664000) 372 [t13_0, t13_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check13_0
  subst s
  exact check13_1
#print axioms paid13
def t14_0 : Tile := ⟨⟨339,(711/2),13/25,Q4.job00_14.block.lo,Q4.job00_14.block.hi,(762833706333333333333334653319/962490880000000000000001664000),oddAmplitude (Q4.k1Row 0) Q4.job00_14.block.lo,1,false,0,0,0⟩,false⟩
private theorem check14_0 : tileCheck (Q4.k1Row 0) Q4.job00_14 (762833706333333333333334653319/962490880000000000000001664000) (17497945000000000000000030163/80207573333333333333333472000) t14_0 160=true := by decide +kernel
def t14_1 : Tile := ⟨⟨(711/2),372,13/25,Q4.job00_14.block.lo,Q4.job00_14.block.hi,(762833706333333333333334653319/962490880000000000000001664000),oddAmplitude (Q4.k1Row 0) Q4.job00_14.block.lo,1,false,0,0,0⟩,false⟩
private theorem check14_1 : tileCheck (Q4.k1Row 0) Q4.job00_14 (762833706333333333333334653319/962490880000000000000001664000) (17497945000000000000000030163/80207573333333333333333472000) t14_1 160=true := by decide +kernel
theorem paid14 (pe : LegendreInputs.PrimeEstimates) : OscillationJob (Q4.k1Row 0) Q4.job00_14 := by
  apply SmoothOriginal.frozen pe 0 (by decide) Q4.job00_14 (762833706333333333333334653319/962490880000000000000001664000) (17497945000000000000000030163/80207573333333333333333472000) 372 [t14_0, t14_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check14_0
  subst s
  exact check14_1
#print axioms paid14
def t107_0 : Tile := ⟨⟨339,(711/2),13/25,Q4.job00_107.block.lo,Q4.job00_107.block.hi,(45445967000000000000000082149/160415146666666666666666944000),oddAmplitude (Q4.k1Row 0) Q4.job00_107.block.lo,3,true,0,0,0⟩,true⟩
private theorem check107_0 : tileCheck (Q4.k1Row 0) Q4.job00_107 (45445967000000000000000082149/160415146666666666666666944000) (131/1742) t107_0 160=true := by decide +kernel
def t107_1 : Tile := ⟨⟨(711/2),372,13/25,Q4.job00_107.block.lo,Q4.job00_107.block.hi,(45445967000000000000000082149/160415146666666666666666944000),oddAmplitude (Q4.k1Row 0) Q4.job00_107.block.lo,4,true,0,0,0⟩,true⟩
private theorem check107_1 : tileCheck (Q4.k1Row 0) Q4.job00_107 (45445967000000000000000082149/160415146666666666666666944000) (131/1742) t107_1 160=true := by decide +kernel
theorem paid107 (pe : LegendreInputs.PrimeEstimates) : OscillationJob (Q4.k1Row 0) Q4.job00_107 := by
  apply SmoothOriginal.frozen pe 0 (by decide) Q4.job00_107 (45445967000000000000000082149/160415146666666666666666944000) (131/1742) 372 [t107_0, t107_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check107_0
  subst s
  exact check107_1
#print axioms paid107
end ClosedCusp.SmoothWindow0Part12
