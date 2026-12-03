import S8.SmoothOriginal
namespace ClosedCusp.SmoothWindow0Part20
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 S8SmoothMoments
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def t112_0 : Tile := ⟨⟨339,(711/2),13/25,Q4.job00_112.block.lo,Q4.job00_112.block.hi,(16760131666666666666666697587/80207573333333333333333472000),oddAmplitude (Q4.k1Row 0) Q4.job00_112.block.lo,3,true,0,0,0⟩,true⟩
private theorem check112_0 : tileCheck (Q4.k1Row 0) Q4.job00_112 (16760131666666666666666697587/80207573333333333333333472000) (15217678333333333333333361587/160415146666666666666666944000) t112_0 160=true := by decide +kernel
def t112_1 : Tile := ⟨⟨(711/2),372,13/25,Q4.job00_112.block.lo,Q4.job00_112.block.hi,(16760131666666666666666697587/80207573333333333333333472000),oddAmplitude (Q4.k1Row 0) Q4.job00_112.block.lo,4,true,0,0,0⟩,true⟩
private theorem check112_1 : tileCheck (Q4.k1Row 0) Q4.job00_112 (16760131666666666666666697587/80207573333333333333333472000) (15217678333333333333333361587/160415146666666666666666944000) t112_1 160=true := by decide +kernel
theorem paid112 (pe : LegendreInputs.PrimeEstimates) : OscillationJob (Q4.k1Row 0) Q4.job00_112 := by
  apply SmoothOriginal.frozen pe 0 (by decide) Q4.job00_112 (16760131666666666666666697587/80207573333333333333333472000) (15217678333333333333333361587/160415146666666666666666944000) 372 [t112_0, t112_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check112_0
  subst s
  exact check112_1
#print axioms paid112
def t113_0 : Tile := ⟨⟨339,(711/2),13/25,Q4.job00_113.block.lo,Q4.job00_113.block.hi,(11794804333333333333333355209/60155680000000000000000104000),oddAmplitude (Q4.k1Row 0) Q4.job00_113.block.lo,3,true,0,0,0⟩,true⟩
private theorem check113_0 : tileCheck (Q4.k1Row 0) Q4.job00_113 (11794804333333333333333355209/60155680000000000000000104000) (10753648333333333333333353409/120311360000000000000000208000) t113_0 160=true := by decide +kernel
def t113_1 : Tile := ⟨⟨(711/2),372,13/25,Q4.job00_113.block.lo,Q4.job00_113.block.hi,(11794804333333333333333355209/60155680000000000000000104000),oddAmplitude (Q4.k1Row 0) Q4.job00_113.block.lo,4,true,0,0,0⟩,true⟩
private theorem check113_1 : tileCheck (Q4.k1Row 0) Q4.job00_113 (11794804333333333333333355209/60155680000000000000000104000) (10753648333333333333333353409/120311360000000000000000208000) t113_1 160=true := by decide +kernel
theorem paid113 (pe : LegendreInputs.PrimeEstimates) : OscillationJob (Q4.k1Row 0) Q4.job00_113 := by
  apply SmoothOriginal.frozen pe 0 (by decide) Q4.job00_113 (11794804333333333333333355209/60155680000000000000000104000) (10753648333333333333333353409/120311360000000000000000208000) 372 [t113_0, t113_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check113_0
  subst s
  exact check113_1
#print axioms paid113
def t114_0 : Tile := ⟨⟨339,(711/2),13/25,Q4.job00_114.block.lo,Q4.job00_114.block.hi,(6520986333333333333333345631/40103786666666666666666736000),oddAmplitude (Q4.k1Row 0) Q4.job00_114.block.lo,6,true,0,0,0⟩,true⟩
private theorem check114_0 : tileCheck (Q4.k1Row 0) Q4.job00_114 (6520986333333333333333345631/40103786666666666666666736000) (6289618333333333333333345231/80207573333333333333333472000) t114_0 160=true := by decide +kernel
def t114_1 : Tile := ⟨⟨(711/2),372,13/25,Q4.job00_114.block.lo,Q4.job00_114.block.hi,(6520986333333333333333345631/40103786666666666666666736000),oddAmplitude (Q4.k1Row 0) Q4.job00_114.block.lo,7,true,0,0,0⟩,true⟩
private theorem check114_1 : tileCheck (Q4.k1Row 0) Q4.job00_114 (6520986333333333333333345631/40103786666666666666666736000) (6289618333333333333333345231/80207573333333333333333472000) t114_1 160=true := by decide +kernel
theorem paid114 (pe : LegendreInputs.PrimeEstimates) : OscillationJob (Q4.k1Row 0) Q4.job00_114 := by
  apply SmoothOriginal.frozen pe 0 (by decide) Q4.job00_114 (6520986333333333333333345631/40103786666666666666666736000) (6289618333333333333333345231/80207573333333333333333472000) 372 [t114_0, t114_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check114_0
  subst s
  exact check114_1
#print axioms paid114
end ClosedCusp.SmoothWindow0Part20
