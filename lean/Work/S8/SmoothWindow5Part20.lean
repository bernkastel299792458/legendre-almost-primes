import S8.SmoothOriginal
namespace ClosedCusp.SmoothWindow5Part20
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 S8SmoothMoments
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def t112_0 : Tile := ⟨⟨537,551,13/25,Q4.job05_112.block.lo,Q4.job05_112.block.hi,(16760131666666666666666697587/80207573333333333333333472000),oddAmplitude (Q4.k1Row 5) Q4.job05_112.block.lo,5,true,0,0,0⟩,true⟩
private theorem check112_0 : tileCheck (Q4.k1Row 5) Q4.job05_112 (16760131666666666666666697587/80207573333333333333333472000) (13/200) t112_0 160=true := by decide +kernel
noncomputable def t112_1 : Tile := ⟨⟨551,565,13/25,Q4.job05_112.block.lo,Q4.job05_112.block.hi,(16760131666666666666666697587/80207573333333333333333472000),oddAmplitude (Q4.k1Row 5) Q4.job05_112.block.lo,5,true,0,0,0⟩,true⟩
private theorem check112_1 : tileCheck (Q4.k1Row 5) Q4.job05_112 (16760131666666666666666697587/80207573333333333333333472000) (13/200) t112_1 160=true := by decide +kernel
theorem paid112 (pe : LegendreInputs.PrimeEstimates) : OscillationJob (Q4.k1Row 5) Q4.job05_112 := by
  apply SmoothOriginal.frozen pe 5 (by decide) Q4.job05_112 (16760131666666666666666697587/80207573333333333333333472000) (13/200) 565 [t112_0, t112_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check112_0
  subst s
  exact check112_1
#print axioms paid112
noncomputable def t113_0 : Tile := ⟨⟨537,551,13/25,Q4.job05_113.block.lo,Q4.job05_113.block.hi,(11794804333333333333333355209/60155680000000000000000104000),oddAmplitude (Q4.k1Row 5) Q4.job05_113.block.lo,5,true,0,0,0⟩,true⟩
private theorem check113_0 : tileCheck (Q4.k1Row 5) Q4.job05_113 (11794804333333333333333355209/60155680000000000000000104000) (13/200) t113_0 160=true := by decide +kernel
noncomputable def t113_1 : Tile := ⟨⟨551,565,13/25,Q4.job05_113.block.lo,Q4.job05_113.block.hi,(11794804333333333333333355209/60155680000000000000000104000),oddAmplitude (Q4.k1Row 5) Q4.job05_113.block.lo,5,true,0,0,0⟩,true⟩
private theorem check113_1 : tileCheck (Q4.k1Row 5) Q4.job05_113 (11794804333333333333333355209/60155680000000000000000104000) (13/200) t113_1 160=true := by decide +kernel
theorem paid113 (pe : LegendreInputs.PrimeEstimates) : OscillationJob (Q4.k1Row 5) Q4.job05_113 := by
  apply SmoothOriginal.frozen pe 5 (by decide) Q4.job05_113 (11794804333333333333333355209/60155680000000000000000104000) (13/200) 565 [t113_0, t113_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check113_0
  subst s
  exact check113_1
#print axioms paid113
noncomputable def t114_0 : Tile := ⟨⟨537,551,13/25,Q4.job05_114.block.lo,Q4.job05_114.block.hi,(6520986333333333333333345631/40103786666666666666666736000),oddAmplitude (Q4.k1Row 5) Q4.job05_114.block.lo,10,true,0,0,0⟩,true⟩
private theorem check114_0 : tileCheck (Q4.k1Row 5) Q4.job05_114 (6520986333333333333333345631/40103786666666666666666736000) (6289618333333333333333345231/80207573333333333333333472000) t114_0 160=true := by decide +kernel
noncomputable def t114_1 : Tile := ⟨⟨551,565,13/25,Q4.job05_114.block.lo,Q4.job05_114.block.hi,(6520986333333333333333345631/40103786666666666666666736000),oddAmplitude (Q4.k1Row 5) Q4.job05_114.block.lo,10,true,0,0,0⟩,true⟩
private theorem check114_1 : tileCheck (Q4.k1Row 5) Q4.job05_114 (6520986333333333333333345631/40103786666666666666666736000) (6289618333333333333333345231/80207573333333333333333472000) t114_1 160=true := by decide +kernel
theorem paid114 (pe : LegendreInputs.PrimeEstimates) : OscillationJob (Q4.k1Row 5) Q4.job05_114 := by
  apply SmoothOriginal.frozen pe 5 (by decide) Q4.job05_114 (6520986333333333333333345631/40103786666666666666666736000) (6289618333333333333333345231/80207573333333333333333472000) 565 [t114_0, t114_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check114_0
  subst s
  exact check114_1
#print axioms paid114
end ClosedCusp.SmoothWindow5Part20
