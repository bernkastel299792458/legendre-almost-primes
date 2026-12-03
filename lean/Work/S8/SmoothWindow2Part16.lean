import S8.SmoothOriginal
namespace ClosedCusp.SmoothWindow2Part16
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 S8SmoothMoments
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def t108_0 : Tile := ⟨⟨413,455,13/25,Q4.job02_108.block.lo,Q4.job02_108.block.hi,(66849729666666666666666787661/240622720000000000000000416000),oddAmplitude (Q4.k1Row 2) Q4.job02_108.block.lo,2,true,0,0,0⟩,true⟩
private theorem check108_0 : tileCheck (Q4.k1Row 2) Q4.job02_108 (66849729666666666666666787661/240622720000000000000000416000) (131/1742) t108_0 160=true := by decide +kernel
theorem paid108 (pe : LegendreInputs.PrimeEstimates) : OscillationJob (Q4.k1Row 2) Q4.job02_108 := by
  apply SmoothOriginal.frozen pe 2 (by decide) Q4.job02_108 (66849729666666666666666787661/240622720000000000000000416000) (131/1742) 455 [t108_0] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact check108_0
#print axioms paid108
noncomputable def t109_0 : Tile := ⟨⟨413,434,13/25,Q4.job02_109.block.lo,Q4.job02_109.block.hi,(297274481481481481481482021/1113994074074074074074076000),oddAmplitude (Q4.k1Row 2) Q4.job02_109.block.lo,4,true,0,0,0⟩,true⟩
private theorem check109_0 : tileCheck (Q4.k1Row 2) Q4.job02_109 (297274481481481481481482021/1113994074074074074074076000) (131/1742) t109_0 160=true := by decide +kernel
noncomputable def t109_1 : Tile := ⟨⟨434,455,13/25,Q4.job02_109.block.lo,Q4.job02_109.block.hi,(297274481481481481481482021/1113994074074074074074076000),oddAmplitude (Q4.k1Row 2) Q4.job02_109.block.lo,4,true,0,0,0⟩,true⟩
private theorem check109_1 : tileCheck (Q4.k1Row 2) Q4.job02_109 (297274481481481481481482021/1113994074074074074074076000) (131/1742) t109_1 160=true := by decide +kernel
theorem paid109 (pe : LegendreInputs.PrimeEstimates) : OscillationJob (Q4.k1Row 2) Q4.job02_109 := by
  apply SmoothOriginal.frozen pe 2 (by decide) Q4.job02_109 (297274481481481481481482021/1113994074074074074074076000) (131/1742) 455 [t109_0, t109_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check109_0
  subst s
  exact check109_1
#print axioms paid109
noncomputable def t110_0 : Tile := ⟨⟨413,434,13/25,Q4.job02_110.block.lo,Q4.job02_110.block.hi,(59721902333333333333333442211/240622720000000000000000416000),oddAmplitude (Q4.k1Row 2) Q4.job02_110.block.lo,4,true,0,0,0⟩,true⟩
private theorem check110_0 : tileCheck (Q4.k1Row 2) Q4.job02_110 (59721902333333333333333442211/240622720000000000000000416000) (131/1742) t110_0 160=true := by decide +kernel
noncomputable def t110_1 : Tile := ⟨⟨434,455,13/25,Q4.job02_110.block.lo,Q4.job02_110.block.hi,(59721902333333333333333442211/240622720000000000000000416000),oddAmplitude (Q4.k1Row 2) Q4.job02_110.block.lo,4,true,0,0,0⟩,true⟩
private theorem check110_1 : tileCheck (Q4.k1Row 2) Q4.job02_110 (59721902333333333333333442211/240622720000000000000000416000) (131/1742) t110_1 160=true := by decide +kernel
theorem paid110 (pe : LegendreInputs.PrimeEstimates) : OscillationJob (Q4.k1Row 2) Q4.job02_110 := by
  apply SmoothOriginal.frozen pe 2 (by decide) Q4.job02_110 (59721902333333333333333442211/240622720000000000000000416000) (131/1742) 455 [t110_0, t110_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check110_0
  subst s
  exact check110_1
#print axioms paid110
noncomputable def t111_0 : Tile := ⟨⟨413,434,13/25,Q4.job02_111.block.lo,Q4.job02_111.block.hi,(27384890333333333333333383543/120311360000000000000000208000),oddAmplitude (Q4.k1Row 2) Q4.job02_111.block.lo,4,true,0,0,0⟩,true⟩
private theorem check111_0 : tileCheck (Q4.k1Row 2) Q4.job02_111 (27384890333333333333333383543/120311360000000000000000208000) (13/200) t111_0 160=true := by decide +kernel
noncomputable def t111_1 : Tile := ⟨⟨434,455,13/25,Q4.job02_111.block.lo,Q4.job02_111.block.hi,(27384890333333333333333383543/120311360000000000000000208000),oddAmplitude (Q4.k1Row 2) Q4.job02_111.block.lo,4,true,0,0,0⟩,true⟩
private theorem check111_1 : tileCheck (Q4.k1Row 2) Q4.job02_111 (27384890333333333333333383543/120311360000000000000000208000) (13/200) t111_1 160=true := by decide +kernel
theorem paid111 (pe : LegendreInputs.PrimeEstimates) : OscillationJob (Q4.k1Row 2) Q4.job02_111 := by
  apply SmoothOriginal.frozen pe 2 (by decide) Q4.job02_111 (27384890333333333333333383543/120311360000000000000000208000) (13/200) 455 [t111_0, t111_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check111_0
  subst s
  exact check111_1
#print axioms paid111
end ClosedCusp.SmoothWindow2Part16
