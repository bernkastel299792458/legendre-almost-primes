import S8.SmoothOriginal
namespace ClosedCusp.SmoothWindow1Part0
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 S8SmoothMoments
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def t0_0 : Tile := ⟨⟨372,(785/2),13/25,Q4.job01_0.block.lo,Q4.job01_0.block.hi,(383897146333333333333333997047/481245440000000000000000832000),oddAmplitude (Q4.k1Row 1) Q4.job01_0.block.lo,1,false,0,0,0⟩,false⟩
private theorem check0_0 : tileCheck (Q4.k1Row 1) Q4.job01_0 (383897146333333333333333997047/481245440000000000000000832000) (19/100) t0_0 160=true := by decide +kernel
noncomputable def t0_1 : Tile := ⟨⟨(785/2),413,13/25,Q4.job01_0.block.lo,Q4.job01_0.block.hi,(383897146333333333333333997047/481245440000000000000000832000),oddAmplitude (Q4.k1Row 1) Q4.job01_0.block.lo,1,false,0,0,0⟩,false⟩
private theorem check0_1 : tileCheck (Q4.k1Row 1) Q4.job01_0 (383897146333333333333333997047/481245440000000000000000832000) (19/100) t0_1 160=true := by decide +kernel
theorem paid0 (pe : LegendreInputs.PrimeEstimates) : OscillationJob (Q4.k1Row 1) Q4.job01_0 := by
  apply SmoothOriginal.frozen pe 1 (by decide) Q4.job01_0 (383897146333333333333333997047/481245440000000000000000832000) (19/100) 413 [t0_0, t0_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check0_0
  subst s
  exact check0_1
#print axioms paid0
noncomputable def t1_0 : Tile := ⟨⟨372,(785/2),13/25,Q4.job01_1.block.lo,Q4.job01_1.block.hi,(1532950143666666666666669317063/1924981760000000000000003328000),oddAmplitude (Q4.k1Row 1) Q4.job01_1.block.lo,1,false,0,0,0⟩,false⟩
private theorem check1_0 : tileCheck (Q4.k1Row 1) Q4.job01_1 (1532950143666666666666669317063/1924981760000000000000003328000) (91795461666666666666666825353/481245440000000000000000832000) t1_0 160=true := by decide +kernel
noncomputable def t1_1 : Tile := ⟨⟨(785/2),413,13/25,Q4.job01_1.block.lo,Q4.job01_1.block.hi,(1532950143666666666666669317063/1924981760000000000000003328000),oddAmplitude (Q4.k1Row 1) Q4.job01_1.block.lo,1,false,0,0,0⟩,false⟩
private theorem check1_1 : tileCheck (Q4.k1Row 1) Q4.job01_1 (1532950143666666666666669317063/1924981760000000000000003328000) (91795461666666666666666825353/481245440000000000000000832000) t1_1 160=true := by decide +kernel
theorem paid1 (pe : LegendreInputs.PrimeEstimates) : OscillationJob (Q4.k1Row 1) Q4.job01_1 := by
  apply SmoothOriginal.frozen pe 1 (by decide) Q4.job01_1 (1532950143666666666666669317063/1924981760000000000000003328000) (91795461666666666666666825353/481245440000000000000000832000) 413 [t1_0, t1_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check1_0
  subst s
  exact check1_1
#print axioms paid1
noncomputable def t2_0 : Tile := ⟨⟨372,(785/2),13/25,Q4.job01_2.block.lo,Q4.job01_2.block.hi,(255051950333333333333333774323/320830293333333333333333888000),oddAmplitude (Q4.k1Row 1) Q4.job01_2.block.lo,1,false,0,0,0⟩,false⟩
private theorem check2_0 : tileCheck (Q4.k1Row 1) Q4.job01_2 (255051950333333333333333774323/320830293333333333333333888000) (369820288333333333333333972537/1924981760000000000000003328000) t2_0 160=true := by decide +kernel
noncomputable def t2_1 : Tile := ⟨⟨(785/2),413,13/25,Q4.job01_2.block.lo,Q4.job01_2.block.hi,(255051950333333333333333774323/320830293333333333333333888000),oddAmplitude (Q4.k1Row 1) Q4.job01_2.block.lo,1,false,0,0,0⟩,false⟩
private theorem check2_1 : tileCheck (Q4.k1Row 1) Q4.job01_2 (255051950333333333333333774323/320830293333333333333333888000) (369820288333333333333333972537/1924981760000000000000003328000) t2_1 160=true := by decide +kernel
theorem paid2 (pe : LegendreInputs.PrimeEstimates) : OscillationJob (Q4.k1Row 1) Q4.job01_2 := by
  apply SmoothOriginal.frozen pe 1 (by decide) Q4.job01_2 (255051950333333333333333774323/320830293333333333333333888000) (369820288333333333333333972537/1924981760000000000000003328000) 413 [t2_0, t2_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check2_0
  subst s
  exact check2_1
#print axioms paid2
noncomputable def t3_0 : Tile := ⟨⟨372,(785/2),13/25,Q4.job01_3.block.lo,Q4.job01_3.block.hi,(1535077036333333333333335987613/1924981760000000000000003328000),oddAmplitude (Q4.k1Row 1) Q4.job01_3.block.lo,1,false,0,0,0⟩,false⟩
private theorem check3_0 : tileCheck (Q4.k1Row 1) Q4.job01_3 (1535077036333333333333335987613/1924981760000000000000003328000) (62076455000000000000000107277/320830293333333333333333888000) t3_0 160=true := by decide +kernel
noncomputable def t3_1 : Tile := ⟨⟨(785/2),413,13/25,Q4.job01_3.block.lo,Q4.job01_3.block.hi,(1535077036333333333333335987613/1924981760000000000000003328000),oddAmplitude (Q4.k1Row 1) Q4.job01_3.block.lo,1,false,0,0,0⟩,false⟩
private theorem check3_1 : tileCheck (Q4.k1Row 1) Q4.job01_3 (1535077036333333333333335987613/1924981760000000000000003328000) (62076455000000000000000107277/320830293333333333333333888000) t3_1 160=true := by decide +kernel
theorem paid3 (pe : LegendreInputs.PrimeEstimates) : OscillationJob (Q4.k1Row 1) Q4.job01_3 := by
  apply SmoothOriginal.frozen pe 1 (by decide) Q4.job01_3 (1535077036333333333333335987613/1924981760000000000000003328000) (62076455000000000000000107277/320830293333333333333333888000) 413 [t3_0, t3_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check3_0
  subst s
  exact check3_1
#print axioms paid3
end ClosedCusp.SmoothWindow1Part0
