import S8.SmoothOriginal
import S8.RealRows.ActualS8Row325
namespace ClosedCusp.S8Odd325Part0
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 S8SmoothMoments
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def t0_0 : Tile := ⟨⟨325,332,(13/25),ActualS8Row325.job0.block.lo,ActualS8Row325.job0.block.hi,(383897146333333333333333997047/481245440000000000000000832000),oddAmplitude ActualS8Row325.row ActualS8Row325.job0.block.lo,1,false,0,0,0⟩,false⟩
private theorem check0_0 : tileCheck ActualS8Row325.row ActualS8Row325.job0 (383897146333333333333333997047/481245440000000000000000832000) (19/100) t0_0 160=true := by decide +kernel
noncomputable def t0_1 : Tile := ⟨⟨332,339,(13/25),ActualS8Row325.job0.block.lo,ActualS8Row325.job0.block.hi,(383897146333333333333333997047/481245440000000000000000832000),oddAmplitude ActualS8Row325.row ActualS8Row325.job0.block.lo,1,false,0,0,0⟩,false⟩
private theorem check0_1 : tileCheck ActualS8Row325.row ActualS8Row325.job0 (383897146333333333333333997047/481245440000000000000000832000) (19/100) t0_1 160=true := by decide +kernel
theorem paid0 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row325.row ActualS8Row325.job0 := by
  apply paid_list pe rosser ActualS8Row325.row (S8RowBasis.geometry 53).1 (S8RowBasis.geometry 53).2 ActualS8Row325.job0 (383897146333333333333333997047/481245440000000000000000832000) (19/100) 339 [t0_0, t0_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check0_0
  subst s
  exact check0_1
#print axioms paid0
noncomputable def t1_0 : Tile := ⟨⟨325,332,(13/25),ActualS8Row325.job1.block.lo,ActualS8Row325.job1.block.hi,(1532950143666666666666669317063/1924981760000000000000003328000),oddAmplitude ActualS8Row325.row ActualS8Row325.job1.block.lo,1,false,0,0,0⟩,false⟩
private theorem check1_0 : tileCheck ActualS8Row325.row ActualS8Row325.job1 (1532950143666666666666669317063/1924981760000000000000003328000) (91795461666666666666666825353/481245440000000000000000832000) t1_0 160=true := by decide +kernel
noncomputable def t1_1 : Tile := ⟨⟨332,339,(13/25),ActualS8Row325.job1.block.lo,ActualS8Row325.job1.block.hi,(1532950143666666666666669317063/1924981760000000000000003328000),oddAmplitude ActualS8Row325.row ActualS8Row325.job1.block.lo,1,false,0,0,0⟩,false⟩
private theorem check1_1 : tileCheck ActualS8Row325.row ActualS8Row325.job1 (1532950143666666666666669317063/1924981760000000000000003328000) (91795461666666666666666825353/481245440000000000000000832000) t1_1 160=true := by decide +kernel
theorem paid1 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row325.row ActualS8Row325.job1 := by
  apply paid_list pe rosser ActualS8Row325.row (S8RowBasis.geometry 53).1 (S8RowBasis.geometry 53).2 ActualS8Row325.job1 (1532950143666666666666669317063/1924981760000000000000003328000) (91795461666666666666666825353/481245440000000000000000832000) 339 [t1_0, t1_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check1_0
  subst s
  exact check1_1
#print axioms paid1
noncomputable def t2_0 : Tile := ⟨⟨325,332,(13/25),ActualS8Row325.job2.block.lo,ActualS8Row325.job2.block.hi,(255051950333333333333333774323/320830293333333333333333888000),oddAmplitude ActualS8Row325.row ActualS8Row325.job2.block.lo,1,false,0,0,0⟩,false⟩
private theorem check2_0 : tileCheck ActualS8Row325.row ActualS8Row325.job2 (255051950333333333333333774323/320830293333333333333333888000) (369820288333333333333333972537/1924981760000000000000003328000) t2_0 160=true := by decide +kernel
noncomputable def t2_1 : Tile := ⟨⟨332,339,(13/25),ActualS8Row325.job2.block.lo,ActualS8Row325.job2.block.hi,(255051950333333333333333774323/320830293333333333333333888000),oddAmplitude ActualS8Row325.row ActualS8Row325.job2.block.lo,1,false,0,0,0⟩,false⟩
private theorem check2_1 : tileCheck ActualS8Row325.row ActualS8Row325.job2 (255051950333333333333333774323/320830293333333333333333888000) (369820288333333333333333972537/1924981760000000000000003328000) t2_1 160=true := by decide +kernel
theorem paid2 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row325.row ActualS8Row325.job2 := by
  apply paid_list pe rosser ActualS8Row325.row (S8RowBasis.geometry 53).1 (S8RowBasis.geometry 53).2 ActualS8Row325.job2 (255051950333333333333333774323/320830293333333333333333888000) (369820288333333333333333972537/1924981760000000000000003328000) 339 [t2_0, t2_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check2_0
  subst s
  exact check2_1
#print axioms paid2
noncomputable def t3_0 : Tile := ⟨⟨325,332,(13/25),ActualS8Row325.job3.block.lo,ActualS8Row325.job3.block.hi,(1535077036333333333333335987613/1924981760000000000000003328000),oddAmplitude ActualS8Row325.row ActualS8Row325.job3.block.lo,1,false,0,0,0⟩,false⟩
private theorem check3_0 : tileCheck ActualS8Row325.row ActualS8Row325.job3 (1535077036333333333333335987613/1924981760000000000000003328000) (62076455000000000000000107277/320830293333333333333333888000) t3_0 160=true := by decide +kernel
noncomputable def t3_1 : Tile := ⟨⟨332,339,(13/25),ActualS8Row325.job3.block.lo,ActualS8Row325.job3.block.hi,(1535077036333333333333335987613/1924981760000000000000003328000),oddAmplitude ActualS8Row325.row ActualS8Row325.job3.block.lo,1,false,0,0,0⟩,false⟩
private theorem check3_1 : tileCheck ActualS8Row325.row ActualS8Row325.job3 (1535077036333333333333335987613/1924981760000000000000003328000) (62076455000000000000000107277/320830293333333333333333888000) t3_1 160=true := by decide +kernel
theorem paid3 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row325.row ActualS8Row325.job3 := by
  apply paid_list pe rosser ActualS8Row325.row (S8RowBasis.geometry 53).1 (S8RowBasis.geometry 53).2 ActualS8Row325.job3 (1535077036333333333333335987613/1924981760000000000000003328000) (62076455000000000000000107277/320830293333333333333333888000) 339 [t3_0, t3_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check3_0
  subst s
  exact check3_1
#print axioms paid3
end ClosedCusp.S8Odd325Part0
