import S8.SmoothOriginal
import S8.RealRows.ActualS8Row306
namespace ClosedCusp.S8Odd306Part0
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 S8SmoothMoments
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def t0_0 : Tile := ⟨⟨306,(631/2),(13/25),ActualS8Row306.job0.block.lo,ActualS8Row306.job0.block.hi,(1532950143666666666666669317063/1924981760000000000000003328000),oddAmplitude ActualS8Row306.row ActualS8Row306.job0.block.lo,1,false,0,0,0⟩,false⟩
private theorem check0_0 : tileCheck ActualS8Row306.row ActualS8Row306.job0 (1532950143666666666666669317063/1924981760000000000000003328000) (19/100) t0_0 160=true := by decide +kernel
noncomputable def t0_1 : Tile := ⟨⟨(631/2),325,(13/25),ActualS8Row306.job0.block.lo,ActualS8Row306.job0.block.hi,(1532950143666666666666669317063/1924981760000000000000003328000),oddAmplitude ActualS8Row306.row ActualS8Row306.job0.block.lo,1,false,0,0,0⟩,false⟩
private theorem check0_1 : tileCheck ActualS8Row306.row ActualS8Row306.job0 (1532950143666666666666669317063/1924981760000000000000003328000) (19/100) t0_1 160=true := by decide +kernel
theorem paid0 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row306.row ActualS8Row306.job0 := by
  apply paid_list pe rosser ActualS8Row306.row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 ActualS8Row306.job0 (1532950143666666666666669317063/1924981760000000000000003328000) (19/100) 325 [t0_0, t0_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check0_0
  subst s
  exact check0_1
#print axioms paid0
noncomputable def t1_0 : Tile := ⟨⟨306,(631/2),(13/25),ActualS8Row306.job1.block.lo,ActualS8Row306.job1.block.hi,(255051950333333333333333774323/320830293333333333333333888000),oddAmplitude ActualS8Row306.row ActualS8Row306.job1.block.lo,1,false,0,0,0⟩,false⟩
private theorem check1_0 : tileCheck ActualS8Row306.row ActualS8Row306.job1 (255051950333333333333333774323/320830293333333333333333888000) (369820288333333333333333972537/1924981760000000000000003328000) t1_0 160=true := by decide +kernel
noncomputable def t1_1 : Tile := ⟨⟨(631/2),325,(13/25),ActualS8Row306.job1.block.lo,ActualS8Row306.job1.block.hi,(255051950333333333333333774323/320830293333333333333333888000),oddAmplitude ActualS8Row306.row ActualS8Row306.job1.block.lo,1,false,0,0,0⟩,false⟩
private theorem check1_1 : tileCheck ActualS8Row306.row ActualS8Row306.job1 (255051950333333333333333774323/320830293333333333333333888000) (369820288333333333333333972537/1924981760000000000000003328000) t1_1 160=true := by decide +kernel
theorem paid1 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row306.row ActualS8Row306.job1 := by
  apply paid_list pe rosser ActualS8Row306.row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 ActualS8Row306.job1 (255051950333333333333333774323/320830293333333333333333888000) (369820288333333333333333972537/1924981760000000000000003328000) 325 [t1_0, t1_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check1_0
  subst s
  exact check1_1
#print axioms paid1
noncomputable def t2_0 : Tile := ⟨⟨306,(631/2),(13/25),ActualS8Row306.job2.block.lo,ActualS8Row306.job2.block.hi,(1527673260333333333333335974813/1924981760000000000000003328000),oddAmplitude ActualS8Row306.row ActualS8Row306.job2.block.lo,1,false,0,0,0⟩,false⟩
private theorem check2_0 : tileCheck ActualS8Row306.row ActualS8Row306.job2 (1527673260333333333333335974813/1924981760000000000000003328000) (62076455000000000000000107277/320830293333333333333333888000) t2_0 160=true := by decide +kernel
noncomputable def t2_1 : Tile := ⟨⟨(631/2),325,(13/25),ActualS8Row306.job2.block.lo,ActualS8Row306.job2.block.hi,(1527673260333333333333335974813/1924981760000000000000003328000),oddAmplitude ActualS8Row306.row ActualS8Row306.job2.block.lo,1,false,0,0,0⟩,false⟩
private theorem check2_1 : tileCheck ActualS8Row306.row ActualS8Row306.job2 (1527673260333333333333335974813/1924981760000000000000003328000) (62076455000000000000000107277/320830293333333333333333888000) t2_1 160=true := by decide +kernel
theorem paid2 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row306.row ActualS8Row306.job2 := by
  apply paid_list pe rosser ActualS8Row306.row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 ActualS8Row306.job2 (1527673260333333333333335974813/1924981760000000000000003328000) (62076455000000000000000107277/320830293333333333333333888000) 325 [t2_0, t2_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check2_0
  subst s
  exact check2_1
#print axioms paid2
noncomputable def t3_0 : Tile := ⟨⟨306,(631/2),(13/25),ActualS8Row306.job3.block.lo,ActualS8Row306.job3.block.hi,(191092088333333333333333663761/240622720000000000000000416000),oddAmplitude ActualS8Row306.row ActualS8Row306.job3.block.lo,1,false,0,0,0⟩,false⟩
private theorem check3_0 : tileCheck ActualS8Row306.row ActualS8Row306.job3 (191092088333333333333333663761/240622720000000000000000416000) (375097171666666666666667314787/1924981760000000000000003328000) t3_0 160=true := by decide +kernel
noncomputable def t3_1 : Tile := ⟨⟨(631/2),325,(13/25),ActualS8Row306.job3.block.lo,ActualS8Row306.job3.block.hi,(191092088333333333333333663761/240622720000000000000000416000),oddAmplitude ActualS8Row306.row ActualS8Row306.job3.block.lo,1,false,0,0,0⟩,false⟩
private theorem check3_1 : tileCheck ActualS8Row306.row ActualS8Row306.job3 (191092088333333333333333663761/240622720000000000000000416000) (375097171666666666666667314787/1924981760000000000000003328000) t3_1 160=true := by decide +kernel
theorem paid3 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row306.row ActualS8Row306.job3 := by
  apply paid_list pe rosser ActualS8Row306.row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 ActualS8Row306.job3 (191092088333333333333333663761/240622720000000000000000416000) (375097171666666666666667314787/1924981760000000000000003328000) 325 [t3_0, t3_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check3_0
  subst s
  exact check3_1
#print axioms paid3
end ClosedCusp.S8Odd306Part0
