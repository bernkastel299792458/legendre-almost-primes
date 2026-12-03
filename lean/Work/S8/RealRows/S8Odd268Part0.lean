import S8.SmoothOriginal
import S8.RealRows.ActualS8Row268
namespace ClosedCusp.S8Odd268Part0
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 S8SmoothMoments
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def t0_0 : Tile := ⟨⟨268,269,(13/25),ActualS8Row268.job0.block.lo,ActualS8Row268.job0.block.hi,(1525546367666666666666669304263/1924981760000000000000003328000),oddAmplitude ActualS8Row268.row ActualS8Row268.job0.block.lo,1,false,0,0,0⟩,false⟩
private theorem check0_0 : tileCheck ActualS8Row268.row ActualS8Row268.job0 (1525546367666666666666669304263/1924981760000000000000003328000) (19/100) t0_0 160=true := by decide +kernel
noncomputable def t0_1 : Tile := ⟨⟨269,270,(13/25),ActualS8Row268.job0.block.lo,ActualS8Row268.job0.block.hi,(1525546367666666666666669304263/1924981760000000000000003328000),oddAmplitude ActualS8Row268.row ActualS8Row268.job0.block.lo,1,false,0,0,0⟩,false⟩
private theorem check0_1 : tileCheck ActualS8Row268.row ActualS8Row268.job0 (1525546367666666666666669304263/1924981760000000000000003328000) (19/100) t0_1 160=true := by decide +kernel
noncomputable def t0_2 : Tile := ⟨⟨270,271,(13/25),ActualS8Row268.job0.block.lo,ActualS8Row268.job0.block.hi,(1525546367666666666666669304263/1924981760000000000000003328000),oddAmplitude ActualS8Row268.row ActualS8Row268.job0.block.lo,1,false,0,0,0⟩,false⟩
private theorem check0_2 : tileCheck ActualS8Row268.row ActualS8Row268.job0 (1525546367666666666666669304263/1924981760000000000000003328000) (19/100) t0_2 160=true := by decide +kernel
noncomputable def t0_3 : Tile := ⟨⟨271,272,(13/25),ActualS8Row268.job0.block.lo,ActualS8Row268.job0.block.hi,(1525546367666666666666669304263/1924981760000000000000003328000),oddAmplitude ActualS8Row268.row ActualS8Row268.job0.block.lo,1,false,0,0,0⟩,false⟩
private theorem check0_3 : tileCheck ActualS8Row268.row ActualS8Row268.job0 (1525546367666666666666669304263/1924981760000000000000003328000) (19/100) t0_3 160=true := by decide +kernel
theorem paid0 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row268.row ActualS8Row268.job0 := by
  apply paid_list pe rosser ActualS8Row268.row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 ActualS8Row268.job0 (1525546367666666666666669304263/1924981760000000000000003328000) (19/100) 272 [t0_0, t0_1, t0_2, t0_3] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check0_0
  rcases hs with rfl | hs
  · exact check0_1
  rcases hs with rfl | hs
  · exact check0_2
  subst s
  exact check0_3
#print axioms paid0
noncomputable def t1_0 : Tile := ⟨⟨268,269,(13/25),ActualS8Row268.job1.block.lo,ActualS8Row268.job1.block.hi,(253817987666666666666667105523/320830293333333333333333888000),oddAmplitude ActualS8Row268.row ActualS8Row268.job1.block.lo,1,false,0,0,0⟩,false⟩
private theorem check1_0 : tileCheck ActualS8Row268.row ActualS8Row268.job1 (253817987666666666666667105523/320830293333333333333333888000) (369820288333333333333333972537/1924981760000000000000003328000) t1_0 160=true := by decide +kernel
noncomputable def t1_1 : Tile := ⟨⟨269,270,(13/25),ActualS8Row268.job1.block.lo,ActualS8Row268.job1.block.hi,(253817987666666666666667105523/320830293333333333333333888000),oddAmplitude ActualS8Row268.row ActualS8Row268.job1.block.lo,1,false,0,0,0⟩,false⟩
private theorem check1_1 : tileCheck ActualS8Row268.row ActualS8Row268.job1 (253817987666666666666667105523/320830293333333333333333888000) (369820288333333333333333972537/1924981760000000000000003328000) t1_1 160=true := by decide +kernel
noncomputable def t1_2 : Tile := ⟨⟨270,271,(13/25),ActualS8Row268.job1.block.lo,ActualS8Row268.job1.block.hi,(253817987666666666666667105523/320830293333333333333333888000),oddAmplitude ActualS8Row268.row ActualS8Row268.job1.block.lo,1,false,0,0,0⟩,false⟩
private theorem check1_2 : tileCheck ActualS8Row268.row ActualS8Row268.job1 (253817987666666666666667105523/320830293333333333333333888000) (369820288333333333333333972537/1924981760000000000000003328000) t1_2 160=true := by decide +kernel
noncomputable def t1_3 : Tile := ⟨⟨271,272,(13/25),ActualS8Row268.job1.block.lo,ActualS8Row268.job1.block.hi,(253817987666666666666667105523/320830293333333333333333888000),oddAmplitude ActualS8Row268.row ActualS8Row268.job1.block.lo,1,false,0,0,0⟩,false⟩
private theorem check1_3 : tileCheck ActualS8Row268.row ActualS8Row268.job1 (253817987666666666666667105523/320830293333333333333333888000) (369820288333333333333333972537/1924981760000000000000003328000) t1_3 160=true := by decide +kernel
theorem paid1 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row268.row ActualS8Row268.job1 := by
  apply paid_list pe rosser ActualS8Row268.row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 ActualS8Row268.job1 (253817987666666666666667105523/320830293333333333333333888000) (369820288333333333333333972537/1924981760000000000000003328000) 272 [t1_0, t1_1, t1_2, t1_3] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check1_0
  rcases hs with rfl | hs
  · exact check1_1
  rcases hs with rfl | hs
  · exact check1_2
  subst s
  exact check1_3
#print axioms paid1
noncomputable def t2_0 : Tile := ⟨⟨268,269,(13/25),ActualS8Row268.job2.block.lo,ActualS8Row268.job2.block.hi,(1520269484333333333333335962013/1924981760000000000000003328000),oddAmplitude ActualS8Row268.row ActualS8Row268.job2.block.lo,1,false,0,0,0⟩,false⟩
private theorem check2_0 : tileCheck ActualS8Row268.row ActualS8Row268.job2 (1520269484333333333333335962013/1924981760000000000000003328000) (62076455000000000000000107277/320830293333333333333333888000) t2_0 160=true := by decide +kernel
noncomputable def t2_1 : Tile := ⟨⟨269,270,(13/25),ActualS8Row268.job2.block.lo,ActualS8Row268.job2.block.hi,(1520269484333333333333335962013/1924981760000000000000003328000),oddAmplitude ActualS8Row268.row ActualS8Row268.job2.block.lo,1,false,0,0,0⟩,false⟩
private theorem check2_1 : tileCheck ActualS8Row268.row ActualS8Row268.job2 (1520269484333333333333335962013/1924981760000000000000003328000) (62076455000000000000000107277/320830293333333333333333888000) t2_1 160=true := by decide +kernel
noncomputable def t2_2 : Tile := ⟨⟨270,271,(13/25),ActualS8Row268.job2.block.lo,ActualS8Row268.job2.block.hi,(1520269484333333333333335962013/1924981760000000000000003328000),oddAmplitude ActualS8Row268.row ActualS8Row268.job2.block.lo,1,false,0,0,0⟩,false⟩
private theorem check2_2 : tileCheck ActualS8Row268.row ActualS8Row268.job2 (1520269484333333333333335962013/1924981760000000000000003328000) (62076455000000000000000107277/320830293333333333333333888000) t2_2 160=true := by decide +kernel
noncomputable def t2_3 : Tile := ⟨⟨271,272,(13/25),ActualS8Row268.job2.block.lo,ActualS8Row268.job2.block.hi,(1520269484333333333333335962013/1924981760000000000000003328000),oddAmplitude ActualS8Row268.row ActualS8Row268.job2.block.lo,1,false,0,0,0⟩,false⟩
private theorem check2_3 : tileCheck ActualS8Row268.row ActualS8Row268.job2 (1520269484333333333333335962013/1924981760000000000000003328000) (62076455000000000000000107277/320830293333333333333333888000) t2_3 160=true := by decide +kernel
theorem paid2 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row268.row ActualS8Row268.job2 := by
  apply paid_list pe rosser ActualS8Row268.row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 ActualS8Row268.job2 (1520269484333333333333335962013/1924981760000000000000003328000) (62076455000000000000000107277/320830293333333333333333888000) 272 [t2_0, t2_1, t2_2, t2_3] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check2_0
  rcases hs with rfl | hs
  · exact check2_1
  rcases hs with rfl | hs
  · exact check2_2
  subst s
  exact check2_3
#print axioms paid2
noncomputable def t3_0 : Tile := ⟨⟨268,269,(13/25),ActualS8Row268.job3.block.lo,ActualS8Row268.job3.block.hi,(190166616333333333333333662161/240622720000000000000000416000),oddAmplitude ActualS8Row268.row ActualS8Row268.job3.block.lo,1,false,0,0,0⟩,false⟩
private theorem check3_0 : tileCheck ActualS8Row268.row ActualS8Row268.job3 (190166616333333333333333662161/240622720000000000000000416000) (375097171666666666666667314787/1924981760000000000000003328000) t3_0 160=true := by decide +kernel
noncomputable def t3_1 : Tile := ⟨⟨269,270,(13/25),ActualS8Row268.job3.block.lo,ActualS8Row268.job3.block.hi,(190166616333333333333333662161/240622720000000000000000416000),oddAmplitude ActualS8Row268.row ActualS8Row268.job3.block.lo,1,false,0,0,0⟩,false⟩
private theorem check3_1 : tileCheck ActualS8Row268.row ActualS8Row268.job3 (190166616333333333333333662161/240622720000000000000000416000) (375097171666666666666667314787/1924981760000000000000003328000) t3_1 160=true := by decide +kernel
noncomputable def t3_2 : Tile := ⟨⟨270,271,(13/25),ActualS8Row268.job3.block.lo,ActualS8Row268.job3.block.hi,(190166616333333333333333662161/240622720000000000000000416000),oddAmplitude ActualS8Row268.row ActualS8Row268.job3.block.lo,1,false,0,0,0⟩,false⟩
private theorem check3_2 : tileCheck ActualS8Row268.row ActualS8Row268.job3 (190166616333333333333333662161/240622720000000000000000416000) (375097171666666666666667314787/1924981760000000000000003328000) t3_2 160=true := by decide +kernel
noncomputable def t3_3 : Tile := ⟨⟨271,272,(13/25),ActualS8Row268.job3.block.lo,ActualS8Row268.job3.block.hi,(190166616333333333333333662161/240622720000000000000000416000),oddAmplitude ActualS8Row268.row ActualS8Row268.job3.block.lo,1,false,0,0,0⟩,false⟩
private theorem check3_3 : tileCheck ActualS8Row268.row ActualS8Row268.job3 (190166616333333333333333662161/240622720000000000000000416000) (375097171666666666666667314787/1924981760000000000000003328000) t3_3 160=true := by decide +kernel
theorem paid3 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row268.row ActualS8Row268.job3 := by
  apply paid_list pe rosser ActualS8Row268.row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 ActualS8Row268.job3 (190166616333333333333333662161/240622720000000000000000416000) (375097171666666666666667314787/1924981760000000000000003328000) 272 [t3_0, t3_1, t3_2, t3_3] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check3_0
  rcases hs with rfl | hs
  · exact check3_1
  rcases hs with rfl | hs
  · exact check3_2
  subst s
  exact check3_3
#print axioms paid3
end ClosedCusp.S8Odd268Part0
