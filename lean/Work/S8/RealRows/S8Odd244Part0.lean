import S8.SmoothOriginal
import S8.RealRows.ActualS8Row244
namespace ClosedCusp.S8Odd244Part0
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 S8SmoothMoments
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def t0_0 : Tile := ⟨⟨244,(979/4),(13/25),ActualS8Row244.job0.block.lo,ActualS8Row244.job0.block.hi,(1508544529166666666666669274823/1924981760000000000000003328000),oddAmplitude ActualS8Row244.row ActualS8Row244.job0.block.lo,1,false,0,0,0⟩,false⟩
private theorem check0_0 : tileCheck ActualS8Row244.row ActualS8Row244.job0 (1508544529166666666666669274823/1924981760000000000000003328000) (39/200) t0_0 160=true := by decide +kernel
noncomputable def t0_1 : Tile := ⟨⟨(979/4),(491/2),(13/25),ActualS8Row244.job0.block.lo,ActualS8Row244.job0.block.hi,(1508544529166666666666669274823/1924981760000000000000003328000),oddAmplitude ActualS8Row244.row ActualS8Row244.job0.block.lo,1,false,0,0,0⟩,false⟩
private theorem check0_1 : tileCheck ActualS8Row244.row ActualS8Row244.job0 (1508544529166666666666669274823/1924981760000000000000003328000) (39/200) t0_1 160=true := by decide +kernel
noncomputable def t0_2 : Tile := ⟨⟨(491/2),(985/4),(13/25),ActualS8Row244.job0.block.lo,ActualS8Row244.job0.block.hi,(1508544529166666666666669274823/1924981760000000000000003328000),oddAmplitude ActualS8Row244.row ActualS8Row244.job0.block.lo,1,false,0,0,0⟩,false⟩
private theorem check0_2 : tileCheck ActualS8Row244.row ActualS8Row244.job0 (1508544529166666666666669274823/1924981760000000000000003328000) (39/200) t0_2 160=true := by decide +kernel
noncomputable def t0_3 : Tile := ⟨⟨(985/4),247,(13/25),ActualS8Row244.job0.block.lo,ActualS8Row244.job0.block.hi,(1508544529166666666666669274823/1924981760000000000000003328000),oddAmplitude ActualS8Row244.row ActualS8Row244.job0.block.lo,1,false,0,0,0⟩,false⟩
private theorem check0_3 : tileCheck ActualS8Row244.row ActualS8Row244.job0 (1508544529166666666666669274823/1924981760000000000000003328000) (39/200) t0_3 160=true := by decide +kernel
theorem paid0 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row244.row ActualS8Row244.job0 := by
  apply paid_list pe rosser ActualS8Row244.row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 ActualS8Row244.job0 (1508544529166666666666669274823/1924981760000000000000003328000) (39/200) 247 [t0_0, t0_1, t0_2, t0_3] 160 rfl (by decide +kernel)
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
noncomputable def t1_0 : Tile := ⟨⟨244,(979/4),(13/25),ActualS8Row244.job1.block.lo,ActualS8Row244.job1.block.hi,(250987245833333333333333767283/320830293333333333333333888000),oddAmplitude ActualS8Row244.row ActualS8Row244.job1.block.lo,1,false,0,0,0⟩,false⟩
private theorem check1_0 : tileCheck ActualS8Row244.row ActualS8Row244.job1 (250987245833333333333333767283/320830293333333333333333888000) (379418350833333333333333989177/1924981760000000000000003328000) t1_0 160=true := by decide +kernel
noncomputable def t1_1 : Tile := ⟨⟨(979/4),(491/2),(13/25),ActualS8Row244.job1.block.lo,ActualS8Row244.job1.block.hi,(250987245833333333333333767283/320830293333333333333333888000),oddAmplitude ActualS8Row244.row ActualS8Row244.job1.block.lo,1,false,0,0,0⟩,false⟩
private theorem check1_1 : tileCheck ActualS8Row244.row ActualS8Row244.job1 (250987245833333333333333767283/320830293333333333333333888000) (379418350833333333333333989177/1924981760000000000000003328000) t1_1 160=true := by decide +kernel
noncomputable def t1_2 : Tile := ⟨⟨(491/2),(985/4),(13/25),ActualS8Row244.job1.block.lo,ActualS8Row244.job1.block.hi,(250987245833333333333333767283/320830293333333333333333888000),oddAmplitude ActualS8Row244.row ActualS8Row244.job1.block.lo,1,false,0,0,0⟩,false⟩
private theorem check1_2 : tileCheck ActualS8Row244.row ActualS8Row244.job1 (250987245833333333333333767283/320830293333333333333333888000) (379418350833333333333333989177/1924981760000000000000003328000) t1_2 160=true := by decide +kernel
noncomputable def t1_3 : Tile := ⟨⟨(985/4),247,(13/25),ActualS8Row244.job1.block.lo,ActualS8Row244.job1.block.hi,(250987245833333333333333767283/320830293333333333333333888000),oddAmplitude ActualS8Row244.row ActualS8Row244.job1.block.lo,1,false,0,0,0⟩,false⟩
private theorem check1_3 : tileCheck ActualS8Row244.row ActualS8Row244.job1 (250987245833333333333333767283/320830293333333333333333888000) (379418350833333333333333989177/1924981760000000000000003328000) t1_3 160=true := by decide +kernel
theorem paid1 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row244.row ActualS8Row244.job1 := by
  apply paid_list pe rosser ActualS8Row244.row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 ActualS8Row244.job1 (250987245833333333333333767283/320830293333333333333333888000) (379418350833333333333333989177/1924981760000000000000003328000) 247 [t1_0, t1_1, t1_2, t1_3] 160 rfl (by decide +kernel)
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
noncomputable def t2_0 : Tile := ⟨⟨244,(979/4),(13/25),ActualS8Row244.job2.block.lo,ActualS8Row244.job2.block.hi,(188510642833333333333333659281/240622720000000000000000416000),oddAmplitude ActualS8Row244.row ActualS8Row244.job2.block.lo,1,false,0,0,0⟩,false⟩
private theorem check2_0 : tileCheck ActualS8Row244.row ActualS8Row244.job2 (188510642833333333333333659281/240622720000000000000000416000) (63673234166666666666666776717/320830293333333333333333888000) t2_0 160=true := by decide +kernel
noncomputable def t2_1 : Tile := ⟨⟨(979/4),(491/2),(13/25),ActualS8Row244.job2.block.lo,ActualS8Row244.job2.block.hi,(188510642833333333333333659281/240622720000000000000000416000),oddAmplitude ActualS8Row244.row ActualS8Row244.job2.block.lo,1,false,0,0,0⟩,false⟩
private theorem check2_1 : tileCheck ActualS8Row244.row ActualS8Row244.job2 (188510642833333333333333659281/240622720000000000000000416000) (63673234166666666666666776717/320830293333333333333333888000) t2_1 160=true := by decide +kernel
noncomputable def t2_2 : Tile := ⟨⟨(491/2),(985/4),(13/25),ActualS8Row244.job2.block.lo,ActualS8Row244.job2.block.hi,(188510642833333333333333659281/240622720000000000000000416000),oddAmplitude ActualS8Row244.row ActualS8Row244.job2.block.lo,1,false,0,0,0⟩,false⟩
private theorem check2_2 : tileCheck ActualS8Row244.row ActualS8Row244.job2 (188510642833333333333333659281/240622720000000000000000416000) (63673234166666666666666776717/320830293333333333333333888000) t2_2 160=true := by decide +kernel
noncomputable def t2_3 : Tile := ⟨⟨(985/4),247,(13/25),ActualS8Row244.job2.block.lo,ActualS8Row244.job2.block.hi,(188510642833333333333333659281/240622720000000000000000416000),oddAmplitude ActualS8Row244.row ActualS8Row244.job2.block.lo,1,false,0,0,0⟩,false⟩
private theorem check2_3 : tileCheck ActualS8Row244.row ActualS8Row244.job2 (188510642833333333333333659281/240622720000000000000000416000) (63673234166666666666666776717/320830293333333333333333888000) t2_3 160=true := by decide +kernel
theorem paid2 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row244.row ActualS8Row244.job2 := by
  apply paid_list pe rosser ActualS8Row244.row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 ActualS8Row244.job2 (188510642833333333333333659281/240622720000000000000000416000) (63673234166666666666666776717/320830293333333333333333888000) 247 [t2_0, t2_1, t2_2, t2_3] 160 rfl (by decide +kernel)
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
noncomputable def t3_0 : Tile := ⟨⟨244,(979/4),(13/25),ActualS8Row244.job3.block.lo,ActualS8Row244.job3.block.hi,(753272461166666666666667969199/962490880000000000000001664000),oddAmplitude ActualS8Row244.row ActualS8Row244.job3.block.lo,1,false,0,0,0⟩,false⟩
private theorem check3_0 : tileCheck ActualS8Row244.row ActualS8Row244.job3 (753272461166666666666667969199/962490880000000000000001664000) (48410189166666666666666750319/240622720000000000000000416000) t3_0 160=true := by decide +kernel
noncomputable def t3_1 : Tile := ⟨⟨(979/4),(491/2),(13/25),ActualS8Row244.job3.block.lo,ActualS8Row244.job3.block.hi,(753272461166666666666667969199/962490880000000000000001664000),oddAmplitude ActualS8Row244.row ActualS8Row244.job3.block.lo,1,false,0,0,0⟩,false⟩
private theorem check3_1 : tileCheck ActualS8Row244.row ActualS8Row244.job3 (753272461166666666666667969199/962490880000000000000001664000) (48410189166666666666666750319/240622720000000000000000416000) t3_1 160=true := by decide +kernel
noncomputable def t3_2 : Tile := ⟨⟨(491/2),(985/4),(13/25),ActualS8Row244.job3.block.lo,ActualS8Row244.job3.block.hi,(753272461166666666666667969199/962490880000000000000001664000),oddAmplitude ActualS8Row244.row ActualS8Row244.job3.block.lo,1,false,0,0,0⟩,false⟩
private theorem check3_2 : tileCheck ActualS8Row244.row ActualS8Row244.job3 (753272461166666666666667969199/962490880000000000000001664000) (48410189166666666666666750319/240622720000000000000000416000) t3_2 160=true := by decide +kernel
noncomputable def t3_3 : Tile := ⟨⟨(985/4),247,(13/25),ActualS8Row244.job3.block.lo,ActualS8Row244.job3.block.hi,(753272461166666666666667969199/962490880000000000000001664000),oddAmplitude ActualS8Row244.row ActualS8Row244.job3.block.lo,1,false,0,0,0⟩,false⟩
private theorem check3_3 : tileCheck ActualS8Row244.row ActualS8Row244.job3 (753272461166666666666667969199/962490880000000000000001664000) (48410189166666666666666750319/240622720000000000000000416000) t3_3 160=true := by decide +kernel
theorem paid3 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row244.row ActualS8Row244.job3 := by
  apply paid_list pe rosser ActualS8Row244.row (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2 ActualS8Row244.job3 (753272461166666666666667969199/962490880000000000000001664000) (48410189166666666666666750319/240622720000000000000000416000) 247 [t3_0, t3_1, t3_2, t3_3] 160 rfl (by decide +kernel)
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
end ClosedCusp.S8Odd244Part0
