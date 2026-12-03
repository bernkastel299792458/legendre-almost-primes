import S8.SmoothOriginal
import S8.RealRows.ActualS8Row236
namespace ClosedCusp.S8Odd236Part0
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 S8SmoothMoments
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def t0_0 : Tile := ⟨⟨236,(473/2),(13/25),ActualS8Row236.job0.block.lo,ActualS8Row236.job0.block.hi,(1508544529166666666666669274823/1924981760000000000000003328000),oddAmplitude ActualS8Row236.row ActualS8Row236.job0.block.lo,1,false,0,0,0⟩,false⟩
private theorem check0_0 : tileCheck ActualS8Row236.row ActualS8Row236.job0 (1508544529166666666666669274823/1924981760000000000000003328000) (39/200) t0_0 160=true := by decide +kernel
noncomputable def t0_1 : Tile := ⟨⟨(473/2),237,(13/25),ActualS8Row236.job0.block.lo,ActualS8Row236.job0.block.hi,(1508544529166666666666669274823/1924981760000000000000003328000),oddAmplitude ActualS8Row236.row ActualS8Row236.job0.block.lo,1,false,0,0,0⟩,false⟩
private theorem check0_1 : tileCheck ActualS8Row236.row ActualS8Row236.job0 (1508544529166666666666669274823/1924981760000000000000003328000) (39/200) t0_1 160=true := by decide +kernel
theorem paid0 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row236.row ActualS8Row236.job0 := by
  apply paid_list pe rosser ActualS8Row236.row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 ActualS8Row236.job0 (1508544529166666666666669274823/1924981760000000000000003328000) (39/200) 237 [t0_0, t0_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check0_0
  subst s
  exact check0_1
#print axioms paid0
noncomputable def t1_0 : Tile := ⟨⟨236,(473/2),(13/25),ActualS8Row236.job1.block.lo,ActualS8Row236.job1.block.hi,(250987245833333333333333767283/320830293333333333333333888000),oddAmplitude ActualS8Row236.row ActualS8Row236.job1.block.lo,1,false,0,0,0⟩,false⟩
private theorem check1_0 : tileCheck ActualS8Row236.row ActualS8Row236.job1 (250987245833333333333333767283/320830293333333333333333888000) (379418350833333333333333989177/1924981760000000000000003328000) t1_0 160=true := by decide +kernel
noncomputable def t1_1 : Tile := ⟨⟨(473/2),237,(13/25),ActualS8Row236.job1.block.lo,ActualS8Row236.job1.block.hi,(250987245833333333333333767283/320830293333333333333333888000),oddAmplitude ActualS8Row236.row ActualS8Row236.job1.block.lo,1,false,0,0,0⟩,false⟩
private theorem check1_1 : tileCheck ActualS8Row236.row ActualS8Row236.job1 (250987245833333333333333767283/320830293333333333333333888000) (379418350833333333333333989177/1924981760000000000000003328000) t1_1 160=true := by decide +kernel
theorem paid1 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row236.row ActualS8Row236.job1 := by
  apply paid_list pe rosser ActualS8Row236.row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 ActualS8Row236.job1 (250987245833333333333333767283/320830293333333333333333888000) (379418350833333333333333989177/1924981760000000000000003328000) 237 [t1_0, t1_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check1_0
  subst s
  exact check1_1
#print axioms paid1
noncomputable def t2_0 : Tile := ⟨⟨236,(473/2),(13/25),ActualS8Row236.job2.block.lo,ActualS8Row236.job2.block.hi,(188510642833333333333333659281/240622720000000000000000416000),oddAmplitude ActualS8Row236.row ActualS8Row236.job2.block.lo,1,false,0,0,0⟩,false⟩
private theorem check2_0 : tileCheck ActualS8Row236.row ActualS8Row236.job2 (188510642833333333333333659281/240622720000000000000000416000) (63673234166666666666666776717/320830293333333333333333888000) t2_0 160=true := by decide +kernel
noncomputable def t2_1 : Tile := ⟨⟨(473/2),237,(13/25),ActualS8Row236.job2.block.lo,ActualS8Row236.job2.block.hi,(188510642833333333333333659281/240622720000000000000000416000),oddAmplitude ActualS8Row236.row ActualS8Row236.job2.block.lo,1,false,0,0,0⟩,false⟩
private theorem check2_1 : tileCheck ActualS8Row236.row ActualS8Row236.job2 (188510642833333333333333659281/240622720000000000000000416000) (63673234166666666666666776717/320830293333333333333333888000) t2_1 160=true := by decide +kernel
theorem paid2 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row236.row ActualS8Row236.job2 := by
  apply paid_list pe rosser ActualS8Row236.row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 ActualS8Row236.job2 (188510642833333333333333659281/240622720000000000000000416000) (63673234166666666666666776717/320830293333333333333333888000) 237 [t2_0, t2_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check2_0
  subst s
  exact check2_1
#print axioms paid2
noncomputable def t3_0 : Tile := ⟨⟨236,(473/2),(13/25),ActualS8Row236.job3.block.lo,ActualS8Row236.job3.block.hi,(753272461166666666666667969199/962490880000000000000001664000),oddAmplitude ActualS8Row236.row ActualS8Row236.job3.block.lo,1,false,0,0,0⟩,false⟩
private theorem check3_0 : tileCheck ActualS8Row236.row ActualS8Row236.job3 (753272461166666666666667969199/962490880000000000000001664000) (48410189166666666666666750319/240622720000000000000000416000) t3_0 160=true := by decide +kernel
noncomputable def t3_1 : Tile := ⟨⟨(473/2),237,(13/25),ActualS8Row236.job3.block.lo,ActualS8Row236.job3.block.hi,(753272461166666666666667969199/962490880000000000000001664000),oddAmplitude ActualS8Row236.row ActualS8Row236.job3.block.lo,1,false,0,0,0⟩,false⟩
private theorem check3_1 : tileCheck ActualS8Row236.row ActualS8Row236.job3 (753272461166666666666667969199/962490880000000000000001664000) (48410189166666666666666750319/240622720000000000000000416000) t3_1 160=true := by decide +kernel
theorem paid3 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row236.row ActualS8Row236.job3 := by
  apply paid_list pe rosser ActualS8Row236.row (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2 ActualS8Row236.job3 (753272461166666666666667969199/962490880000000000000001664000) (48410189166666666666666750319/240622720000000000000000416000) 237 [t3_0, t3_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check3_0
  subst s
  exact check3_1
#print axioms paid3
end ClosedCusp.S8Odd236Part0
