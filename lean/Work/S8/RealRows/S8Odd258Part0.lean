import S8.SmoothOriginal
import S8.RealRows.ActualS8Row258
namespace ClosedCusp.S8Odd258Part0
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 S8SmoothMoments
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def t0_0 : Tile := ⟨⟨258,(2071/8),(13/25),ActualS8Row258.job0.block.lo,ActualS8Row258.job0.block.hi,(1508544529166666666666669274823/1924981760000000000000003328000),oddAmplitude ActualS8Row258.row ActualS8Row258.job0.block.lo,1,false,0,0,0⟩,false⟩
private theorem check0_0 : tileCheck ActualS8Row258.row ActualS8Row258.job0 (1508544529166666666666669274823/1924981760000000000000003328000) (39/200) t0_0 160=true := by decide +kernel
noncomputable def t0_1 : Tile := ⟨⟨(2071/8),(1039/4),(13/25),ActualS8Row258.job0.block.lo,ActualS8Row258.job0.block.hi,(1508544529166666666666669274823/1924981760000000000000003328000),oddAmplitude ActualS8Row258.row ActualS8Row258.job0.block.lo,1,false,0,0,0⟩,false⟩
private theorem check0_1 : tileCheck ActualS8Row258.row ActualS8Row258.job0 (1508544529166666666666669274823/1924981760000000000000003328000) (39/200) t0_1 160=true := by decide +kernel
noncomputable def t0_2 : Tile := ⟨⟨(1039/4),(2085/8),(13/25),ActualS8Row258.job0.block.lo,ActualS8Row258.job0.block.hi,(1508544529166666666666669274823/1924981760000000000000003328000),oddAmplitude ActualS8Row258.row ActualS8Row258.job0.block.lo,1,false,0,0,0⟩,false⟩
private theorem check0_2 : tileCheck ActualS8Row258.row ActualS8Row258.job0 (1508544529166666666666669274823/1924981760000000000000003328000) (39/200) t0_2 160=true := by decide +kernel
noncomputable def t0_3 : Tile := ⟨⟨(2085/8),(523/2),(13/25),ActualS8Row258.job0.block.lo,ActualS8Row258.job0.block.hi,(1508544529166666666666669274823/1924981760000000000000003328000),oddAmplitude ActualS8Row258.row ActualS8Row258.job0.block.lo,1,false,0,0,0⟩,false⟩
private theorem check0_3 : tileCheck ActualS8Row258.row ActualS8Row258.job0 (1508544529166666666666669274823/1924981760000000000000003328000) (39/200) t0_3 160=true := by decide +kernel
noncomputable def t0_4 : Tile := ⟨⟨(523/2),(2099/8),(13/25),ActualS8Row258.job0.block.lo,ActualS8Row258.job0.block.hi,(1508544529166666666666669274823/1924981760000000000000003328000),oddAmplitude ActualS8Row258.row ActualS8Row258.job0.block.lo,1,false,0,0,0⟩,false⟩
private theorem check0_4 : tileCheck ActualS8Row258.row ActualS8Row258.job0 (1508544529166666666666669274823/1924981760000000000000003328000) (39/200) t0_4 160=true := by decide +kernel
noncomputable def t0_5 : Tile := ⟨⟨(2099/8),(1053/4),(13/25),ActualS8Row258.job0.block.lo,ActualS8Row258.job0.block.hi,(1508544529166666666666669274823/1924981760000000000000003328000),oddAmplitude ActualS8Row258.row ActualS8Row258.job0.block.lo,1,false,0,0,0⟩,false⟩
private theorem check0_5 : tileCheck ActualS8Row258.row ActualS8Row258.job0 (1508544529166666666666669274823/1924981760000000000000003328000) (39/200) t0_5 160=true := by decide +kernel
noncomputable def t0_6 : Tile := ⟨⟨(1053/4),(2113/8),(13/25),ActualS8Row258.job0.block.lo,ActualS8Row258.job0.block.hi,(1508544529166666666666669274823/1924981760000000000000003328000),oddAmplitude ActualS8Row258.row ActualS8Row258.job0.block.lo,1,false,0,0,0⟩,false⟩
private theorem check0_6 : tileCheck ActualS8Row258.row ActualS8Row258.job0 (1508544529166666666666669274823/1924981760000000000000003328000) (39/200) t0_6 160=true := by decide +kernel
noncomputable def t0_7 : Tile := ⟨⟨(2113/8),265,(13/25),ActualS8Row258.job0.block.lo,ActualS8Row258.job0.block.hi,(1508544529166666666666669274823/1924981760000000000000003328000),oddAmplitude ActualS8Row258.row ActualS8Row258.job0.block.lo,1,false,0,0,0⟩,false⟩
private theorem check0_7 : tileCheck ActualS8Row258.row ActualS8Row258.job0 (1508544529166666666666669274823/1924981760000000000000003328000) (39/200) t0_7 160=true := by decide +kernel
theorem paid0 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row258.row ActualS8Row258.job0 := by
  apply paid_list pe rosser ActualS8Row258.row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 ActualS8Row258.job0 (1508544529166666666666669274823/1924981760000000000000003328000) (39/200) 265 [t0_0, t0_1, t0_2, t0_3, t0_4, t0_5, t0_6, t0_7] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check0_0
  rcases hs with rfl | hs
  · exact check0_1
  rcases hs with rfl | hs
  · exact check0_2
  rcases hs with rfl | hs
  · exact check0_3
  rcases hs with rfl | hs
  · exact check0_4
  rcases hs with rfl | hs
  · exact check0_5
  rcases hs with rfl | hs
  · exact check0_6
  subst s
  exact check0_7
#print axioms paid0
noncomputable def t1_0 : Tile := ⟨⟨258,(2071/8),(13/25),ActualS8Row258.job1.block.lo,ActualS8Row258.job1.block.hi,(250987245833333333333333767283/320830293333333333333333888000),oddAmplitude ActualS8Row258.row ActualS8Row258.job1.block.lo,1,false,0,0,0⟩,false⟩
private theorem check1_0 : tileCheck ActualS8Row258.row ActualS8Row258.job1 (250987245833333333333333767283/320830293333333333333333888000) (379418350833333333333333989177/1924981760000000000000003328000) t1_0 160=true := by decide +kernel
noncomputable def t1_1 : Tile := ⟨⟨(2071/8),(1039/4),(13/25),ActualS8Row258.job1.block.lo,ActualS8Row258.job1.block.hi,(250987245833333333333333767283/320830293333333333333333888000),oddAmplitude ActualS8Row258.row ActualS8Row258.job1.block.lo,1,false,0,0,0⟩,false⟩
private theorem check1_1 : tileCheck ActualS8Row258.row ActualS8Row258.job1 (250987245833333333333333767283/320830293333333333333333888000) (379418350833333333333333989177/1924981760000000000000003328000) t1_1 160=true := by decide +kernel
noncomputable def t1_2 : Tile := ⟨⟨(1039/4),(2085/8),(13/25),ActualS8Row258.job1.block.lo,ActualS8Row258.job1.block.hi,(250987245833333333333333767283/320830293333333333333333888000),oddAmplitude ActualS8Row258.row ActualS8Row258.job1.block.lo,1,false,0,0,0⟩,false⟩
private theorem check1_2 : tileCheck ActualS8Row258.row ActualS8Row258.job1 (250987245833333333333333767283/320830293333333333333333888000) (379418350833333333333333989177/1924981760000000000000003328000) t1_2 160=true := by decide +kernel
noncomputable def t1_3 : Tile := ⟨⟨(2085/8),(523/2),(13/25),ActualS8Row258.job1.block.lo,ActualS8Row258.job1.block.hi,(250987245833333333333333767283/320830293333333333333333888000),oddAmplitude ActualS8Row258.row ActualS8Row258.job1.block.lo,1,false,0,0,0⟩,false⟩
private theorem check1_3 : tileCheck ActualS8Row258.row ActualS8Row258.job1 (250987245833333333333333767283/320830293333333333333333888000) (379418350833333333333333989177/1924981760000000000000003328000) t1_3 160=true := by decide +kernel
noncomputable def t1_4 : Tile := ⟨⟨(523/2),(2099/8),(13/25),ActualS8Row258.job1.block.lo,ActualS8Row258.job1.block.hi,(250987245833333333333333767283/320830293333333333333333888000),oddAmplitude ActualS8Row258.row ActualS8Row258.job1.block.lo,1,false,0,0,0⟩,false⟩
private theorem check1_4 : tileCheck ActualS8Row258.row ActualS8Row258.job1 (250987245833333333333333767283/320830293333333333333333888000) (379418350833333333333333989177/1924981760000000000000003328000) t1_4 160=true := by decide +kernel
noncomputable def t1_5 : Tile := ⟨⟨(2099/8),(1053/4),(13/25),ActualS8Row258.job1.block.lo,ActualS8Row258.job1.block.hi,(250987245833333333333333767283/320830293333333333333333888000),oddAmplitude ActualS8Row258.row ActualS8Row258.job1.block.lo,1,false,0,0,0⟩,false⟩
private theorem check1_5 : tileCheck ActualS8Row258.row ActualS8Row258.job1 (250987245833333333333333767283/320830293333333333333333888000) (379418350833333333333333989177/1924981760000000000000003328000) t1_5 160=true := by decide +kernel
noncomputable def t1_6 : Tile := ⟨⟨(1053/4),(2113/8),(13/25),ActualS8Row258.job1.block.lo,ActualS8Row258.job1.block.hi,(250987245833333333333333767283/320830293333333333333333888000),oddAmplitude ActualS8Row258.row ActualS8Row258.job1.block.lo,1,false,0,0,0⟩,false⟩
private theorem check1_6 : tileCheck ActualS8Row258.row ActualS8Row258.job1 (250987245833333333333333767283/320830293333333333333333888000) (379418350833333333333333989177/1924981760000000000000003328000) t1_6 160=true := by decide +kernel
noncomputable def t1_7 : Tile := ⟨⟨(2113/8),265,(13/25),ActualS8Row258.job1.block.lo,ActualS8Row258.job1.block.hi,(250987245833333333333333767283/320830293333333333333333888000),oddAmplitude ActualS8Row258.row ActualS8Row258.job1.block.lo,1,false,0,0,0⟩,false⟩
private theorem check1_7 : tileCheck ActualS8Row258.row ActualS8Row258.job1 (250987245833333333333333767283/320830293333333333333333888000) (379418350833333333333333989177/1924981760000000000000003328000) t1_7 160=true := by decide +kernel
theorem paid1 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row258.row ActualS8Row258.job1 := by
  apply paid_list pe rosser ActualS8Row258.row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 ActualS8Row258.job1 (250987245833333333333333767283/320830293333333333333333888000) (379418350833333333333333989177/1924981760000000000000003328000) 265 [t1_0, t1_1, t1_2, t1_3, t1_4, t1_5, t1_6, t1_7] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check1_0
  rcases hs with rfl | hs
  · exact check1_1
  rcases hs with rfl | hs
  · exact check1_2
  rcases hs with rfl | hs
  · exact check1_3
  rcases hs with rfl | hs
  · exact check1_4
  rcases hs with rfl | hs
  · exact check1_5
  rcases hs with rfl | hs
  · exact check1_6
  subst s
  exact check1_7
#print axioms paid1
noncomputable def t64_0 : Tile := ⟨⟨258,(2071/8),(13/25),ActualS8Row258.job64.block.lo,ActualS8Row258.job64.block.hi,(32739904166666666666666725153/120311360000000000000000208000),oddAmplitude ActualS8Row258.row ActualS8Row258.job64.block.lo,2,true,0,0,0⟩,true⟩
private theorem check64_0 : tileCheck ActualS8Row258.row ActualS8Row258.job64 (32739904166666666666666725153/120311360000000000000000208000) (29269384166666666666666719153/240622720000000000000000416000) t64_0 160=true := by decide +kernel
noncomputable def t64_1 : Tile := ⟨⟨(2071/8),(1039/4),(13/25),ActualS8Row258.job64.block.lo,ActualS8Row258.job64.block.hi,(32739904166666666666666725153/120311360000000000000000208000),oddAmplitude ActualS8Row258.row ActualS8Row258.job64.block.lo,2,true,0,0,0⟩,true⟩
private theorem check64_1 : tileCheck ActualS8Row258.row ActualS8Row258.job64 (32739904166666666666666725153/120311360000000000000000208000) (29269384166666666666666719153/240622720000000000000000416000) t64_1 160=true := by decide +kernel
noncomputable def t64_2 : Tile := ⟨⟨(1039/4),(2085/8),(13/25),ActualS8Row258.job64.block.lo,ActualS8Row258.job64.block.hi,(32739904166666666666666725153/120311360000000000000000208000),oddAmplitude ActualS8Row258.row ActualS8Row258.job64.block.lo,2,true,0,0,0⟩,true⟩
private theorem check64_2 : tileCheck ActualS8Row258.row ActualS8Row258.job64 (32739904166666666666666725153/120311360000000000000000208000) (29269384166666666666666719153/240622720000000000000000416000) t64_2 160=true := by decide +kernel
noncomputable def t64_3 : Tile := ⟨⟨(2085/8),(523/2),(13/25),ActualS8Row258.job64.block.lo,ActualS8Row258.job64.block.hi,(32739904166666666666666725153/120311360000000000000000208000),oddAmplitude ActualS8Row258.row ActualS8Row258.job64.block.lo,2,true,0,0,0⟩,true⟩
private theorem check64_3 : tileCheck ActualS8Row258.row ActualS8Row258.job64 (32739904166666666666666725153/120311360000000000000000208000) (29269384166666666666666719153/240622720000000000000000416000) t64_3 160=true := by decide +kernel
noncomputable def t64_4 : Tile := ⟨⟨(523/2),(2099/8),(13/25),ActualS8Row258.job64.block.lo,ActualS8Row258.job64.block.hi,(32739904166666666666666725153/120311360000000000000000208000),oddAmplitude ActualS8Row258.row ActualS8Row258.job64.block.lo,2,true,0,0,0⟩,true⟩
private theorem check64_4 : tileCheck ActualS8Row258.row ActualS8Row258.job64 (32739904166666666666666725153/120311360000000000000000208000) (29269384166666666666666719153/240622720000000000000000416000) t64_4 160=true := by decide +kernel
noncomputable def t64_5 : Tile := ⟨⟨(2099/8),(1053/4),(13/25),ActualS8Row258.job64.block.lo,ActualS8Row258.job64.block.hi,(32739904166666666666666725153/120311360000000000000000208000),oddAmplitude ActualS8Row258.row ActualS8Row258.job64.block.lo,2,true,0,0,0⟩,true⟩
private theorem check64_5 : tileCheck ActualS8Row258.row ActualS8Row258.job64 (32739904166666666666666725153/120311360000000000000000208000) (29269384166666666666666719153/240622720000000000000000416000) t64_5 160=true := by decide +kernel
noncomputable def t64_6 : Tile := ⟨⟨(1053/4),(2113/8),(13/25),ActualS8Row258.job64.block.lo,ActualS8Row258.job64.block.hi,(32739904166666666666666725153/120311360000000000000000208000),oddAmplitude ActualS8Row258.row ActualS8Row258.job64.block.lo,2,true,0,0,0⟩,true⟩
private theorem check64_6 : tileCheck ActualS8Row258.row ActualS8Row258.job64 (32739904166666666666666725153/120311360000000000000000208000) (29269384166666666666666719153/240622720000000000000000416000) t64_6 160=true := by decide +kernel
noncomputable def t64_7 : Tile := ⟨⟨(2113/8),265,(13/25),ActualS8Row258.job64.block.lo,ActualS8Row258.job64.block.hi,(32739904166666666666666725153/120311360000000000000000208000),oddAmplitude ActualS8Row258.row ActualS8Row258.job64.block.lo,2,true,0,0,0⟩,true⟩
private theorem check64_7 : tileCheck ActualS8Row258.row ActualS8Row258.job64 (32739904166666666666666725153/120311360000000000000000208000) (29269384166666666666666719153/240622720000000000000000416000) t64_7 160=true := by decide +kernel
theorem paid64 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row258.row ActualS8Row258.job64 := by
  apply paid_list pe rosser ActualS8Row258.row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 ActualS8Row258.job64 (32739904166666666666666725153/120311360000000000000000208000) (29269384166666666666666719153/240622720000000000000000416000) 265 [t64_0, t64_1, t64_2, t64_3, t64_4, t64_5, t64_6, t64_7] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check64_0
  rcases hs with rfl | hs
  · exact check64_1
  rcases hs with rfl | hs
  · exact check64_2
  rcases hs with rfl | hs
  · exact check64_3
  rcases hs with rfl | hs
  · exact check64_4
  rcases hs with rfl | hs
  · exact check64_5
  rcases hs with rfl | hs
  · exact check64_6
  subst s
  exact check64_7
#print axioms paid64
noncomputable def t65_0 : Tile := ⟨⟨258,(2071/8),(13/25),ActualS8Row258.job65.block.lo,ActualS8Row258.job65.block.hi,(42779520833333333333333409829/160415146666666666666666944000),oddAmplitude ActualS8Row258.row ActualS8Row258.job65.block.lo,2,true,0,0,0⟩,true⟩
private theorem check65_0 : tileCheck ActualS8Row258.row ActualS8Row258.job65 (42779520833333333333333409829/160415146666666666666666944000) (38152160833333333333333401829/320830293333333333333333888000) t65_0 160=true := by decide +kernel
noncomputable def t65_1 : Tile := ⟨⟨(2071/8),(1039/4),(13/25),ActualS8Row258.job65.block.lo,ActualS8Row258.job65.block.hi,(42779520833333333333333409829/160415146666666666666666944000),oddAmplitude ActualS8Row258.row ActualS8Row258.job65.block.lo,2,true,0,0,0⟩,true⟩
private theorem check65_1 : tileCheck ActualS8Row258.row ActualS8Row258.job65 (42779520833333333333333409829/160415146666666666666666944000) (38152160833333333333333401829/320830293333333333333333888000) t65_1 160=true := by decide +kernel
noncomputable def t65_2 : Tile := ⟨⟨(1039/4),(2085/8),(13/25),ActualS8Row258.job65.block.lo,ActualS8Row258.job65.block.hi,(42779520833333333333333409829/160415146666666666666666944000),oddAmplitude ActualS8Row258.row ActualS8Row258.job65.block.lo,2,true,0,0,0⟩,true⟩
private theorem check65_2 : tileCheck ActualS8Row258.row ActualS8Row258.job65 (42779520833333333333333409829/160415146666666666666666944000) (38152160833333333333333401829/320830293333333333333333888000) t65_2 160=true := by decide +kernel
noncomputable def t65_3 : Tile := ⟨⟨(2085/8),(523/2),(13/25),ActualS8Row258.job65.block.lo,ActualS8Row258.job65.block.hi,(42779520833333333333333409829/160415146666666666666666944000),oddAmplitude ActualS8Row258.row ActualS8Row258.job65.block.lo,2,true,0,0,0⟩,true⟩
private theorem check65_3 : tileCheck ActualS8Row258.row ActualS8Row258.job65 (42779520833333333333333409829/160415146666666666666666944000) (38152160833333333333333401829/320830293333333333333333888000) t65_3 160=true := by decide +kernel
noncomputable def t65_4 : Tile := ⟨⟨(523/2),(2099/8),(13/25),ActualS8Row258.job65.block.lo,ActualS8Row258.job65.block.hi,(42779520833333333333333409829/160415146666666666666666944000),oddAmplitude ActualS8Row258.row ActualS8Row258.job65.block.lo,2,true,0,0,0⟩,true⟩
private theorem check65_4 : tileCheck ActualS8Row258.row ActualS8Row258.job65 (42779520833333333333333409829/160415146666666666666666944000) (38152160833333333333333401829/320830293333333333333333888000) t65_4 160=true := by decide +kernel
noncomputable def t65_5 : Tile := ⟨⟨(2099/8),(1053/4),(13/25),ActualS8Row258.job65.block.lo,ActualS8Row258.job65.block.hi,(42779520833333333333333409829/160415146666666666666666944000),oddAmplitude ActualS8Row258.row ActualS8Row258.job65.block.lo,2,true,0,0,0⟩,true⟩
private theorem check65_5 : tileCheck ActualS8Row258.row ActualS8Row258.job65 (42779520833333333333333409829/160415146666666666666666944000) (38152160833333333333333401829/320830293333333333333333888000) t65_5 160=true := by decide +kernel
noncomputable def t65_6 : Tile := ⟨⟨(1053/4),(2113/8),(13/25),ActualS8Row258.job65.block.lo,ActualS8Row258.job65.block.hi,(42779520833333333333333409829/160415146666666666666666944000),oddAmplitude ActualS8Row258.row ActualS8Row258.job65.block.lo,2,true,0,0,0⟩,true⟩
private theorem check65_6 : tileCheck ActualS8Row258.row ActualS8Row258.job65 (42779520833333333333333409829/160415146666666666666666944000) (38152160833333333333333401829/320830293333333333333333888000) t65_6 160=true := by decide +kernel
noncomputable def t65_7 : Tile := ⟨⟨(2113/8),265,(13/25),ActualS8Row258.job65.block.lo,ActualS8Row258.job65.block.hi,(42779520833333333333333409829/160415146666666666666666944000),oddAmplitude ActualS8Row258.row ActualS8Row258.job65.block.lo,2,true,0,0,0⟩,true⟩
private theorem check65_7 : tileCheck ActualS8Row258.row ActualS8Row258.job65 (42779520833333333333333409829/160415146666666666666666944000) (38152160833333333333333401829/320830293333333333333333888000) t65_7 160=true := by decide +kernel
theorem paid65 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row258.row ActualS8Row258.job65 := by
  apply paid_list pe rosser ActualS8Row258.row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 ActualS8Row258.job65 (42779520833333333333333409829/160415146666666666666666944000) (38152160833333333333333401829/320830293333333333333333888000) 265 [t65_0, t65_1, t65_2, t65_3, t65_4, t65_5, t65_6, t65_7] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check65_0
  rcases hs with rfl | hs
  · exact check65_1
  rcases hs with rfl | hs
  · exact check65_2
  rcases hs with rfl | hs
  · exact check65_3
  rcases hs with rfl | hs
  · exact check65_4
  rcases hs with rfl | hs
  · exact check65_5
  rcases hs with rfl | hs
  · exact check65_6
  subst s
  exact check65_7
#print axioms paid65
end ClosedCusp.S8Odd258Part0
