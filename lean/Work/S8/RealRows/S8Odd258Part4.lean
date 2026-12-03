import S8.SmoothOriginal
import S8.RealRows.ActualS8Row258
namespace ClosedCusp.S8Odd258Part4
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 S8SmoothMoments
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def t66_0 : Tile := ⟨⟨258,(2071/8),(13/25),ActualS8Row258.job66.block.lo,ActualS8Row258.job66.block.hi,(61933282166666666666666777581/240622720000000000000000416000),oddAmplitude ActualS8Row258.row ActualS8Row258.job66.block.lo,2,true,0,0,0⟩,true⟩
private theorem check66_0 : tileCheck ActualS8Row258.row ActualS8Row258.job66 (61933282166666666666666777581/240622720000000000000000416000) (55917714166666666666666767181/481245440000000000000000832000) t66_0 160=true := by decide +kernel
noncomputable def t66_1 : Tile := ⟨⟨(2071/8),(1039/4),(13/25),ActualS8Row258.job66.block.lo,ActualS8Row258.job66.block.hi,(61933282166666666666666777581/240622720000000000000000416000),oddAmplitude ActualS8Row258.row ActualS8Row258.job66.block.lo,2,true,0,0,0⟩,true⟩
private theorem check66_1 : tileCheck ActualS8Row258.row ActualS8Row258.job66 (61933282166666666666666777581/240622720000000000000000416000) (55917714166666666666666767181/481245440000000000000000832000) t66_1 160=true := by decide +kernel
noncomputable def t66_2 : Tile := ⟨⟨(1039/4),(2085/8),(13/25),ActualS8Row258.job66.block.lo,ActualS8Row258.job66.block.hi,(61933282166666666666666777581/240622720000000000000000416000),oddAmplitude ActualS8Row258.row ActualS8Row258.job66.block.lo,2,true,0,0,0⟩,true⟩
private theorem check66_2 : tileCheck ActualS8Row258.row ActualS8Row258.job66 (61933282166666666666666777581/240622720000000000000000416000) (55917714166666666666666767181/481245440000000000000000832000) t66_2 160=true := by decide +kernel
noncomputable def t66_3 : Tile := ⟨⟨(2085/8),(523/2),(13/25),ActualS8Row258.job66.block.lo,ActualS8Row258.job66.block.hi,(61933282166666666666666777581/240622720000000000000000416000),oddAmplitude ActualS8Row258.row ActualS8Row258.job66.block.lo,2,true,0,0,0⟩,true⟩
private theorem check66_3 : tileCheck ActualS8Row258.row ActualS8Row258.job66 (61933282166666666666666777581/240622720000000000000000416000) (55917714166666666666666767181/481245440000000000000000832000) t66_3 160=true := by decide +kernel
noncomputable def t66_4 : Tile := ⟨⟨(523/2),(2099/8),(13/25),ActualS8Row258.job66.block.lo,ActualS8Row258.job66.block.hi,(61933282166666666666666777581/240622720000000000000000416000),oddAmplitude ActualS8Row258.row ActualS8Row258.job66.block.lo,2,true,0,0,0⟩,true⟩
private theorem check66_4 : tileCheck ActualS8Row258.row ActualS8Row258.job66 (61933282166666666666666777581/240622720000000000000000416000) (55917714166666666666666767181/481245440000000000000000832000) t66_4 160=true := by decide +kernel
noncomputable def t66_5 : Tile := ⟨⟨(2099/8),(1053/4),(13/25),ActualS8Row258.job66.block.lo,ActualS8Row258.job66.block.hi,(61933282166666666666666777581/240622720000000000000000416000),oddAmplitude ActualS8Row258.row ActualS8Row258.job66.block.lo,2,true,0,0,0⟩,true⟩
private theorem check66_5 : tileCheck ActualS8Row258.row ActualS8Row258.job66 (61933282166666666666666777581/240622720000000000000000416000) (55917714166666666666666767181/481245440000000000000000832000) t66_5 160=true := by decide +kernel
noncomputable def t66_6 : Tile := ⟨⟨(1053/4),(2113/8),(13/25),ActualS8Row258.job66.block.lo,ActualS8Row258.job66.block.hi,(61933282166666666666666777581/240622720000000000000000416000),oddAmplitude ActualS8Row258.row ActualS8Row258.job66.block.lo,2,true,0,0,0⟩,true⟩
private theorem check66_6 : tileCheck ActualS8Row258.row ActualS8Row258.job66 (61933282166666666666666777581/240622720000000000000000416000) (55917714166666666666666767181/481245440000000000000000832000) t66_6 160=true := by decide +kernel
noncomputable def t66_7 : Tile := ⟨⟨(2113/8),265,(13/25),ActualS8Row258.job66.block.lo,ActualS8Row258.job66.block.hi,(61933282166666666666666777581/240622720000000000000000416000),oddAmplitude ActualS8Row258.row ActualS8Row258.job66.block.lo,2,true,0,0,0⟩,true⟩
private theorem check66_7 : tileCheck ActualS8Row258.row ActualS8Row258.job66 (61933282166666666666666777581/240622720000000000000000416000) (55917714166666666666666767181/481245440000000000000000832000) t66_7 160=true := by decide +kernel
theorem paid66 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row258.row ActualS8Row258.job66 := by
  apply paid_list pe rosser ActualS8Row258.row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 ActualS8Row258.job66 (61933282166666666666666777581/240622720000000000000000416000) (55917714166666666666666767181/481245440000000000000000832000) 265 [t66_0, t66_1, t66_2, t66_3, t66_4, t66_5, t66_6, t66_7] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check66_0
  rcases hs with rfl | hs
  · exact check66_1
  rcases hs with rfl | hs
  · exact check66_2
  rcases hs with rfl | hs
  · exact check66_3
  rcases hs with rfl | hs
  · exact check66_4
  rcases hs with rfl | hs
  · exact check66_5
  rcases hs with rfl | hs
  · exact check66_6
  subst s
  exact check66_7
#print axioms paid66
noncomputable def t67_0 : Tile := ⟨⟨258,(2071/8),(13/25),ActualS8Row258.job67.block.lo,ActualS8Row258.job67.block.hi,(121245510166666666666666884037/481245440000000000000000832000),oddAmplitude ActualS8Row258.row ActualS8Row258.job67.block.lo,2,true,0,0,0⟩,true⟩
private theorem check67_0 : tileCheck ActualS8Row258.row ActualS8Row258.job67 (121245510166666666666666884037/481245440000000000000000832000) (109214374166666666666666863237/962490880000000000000001664000) t67_0 160=true := by decide +kernel
noncomputable def t67_1 : Tile := ⟨⟨(2071/8),(1039/4),(13/25),ActualS8Row258.job67.block.lo,ActualS8Row258.job67.block.hi,(121245510166666666666666884037/481245440000000000000000832000),oddAmplitude ActualS8Row258.row ActualS8Row258.job67.block.lo,2,true,0,0,0⟩,true⟩
private theorem check67_1 : tileCheck ActualS8Row258.row ActualS8Row258.job67 (121245510166666666666666884037/481245440000000000000000832000) (109214374166666666666666863237/962490880000000000000001664000) t67_1 160=true := by decide +kernel
noncomputable def t67_2 : Tile := ⟨⟨(1039/4),(2085/8),(13/25),ActualS8Row258.job67.block.lo,ActualS8Row258.job67.block.hi,(121245510166666666666666884037/481245440000000000000000832000),oddAmplitude ActualS8Row258.row ActualS8Row258.job67.block.lo,2,true,0,0,0⟩,true⟩
private theorem check67_2 : tileCheck ActualS8Row258.row ActualS8Row258.job67 (121245510166666666666666884037/481245440000000000000000832000) (109214374166666666666666863237/962490880000000000000001664000) t67_2 160=true := by decide +kernel
noncomputable def t67_3 : Tile := ⟨⟨(2085/8),(523/2),(13/25),ActualS8Row258.job67.block.lo,ActualS8Row258.job67.block.hi,(121245510166666666666666884037/481245440000000000000000832000),oddAmplitude ActualS8Row258.row ActualS8Row258.job67.block.lo,2,true,0,0,0⟩,true⟩
private theorem check67_3 : tileCheck ActualS8Row258.row ActualS8Row258.job67 (121245510166666666666666884037/481245440000000000000000832000) (109214374166666666666666863237/962490880000000000000001664000) t67_3 160=true := by decide +kernel
noncomputable def t67_4 : Tile := ⟨⟨(523/2),(2099/8),(13/25),ActualS8Row258.job67.block.lo,ActualS8Row258.job67.block.hi,(121245510166666666666666884037/481245440000000000000000832000),oddAmplitude ActualS8Row258.row ActualS8Row258.job67.block.lo,2,true,0,0,0⟩,true⟩
private theorem check67_4 : tileCheck ActualS8Row258.row ActualS8Row258.job67 (121245510166666666666666884037/481245440000000000000000832000) (109214374166666666666666863237/962490880000000000000001664000) t67_4 160=true := by decide +kernel
noncomputable def t67_5 : Tile := ⟨⟨(2099/8),(1053/4),(13/25),ActualS8Row258.job67.block.lo,ActualS8Row258.job67.block.hi,(121245510166666666666666884037/481245440000000000000000832000),oddAmplitude ActualS8Row258.row ActualS8Row258.job67.block.lo,2,true,0,0,0⟩,true⟩
private theorem check67_5 : tileCheck ActualS8Row258.row ActualS8Row258.job67 (121245510166666666666666884037/481245440000000000000000832000) (109214374166666666666666863237/962490880000000000000001664000) t67_5 160=true := by decide +kernel
noncomputable def t67_6 : Tile := ⟨⟨(1053/4),(2113/8),(13/25),ActualS8Row258.job67.block.lo,ActualS8Row258.job67.block.hi,(121245510166666666666666884037/481245440000000000000000832000),oddAmplitude ActualS8Row258.row ActualS8Row258.job67.block.lo,2,true,0,0,0⟩,true⟩
private theorem check67_6 : tileCheck ActualS8Row258.row ActualS8Row258.job67 (121245510166666666666666884037/481245440000000000000000832000) (109214374166666666666666863237/962490880000000000000001664000) t67_6 160=true := by decide +kernel
noncomputable def t67_7 : Tile := ⟨⟨(2113/8),265,(13/25),ActualS8Row258.job67.block.lo,ActualS8Row258.job67.block.hi,(121245510166666666666666884037/481245440000000000000000832000),oddAmplitude ActualS8Row258.row ActualS8Row258.job67.block.lo,2,true,0,0,0⟩,true⟩
private theorem check67_7 : tileCheck ActualS8Row258.row ActualS8Row258.job67 (121245510166666666666666884037/481245440000000000000000832000) (109214374166666666666666863237/962490880000000000000001664000) t67_7 160=true := by decide +kernel
theorem paid67 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row258.row ActualS8Row258.job67 := by
  apply paid_list pe rosser ActualS8Row258.row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 ActualS8Row258.job67 (121245510166666666666666884037/481245440000000000000000832000) (109214374166666666666666863237/962490880000000000000001664000) 265 [t67_0, t67_1, t67_2, t67_3, t67_4, t67_5, t67_6, t67_7] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check67_0
  rcases hs with rfl | hs
  · exact check67_1
  rcases hs with rfl | hs
  · exact check67_2
  rcases hs with rfl | hs
  · exact check67_3
  rcases hs with rfl | hs
  · exact check67_4
  rcases hs with rfl | hs
  · exact check67_5
  rcases hs with rfl | hs
  · exact check67_6
  subst s
  exact check67_7
#print axioms paid67
noncomputable def t68_0 : Tile := ⟨⟨258,(1039/4),(13/25),ActualS8Row258.job68.block.lo,ActualS8Row258.job68.block.hi,(270309055555555555555556041/1113994074074074074074076000),oddAmplitude ActualS8Row258.row ActualS8Row258.job68.block.lo,2,true,0,0,0⟩,true⟩
private theorem check68_0 : tileCheck ActualS8Row258.row ActualS8Row258.job68 (270309055555555555555556041/1113994074074074074074076000) (246743796296296296296296741/2227988148148148148148152000) t68_0 160=true := by decide +kernel
noncomputable def t68_1 : Tile := ⟨⟨(1039/4),(523/2),(13/25),ActualS8Row258.job68.block.lo,ActualS8Row258.job68.block.hi,(270309055555555555555556041/1113994074074074074074076000),oddAmplitude ActualS8Row258.row ActualS8Row258.job68.block.lo,2,true,0,0,0⟩,true⟩
private theorem check68_1 : tileCheck ActualS8Row258.row ActualS8Row258.job68 (270309055555555555555556041/1113994074074074074074076000) (246743796296296296296296741/2227988148148148148148152000) t68_1 160=true := by decide +kernel
noncomputable def t68_2 : Tile := ⟨⟨(523/2),(1053/4),(13/25),ActualS8Row258.job68.block.lo,ActualS8Row258.job68.block.hi,(270309055555555555555556041/1113994074074074074074076000),oddAmplitude ActualS8Row258.row ActualS8Row258.job68.block.lo,2,true,0,0,0⟩,true⟩
private theorem check68_2 : tileCheck ActualS8Row258.row ActualS8Row258.job68 (270309055555555555555556041/1113994074074074074074076000) (246743796296296296296296741/2227988148148148148148152000) t68_2 160=true := by decide +kernel
noncomputable def t68_3 : Tile := ⟨⟨(1053/4),265,(13/25),ActualS8Row258.job68.block.lo,ActualS8Row258.job68.block.hi,(270309055555555555555556041/1113994074074074074074076000),oddAmplitude ActualS8Row258.row ActualS8Row258.job68.block.lo,2,true,0,0,0⟩,true⟩
private theorem check68_3 : tileCheck ActualS8Row258.row ActualS8Row258.job68 (270309055555555555555556041/1113994074074074074074076000) (246743796296296296296296741/2227988148148148148148152000) t68_3 160=true := by decide +kernel
theorem paid68 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row258.row ActualS8Row258.job68 := by
  apply paid_list pe rosser ActualS8Row258.row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 ActualS8Row258.job68 (270309055555555555555556041/1113994074074074074074076000) (246743796296296296296296741/2227988148148148148148152000) 265 [t68_0, t68_1, t68_2, t68_3] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check68_0
  rcases hs with rfl | hs
  · exact check68_1
  rcases hs with rfl | hs
  · exact check68_2
  subst s
  exact check68_3
#print axioms paid68
noncomputable def t69_0 : Tile := ⟨⟨258,(523/2),(13/25),ActualS8Row258.job69.block.lo,ActualS8Row258.job69.block.hi,(53914757833333333333333430531/240622720000000000000000416000),oddAmplitude ActualS8Row258.row ActualS8Row258.job69.block.lo,3,true,0,0,0⟩,true⟩
private theorem check69_0 : tileCheck ActualS8Row258.row ActualS8Row258.job69 (53914757833333333333333430531/240622720000000000000000416000) (50675605833333333333333424931/481245440000000000000000832000) t69_0 160=true := by decide +kernel
noncomputable def t69_1 : Tile := ⟨⟨(523/2),265,(13/25),ActualS8Row258.job69.block.lo,ActualS8Row258.job69.block.hi,(53914757833333333333333430531/240622720000000000000000416000),oddAmplitude ActualS8Row258.row ActualS8Row258.job69.block.lo,3,true,0,0,0⟩,true⟩
private theorem check69_1 : tileCheck ActualS8Row258.row ActualS8Row258.job69 (53914757833333333333333430531/240622720000000000000000416000) (50675605833333333333333424931/481245440000000000000000832000) t69_1 160=true := by decide +kernel
theorem paid69 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row258.row ActualS8Row258.job69 := by
  apply paid_list pe rosser ActualS8Row258.row (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 ActualS8Row258.job69 (53914757833333333333333430531/240622720000000000000000416000) (50675605833333333333333424931/481245440000000000000000832000) 265 [t69_0, t69_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check69_0
  subst s
  exact check69_1
#print axioms paid69
end ClosedCusp.S8Odd258Part4
