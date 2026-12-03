import S8.SmoothOriginal
import S8.RealRows.ActualS8Row247
namespace ClosedCusp.S8Odd247Part4
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 S8SmoothMoments
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def t64_0 : Tile := ⟨⟨247,(991/4),(13/25),ActualS8Row247.job64.block.lo,ActualS8Row247.job64.block.hi,(32739904166666666666666725153/120311360000000000000000208000),oddAmplitude ActualS8Row247.row ActualS8Row247.job64.block.lo,2,true,0,0,0⟩,true⟩
private theorem check64_0 : tileCheck ActualS8Row247.row ActualS8Row247.job64 (32739904166666666666666725153/120311360000000000000000208000) (29269384166666666666666719153/240622720000000000000000416000) t64_0 160=true := by decide +kernel
noncomputable def t64_1 : Tile := ⟨⟨(991/4),(497/2),(13/25),ActualS8Row247.job64.block.lo,ActualS8Row247.job64.block.hi,(32739904166666666666666725153/120311360000000000000000208000),oddAmplitude ActualS8Row247.row ActualS8Row247.job64.block.lo,2,true,0,0,0⟩,true⟩
private theorem check64_1 : tileCheck ActualS8Row247.row ActualS8Row247.job64 (32739904166666666666666725153/120311360000000000000000208000) (29269384166666666666666719153/240622720000000000000000416000) t64_1 160=true := by decide +kernel
noncomputable def t64_2 : Tile := ⟨⟨(497/2),(997/4),(13/25),ActualS8Row247.job64.block.lo,ActualS8Row247.job64.block.hi,(32739904166666666666666725153/120311360000000000000000208000),oddAmplitude ActualS8Row247.row ActualS8Row247.job64.block.lo,2,true,0,0,0⟩,true⟩
private theorem check64_2 : tileCheck ActualS8Row247.row ActualS8Row247.job64 (32739904166666666666666725153/120311360000000000000000208000) (29269384166666666666666719153/240622720000000000000000416000) t64_2 160=true := by decide +kernel
noncomputable def t64_3 : Tile := ⟨⟨(997/4),250,(13/25),ActualS8Row247.job64.block.lo,ActualS8Row247.job64.block.hi,(32739904166666666666666725153/120311360000000000000000208000),oddAmplitude ActualS8Row247.row ActualS8Row247.job64.block.lo,2,true,0,0,0⟩,true⟩
private theorem check64_3 : tileCheck ActualS8Row247.row ActualS8Row247.job64 (32739904166666666666666725153/120311360000000000000000208000) (29269384166666666666666719153/240622720000000000000000416000) t64_3 160=true := by decide +kernel
theorem paid64 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row247.row ActualS8Row247.job64 := by
  apply paid_list pe rosser ActualS8Row247.row (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2 ActualS8Row247.job64 (32739904166666666666666725153/120311360000000000000000208000) (29269384166666666666666719153/240622720000000000000000416000) 250 [t64_0, t64_1, t64_2, t64_3] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check64_0
  rcases hs with rfl | hs
  · exact check64_1
  rcases hs with rfl | hs
  · exact check64_2
  subst s
  exact check64_3
#print axioms paid64
noncomputable def t65_0 : Tile := ⟨⟨247,(991/4),(13/25),ActualS8Row247.job65.block.lo,ActualS8Row247.job65.block.hi,(42779520833333333333333409829/160415146666666666666666944000),oddAmplitude ActualS8Row247.row ActualS8Row247.job65.block.lo,2,true,0,0,0⟩,true⟩
private theorem check65_0 : tileCheck ActualS8Row247.row ActualS8Row247.job65 (42779520833333333333333409829/160415146666666666666666944000) (38152160833333333333333401829/320830293333333333333333888000) t65_0 160=true := by decide +kernel
noncomputable def t65_1 : Tile := ⟨⟨(991/4),(497/2),(13/25),ActualS8Row247.job65.block.lo,ActualS8Row247.job65.block.hi,(42779520833333333333333409829/160415146666666666666666944000),oddAmplitude ActualS8Row247.row ActualS8Row247.job65.block.lo,2,true,0,0,0⟩,true⟩
private theorem check65_1 : tileCheck ActualS8Row247.row ActualS8Row247.job65 (42779520833333333333333409829/160415146666666666666666944000) (38152160833333333333333401829/320830293333333333333333888000) t65_1 160=true := by decide +kernel
noncomputable def t65_2 : Tile := ⟨⟨(497/2),(997/4),(13/25),ActualS8Row247.job65.block.lo,ActualS8Row247.job65.block.hi,(42779520833333333333333409829/160415146666666666666666944000),oddAmplitude ActualS8Row247.row ActualS8Row247.job65.block.lo,2,true,0,0,0⟩,true⟩
private theorem check65_2 : tileCheck ActualS8Row247.row ActualS8Row247.job65 (42779520833333333333333409829/160415146666666666666666944000) (38152160833333333333333401829/320830293333333333333333888000) t65_2 160=true := by decide +kernel
noncomputable def t65_3 : Tile := ⟨⟨(997/4),250,(13/25),ActualS8Row247.job65.block.lo,ActualS8Row247.job65.block.hi,(42779520833333333333333409829/160415146666666666666666944000),oddAmplitude ActualS8Row247.row ActualS8Row247.job65.block.lo,2,true,0,0,0⟩,true⟩
private theorem check65_3 : tileCheck ActualS8Row247.row ActualS8Row247.job65 (42779520833333333333333409829/160415146666666666666666944000) (38152160833333333333333401829/320830293333333333333333888000) t65_3 160=true := by decide +kernel
theorem paid65 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row247.row ActualS8Row247.job65 := by
  apply paid_list pe rosser ActualS8Row247.row (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2 ActualS8Row247.job65 (42779520833333333333333409829/160415146666666666666666944000) (38152160833333333333333401829/320830293333333333333333888000) 250 [t65_0, t65_1, t65_2, t65_3] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check65_0
  rcases hs with rfl | hs
  · exact check65_1
  rcases hs with rfl | hs
  · exact check65_2
  subst s
  exact check65_3
#print axioms paid65
noncomputable def t66_0 : Tile := ⟨⟨247,(991/4),(13/25),ActualS8Row247.job66.block.lo,ActualS8Row247.job66.block.hi,(61933282166666666666666777581/240622720000000000000000416000),oddAmplitude ActualS8Row247.row ActualS8Row247.job66.block.lo,2,true,0,0,0⟩,true⟩
private theorem check66_0 : tileCheck ActualS8Row247.row ActualS8Row247.job66 (61933282166666666666666777581/240622720000000000000000416000) (55917714166666666666666767181/481245440000000000000000832000) t66_0 160=true := by decide +kernel
noncomputable def t66_1 : Tile := ⟨⟨(991/4),(497/2),(13/25),ActualS8Row247.job66.block.lo,ActualS8Row247.job66.block.hi,(61933282166666666666666777581/240622720000000000000000416000),oddAmplitude ActualS8Row247.row ActualS8Row247.job66.block.lo,2,true,0,0,0⟩,true⟩
private theorem check66_1 : tileCheck ActualS8Row247.row ActualS8Row247.job66 (61933282166666666666666777581/240622720000000000000000416000) (55917714166666666666666767181/481245440000000000000000832000) t66_1 160=true := by decide +kernel
noncomputable def t66_2 : Tile := ⟨⟨(497/2),(997/4),(13/25),ActualS8Row247.job66.block.lo,ActualS8Row247.job66.block.hi,(61933282166666666666666777581/240622720000000000000000416000),oddAmplitude ActualS8Row247.row ActualS8Row247.job66.block.lo,2,true,0,0,0⟩,true⟩
private theorem check66_2 : tileCheck ActualS8Row247.row ActualS8Row247.job66 (61933282166666666666666777581/240622720000000000000000416000) (55917714166666666666666767181/481245440000000000000000832000) t66_2 160=true := by decide +kernel
noncomputable def t66_3 : Tile := ⟨⟨(997/4),250,(13/25),ActualS8Row247.job66.block.lo,ActualS8Row247.job66.block.hi,(61933282166666666666666777581/240622720000000000000000416000),oddAmplitude ActualS8Row247.row ActualS8Row247.job66.block.lo,2,true,0,0,0⟩,true⟩
private theorem check66_3 : tileCheck ActualS8Row247.row ActualS8Row247.job66 (61933282166666666666666777581/240622720000000000000000416000) (55917714166666666666666767181/481245440000000000000000832000) t66_3 160=true := by decide +kernel
theorem paid66 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row247.row ActualS8Row247.job66 := by
  apply paid_list pe rosser ActualS8Row247.row (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2 ActualS8Row247.job66 (61933282166666666666666777581/240622720000000000000000416000) (55917714166666666666666767181/481245440000000000000000832000) 250 [t66_0, t66_1, t66_2, t66_3] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check66_0
  rcases hs with rfl | hs
  · exact check66_1
  rcases hs with rfl | hs
  · exact check66_2
  subst s
  exact check66_3
#print axioms paid66
noncomputable def t67_0 : Tile := ⟨⟨247,(991/4),(13/25),ActualS8Row247.job67.block.lo,ActualS8Row247.job67.block.hi,(121245510166666666666666884037/481245440000000000000000832000),oddAmplitude ActualS8Row247.row ActualS8Row247.job67.block.lo,2,true,0,0,0⟩,true⟩
private theorem check67_0 : tileCheck ActualS8Row247.row ActualS8Row247.job67 (121245510166666666666666884037/481245440000000000000000832000) (109214374166666666666666863237/962490880000000000000001664000) t67_0 160=true := by decide +kernel
noncomputable def t67_1 : Tile := ⟨⟨(991/4),(497/2),(13/25),ActualS8Row247.job67.block.lo,ActualS8Row247.job67.block.hi,(121245510166666666666666884037/481245440000000000000000832000),oddAmplitude ActualS8Row247.row ActualS8Row247.job67.block.lo,2,true,0,0,0⟩,true⟩
private theorem check67_1 : tileCheck ActualS8Row247.row ActualS8Row247.job67 (121245510166666666666666884037/481245440000000000000000832000) (109214374166666666666666863237/962490880000000000000001664000) t67_1 160=true := by decide +kernel
noncomputable def t67_2 : Tile := ⟨⟨(497/2),(997/4),(13/25),ActualS8Row247.job67.block.lo,ActualS8Row247.job67.block.hi,(121245510166666666666666884037/481245440000000000000000832000),oddAmplitude ActualS8Row247.row ActualS8Row247.job67.block.lo,2,true,0,0,0⟩,true⟩
private theorem check67_2 : tileCheck ActualS8Row247.row ActualS8Row247.job67 (121245510166666666666666884037/481245440000000000000000832000) (109214374166666666666666863237/962490880000000000000001664000) t67_2 160=true := by decide +kernel
noncomputable def t67_3 : Tile := ⟨⟨(997/4),250,(13/25),ActualS8Row247.job67.block.lo,ActualS8Row247.job67.block.hi,(121245510166666666666666884037/481245440000000000000000832000),oddAmplitude ActualS8Row247.row ActualS8Row247.job67.block.lo,2,true,0,0,0⟩,true⟩
private theorem check67_3 : tileCheck ActualS8Row247.row ActualS8Row247.job67 (121245510166666666666666884037/481245440000000000000000832000) (109214374166666666666666863237/962490880000000000000001664000) t67_3 160=true := by decide +kernel
theorem paid67 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row247.row ActualS8Row247.job67 := by
  apply paid_list pe rosser ActualS8Row247.row (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2 ActualS8Row247.job67 (121245510166666666666666884037/481245440000000000000000832000) (109214374166666666666666863237/962490880000000000000001664000) 250 [t67_0, t67_1, t67_2, t67_3] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check67_0
  rcases hs with rfl | hs
  · exact check67_1
  rcases hs with rfl | hs
  · exact check67_2
  subst s
  exact check67_3
#print axioms paid67
end ClosedCusp.S8Odd247Part4
