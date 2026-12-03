import S8.SmoothOriginal
import S8.RealRows.ActualS8Row306
namespace ClosedCusp.S8Odd306Part4
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 S8SmoothMoments
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def t4_0 : Tile := ⟨⟨306,(631/2),(13/25),ActualS8Row306.job4.block.lo,ActualS8Row306.job4.block.hi,(765431799666666666666667990319/962490880000000000000001664000),oddAmplitude ActualS8Row306.row ActualS8Row306.job4.block.lo,1,false,0,0,0⟩,false⟩
private theorem check4_0 : tileCheck ActualS8Row306.row ActualS8Row306.job4 (765431799666666666666667990319/962490880000000000000001664000) (47216951666666666666666748239/240622720000000000000000416000) t4_0 160=true := by decide +kernel
noncomputable def t4_1 : Tile := ⟨⟨(631/2),325,(13/25),ActualS8Row306.job4.block.lo,ActualS8Row306.job4.block.hi,(765431799666666666666667990319/962490880000000000000001664000),oddAmplitude ActualS8Row306.row ActualS8Row306.job4.block.lo,1,false,0,0,0⟩,false⟩
private theorem check4_1 : tileCheck ActualS8Row306.row ActualS8Row306.job4 (765431799666666666666667990319/962490880000000000000001664000) (47216951666666666666666748239/240622720000000000000000416000) t4_1 160=true := by decide +kernel
theorem paid4 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row306.row ActualS8Row306.job4 := by
  apply paid_list pe rosser ActualS8Row306.row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 ActualS8Row306.job4 (765431799666666666666667990319/962490880000000000000001664000) (47216951666666666666666748239/240622720000000000000000416000) 325 [t4_0, t4_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check4_0
  subst s
  exact check4_1
#print axioms paid4
noncomputable def t5_0 : Tile := ⟨⟨306,(631/2),(13/25),ActualS8Row306.job5.block.lo,ActualS8Row306.job5.block.hi,(1528225157666666666666669309513/1924981760000000000000003328000),oddAmplitude ActualS8Row306.row ActualS8Row306.job5.block.lo,1,false,0,0,0⟩,false⟩
private theorem check5_0 : tileCheck ActualS8Row306.row ActualS8Row306.job5 (1528225157666666666666669309513/1924981760000000000000003328000) (191506248333333333333333664081/962490880000000000000001664000) t5_0 160=true := by decide +kernel
noncomputable def t5_1 : Tile := ⟨⟨(631/2),325,(13/25),ActualS8Row306.job5.block.lo,ActualS8Row306.job5.block.hi,(1528225157666666666666669309513/1924981760000000000000003328000),oddAmplitude ActualS8Row306.row ActualS8Row306.job5.block.lo,1,false,0,0,0⟩,false⟩
private theorem check5_1 : tileCheck ActualS8Row306.row ActualS8Row306.job5 (1528225157666666666666669309513/1924981760000000000000003328000) (191506248333333333333333664081/962490880000000000000001664000) t5_1 160=true := by decide +kernel
theorem paid5 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row306.row ActualS8Row306.job5 := by
  apply paid_list pe rosser ActualS8Row306.row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 ActualS8Row306.job5 (1528225157666666666666669309513/1924981760000000000000003328000) (191506248333333333333333664081/962490880000000000000001664000) 325 [t5_0, t5_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check5_0
  subst s
  exact check5_1
#print axioms paid5
noncomputable def t6_0 : Tile := ⟨⟨306,(631/2),(13/25),ActualS8Row306.job6.block.lo,ActualS8Row306.job6.block.hi,(127132226333333333333333553199/160415146666666666666666944000),oddAmplitude ActualS8Row306.row ActualS8Row306.job6.block.lo,1,false,0,0,0⟩,false⟩
private theorem check6_0 : tileCheck ActualS8Row306.row ActualS8Row306.job6 (127132226333333333333333553199/160415146666666666666666944000) (385650938333333333333333999287/1924981760000000000000003328000) t6_0 160=true := by decide +kernel
noncomputable def t6_1 : Tile := ⟨⟨(631/2),325,(13/25),ActualS8Row306.job6.block.lo,ActualS8Row306.job6.block.hi,(127132226333333333333333553199/160415146666666666666666944000),oddAmplitude ActualS8Row306.row ActualS8Row306.job6.block.lo,1,false,0,0,0⟩,false⟩
private theorem check6_1 : tileCheck ActualS8Row306.row ActualS8Row306.job6 (127132226333333333333333553199/160415146666666666666666944000) (385650938333333333333333999287/1924981760000000000000003328000) t6_1 160=true := by decide +kernel
theorem paid6 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row306.row ActualS8Row306.job6 := by
  apply paid_list pe rosser ActualS8Row306.row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 ActualS8Row306.job6 (127132226333333333333333553199/160415146666666666666666944000) (385650938333333333333333999287/1924981760000000000000003328000) 325 [t6_0, t6_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check6_0
  subst s
  exact check6_1
#print axioms paid6
noncomputable def t7_0 : Tile := ⟨⟨306,(631/2),(13/25),ActualS8Row306.job7.block.lo,ActualS8Row306.job7.block.hi,(763856804333333333333334654469/962490880000000000000001664000),oddAmplitude ActualS8Row306.row ActualS8Row306.job7.block.lo,1,false,0,0,0⟩,false⟩
private theorem check7_0 : tileCheck ActualS8Row306.row ActualS8Row306.job7 (763856804333333333333334654469/962490880000000000000001664000) (32357448333333333333333389201/160415146666666666666666944000) t7_0 160=true := by decide +kernel
noncomputable def t7_1 : Tile := ⟨⟨(631/2),325,(13/25),ActualS8Row306.job7.block.lo,ActualS8Row306.job7.block.hi,(763856804333333333333334654469/962490880000000000000001664000),oddAmplitude ActualS8Row306.row ActualS8Row306.job7.block.lo,1,false,0,0,0⟩,false⟩
private theorem check7_1 : tileCheck ActualS8Row306.row ActualS8Row306.job7 (763856804333333333333334654469/962490880000000000000001664000) (32357448333333333333333389201/160415146666666666666666944000) t7_1 160=true := by decide +kernel
theorem paid7 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row306.row ActualS8Row306.job7 := by
  apply paid_list pe rosser ActualS8Row306.row (S8RowBasis.geometry 52).1 (S8RowBasis.geometry 52).2 ActualS8Row306.job7 (763856804333333333333334654469/962490880000000000000001664000) (32357448333333333333333389201/160415146666666666666666944000) 325 [t7_0, t7_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check7_0
  subst s
  exact check7_1
#print axioms paid7
end ClosedCusp.S8Odd306Part4
