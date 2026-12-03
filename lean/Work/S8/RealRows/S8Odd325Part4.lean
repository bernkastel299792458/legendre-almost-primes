import S8.SmoothOriginal
import S8.RealRows.ActualS8Row325
namespace ClosedCusp.S8Odd325Part4
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 S8SmoothMoments
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def t4_0 : Tile := ⟨⟨325,332,(13/25),ActualS8Row325.job4.block.lo,ActualS8Row325.job4.block.hi,(192017560333333333333333665361/240622720000000000000000416000),oddAmplitude ActualS8Row325.row ActualS8Row325.job4.block.lo,1,false,0,0,0⟩,false⟩
private theorem check4_0 : tileCheck ActualS8Row325.row ActualS8Row325.job4 (192017560333333333333333665361/240622720000000000000000416000) (375097171666666666666667314787/1924981760000000000000003328000) t4_0 160=true := by decide +kernel
noncomputable def t4_1 : Tile := ⟨⟨332,339,(13/25),ActualS8Row325.job4.block.lo,ActualS8Row325.job4.block.hi,(192017560333333333333333665361/240622720000000000000000416000),oddAmplitude ActualS8Row325.row ActualS8Row325.job4.block.lo,1,false,0,0,0⟩,false⟩
private theorem check4_1 : tileCheck ActualS8Row325.row ActualS8Row325.job4 (192017560333333333333333665361/240622720000000000000000416000) (375097171666666666666667314787/1924981760000000000000003328000) t4_1 160=true := by decide +kernel
theorem paid4 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row325.row ActualS8Row325.job4 := by
  apply paid_list pe rosser ActualS8Row325.row (S8RowBasis.geometry 53).1 (S8RowBasis.geometry 53).2 ActualS8Row325.job4 (192017560333333333333333665361/240622720000000000000000416000) (375097171666666666666667314787/1924981760000000000000003328000) 339 [t4_0, t4_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check4_0
  subst s
  exact check4_1
#print axioms paid4
noncomputable def t5_0 : Tile := ⟨⟨325,332,(13/25),ActualS8Row325.job5.block.lo,ActualS8Row325.job5.block.hi,(769133687666666666666667996719/962490880000000000000001664000),oddAmplitude ActualS8Row325.row ActualS8Row325.job5.block.lo,1,false,0,0,0⟩,false⟩
private theorem check5_0 : tileCheck ActualS8Row325.row ActualS8Row325.job5 (769133687666666666666667996719/962490880000000000000001664000) (47216951666666666666666748239/240622720000000000000000416000) t5_0 160=true := by decide +kernel
noncomputable def t5_1 : Tile := ⟨⟨332,339,(13/25),ActualS8Row325.job5.block.lo,ActualS8Row325.job5.block.hi,(769133687666666666666667996719/962490880000000000000001664000),oddAmplitude ActualS8Row325.row ActualS8Row325.job5.block.lo,1,false,0,0,0⟩,false⟩
private theorem check5_1 : tileCheck ActualS8Row325.row ActualS8Row325.job5 (769133687666666666666667996719/962490880000000000000001664000) (47216951666666666666666748239/240622720000000000000000416000) t5_1 160=true := by decide +kernel
theorem paid5 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row325.row ActualS8Row325.job5 := by
  apply paid_list pe rosser ActualS8Row325.row (S8RowBasis.geometry 53).1 (S8RowBasis.geometry 53).2 ActualS8Row325.job5 (769133687666666666666667996719/962490880000000000000001664000) (47216951666666666666666748239/240622720000000000000000416000) 339 [t5_0, t5_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check5_0
  subst s
  exact check5_1
#print axioms paid5
noncomputable def t6_0 : Tile := ⟨⟨325,332,(13/25),ActualS8Row325.job6.block.lo,ActualS8Row325.job6.block.hi,(1535628933666666666666669322313/1924981760000000000000003328000),oddAmplitude ActualS8Row325.row ActualS8Row325.job6.block.lo,1,false,0,0,0⟩,false⟩
private theorem check6_0 : tileCheck ActualS8Row325.row ActualS8Row325.job6 (1535628933666666666666669322313/1924981760000000000000003328000) (191506248333333333333333664081/962490880000000000000001664000) t6_0 160=true := by decide +kernel
noncomputable def t6_1 : Tile := ⟨⟨332,339,(13/25),ActualS8Row325.job6.block.lo,ActualS8Row325.job6.block.hi,(1535628933666666666666669322313/1924981760000000000000003328000),oddAmplitude ActualS8Row325.row ActualS8Row325.job6.block.lo,1,false,0,0,0⟩,false⟩
private theorem check6_1 : tileCheck ActualS8Row325.row ActualS8Row325.job6 (1535628933666666666666669322313/1924981760000000000000003328000) (191506248333333333333333664081/962490880000000000000001664000) t6_1 160=true := by decide +kernel
theorem paid6 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row325.row ActualS8Row325.job6 := by
  apply paid_list pe rosser ActualS8Row325.row (S8RowBasis.geometry 53).1 (S8RowBasis.geometry 53).2 ActualS8Row325.job6 (1535628933666666666666669322313/1924981760000000000000003328000) (191506248333333333333333664081/962490880000000000000001664000) 339 [t6_0, t6_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check6_0
  subst s
  exact check6_1
#print axioms paid6
noncomputable def t7_0 : Tile := ⟨⟨325,332,(13/25),ActualS8Row325.job7.block.lo,ActualS8Row325.job7.block.hi,(9826862128205128205128222123/12339626666666666666666688000),oddAmplitude ActualS8Row325.row ActualS8Row325.job7.block.lo,1,false,0,0,0⟩,false⟩
private theorem check7_0 : tileCheck ActualS8Row325.row ActualS8Row325.job7 (9826862128205128205128222123/12339626666666666666666688000) (385650938333333333333333999287/1924981760000000000000003328000) t7_0 160=true := by decide +kernel
noncomputable def t7_1 : Tile := ⟨⟨332,339,(13/25),ActualS8Row325.job7.block.lo,ActualS8Row325.job7.block.hi,(9826862128205128205128222123/12339626666666666666666688000),oddAmplitude ActualS8Row325.row ActualS8Row325.job7.block.lo,1,false,0,0,0⟩,false⟩
private theorem check7_1 : tileCheck ActualS8Row325.row ActualS8Row325.job7 (9826862128205128205128222123/12339626666666666666666688000) (385650938333333333333333999287/1924981760000000000000003328000) t7_1 160=true := by decide +kernel
theorem paid7 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row325.row ActualS8Row325.job7 := by
  apply paid_list pe rosser ActualS8Row325.row (S8RowBasis.geometry 53).1 (S8RowBasis.geometry 53).2 ActualS8Row325.job7 (9826862128205128205128222123/12339626666666666666666688000) (385650938333333333333333999287/1924981760000000000000003328000) 339 [t7_0, t7_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check7_0
  subst s
  exact check7_1
#print axioms paid7
end ClosedCusp.S8Odd325Part4
