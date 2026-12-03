import S8.SmoothOriginal
import S8.RealRows.ActualS8Row272
namespace ClosedCusp.S8Odd272Part4
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 S8SmoothMoments
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def t4_0 : Tile := ⟨⟨272,(2183/8),(13/25),ActualS8Row272.job4.block.lo,ActualS8Row272.job4.block.hi,(761729911666666666666667983919/962490880000000000000001664000),oddAmplitude ActualS8Row272.row ActualS8Row272.job4.block.lo,1,false,0,0,0⟩,false⟩
private theorem check4_0 : tileCheck ActualS8Row272.row ActualS8Row272.job4 (761729911666666666666667983919/962490880000000000000001664000) (47216951666666666666666748239/240622720000000000000000416000) t4_0 160=true := by decide +kernel
noncomputable def t4_1 : Tile := ⟨⟨(2183/8),(1095/4),(13/25),ActualS8Row272.job4.block.lo,ActualS8Row272.job4.block.hi,(761729911666666666666667983919/962490880000000000000001664000),oddAmplitude ActualS8Row272.row ActualS8Row272.job4.block.lo,1,false,0,0,0⟩,false⟩
private theorem check4_1 : tileCheck ActualS8Row272.row ActualS8Row272.job4 (761729911666666666666667983919/962490880000000000000001664000) (47216951666666666666666748239/240622720000000000000000416000) t4_1 160=true := by decide +kernel
noncomputable def t4_2 : Tile := ⟨⟨(1095/4),(2197/8),(13/25),ActualS8Row272.job4.block.lo,ActualS8Row272.job4.block.hi,(761729911666666666666667983919/962490880000000000000001664000),oddAmplitude ActualS8Row272.row ActualS8Row272.job4.block.lo,1,false,0,0,0⟩,false⟩
private theorem check4_2 : tileCheck ActualS8Row272.row ActualS8Row272.job4 (761729911666666666666667983919/962490880000000000000001664000) (47216951666666666666666748239/240622720000000000000000416000) t4_2 160=true := by decide +kernel
noncomputable def t4_3 : Tile := ⟨⟨(2197/8),(551/2),(13/25),ActualS8Row272.job4.block.lo,ActualS8Row272.job4.block.hi,(761729911666666666666667983919/962490880000000000000001664000),oddAmplitude ActualS8Row272.row ActualS8Row272.job4.block.lo,1,false,0,0,0⟩,false⟩
private theorem check4_3 : tileCheck ActualS8Row272.row ActualS8Row272.job4 (761729911666666666666667983919/962490880000000000000001664000) (47216951666666666666666748239/240622720000000000000000416000) t4_3 160=true := by decide +kernel
noncomputable def t4_4 : Tile := ⟨⟨(551/2),(2211/8),(13/25),ActualS8Row272.job4.block.lo,ActualS8Row272.job4.block.hi,(761729911666666666666667983919/962490880000000000000001664000),oddAmplitude ActualS8Row272.row ActualS8Row272.job4.block.lo,1,false,0,0,0⟩,false⟩
private theorem check4_4 : tileCheck ActualS8Row272.row ActualS8Row272.job4 (761729911666666666666667983919/962490880000000000000001664000) (47216951666666666666666748239/240622720000000000000000416000) t4_4 160=true := by decide +kernel
noncomputable def t4_5 : Tile := ⟨⟨(2211/8),(1109/4),(13/25),ActualS8Row272.job4.block.lo,ActualS8Row272.job4.block.hi,(761729911666666666666667983919/962490880000000000000001664000),oddAmplitude ActualS8Row272.row ActualS8Row272.job4.block.lo,1,false,0,0,0⟩,false⟩
private theorem check4_5 : tileCheck ActualS8Row272.row ActualS8Row272.job4 (761729911666666666666667983919/962490880000000000000001664000) (47216951666666666666666748239/240622720000000000000000416000) t4_5 160=true := by decide +kernel
noncomputable def t4_6 : Tile := ⟨⟨(1109/4),(2225/8),(13/25),ActualS8Row272.job4.block.lo,ActualS8Row272.job4.block.hi,(761729911666666666666667983919/962490880000000000000001664000),oddAmplitude ActualS8Row272.row ActualS8Row272.job4.block.lo,1,false,0,0,0⟩,false⟩
private theorem check4_6 : tileCheck ActualS8Row272.row ActualS8Row272.job4 (761729911666666666666667983919/962490880000000000000001664000) (47216951666666666666666748239/240622720000000000000000416000) t4_6 160=true := by decide +kernel
noncomputable def t4_7 : Tile := ⟨⟨(2225/8),279,(13/25),ActualS8Row272.job4.block.lo,ActualS8Row272.job4.block.hi,(761729911666666666666667983919/962490880000000000000001664000),oddAmplitude ActualS8Row272.row ActualS8Row272.job4.block.lo,1,false,0,0,0⟩,false⟩
private theorem check4_7 : tileCheck ActualS8Row272.row ActualS8Row272.job4 (761729911666666666666667983919/962490880000000000000001664000) (47216951666666666666666748239/240622720000000000000000416000) t4_7 160=true := by decide +kernel
theorem paid4 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row272.row ActualS8Row272.job4 := by
  apply paid_list pe rosser ActualS8Row272.row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 ActualS8Row272.job4 (761729911666666666666667983919/962490880000000000000001664000) (47216951666666666666666748239/240622720000000000000000416000) 279 [t4_0, t4_1, t4_2, t4_3, t4_4, t4_5, t4_6, t4_7] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check4_0
  rcases hs with rfl | hs
  · exact check4_1
  rcases hs with rfl | hs
  · exact check4_2
  rcases hs with rfl | hs
  · exact check4_3
  rcases hs with rfl | hs
  · exact check4_4
  rcases hs with rfl | hs
  · exact check4_5
  rcases hs with rfl | hs
  · exact check4_6
  subst s
  exact check4_7
#print axioms paid4
noncomputable def t5_0 : Tile := ⟨⟨272,(2183/8),(13/25),ActualS8Row272.job5.block.lo,ActualS8Row272.job5.block.hi,(126515245000000000000000218799/160415146666666666666666944000),oddAmplitude ActualS8Row272.row ActualS8Row272.job5.block.lo,1,false,0,0,0⟩,false⟩
private theorem check5_0 : tileCheck ActualS8Row272.row ActualS8Row272.job5 (126515245000000000000000218799/160415146666666666666666944000) (191506248333333333333333664081/962490880000000000000001664000) t5_0 160=true := by decide +kernel
noncomputable def t5_1 : Tile := ⟨⟨(2183/8),(1095/4),(13/25),ActualS8Row272.job5.block.lo,ActualS8Row272.job5.block.hi,(126515245000000000000000218799/160415146666666666666666944000),oddAmplitude ActualS8Row272.row ActualS8Row272.job5.block.lo,1,false,0,0,0⟩,false⟩
private theorem check5_1 : tileCheck ActualS8Row272.row ActualS8Row272.job5 (126515245000000000000000218799/160415146666666666666666944000) (191506248333333333333333664081/962490880000000000000001664000) t5_1 160=true := by decide +kernel
noncomputable def t5_2 : Tile := ⟨⟨(1095/4),(2197/8),(13/25),ActualS8Row272.job5.block.lo,ActualS8Row272.job5.block.hi,(126515245000000000000000218799/160415146666666666666666944000),oddAmplitude ActualS8Row272.row ActualS8Row272.job5.block.lo,1,false,0,0,0⟩,false⟩
private theorem check5_2 : tileCheck ActualS8Row272.row ActualS8Row272.job5 (126515245000000000000000218799/160415146666666666666666944000) (191506248333333333333333664081/962490880000000000000001664000) t5_2 160=true := by decide +kernel
noncomputable def t5_3 : Tile := ⟨⟨(2197/8),(551/2),(13/25),ActualS8Row272.job5.block.lo,ActualS8Row272.job5.block.hi,(126515245000000000000000218799/160415146666666666666666944000),oddAmplitude ActualS8Row272.row ActualS8Row272.job5.block.lo,1,false,0,0,0⟩,false⟩
private theorem check5_3 : tileCheck ActualS8Row272.row ActualS8Row272.job5 (126515245000000000000000218799/160415146666666666666666944000) (191506248333333333333333664081/962490880000000000000001664000) t5_3 160=true := by decide +kernel
noncomputable def t5_4 : Tile := ⟨⟨(551/2),(2211/8),(13/25),ActualS8Row272.job5.block.lo,ActualS8Row272.job5.block.hi,(126515245000000000000000218799/160415146666666666666666944000),oddAmplitude ActualS8Row272.row ActualS8Row272.job5.block.lo,1,false,0,0,0⟩,false⟩
private theorem check5_4 : tileCheck ActualS8Row272.row ActualS8Row272.job5 (126515245000000000000000218799/160415146666666666666666944000) (191506248333333333333333664081/962490880000000000000001664000) t5_4 160=true := by decide +kernel
noncomputable def t5_5 : Tile := ⟨⟨(2211/8),(1109/4),(13/25),ActualS8Row272.job5.block.lo,ActualS8Row272.job5.block.hi,(126515245000000000000000218799/160415146666666666666666944000),oddAmplitude ActualS8Row272.row ActualS8Row272.job5.block.lo,1,false,0,0,0⟩,false⟩
private theorem check5_5 : tileCheck ActualS8Row272.row ActualS8Row272.job5 (126515245000000000000000218799/160415146666666666666666944000) (191506248333333333333333664081/962490880000000000000001664000) t5_5 160=true := by decide +kernel
noncomputable def t5_6 : Tile := ⟨⟨(1109/4),(2225/8),(13/25),ActualS8Row272.job5.block.lo,ActualS8Row272.job5.block.hi,(126515245000000000000000218799/160415146666666666666666944000),oddAmplitude ActualS8Row272.row ActualS8Row272.job5.block.lo,1,false,0,0,0⟩,false⟩
private theorem check5_6 : tileCheck ActualS8Row272.row ActualS8Row272.job5 (126515245000000000000000218799/160415146666666666666666944000) (191506248333333333333333664081/962490880000000000000001664000) t5_6 160=true := by decide +kernel
noncomputable def t5_7 : Tile := ⟨⟨(2225/8),279,(13/25),ActualS8Row272.job5.block.lo,ActualS8Row272.job5.block.hi,(126515245000000000000000218799/160415146666666666666666944000),oddAmplitude ActualS8Row272.row ActualS8Row272.job5.block.lo,1,false,0,0,0⟩,false⟩
private theorem check5_7 : tileCheck ActualS8Row272.row ActualS8Row272.job5 (126515245000000000000000218799/160415146666666666666666944000) (191506248333333333333333664081/962490880000000000000001664000) t5_7 160=true := by decide +kernel
theorem paid5 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row272.row ActualS8Row272.job5 := by
  apply paid_list pe rosser ActualS8Row272.row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 ActualS8Row272.job5 (126515245000000000000000218799/160415146666666666666666944000) (191506248333333333333333664081/962490880000000000000001664000) 279 [t5_0, t5_1, t5_2, t5_3, t5_4, t5_5, t5_6, t5_7] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check5_0
  rcases hs with rfl | hs
  · exact check5_1
  rcases hs with rfl | hs
  · exact check5_2
  rcases hs with rfl | hs
  · exact check5_3
  rcases hs with rfl | hs
  · exact check5_4
  rcases hs with rfl | hs
  · exact check5_5
  rcases hs with rfl | hs
  · exact check5_6
  subst s
  exact check5_7
#print axioms paid5
noncomputable def t6_0 : Tile := ⟨⟨272,(551/2),(13/25),ActualS8Row272.job6.block.lo,ActualS8Row272.job6.block.hi,(760154916333333333333334648069/962490880000000000000001664000),oddAmplitude ActualS8Row272.row ActualS8Row272.job6.block.lo,1,false,0,0,0⟩,false⟩
private theorem check6_0 : tileCheck ActualS8Row272.row ActualS8Row272.job6 (760154916333333333333334648069/962490880000000000000001664000) (32357448333333333333333389201/160415146666666666666666944000) t6_0 160=true := by decide +kernel
noncomputable def t6_1 : Tile := ⟨⟨(551/2),279,(13/25),ActualS8Row272.job6.block.lo,ActualS8Row272.job6.block.hi,(760154916333333333333334648069/962490880000000000000001664000),oddAmplitude ActualS8Row272.row ActualS8Row272.job6.block.lo,1,false,0,0,0⟩,false⟩
private theorem check6_1 : tileCheck ActualS8Row272.row ActualS8Row272.job6 (760154916333333333333334648069/962490880000000000000001664000) (32357448333333333333333389201/160415146666666666666666944000) t6_1 160=true := by decide +kernel
theorem paid6 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row272.row ActualS8Row272.job6 := by
  apply paid_list pe rosser ActualS8Row272.row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 ActualS8Row272.job6 (760154916333333333333334648069/962490880000000000000001664000) (32357448333333333333333389201/160415146666666666666666944000) 279 [t6_0, t6_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check6_0
  subst s
  exact check6_1
#print axioms paid6
noncomputable def t7_0 : Tile := ⟨⟨272,(551/2),(13/25),ActualS8Row272.job7.block.lo,ActualS8Row272.job7.block.hi,(47460463666666666666666748759/60155680000000000000000104000),oddAmplitude ActualS8Row272.row ActualS8Row272.job7.block.lo,1,false,0,0,0⟩,false⟩
private theorem check7_0 : tileCheck ActualS8Row272.row ActualS8Row272.job7 (47460463666666666666666748759/60155680000000000000000104000) (196783131666666666666667006331/962490880000000000000001664000) t7_0 160=true := by decide +kernel
noncomputable def t7_1 : Tile := ⟨⟨(551/2),279,(13/25),ActualS8Row272.job7.block.lo,ActualS8Row272.job7.block.hi,(47460463666666666666666748759/60155680000000000000000104000),oddAmplitude ActualS8Row272.row ActualS8Row272.job7.block.lo,1,false,0,0,0⟩,false⟩
private theorem check7_1 : tileCheck ActualS8Row272.row ActualS8Row272.job7 (47460463666666666666666748759/60155680000000000000000104000) (196783131666666666666667006331/962490880000000000000001664000) t7_1 160=true := by decide +kernel
theorem paid7 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row272.row ActualS8Row272.job7 := by
  apply paid_list pe rosser ActualS8Row272.row (S8RowBasis.geometry 49).1 (S8RowBasis.geometry 49).2 ActualS8Row272.job7 (47460463666666666666666748759/60155680000000000000000104000) (196783131666666666666667006331/962490880000000000000001664000) 279 [t7_0, t7_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check7_0
  subst s
  exact check7_1
#print axioms paid7
end ClosedCusp.S8Odd272Part4
