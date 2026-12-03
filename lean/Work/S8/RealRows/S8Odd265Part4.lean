import S8.SmoothOriginal
import S8.RealRows.ActualS8Row265
namespace ClosedCusp.S8Odd265Part4
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 S8SmoothMoments
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def t4_0 : Tile := ⟨⟨265,(1063/4),(13/25),ActualS8Row265.job4.block.lo,ActualS8Row265.job4.block.hi,(758028023666666666666667977519/962490880000000000000001664000),oddAmplitude ActualS8Row265.row ActualS8Row265.job4.block.lo,1,false,0,0,0⟩,false⟩
private theorem check4_0 : tileCheck ActualS8Row265.row ActualS8Row265.job4 (758028023666666666666667977519/962490880000000000000001664000) (47216951666666666666666748239/240622720000000000000000416000) t4_0 160=true := by decide +kernel
noncomputable def t4_1 : Tile := ⟨⟨(1063/4),(533/2),(13/25),ActualS8Row265.job4.block.lo,ActualS8Row265.job4.block.hi,(758028023666666666666667977519/962490880000000000000001664000),oddAmplitude ActualS8Row265.row ActualS8Row265.job4.block.lo,1,false,0,0,0⟩,false⟩
private theorem check4_1 : tileCheck ActualS8Row265.row ActualS8Row265.job4 (758028023666666666666667977519/962490880000000000000001664000) (47216951666666666666666748239/240622720000000000000000416000) t4_1 160=true := by decide +kernel
noncomputable def t4_2 : Tile := ⟨⟨(533/2),(1069/4),(13/25),ActualS8Row265.job4.block.lo,ActualS8Row265.job4.block.hi,(758028023666666666666667977519/962490880000000000000001664000),oddAmplitude ActualS8Row265.row ActualS8Row265.job4.block.lo,1,false,0,0,0⟩,false⟩
private theorem check4_2 : tileCheck ActualS8Row265.row ActualS8Row265.job4 (758028023666666666666667977519/962490880000000000000001664000) (47216951666666666666666748239/240622720000000000000000416000) t4_2 160=true := by decide +kernel
noncomputable def t4_3 : Tile := ⟨⟨(1069/4),268,(13/25),ActualS8Row265.job4.block.lo,ActualS8Row265.job4.block.hi,(758028023666666666666667977519/962490880000000000000001664000),oddAmplitude ActualS8Row265.row ActualS8Row265.job4.block.lo,1,false,0,0,0⟩,false⟩
private theorem check4_3 : tileCheck ActualS8Row265.row ActualS8Row265.job4 (758028023666666666666667977519/962490880000000000000001664000) (47216951666666666666666748239/240622720000000000000000416000) t4_3 160=true := by decide +kernel
theorem paid4 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row265.row ActualS8Row265.job4 := by
  apply paid_list pe rosser ActualS8Row265.row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 ActualS8Row265.job4 (758028023666666666666667977519/962490880000000000000001664000) (47216951666666666666666748239/240622720000000000000000416000) 268 [t4_0, t4_1, t4_2, t4_3] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check4_0
  rcases hs with rfl | hs
  · exact check4_1
  rcases hs with rfl | hs
  · exact check4_2
  subst s
  exact check4_3
#print axioms paid4
noncomputable def t5_0 : Tile := ⟨⟨265,(1063/4),(13/25),ActualS8Row265.job5.block.lo,ActualS8Row265.job5.block.hi,(126515245000000000000000218799/160415146666666666666666944000),oddAmplitude ActualS8Row265.row ActualS8Row265.job5.block.lo,1,false,0,0,0⟩,false⟩
private theorem check5_0 : tileCheck ActualS8Row265.row ActualS8Row265.job5 (126515245000000000000000218799/160415146666666666666666944000) (191506248333333333333333664081/962490880000000000000001664000) t5_0 160=true := by decide +kernel
noncomputable def t5_1 : Tile := ⟨⟨(1063/4),(533/2),(13/25),ActualS8Row265.job5.block.lo,ActualS8Row265.job5.block.hi,(126515245000000000000000218799/160415146666666666666666944000),oddAmplitude ActualS8Row265.row ActualS8Row265.job5.block.lo,1,false,0,0,0⟩,false⟩
private theorem check5_1 : tileCheck ActualS8Row265.row ActualS8Row265.job5 (126515245000000000000000218799/160415146666666666666666944000) (191506248333333333333333664081/962490880000000000000001664000) t5_1 160=true := by decide +kernel
noncomputable def t5_2 : Tile := ⟨⟨(533/2),(1069/4),(13/25),ActualS8Row265.job5.block.lo,ActualS8Row265.job5.block.hi,(126515245000000000000000218799/160415146666666666666666944000),oddAmplitude ActualS8Row265.row ActualS8Row265.job5.block.lo,1,false,0,0,0⟩,false⟩
private theorem check5_2 : tileCheck ActualS8Row265.row ActualS8Row265.job5 (126515245000000000000000218799/160415146666666666666666944000) (191506248333333333333333664081/962490880000000000000001664000) t5_2 160=true := by decide +kernel
noncomputable def t5_3 : Tile := ⟨⟨(1069/4),268,(13/25),ActualS8Row265.job5.block.lo,ActualS8Row265.job5.block.hi,(126515245000000000000000218799/160415146666666666666666944000),oddAmplitude ActualS8Row265.row ActualS8Row265.job5.block.lo,1,false,0,0,0⟩,false⟩
private theorem check5_3 : tileCheck ActualS8Row265.row ActualS8Row265.job5 (126515245000000000000000218799/160415146666666666666666944000) (191506248333333333333333664081/962490880000000000000001664000) t5_3 160=true := by decide +kernel
theorem paid5 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row265.row ActualS8Row265.job5 := by
  apply paid_list pe rosser ActualS8Row265.row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 ActualS8Row265.job5 (126515245000000000000000218799/160415146666666666666666944000) (191506248333333333333333664081/962490880000000000000001664000) 268 [t5_0, t5_1, t5_2, t5_3] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check5_0
  rcases hs with rfl | hs
  · exact check5_1
  rcases hs with rfl | hs
  · exact check5_2
  subst s
  exact check5_3
#print axioms paid5
noncomputable def t6_0 : Tile := ⟨⟨265,(1063/4),(13/25),ActualS8Row265.job6.block.lo,ActualS8Row265.job6.block.hi,(756453028333333333333334641669/962490880000000000000001664000),oddAmplitude ActualS8Row265.row ActualS8Row265.job6.block.lo,1,false,0,0,0⟩,false⟩
private theorem check6_0 : tileCheck ActualS8Row265.row ActualS8Row265.job6 (756453028333333333333334641669/962490880000000000000001664000) (32357448333333333333333389201/160415146666666666666666944000) t6_0 160=true := by decide +kernel
noncomputable def t6_1 : Tile := ⟨⟨(1063/4),(533/2),(13/25),ActualS8Row265.job6.block.lo,ActualS8Row265.job6.block.hi,(756453028333333333333334641669/962490880000000000000001664000),oddAmplitude ActualS8Row265.row ActualS8Row265.job6.block.lo,1,false,0,0,0⟩,false⟩
private theorem check6_1 : tileCheck ActualS8Row265.row ActualS8Row265.job6 (756453028333333333333334641669/962490880000000000000001664000) (32357448333333333333333389201/160415146666666666666666944000) t6_1 160=true := by decide +kernel
noncomputable def t6_2 : Tile := ⟨⟨(533/2),(1069/4),(13/25),ActualS8Row265.job6.block.lo,ActualS8Row265.job6.block.hi,(756453028333333333333334641669/962490880000000000000001664000),oddAmplitude ActualS8Row265.row ActualS8Row265.job6.block.lo,1,false,0,0,0⟩,false⟩
private theorem check6_2 : tileCheck ActualS8Row265.row ActualS8Row265.job6 (756453028333333333333334641669/962490880000000000000001664000) (32357448333333333333333389201/160415146666666666666666944000) t6_2 160=true := by decide +kernel
noncomputable def t6_3 : Tile := ⟨⟨(1069/4),268,(13/25),ActualS8Row265.job6.block.lo,ActualS8Row265.job6.block.hi,(756453028333333333333334641669/962490880000000000000001664000),oddAmplitude ActualS8Row265.row ActualS8Row265.job6.block.lo,1,false,0,0,0⟩,false⟩
private theorem check6_3 : tileCheck ActualS8Row265.row ActualS8Row265.job6 (756453028333333333333334641669/962490880000000000000001664000) (32357448333333333333333389201/160415146666666666666666944000) t6_3 160=true := by decide +kernel
theorem paid6 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row265.row ActualS8Row265.job6 := by
  apply paid_list pe rosser ActualS8Row265.row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 ActualS8Row265.job6 (756453028333333333333334641669/962490880000000000000001664000) (32357448333333333333333389201/160415146666666666666666944000) 268 [t6_0, t6_1, t6_2, t6_3] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check6_0
  rcases hs with rfl | hs
  · exact check6_1
  rcases hs with rfl | hs
  · exact check6_2
  subst s
  exact check6_3
#print axioms paid6
noncomputable def t7_0 : Tile := ⟨⟨265,(1063/4),(13/25),ActualS8Row265.job7.block.lo,ActualS8Row265.job7.block.hi,(3633007358974358974358980643/4627360000000000000000008000),oddAmplitude ActualS8Row265.row ActualS8Row265.job7.block.lo,1,false,0,0,0⟩,false⟩
private theorem check7_0 : tileCheck ActualS8Row265.row ActualS8Row265.job7 (3633007358974358974358980643/4627360000000000000000008000) (196783131666666666666667006331/962490880000000000000001664000) t7_0 160=true := by decide +kernel
noncomputable def t7_1 : Tile := ⟨⟨(1063/4),(533/2),(13/25),ActualS8Row265.job7.block.lo,ActualS8Row265.job7.block.hi,(3633007358974358974358980643/4627360000000000000000008000),oddAmplitude ActualS8Row265.row ActualS8Row265.job7.block.lo,1,false,0,0,0⟩,false⟩
private theorem check7_1 : tileCheck ActualS8Row265.row ActualS8Row265.job7 (3633007358974358974358980643/4627360000000000000000008000) (196783131666666666666667006331/962490880000000000000001664000) t7_1 160=true := by decide +kernel
noncomputable def t7_2 : Tile := ⟨⟨(533/2),(1069/4),(13/25),ActualS8Row265.job7.block.lo,ActualS8Row265.job7.block.hi,(3633007358974358974358980643/4627360000000000000000008000),oddAmplitude ActualS8Row265.row ActualS8Row265.job7.block.lo,1,false,0,0,0⟩,false⟩
private theorem check7_2 : tileCheck ActualS8Row265.row ActualS8Row265.job7 (3633007358974358974358980643/4627360000000000000000008000) (196783131666666666666667006331/962490880000000000000001664000) t7_2 160=true := by decide +kernel
noncomputable def t7_3 : Tile := ⟨⟨(1069/4),268,(13/25),ActualS8Row265.job7.block.lo,ActualS8Row265.job7.block.hi,(3633007358974358974358980643/4627360000000000000000008000),oddAmplitude ActualS8Row265.row ActualS8Row265.job7.block.lo,1,false,0,0,0⟩,false⟩
private theorem check7_3 : tileCheck ActualS8Row265.row ActualS8Row265.job7 (3633007358974358974358980643/4627360000000000000000008000) (196783131666666666666667006331/962490880000000000000001664000) t7_3 160=true := by decide +kernel
theorem paid7 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row265.row ActualS8Row265.job7 := by
  apply paid_list pe rosser ActualS8Row265.row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 ActualS8Row265.job7 (3633007358974358974358980643/4627360000000000000000008000) (196783131666666666666667006331/962490880000000000000001664000) 268 [t7_0, t7_1, t7_2, t7_3] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check7_0
  rcases hs with rfl | hs
  · exact check7_1
  rcases hs with rfl | hs
  · exact check7_2
  subst s
  exact check7_3
#print axioms paid7
end ClosedCusp.S8Odd265Part4
