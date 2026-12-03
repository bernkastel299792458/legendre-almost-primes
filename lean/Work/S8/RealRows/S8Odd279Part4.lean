import S8.SmoothOriginal
import S8.RealRows.ActualS8Row279
namespace ClosedCusp.S8Odd279Part4
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 S8SmoothMoments
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def t4_0 : Tile := ⟨⟨279,(2243/8),(13/25),ActualS8Row279.job4.block.lo,ActualS8Row279.job4.block.hi,(761729911666666666666667983919/962490880000000000000001664000),oddAmplitude ActualS8Row279.row ActualS8Row279.job4.block.lo,1,false,0,0,0⟩,false⟩
private theorem check4_0 : tileCheck ActualS8Row279.row ActualS8Row279.job4 (761729911666666666666667983919/962490880000000000000001664000) (47216951666666666666666748239/240622720000000000000000416000) t4_0 160=true := by decide +kernel
noncomputable def t4_1 : Tile := ⟨⟨(2243/8),(1127/4),(13/25),ActualS8Row279.job4.block.lo,ActualS8Row279.job4.block.hi,(761729911666666666666667983919/962490880000000000000001664000),oddAmplitude ActualS8Row279.row ActualS8Row279.job4.block.lo,1,false,0,0,0⟩,false⟩
private theorem check4_1 : tileCheck ActualS8Row279.row ActualS8Row279.job4 (761729911666666666666667983919/962490880000000000000001664000) (47216951666666666666666748239/240622720000000000000000416000) t4_1 160=true := by decide +kernel
noncomputable def t4_2 : Tile := ⟨⟨(1127/4),(2265/8),(13/25),ActualS8Row279.job4.block.lo,ActualS8Row279.job4.block.hi,(761729911666666666666667983919/962490880000000000000001664000),oddAmplitude ActualS8Row279.row ActualS8Row279.job4.block.lo,1,false,0,0,0⟩,false⟩
private theorem check4_2 : tileCheck ActualS8Row279.row ActualS8Row279.job4 (761729911666666666666667983919/962490880000000000000001664000) (47216951666666666666666748239/240622720000000000000000416000) t4_2 160=true := by decide +kernel
noncomputable def t4_3 : Tile := ⟨⟨(2265/8),(569/2),(13/25),ActualS8Row279.job4.block.lo,ActualS8Row279.job4.block.hi,(761729911666666666666667983919/962490880000000000000001664000),oddAmplitude ActualS8Row279.row ActualS8Row279.job4.block.lo,1,false,0,0,0⟩,false⟩
private theorem check4_3 : tileCheck ActualS8Row279.row ActualS8Row279.job4 (761729911666666666666667983919/962490880000000000000001664000) (47216951666666666666666748239/240622720000000000000000416000) t4_3 160=true := by decide +kernel
noncomputable def t4_4 : Tile := ⟨⟨(569/2),(2287/8),(13/25),ActualS8Row279.job4.block.lo,ActualS8Row279.job4.block.hi,(761729911666666666666667983919/962490880000000000000001664000),oddAmplitude ActualS8Row279.row ActualS8Row279.job4.block.lo,1,false,0,0,0⟩,false⟩
private theorem check4_4 : tileCheck ActualS8Row279.row ActualS8Row279.job4 (761729911666666666666667983919/962490880000000000000001664000) (47216951666666666666666748239/240622720000000000000000416000) t4_4 160=true := by decide +kernel
noncomputable def t4_5 : Tile := ⟨⟨(2287/8),(1149/4),(13/25),ActualS8Row279.job4.block.lo,ActualS8Row279.job4.block.hi,(761729911666666666666667983919/962490880000000000000001664000),oddAmplitude ActualS8Row279.row ActualS8Row279.job4.block.lo,1,false,0,0,0⟩,false⟩
private theorem check4_5 : tileCheck ActualS8Row279.row ActualS8Row279.job4 (761729911666666666666667983919/962490880000000000000001664000) (47216951666666666666666748239/240622720000000000000000416000) t4_5 160=true := by decide +kernel
noncomputable def t4_6 : Tile := ⟨⟨(1149/4),(2309/8),(13/25),ActualS8Row279.job4.block.lo,ActualS8Row279.job4.block.hi,(761729911666666666666667983919/962490880000000000000001664000),oddAmplitude ActualS8Row279.row ActualS8Row279.job4.block.lo,1,false,0,0,0⟩,false⟩
private theorem check4_6 : tileCheck ActualS8Row279.row ActualS8Row279.job4 (761729911666666666666667983919/962490880000000000000001664000) (47216951666666666666666748239/240622720000000000000000416000) t4_6 160=true := by decide +kernel
noncomputable def t4_7 : Tile := ⟨⟨(2309/8),290,(13/25),ActualS8Row279.job4.block.lo,ActualS8Row279.job4.block.hi,(761729911666666666666667983919/962490880000000000000001664000),oddAmplitude ActualS8Row279.row ActualS8Row279.job4.block.lo,1,false,0,0,0⟩,false⟩
private theorem check4_7 : tileCheck ActualS8Row279.row ActualS8Row279.job4 (761729911666666666666667983919/962490880000000000000001664000) (47216951666666666666666748239/240622720000000000000000416000) t4_7 160=true := by decide +kernel
theorem paid4 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row279.row ActualS8Row279.job4 := by
  apply paid_list pe rosser ActualS8Row279.row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 ActualS8Row279.job4 (761729911666666666666667983919/962490880000000000000001664000) (47216951666666666666666748239/240622720000000000000000416000) 290 [t4_0, t4_1, t4_2, t4_3, t4_4, t4_5, t4_6, t4_7] 160 rfl (by decide +kernel)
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
noncomputable def t5_0 : Tile := ⟨⟨279,(2243/8),(13/25),ActualS8Row279.job5.block.lo,ActualS8Row279.job5.block.hi,(1520821381666666666666669296713/1924981760000000000000003328000),oddAmplitude ActualS8Row279.row ActualS8Row279.job5.block.lo,1,false,0,0,0⟩,false⟩
private theorem check5_0 : tileCheck ActualS8Row279.row ActualS8Row279.job5 (1520821381666666666666669296713/1924981760000000000000003328000) (191506248333333333333333664081/962490880000000000000001664000) t5_0 160=true := by decide +kernel
noncomputable def t5_1 : Tile := ⟨⟨(2243/8),(1127/4),(13/25),ActualS8Row279.job5.block.lo,ActualS8Row279.job5.block.hi,(1520821381666666666666669296713/1924981760000000000000003328000),oddAmplitude ActualS8Row279.row ActualS8Row279.job5.block.lo,1,false,0,0,0⟩,false⟩
private theorem check5_1 : tileCheck ActualS8Row279.row ActualS8Row279.job5 (1520821381666666666666669296713/1924981760000000000000003328000) (191506248333333333333333664081/962490880000000000000001664000) t5_1 160=true := by decide +kernel
noncomputable def t5_2 : Tile := ⟨⟨(1127/4),(2265/8),(13/25),ActualS8Row279.job5.block.lo,ActualS8Row279.job5.block.hi,(1520821381666666666666669296713/1924981760000000000000003328000),oddAmplitude ActualS8Row279.row ActualS8Row279.job5.block.lo,1,false,0,0,0⟩,false⟩
private theorem check5_2 : tileCheck ActualS8Row279.row ActualS8Row279.job5 (1520821381666666666666669296713/1924981760000000000000003328000) (191506248333333333333333664081/962490880000000000000001664000) t5_2 160=true := by decide +kernel
noncomputable def t5_3 : Tile := ⟨⟨(2265/8),(569/2),(13/25),ActualS8Row279.job5.block.lo,ActualS8Row279.job5.block.hi,(1520821381666666666666669296713/1924981760000000000000003328000),oddAmplitude ActualS8Row279.row ActualS8Row279.job5.block.lo,1,false,0,0,0⟩,false⟩
private theorem check5_3 : tileCheck ActualS8Row279.row ActualS8Row279.job5 (1520821381666666666666669296713/1924981760000000000000003328000) (191506248333333333333333664081/962490880000000000000001664000) t5_3 160=true := by decide +kernel
noncomputable def t5_4 : Tile := ⟨⟨(569/2),(2287/8),(13/25),ActualS8Row279.job5.block.lo,ActualS8Row279.job5.block.hi,(1520821381666666666666669296713/1924981760000000000000003328000),oddAmplitude ActualS8Row279.row ActualS8Row279.job5.block.lo,1,false,0,0,0⟩,false⟩
private theorem check5_4 : tileCheck ActualS8Row279.row ActualS8Row279.job5 (1520821381666666666666669296713/1924981760000000000000003328000) (191506248333333333333333664081/962490880000000000000001664000) t5_4 160=true := by decide +kernel
noncomputable def t5_5 : Tile := ⟨⟨(2287/8),(1149/4),(13/25),ActualS8Row279.job5.block.lo,ActualS8Row279.job5.block.hi,(1520821381666666666666669296713/1924981760000000000000003328000),oddAmplitude ActualS8Row279.row ActualS8Row279.job5.block.lo,1,false,0,0,0⟩,false⟩
private theorem check5_5 : tileCheck ActualS8Row279.row ActualS8Row279.job5 (1520821381666666666666669296713/1924981760000000000000003328000) (191506248333333333333333664081/962490880000000000000001664000) t5_5 160=true := by decide +kernel
noncomputable def t5_6 : Tile := ⟨⟨(1149/4),(2309/8),(13/25),ActualS8Row279.job5.block.lo,ActualS8Row279.job5.block.hi,(1520821381666666666666669296713/1924981760000000000000003328000),oddAmplitude ActualS8Row279.row ActualS8Row279.job5.block.lo,1,false,0,0,0⟩,false⟩
private theorem check5_6 : tileCheck ActualS8Row279.row ActualS8Row279.job5 (1520821381666666666666669296713/1924981760000000000000003328000) (191506248333333333333333664081/962490880000000000000001664000) t5_6 160=true := by decide +kernel
noncomputable def t5_7 : Tile := ⟨⟨(2309/8),290,(13/25),ActualS8Row279.job5.block.lo,ActualS8Row279.job5.block.hi,(1520821381666666666666669296713/1924981760000000000000003328000),oddAmplitude ActualS8Row279.row ActualS8Row279.job5.block.lo,1,false,0,0,0⟩,false⟩
private theorem check5_7 : tileCheck ActualS8Row279.row ActualS8Row279.job5 (1520821381666666666666669296713/1924981760000000000000003328000) (191506248333333333333333664081/962490880000000000000001664000) t5_7 160=true := by decide +kernel
theorem paid5 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row279.row ActualS8Row279.job5 := by
  apply paid_list pe rosser ActualS8Row279.row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 ActualS8Row279.job5 (1520821381666666666666669296713/1924981760000000000000003328000) (191506248333333333333333664081/962490880000000000000001664000) 290 [t5_0, t5_1, t5_2, t5_3, t5_4, t5_5, t5_6, t5_7] 160 rfl (by decide +kernel)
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
noncomputable def t6_0 : Tile := ⟨⟨279,(2243/8),(13/25),ActualS8Row279.job6.block.lo,ActualS8Row279.job6.block.hi,(126515245000000000000000218799/160415146666666666666666944000),oddAmplitude ActualS8Row279.row ActualS8Row279.job6.block.lo,1,false,0,0,0⟩,false⟩
private theorem check6_0 : tileCheck ActualS8Row279.row ActualS8Row279.job6 (126515245000000000000000218799/160415146666666666666666944000) (385650938333333333333333999287/1924981760000000000000003328000) t6_0 160=true := by decide +kernel
noncomputable def t6_1 : Tile := ⟨⟨(2243/8),(1127/4),(13/25),ActualS8Row279.job6.block.lo,ActualS8Row279.job6.block.hi,(126515245000000000000000218799/160415146666666666666666944000),oddAmplitude ActualS8Row279.row ActualS8Row279.job6.block.lo,1,false,0,0,0⟩,false⟩
private theorem check6_1 : tileCheck ActualS8Row279.row ActualS8Row279.job6 (126515245000000000000000218799/160415146666666666666666944000) (385650938333333333333333999287/1924981760000000000000003328000) t6_1 160=true := by decide +kernel
noncomputable def t6_2 : Tile := ⟨⟨(1127/4),(2265/8),(13/25),ActualS8Row279.job6.block.lo,ActualS8Row279.job6.block.hi,(126515245000000000000000218799/160415146666666666666666944000),oddAmplitude ActualS8Row279.row ActualS8Row279.job6.block.lo,1,false,0,0,0⟩,false⟩
private theorem check6_2 : tileCheck ActualS8Row279.row ActualS8Row279.job6 (126515245000000000000000218799/160415146666666666666666944000) (385650938333333333333333999287/1924981760000000000000003328000) t6_2 160=true := by decide +kernel
noncomputable def t6_3 : Tile := ⟨⟨(2265/8),(569/2),(13/25),ActualS8Row279.job6.block.lo,ActualS8Row279.job6.block.hi,(126515245000000000000000218799/160415146666666666666666944000),oddAmplitude ActualS8Row279.row ActualS8Row279.job6.block.lo,1,false,0,0,0⟩,false⟩
private theorem check6_3 : tileCheck ActualS8Row279.row ActualS8Row279.job6 (126515245000000000000000218799/160415146666666666666666944000) (385650938333333333333333999287/1924981760000000000000003328000) t6_3 160=true := by decide +kernel
noncomputable def t6_4 : Tile := ⟨⟨(569/2),(2287/8),(13/25),ActualS8Row279.job6.block.lo,ActualS8Row279.job6.block.hi,(126515245000000000000000218799/160415146666666666666666944000),oddAmplitude ActualS8Row279.row ActualS8Row279.job6.block.lo,1,false,0,0,0⟩,false⟩
private theorem check6_4 : tileCheck ActualS8Row279.row ActualS8Row279.job6 (126515245000000000000000218799/160415146666666666666666944000) (385650938333333333333333999287/1924981760000000000000003328000) t6_4 160=true := by decide +kernel
noncomputable def t6_5 : Tile := ⟨⟨(2287/8),(1149/4),(13/25),ActualS8Row279.job6.block.lo,ActualS8Row279.job6.block.hi,(126515245000000000000000218799/160415146666666666666666944000),oddAmplitude ActualS8Row279.row ActualS8Row279.job6.block.lo,1,false,0,0,0⟩,false⟩
private theorem check6_5 : tileCheck ActualS8Row279.row ActualS8Row279.job6 (126515245000000000000000218799/160415146666666666666666944000) (385650938333333333333333999287/1924981760000000000000003328000) t6_5 160=true := by decide +kernel
noncomputable def t6_6 : Tile := ⟨⟨(1149/4),(2309/8),(13/25),ActualS8Row279.job6.block.lo,ActualS8Row279.job6.block.hi,(126515245000000000000000218799/160415146666666666666666944000),oddAmplitude ActualS8Row279.row ActualS8Row279.job6.block.lo,1,false,0,0,0⟩,false⟩
private theorem check6_6 : tileCheck ActualS8Row279.row ActualS8Row279.job6 (126515245000000000000000218799/160415146666666666666666944000) (385650938333333333333333999287/1924981760000000000000003328000) t6_6 160=true := by decide +kernel
noncomputable def t6_7 : Tile := ⟨⟨(2309/8),290,(13/25),ActualS8Row279.job6.block.lo,ActualS8Row279.job6.block.hi,(126515245000000000000000218799/160415146666666666666666944000),oddAmplitude ActualS8Row279.row ActualS8Row279.job6.block.lo,1,false,0,0,0⟩,false⟩
private theorem check6_7 : tileCheck ActualS8Row279.row ActualS8Row279.job6 (126515245000000000000000218799/160415146666666666666666944000) (385650938333333333333333999287/1924981760000000000000003328000) t6_7 160=true := by decide +kernel
theorem paid6 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row279.row ActualS8Row279.job6 := by
  apply paid_list pe rosser ActualS8Row279.row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 ActualS8Row279.job6 (126515245000000000000000218799/160415146666666666666666944000) (385650938333333333333333999287/1924981760000000000000003328000) 290 [t6_0, t6_1, t6_2, t6_3, t6_4, t6_5, t6_6, t6_7] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check6_0
  rcases hs with rfl | hs
  · exact check6_1
  rcases hs with rfl | hs
  · exact check6_2
  rcases hs with rfl | hs
  · exact check6_3
  rcases hs with rfl | hs
  · exact check6_4
  rcases hs with rfl | hs
  · exact check6_5
  rcases hs with rfl | hs
  · exact check6_6
  subst s
  exact check6_7
#print axioms paid6
noncomputable def t7_0 : Tile := ⟨⟨279,(569/2),(13/25),ActualS8Row279.job7.block.lo,ActualS8Row279.job7.block.hi,(760154916333333333333334648069/962490880000000000000001664000),oddAmplitude ActualS8Row279.row ActualS8Row279.job7.block.lo,1,false,0,0,0⟩,false⟩
private theorem check7_0 : tileCheck ActualS8Row279.row ActualS8Row279.job7 (760154916333333333333334648069/962490880000000000000001664000) (32357448333333333333333389201/160415146666666666666666944000) t7_0 160=true := by decide +kernel
noncomputable def t7_1 : Tile := ⟨⟨(569/2),290,(13/25),ActualS8Row279.job7.block.lo,ActualS8Row279.job7.block.hi,(760154916333333333333334648069/962490880000000000000001664000),oddAmplitude ActualS8Row279.row ActualS8Row279.job7.block.lo,1,false,0,0,0⟩,false⟩
private theorem check7_1 : tileCheck ActualS8Row279.row ActualS8Row279.job7 (760154916333333333333334648069/962490880000000000000001664000) (32357448333333333333333389201/160415146666666666666666944000) t7_1 160=true := by decide +kernel
theorem paid7 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row279.row ActualS8Row279.job7 := by
  apply paid_list pe rosser ActualS8Row279.row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 ActualS8Row279.job7 (760154916333333333333334648069/962490880000000000000001664000) (32357448333333333333333389201/160415146666666666666666944000) 290 [t7_0, t7_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check7_0
  subst s
  exact check7_1
#print axioms paid7
end ClosedCusp.S8Odd279Part4
