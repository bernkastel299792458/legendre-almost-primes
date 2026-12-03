import S8.SmoothOriginal
import S8.RealRows.ActualS8Row279
namespace ClosedCusp.S8Odd279Part8
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 S8SmoothMoments
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def t8_0 : Tile := ⟨⟨279,(569/2),(13/25),ActualS8Row279.job8.block.lo,ActualS8Row279.job8.block.hi,(47460463666666666666666748759/60155680000000000000000104000),oddAmplitude ActualS8Row279.row ActualS8Row279.job8.block.lo,1,false,0,0,0⟩,false⟩
private theorem check8_0 : tileCheck ActualS8Row279.row ActualS8Row279.job8 (47460463666666666666666748759/60155680000000000000000104000) (196783131666666666666667006331/962490880000000000000001664000) t8_0 160=true := by decide +kernel
noncomputable def t8_1 : Tile := ⟨⟨(569/2),290,(13/25),ActualS8Row279.job8.block.lo,ActualS8Row279.job8.block.hi,(47460463666666666666666748759/60155680000000000000000104000),oddAmplitude ActualS8Row279.row ActualS8Row279.job8.block.lo,1,false,0,0,0⟩,false⟩
private theorem check8_1 : tileCheck ActualS8Row279.row ActualS8Row279.job8 (47460463666666666666666748759/60155680000000000000000104000) (196783131666666666666667006331/962490880000000000000001664000) t8_1 160=true := by decide +kernel
theorem paid8 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row279.row ActualS8Row279.job8 := by
  apply paid_list pe rosser ActualS8Row279.row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 ActualS8Row279.job8 (47460463666666666666666748759/60155680000000000000000104000) (196783131666666666666667006331/962490880000000000000001664000) 290 [t8_0, t8_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check8_0
  subst s
  exact check8_1
#print axioms paid8
noncomputable def t9_0 : Tile := ⟨⟨279,(569/2),(13/25),ActualS8Row279.job9.block.lo,ActualS8Row279.job9.block.hi,(84286657888888888888889034691/106943431111111111111111296000),oddAmplitude ActualS8Row279.row ActualS8Row279.job9.block.lo,1,false,0,0,0⟩,false⟩
private theorem check9_0 : tileCheck ActualS8Row279.row ActualS8Row279.job9 (84286657888888888888889034691/106943431111111111111111296000) (12463848333333333333333354841/60155680000000000000000104000) t9_0 160=true := by decide +kernel
noncomputable def t9_1 : Tile := ⟨⟨(569/2),290,(13/25),ActualS8Row279.job9.block.lo,ActualS8Row279.job9.block.hi,(84286657888888888888889034691/106943431111111111111111296000),oddAmplitude ActualS8Row279.row ActualS8Row279.job9.block.lo,1,false,0,0,0⟩,false⟩
private theorem check9_1 : tileCheck ActualS8Row279.row ActualS8Row279.job9 (84286657888888888888889034691/106943431111111111111111296000) (12463848333333333333333354841/60155680000000000000000104000) t9_1 160=true := by decide +kernel
theorem paid9 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row279.row ActualS8Row279.job9 := by
  apply paid_list pe rosser ActualS8Row279.row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 ActualS8Row279.job9 (84286657888888888888889034691/106943431111111111111111296000) (12463848333333333333333354841/60155680000000000000000104000) 290 [t9_0, t9_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check9_0
  subst s
  exact check9_1
#print axioms paid9
noncomputable def t10_0 : Tile := ⟨⟨279,(569/2),(13/25),ActualS8Row279.job10.block.lo,ActualS8Row279.job10.block.hi,(378896211666666666666667322147/481245440000000000000000832000),oddAmplitude ActualS8Row279.row ActualS8Row279.job10.block.lo,1,false,0,0,0⟩,false⟩
private theorem check10_0 : tileCheck ActualS8Row279.row ActualS8Row279.job10 (378896211666666666666667322147/481245440000000000000000832000) (22451112777777777777777816509/106943431111111111111111296000) t10_0 160=true := by decide +kernel
noncomputable def t10_1 : Tile := ⟨⟨(569/2),290,(13/25),ActualS8Row279.job10.block.lo,ActualS8Row279.job10.block.hi,(378896211666666666666667322147/481245440000000000000000832000),oddAmplitude ActualS8Row279.row ActualS8Row279.job10.block.lo,1,false,0,0,0⟩,false⟩
private theorem check10_1 : tileCheck ActualS8Row279.row ActualS8Row279.job10 (378896211666666666666667322147/481245440000000000000000832000) (22451112777777777777777816509/106943431111111111111111296000) t10_1 160=true := by decide +kernel
theorem paid10 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row279.row ActualS8Row279.job10 := by
  apply paid_list pe rosser ActualS8Row279.row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 ActualS8Row279.job10 (378896211666666666666667322147/481245440000000000000000832000) (22451112777777777777777816509/106943431111111111111111296000) 290 [t10_0, t10_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check10_0
  subst s
  exact check10_1
#print axioms paid10
noncomputable def t11_0 : Tile := ⟨⟨279,(569/2),(13/25),ActualS8Row279.job11.block.lo,ActualS8Row279.job11.block.hi,(758855869666666666666667979569/962490880000000000000001664000),oddAmplitude ActualS8Row279.row ActualS8Row279.job11.block.lo,1,false,0,0,0⟩,false⟩
private theorem check11_0 : tileCheck ActualS8Row279.row ActualS8Row279.job11 (758855869666666666666667979569/962490880000000000000001664000) (102349228333333333333333509853/481245440000000000000000832000) t11_0 160=true := by decide +kernel
noncomputable def t11_1 : Tile := ⟨⟨(569/2),290,(13/25),ActualS8Row279.job11.block.lo,ActualS8Row279.job11.block.hi,(758855869666666666666667979569/962490880000000000000001664000),oddAmplitude ActualS8Row279.row ActualS8Row279.job11.block.lo,1,false,0,0,0⟩,false⟩
private theorem check11_1 : tileCheck ActualS8Row279.row ActualS8Row279.job11 (758855869666666666666667979569/962490880000000000000001664000) (102349228333333333333333509853/481245440000000000000000832000) t11_1 160=true := by decide +kernel
theorem paid11 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row279.row ActualS8Row279.job11 := by
  apply paid_list pe rosser ActualS8Row279.row (S8RowBasis.geometry 50).1 (S8RowBasis.geometry 50).2 ActualS8Row279.job11 (758855869666666666666667979569/962490880000000000000001664000) (102349228333333333333333509853/481245440000000000000000832000) 290 [t11_0, t11_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check11_0
  subst s
  exact check11_1
#print axioms paid11
end ClosedCusp.S8Odd279Part8
