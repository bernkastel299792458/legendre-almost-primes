import S8.SmoothOriginal
import S8.RealRows.ActualS8Row265
namespace ClosedCusp.S8Odd265Part8
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 S8SmoothMoments
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def t8_0 : Tile := ⟨⟨265,(1063/4),(13/25),ActualS8Row265.job8.block.lo,ActualS8Row265.job8.block.hi,(83875337000000000000000145091/106943431111111111111111296000),oddAmplitude ActualS8Row265.row ActualS8Row265.job8.block.lo,1,false,0,0,0⟩,false⟩
private theorem check8_0 : tileCheck ActualS8Row265.row ActualS8Row265.job8 (83875337000000000000000145091/106943431111111111111111296000) (12463848333333333333333354841/60155680000000000000000104000) t8_0 160=true := by decide +kernel
noncomputable def t8_1 : Tile := ⟨⟨(1063/4),(533/2),(13/25),ActualS8Row265.job8.block.lo,ActualS8Row265.job8.block.hi,(83875337000000000000000145091/106943431111111111111111296000),oddAmplitude ActualS8Row265.row ActualS8Row265.job8.block.lo,1,false,0,0,0⟩,false⟩
private theorem check8_1 : tileCheck ActualS8Row265.row ActualS8Row265.job8 (83875337000000000000000145091/106943431111111111111111296000) (12463848333333333333333354841/60155680000000000000000104000) t8_1 160=true := by decide +kernel
noncomputable def t8_2 : Tile := ⟨⟨(533/2),(1069/4),(13/25),ActualS8Row265.job8.block.lo,ActualS8Row265.job8.block.hi,(83875337000000000000000145091/106943431111111111111111296000),oddAmplitude ActualS8Row265.row ActualS8Row265.job8.block.lo,1,false,0,0,0⟩,false⟩
private theorem check8_2 : tileCheck ActualS8Row265.row ActualS8Row265.job8 (83875337000000000000000145091/106943431111111111111111296000) (12463848333333333333333354841/60155680000000000000000104000) t8_2 160=true := by decide +kernel
noncomputable def t8_3 : Tile := ⟨⟨(1069/4),268,(13/25),ActualS8Row265.job8.block.lo,ActualS8Row265.job8.block.hi,(83875337000000000000000145091/106943431111111111111111296000),oddAmplitude ActualS8Row265.row ActualS8Row265.job8.block.lo,1,false,0,0,0⟩,false⟩
private theorem check8_3 : tileCheck ActualS8Row265.row ActualS8Row265.job8 (83875337000000000000000145091/106943431111111111111111296000) (12463848333333333333333354841/60155680000000000000000104000) t8_3 160=true := by decide +kernel
theorem paid8 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row265.row ActualS8Row265.job8 := by
  apply paid_list pe rosser ActualS8Row265.row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 ActualS8Row265.job8 (83875337000000000000000145091/106943431111111111111111296000) (12463848333333333333333354841/60155680000000000000000104000) 268 [t8_0, t8_1, t8_2, t8_3] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check8_0
  rcases hs with rfl | hs
  · exact check8_1
  rcases hs with rfl | hs
  · exact check8_2
  subst s
  exact check8_3
#print axioms paid8
noncomputable def t9_0 : Tile := ⟨⟨265,(1063/4),(13/25),ActualS8Row265.job9.block.lo,ActualS8Row265.job9.block.hi,(377045267666666666666667318947/481245440000000000000000832000),oddAmplitude ActualS8Row265.row ActualS8Row265.job9.block.lo,1,false,0,0,0⟩,false⟩
private theorem check9_0 : tileCheck ActualS8Row265.row ActualS8Row265.job9 (377045267666666666666667318947/481245440000000000000000832000) (22451112777777777777777816509/106943431111111111111111296000) t9_0 160=true := by decide +kernel
noncomputable def t9_1 : Tile := ⟨⟨(1063/4),(533/2),(13/25),ActualS8Row265.job9.block.lo,ActualS8Row265.job9.block.hi,(377045267666666666666667318947/481245440000000000000000832000),oddAmplitude ActualS8Row265.row ActualS8Row265.job9.block.lo,1,false,0,0,0⟩,false⟩
private theorem check9_1 : tileCheck ActualS8Row265.row ActualS8Row265.job9 (377045267666666666666667318947/481245440000000000000000832000) (22451112777777777777777816509/106943431111111111111111296000) t9_1 160=true := by decide +kernel
noncomputable def t9_2 : Tile := ⟨⟨(533/2),(1069/4),(13/25),ActualS8Row265.job9.block.lo,ActualS8Row265.job9.block.hi,(377045267666666666666667318947/481245440000000000000000832000),oddAmplitude ActualS8Row265.row ActualS8Row265.job9.block.lo,1,false,0,0,0⟩,false⟩
private theorem check9_2 : tileCheck ActualS8Row265.row ActualS8Row265.job9 (377045267666666666666667318947/481245440000000000000000832000) (22451112777777777777777816509/106943431111111111111111296000) t9_2 160=true := by decide +kernel
noncomputable def t9_3 : Tile := ⟨⟨(1069/4),268,(13/25),ActualS8Row265.job9.block.lo,ActualS8Row265.job9.block.hi,(377045267666666666666667318947/481245440000000000000000832000),oddAmplitude ActualS8Row265.row ActualS8Row265.job9.block.lo,1,false,0,0,0⟩,false⟩
private theorem check9_3 : tileCheck ActualS8Row265.row ActualS8Row265.job9 (377045267666666666666667318947/481245440000000000000000832000) (22451112777777777777777816509/106943431111111111111111296000) t9_3 160=true := by decide +kernel
theorem paid9 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row265.row ActualS8Row265.job9 := by
  apply paid_list pe rosser ActualS8Row265.row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 ActualS8Row265.job9 (377045267666666666666667318947/481245440000000000000000832000) (22451112777777777777777816509/106943431111111111111111296000) 268 [t9_0, t9_1, t9_2, t9_3] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check9_0
  rcases hs with rfl | hs
  · exact check9_1
  rcases hs with rfl | hs
  · exact check9_2
  subst s
  exact check9_3
#print axioms paid9
noncomputable def t10_0 : Tile := ⟨⟨265,(1063/4),(13/25),ActualS8Row265.job10.block.lo,ActualS8Row265.job10.block.hi,(755153981666666666666667973169/962490880000000000000001664000),oddAmplitude ActualS8Row265.row ActualS8Row265.job10.block.lo,1,false,0,0,0⟩,false⟩
private theorem check10_0 : tileCheck ActualS8Row265.row ActualS8Row265.job10 (755153981666666666666667973169/962490880000000000000001664000) (102349228333333333333333509853/481245440000000000000000832000) t10_0 160=true := by decide +kernel
noncomputable def t10_1 : Tile := ⟨⟨(1063/4),(533/2),(13/25),ActualS8Row265.job10.block.lo,ActualS8Row265.job10.block.hi,(755153981666666666666667973169/962490880000000000000001664000),oddAmplitude ActualS8Row265.row ActualS8Row265.job10.block.lo,1,false,0,0,0⟩,false⟩
private theorem check10_1 : tileCheck ActualS8Row265.row ActualS8Row265.job10 (755153981666666666666667973169/962490880000000000000001664000) (102349228333333333333333509853/481245440000000000000000832000) t10_1 160=true := by decide +kernel
noncomputable def t10_2 : Tile := ⟨⟨(533/2),(1069/4),(13/25),ActualS8Row265.job10.block.lo,ActualS8Row265.job10.block.hi,(755153981666666666666667973169/962490880000000000000001664000),oddAmplitude ActualS8Row265.row ActualS8Row265.job10.block.lo,1,false,0,0,0⟩,false⟩
private theorem check10_2 : tileCheck ActualS8Row265.row ActualS8Row265.job10 (755153981666666666666667973169/962490880000000000000001664000) (102349228333333333333333509853/481245440000000000000000832000) t10_2 160=true := by decide +kernel
noncomputable def t10_3 : Tile := ⟨⟨(1069/4),268,(13/25),ActualS8Row265.job10.block.lo,ActualS8Row265.job10.block.hi,(755153981666666666666667973169/962490880000000000000001664000),oddAmplitude ActualS8Row265.row ActualS8Row265.job10.block.lo,1,false,0,0,0⟩,false⟩
private theorem check10_3 : tileCheck ActualS8Row265.row ActualS8Row265.job10 (755153981666666666666667973169/962490880000000000000001664000) (102349228333333333333333509853/481245440000000000000000832000) t10_3 160=true := by decide +kernel
theorem paid10 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row265.row ActualS8Row265.job10 := by
  apply paid_list pe rosser ActualS8Row265.row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 ActualS8Row265.job10 (755153981666666666666667973169/962490880000000000000001664000) (102349228333333333333333509853/481245440000000000000000832000) 268 [t10_0, t10_1, t10_2, t10_3] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check10_0
  rcases hs with rfl | hs
  · exact check10_1
  rcases hs with rfl | hs
  · exact check10_2
  subst s
  exact check10_3
#print axioms paid10
noncomputable def t11_0 : Tile := ⟨⟨265,(1063/4),(13/25),ActualS8Row265.job11.block.lo,ActualS8Row265.job11.block.hi,(62863873666666666666666775437/80207573333333333333333472000),oddAmplitude ActualS8Row265.row ActualS8Row265.job11.block.lo,1,false,0,0,0⟩,false⟩
private theorem check11_0 : tileCheck ActualS8Row265.row ActualS8Row265.job11 (62863873666666666666666775437/80207573333333333333333472000) (207336898333333333333333690831/962490880000000000000001664000) t11_0 160=true := by decide +kernel
noncomputable def t11_1 : Tile := ⟨⟨(1063/4),(533/2),(13/25),ActualS8Row265.job11.block.lo,ActualS8Row265.job11.block.hi,(62863873666666666666666775437/80207573333333333333333472000),oddAmplitude ActualS8Row265.row ActualS8Row265.job11.block.lo,1,false,0,0,0⟩,false⟩
private theorem check11_1 : tileCheck ActualS8Row265.row ActualS8Row265.job11 (62863873666666666666666775437/80207573333333333333333472000) (207336898333333333333333690831/962490880000000000000001664000) t11_1 160=true := by decide +kernel
noncomputable def t11_2 : Tile := ⟨⟨(533/2),(1069/4),(13/25),ActualS8Row265.job11.block.lo,ActualS8Row265.job11.block.hi,(62863873666666666666666775437/80207573333333333333333472000),oddAmplitude ActualS8Row265.row ActualS8Row265.job11.block.lo,1,false,0,0,0⟩,false⟩
private theorem check11_2 : tileCheck ActualS8Row265.row ActualS8Row265.job11 (62863873666666666666666775437/80207573333333333333333472000) (207336898333333333333333690831/962490880000000000000001664000) t11_2 160=true := by decide +kernel
noncomputable def t11_3 : Tile := ⟨⟨(1069/4),268,(13/25),ActualS8Row265.job11.block.lo,ActualS8Row265.job11.block.hi,(62863873666666666666666775437/80207573333333333333333472000),oddAmplitude ActualS8Row265.row ActualS8Row265.job11.block.lo,1,false,0,0,0⟩,false⟩
private theorem check11_3 : tileCheck ActualS8Row265.row ActualS8Row265.job11 (62863873666666666666666775437/80207573333333333333333472000) (207336898333333333333333690831/962490880000000000000001664000) t11_3 160=true := by decide +kernel
theorem paid11 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row265.row ActualS8Row265.job11 := by
  apply paid_list pe rosser ActualS8Row265.row (S8RowBasis.geometry 47).1 (S8RowBasis.geometry 47).2 ActualS8Row265.job11 (62863873666666666666666775437/80207573333333333333333472000) (207336898333333333333333690831/962490880000000000000001664000) 268 [t11_0, t11_1, t11_2, t11_3] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check11_0
  rcases hs with rfl | hs
  · exact check11_1
  rcases hs with rfl | hs
  · exact check11_2
  subst s
  exact check11_3
#print axioms paid11
end ClosedCusp.S8Odd265Part8
