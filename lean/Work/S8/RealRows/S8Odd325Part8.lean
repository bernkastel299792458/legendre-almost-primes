import S8.SmoothOriginal
import S8.RealRows.ActualS8Row325
namespace ClosedCusp.S8Odd325Part8
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 S8SmoothMoments
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def t8_0 : Tile := ⟨⟨325,332,(13/25),ActualS8Row325.job8.block.lo,ActualS8Row325.job8.block.hi,(763856804333333333333334654469/962490880000000000000001664000),oddAmplitude ActualS8Row325.row ActualS8Row325.job8.block.lo,1,false,0,0,0⟩,false⟩
private theorem check8_0 : tileCheck ActualS8Row325.row ActualS8Row325.job8 (763856804333333333333334654469/962490880000000000000001664000) (32357448333333333333333389201/160415146666666666666666944000) t8_0 160=true := by decide +kernel
noncomputable def t8_1 : Tile := ⟨⟨332,339,(13/25),ActualS8Row325.job8.block.lo,ActualS8Row325.job8.block.hi,(763856804333333333333334654469/962490880000000000000001664000),oddAmplitude ActualS8Row325.row ActualS8Row325.job8.block.lo,1,false,0,0,0⟩,false⟩
private theorem check8_1 : tileCheck ActualS8Row325.row ActualS8Row325.job8 (763856804333333333333334654469/962490880000000000000001664000) (32357448333333333333333389201/160415146666666666666666944000) t8_1 160=true := by decide +kernel
theorem paid8 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row325.row ActualS8Row325.job8 := by
  apply paid_list pe rosser ActualS8Row325.row (S8RowBasis.geometry 53).1 (S8RowBasis.geometry 53).2 ActualS8Row325.job8 (763856804333333333333334654469/962490880000000000000001664000) (32357448333333333333333389201/160415146666666666666666944000) 339 [t8_0, t8_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check8_0
  subst s
  exact check8_1
#print axioms paid8
noncomputable def t9_0 : Tile := ⟨⟨325,332,(13/25),ActualS8Row325.job9.block.lo,ActualS8Row325.job9.block.hi,(47691831666666666666666749159/60155680000000000000000104000),oddAmplitude ActualS8Row325.row ActualS8Row325.job9.block.lo,1,false,0,0,0⟩,false⟩
private theorem check9_0 : tileCheck ActualS8Row325.row ActualS8Row325.job9 (47691831666666666666666749159/60155680000000000000000104000) (196783131666666666666667006331/962490880000000000000001664000) t9_0 160=true := by decide +kernel
noncomputable def t9_1 : Tile := ⟨⟨332,339,(13/25),ActualS8Row325.job9.block.lo,ActualS8Row325.job9.block.hi,(47691831666666666666666749159/60155680000000000000000104000),oddAmplitude ActualS8Row325.row ActualS8Row325.job9.block.lo,1,false,0,0,0⟩,false⟩
private theorem check9_1 : tileCheck ActualS8Row325.row ActualS8Row325.job9 (47691831666666666666666749159/60155680000000000000000104000) (196783131666666666666667006331/962490880000000000000001664000) t9_1 160=true := by decide +kernel
theorem paid9 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row325.row ActualS8Row325.job9 := by
  apply paid_list pe rosser ActualS8Row325.row (S8RowBasis.geometry 53).1 (S8RowBasis.geometry 53).2 ActualS8Row325.job9 (47691831666666666666666749159/60155680000000000000000104000) (196783131666666666666667006331/962490880000000000000001664000) 339 [t9_0, t9_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check9_0
  subst s
  exact check9_1
#print axioms paid9
noncomputable def t10_0 : Tile := ⟨⟨325,332,(13/25),ActualS8Row325.job10.block.lo,ActualS8Row325.job10.block.hi,(6515229136752136752136763407/8226417777777777777777792000),oddAmplitude ActualS8Row325.row ActualS8Row325.job10.block.lo,1,false,0,0,0⟩,false⟩
private theorem check10_0 : tileCheck ActualS8Row325.row ActualS8Row325.job10 (6515229136752136752136763407/8226417777777777777777792000) (12463848333333333333333354841/60155680000000000000000104000) t10_0 160=true := by decide +kernel
noncomputable def t10_1 : Tile := ⟨⟨332,339,(13/25),ActualS8Row325.job10.block.lo,ActualS8Row325.job10.block.hi,(6515229136752136752136763407/8226417777777777777777792000),oddAmplitude ActualS8Row325.row ActualS8Row325.job10.block.lo,1,false,0,0,0⟩,false⟩
private theorem check10_1 : tileCheck ActualS8Row325.row ActualS8Row325.job10 (6515229136752136752136763407/8226417777777777777777792000) (12463848333333333333333354841/60155680000000000000000104000) t10_1 160=true := by decide +kernel
theorem paid10 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row325.row ActualS8Row325.job10 := by
  apply paid_list pe rosser ActualS8Row325.row (S8RowBasis.geometry 53).1 (S8RowBasis.geometry 53).2 ActualS8Row325.job10 (6515229136752136752136763407/8226417777777777777777792000) (12463848333333333333333354841/60155680000000000000000104000) 339 [t10_0, t10_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check10_0
  subst s
  exact check10_1
#print axioms paid10
noncomputable def t11_0 : Tile := ⟨⟨325,332,(13/25),ActualS8Row325.job11.block.lo,ActualS8Row325.job11.block.hi,(380747155666666666666667325347/481245440000000000000000832000),oddAmplitude ActualS8Row325.row ActualS8Row325.job11.block.lo,1,false,0,0,0⟩,false⟩
private theorem check11_0 : tileCheck ActualS8Row325.row ActualS8Row325.job11 (380747155666666666666667325347/481245440000000000000000832000) (22451112777777777777777816509/106943431111111111111111296000) t11_0 160=true := by decide +kernel
noncomputable def t11_1 : Tile := ⟨⟨332,339,(13/25),ActualS8Row325.job11.block.lo,ActualS8Row325.job11.block.hi,(380747155666666666666667325347/481245440000000000000000832000),oddAmplitude ActualS8Row325.row ActualS8Row325.job11.block.lo,1,false,0,0,0⟩,false⟩
private theorem check11_1 : tileCheck ActualS8Row325.row ActualS8Row325.job11 (380747155666666666666667325347/481245440000000000000000832000) (22451112777777777777777816509/106943431111111111111111296000) t11_1 160=true := by decide +kernel
theorem paid11 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row325.row ActualS8Row325.job11 := by
  apply paid_list pe rosser ActualS8Row325.row (S8RowBasis.geometry 53).1 (S8RowBasis.geometry 53).2 ActualS8Row325.job11 (380747155666666666666667325347/481245440000000000000000832000) (22451112777777777777777816509/106943431111111111111111296000) 339 [t11_0, t11_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check11_0
  subst s
  exact check11_1
#print axioms paid11
end ClosedCusp.S8Odd325Part8
