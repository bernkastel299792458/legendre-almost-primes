import S8.SmoothOriginal
import S8.RealRows.ActualS8Row268
namespace ClosedCusp.S8Odd268Part16
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 S8SmoothMoments
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def t103_0 : Tile := ⟨⟨268,269,(13/25),ActualS8Row268.job103.block.lo,ActualS8Row268.job103.block.hi,(1218050743589743589743591999/6169813333333333333333344000),oddAmplitude ActualS8Row268.row ActualS8Row268.job103.block.lo,3,true,0,0,0⟩,true⟩
private theorem check103_0 : tileCheck ActualS8Row268.row ActualS8Row268.job103 (1218050743589743589743591999/6169813333333333333333344000) (15217678333333333333333361587/160415146666666666666666944000) t103_0 160=true := by decide +kernel
noncomputable def t103_1 : Tile := ⟨⟨269,270,(13/25),ActualS8Row268.job103.block.lo,ActualS8Row268.job103.block.hi,(1218050743589743589743591999/6169813333333333333333344000),oddAmplitude ActualS8Row268.row ActualS8Row268.job103.block.lo,3,true,0,0,0⟩,true⟩
private theorem check103_1 : tileCheck ActualS8Row268.row ActualS8Row268.job103 (1218050743589743589743591999/6169813333333333333333344000) (15217678333333333333333361587/160415146666666666666666944000) t103_1 160=true := by decide +kernel
noncomputable def t103_2 : Tile := ⟨⟨270,271,(13/25),ActualS8Row268.job103.block.lo,ActualS8Row268.job103.block.hi,(1218050743589743589743591999/6169813333333333333333344000),oddAmplitude ActualS8Row268.row ActualS8Row268.job103.block.lo,3,true,0,0,0⟩,true⟩
private theorem check103_2 : tileCheck ActualS8Row268.row ActualS8Row268.job103 (1218050743589743589743591999/6169813333333333333333344000) (15217678333333333333333361587/160415146666666666666666944000) t103_2 160=true := by decide +kernel
noncomputable def t103_3 : Tile := ⟨⟨271,272,(13/25),ActualS8Row268.job103.block.lo,ActualS8Row268.job103.block.hi,(1218050743589743589743591999/6169813333333333333333344000),oddAmplitude ActualS8Row268.row ActualS8Row268.job103.block.lo,3,true,0,0,0⟩,true⟩
private theorem check103_3 : tileCheck ActualS8Row268.row ActualS8Row268.job103 (1218050743589743589743591999/6169813333333333333333344000) (15217678333333333333333361587/160415146666666666666666944000) t103_3 160=true := by decide +kernel
theorem paid103 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row268.row ActualS8Row268.job103 := by
  apply paid_list pe rosser ActualS8Row268.row (S8RowBasis.geometry 48).1 (S8RowBasis.geometry 48).2 ActualS8Row268.job103 (1218050743589743589743591999/6169813333333333333333344000) (15217678333333333333333361587/160415146666666666666666944000) 272 [t103_0, t103_1, t103_2, t103_3] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check103_0
  rcases hs with rfl | hs
  · exact check103_1
  rcases hs with rfl | hs
  · exact check103_2
  subst s
  exact check103_3
#print axioms paid103
end ClosedCusp.S8Odd268Part16
