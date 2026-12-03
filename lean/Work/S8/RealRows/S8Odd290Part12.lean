import S8.SmoothOriginal
import S8.RealRows.ActualS8Row290
namespace ClosedCusp.S8Odd290Part12
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 S8SmoothMoments
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def t12_0 : Tile := ⟨⟨290,298,(13/25),ActualS8Row290.job12.block.lo,ActualS8Row290.job12.block.hi,(4859412641025641025641034049/6169813333333333333333344000),oddAmplitude ActualS8Row290.row ActualS8Row290.job12.block.lo,1,false,0,0,0⟩,false⟩
private theorem check12_0 : tileCheck ActualS8Row290.row ActualS8Row290.job12 (4859412641025641025641034049/6169813333333333333333344000) (207336898333333333333333690831/962490880000000000000001664000) t12_0 160=true := by decide +kernel
noncomputable def t12_1 : Tile := ⟨⟨298,306,(13/25),ActualS8Row290.job12.block.lo,ActualS8Row290.job12.block.hi,(4859412641025641025641034049/6169813333333333333333344000),oddAmplitude ActualS8Row290.row ActualS8Row290.job12.block.lo,1,false,0,0,0⟩,false⟩
private theorem check12_1 : tileCheck ActualS8Row290.row ActualS8Row290.job12 (4859412641025641025641034049/6169813333333333333333344000) (207336898333333333333333690831/962490880000000000000001664000) t12_1 160=true := by decide +kernel
theorem paid12 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row290.row ActualS8Row290.job12 := by
  apply paid_list pe rosser ActualS8Row290.row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 ActualS8Row290.job12 (4859412641025641025641034049/6169813333333333333333344000) (207336898333333333333333690831/962490880000000000000001664000) 306 [t12_0, t12_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check12_0
  subst s
  exact check12_1
#print axioms paid12
noncomputable def t103_0 : Tile := ⟨⟨290,292,(13/25),ActualS8Row290.job103.block.lo,ActualS8Row290.job103.block.hi,(66849729666666666666666787661/240622720000000000000000416000),oddAmplitude ActualS8Row290.row ActualS8Row290.job103.block.lo,7,true,0,0,0⟩,true⟩
private theorem check103_0 : tileCheck ActualS8Row290.row ActualS8Row290.job103 (66849729666666666666666787661/240622720000000000000000416000) (131/1508) t103_0 160=true := by decide +kernel
noncomputable def t103_1 : Tile := ⟨⟨292,294,(13/25),ActualS8Row290.job103.block.lo,ActualS8Row290.job103.block.hi,(66849729666666666666666787661/240622720000000000000000416000),oddAmplitude ActualS8Row290.row ActualS8Row290.job103.block.lo,7,true,0,0,0⟩,true⟩
private theorem check103_1 : tileCheck ActualS8Row290.row ActualS8Row290.job103 (66849729666666666666666787661/240622720000000000000000416000) (131/1508) t103_1 160=true := by decide +kernel
noncomputable def t103_2 : Tile := ⟨⟨294,296,(13/25),ActualS8Row290.job103.block.lo,ActualS8Row290.job103.block.hi,(66849729666666666666666787661/240622720000000000000000416000),oddAmplitude ActualS8Row290.row ActualS8Row290.job103.block.lo,7,true,0,0,0⟩,true⟩
private theorem check103_2 : tileCheck ActualS8Row290.row ActualS8Row290.job103 (66849729666666666666666787661/240622720000000000000000416000) (131/1508) t103_2 160=true := by decide +kernel
noncomputable def t103_3 : Tile := ⟨⟨296,298,(13/25),ActualS8Row290.job103.block.lo,ActualS8Row290.job103.block.hi,(66849729666666666666666787661/240622720000000000000000416000),oddAmplitude ActualS8Row290.row ActualS8Row290.job103.block.lo,7,true,0,0,0⟩,true⟩
private theorem check103_3 : tileCheck ActualS8Row290.row ActualS8Row290.job103 (66849729666666666666666787661/240622720000000000000000416000) (131/1508) t103_3 160=true := by decide +kernel
noncomputable def t103_4 : Tile := ⟨⟨298,300,(13/25),ActualS8Row290.job103.block.lo,ActualS8Row290.job103.block.hi,(66849729666666666666666787661/240622720000000000000000416000),oddAmplitude ActualS8Row290.row ActualS8Row290.job103.block.lo,7,true,0,0,0⟩,true⟩
private theorem check103_4 : tileCheck ActualS8Row290.row ActualS8Row290.job103 (66849729666666666666666787661/240622720000000000000000416000) (131/1508) t103_4 160=true := by decide +kernel
noncomputable def t103_5 : Tile := ⟨⟨300,302,(13/25),ActualS8Row290.job103.block.lo,ActualS8Row290.job103.block.hi,(66849729666666666666666787661/240622720000000000000000416000),oddAmplitude ActualS8Row290.row ActualS8Row290.job103.block.lo,7,true,0,0,0⟩,true⟩
private theorem check103_5 : tileCheck ActualS8Row290.row ActualS8Row290.job103 (66849729666666666666666787661/240622720000000000000000416000) (131/1508) t103_5 160=true := by decide +kernel
noncomputable def t103_6 : Tile := ⟨⟨302,304,(13/25),ActualS8Row290.job103.block.lo,ActualS8Row290.job103.block.hi,(66849729666666666666666787661/240622720000000000000000416000),oddAmplitude ActualS8Row290.row ActualS8Row290.job103.block.lo,7,true,0,0,0⟩,true⟩
private theorem check103_6 : tileCheck ActualS8Row290.row ActualS8Row290.job103 (66849729666666666666666787661/240622720000000000000000416000) (131/1508) t103_6 160=true := by decide +kernel
noncomputable def t103_7 : Tile := ⟨⟨304,306,(13/25),ActualS8Row290.job103.block.lo,ActualS8Row290.job103.block.hi,(66849729666666666666666787661/240622720000000000000000416000),oddAmplitude ActualS8Row290.row ActualS8Row290.job103.block.lo,7,true,0,0,0⟩,true⟩
private theorem check103_7 : tileCheck ActualS8Row290.row ActualS8Row290.job103 (66849729666666666666666787661/240622720000000000000000416000) (131/1508) t103_7 160=true := by decide +kernel
theorem paid103 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row290.row ActualS8Row290.job103 := by
  apply paid_list pe rosser ActualS8Row290.row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 ActualS8Row290.job103 (66849729666666666666666787661/240622720000000000000000416000) (131/1508) 306 [t103_0, t103_1, t103_2, t103_3, t103_4, t103_5, t103_6, t103_7] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check103_0
  rcases hs with rfl | hs
  · exact check103_1
  rcases hs with rfl | hs
  · exact check103_2
  rcases hs with rfl | hs
  · exact check103_3
  rcases hs with rfl | hs
  · exact check103_4
  rcases hs with rfl | hs
  · exact check103_5
  rcases hs with rfl | hs
  · exact check103_6
  subst s
  exact check103_7
#print axioms paid103
noncomputable def t104_0 : Tile := ⟨⟨290,294,(13/25),ActualS8Row290.job104.block.lo,ActualS8Row290.job104.block.hi,(127359129666666666666666897797/481245440000000000000000832000),oddAmplitude ActualS8Row290.row ActualS8Row290.job104.block.lo,2,true,0,0,0⟩,true⟩
private theorem check104_0 : tileCheck ActualS8Row290.row ActualS8Row290.job104 (127359129666666666666666897797/481245440000000000000000832000) (131/1508) t104_0 160=true := by decide +kernel
noncomputable def t104_1 : Tile := ⟨⟨294,298,(13/25),ActualS8Row290.job104.block.lo,ActualS8Row290.job104.block.hi,(127359129666666666666666897797/481245440000000000000000832000),oddAmplitude ActualS8Row290.row ActualS8Row290.job104.block.lo,2,true,0,0,0⟩,true⟩
private theorem check104_1 : tileCheck ActualS8Row290.row ActualS8Row290.job104 (127359129666666666666666897797/481245440000000000000000832000) (131/1508) t104_1 160=true := by decide +kernel
noncomputable def t104_2 : Tile := ⟨⟨298,302,(13/25),ActualS8Row290.job104.block.lo,ActualS8Row290.job104.block.hi,(127359129666666666666666897797/481245440000000000000000832000),oddAmplitude ActualS8Row290.row ActualS8Row290.job104.block.lo,2,true,0,0,0⟩,true⟩
private theorem check104_2 : tileCheck ActualS8Row290.row ActualS8Row290.job104 (127359129666666666666666897797/481245440000000000000000832000) (131/1508) t104_2 160=true := by decide +kernel
noncomputable def t104_3 : Tile := ⟨⟨302,306,(13/25),ActualS8Row290.job104.block.lo,ActualS8Row290.job104.block.hi,(127359129666666666666666897797/481245440000000000000000832000),oddAmplitude ActualS8Row290.row ActualS8Row290.job104.block.lo,2,true,0,0,0⟩,true⟩
private theorem check104_3 : tileCheck ActualS8Row290.row ActualS8Row290.job104 (127359129666666666666666897797/481245440000000000000000832000) (131/1508) t104_3 160=true := by decide +kernel
theorem paid104 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row290.row ActualS8Row290.job104 := by
  apply paid_list pe rosser ActualS8Row290.row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 ActualS8Row290.job104 (127359129666666666666666897797/481245440000000000000000832000) (131/1508) 306 [t104_0, t104_1, t104_2, t104_3] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check104_0
  rcases hs with rfl | hs
  · exact check104_1
  rcases hs with rfl | hs
  · exact check104_2
  subst s
  exact check104_3
#print axioms paid104
noncomputable def t105_0 : Tile := ⟨⟨290,298,(13/25),ActualS8Row290.job105.block.lo,ActualS8Row290.job105.block.hi,(280136111111111111111111621/1113994074074074074074076000),oddAmplitude ActualS8Row290.row ActualS8Row290.job105.block.lo,2,true,0,0,0⟩,true⟩
private theorem check105_0 : tileCheck ActualS8Row290.row ActualS8Row290.job105 (280136111111111111111111621/1113994074074074074074076000) (248001666666666666666667121/2227988148148148148148152000) t105_0 160=true := by decide +kernel
noncomputable def t105_1 : Tile := ⟨⟨298,306,(13/25),ActualS8Row290.job105.block.lo,ActualS8Row290.job105.block.hi,(280136111111111111111111621/1113994074074074074074076000),oddAmplitude ActualS8Row290.row ActualS8Row290.job105.block.lo,2,true,0,0,0⟩,true⟩
private theorem check105_1 : tileCheck ActualS8Row290.row ActualS8Row290.job105 (280136111111111111111111621/1113994074074074074074076000) (248001666666666666666667121/2227988148148148148148152000) t105_1 160=true := by decide +kernel
theorem paid105 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row290.row ActualS8Row290.job105 := by
  apply paid_list pe rosser ActualS8Row290.row (S8RowBasis.geometry 51).1 (S8RowBasis.geometry 51).2 ActualS8Row290.job105 (280136111111111111111111621/1113994074074074074074076000) (248001666666666666666667121/2227988148148148148148152000) 306 [t105_0, t105_1] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check105_0
  subst s
  exact check105_1
#print axioms paid105
end ClosedCusp.S8Odd290Part12
