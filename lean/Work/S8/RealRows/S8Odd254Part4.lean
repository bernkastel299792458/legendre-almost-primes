import S8.SmoothOriginal
import S8.RealRows.ActualS8Row254
namespace ClosedCusp.S8Odd254Part4
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 S8SmoothMoments
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def t100_0 : Tile := ⟨⟨254,255,(13/25),ActualS8Row254.job100.block.lo,ActualS8Row254.job100.block.hi,(64709698166666666666666782381/240622720000000000000000416000),oddAmplitude ActualS8Row254.row ActualS8Row254.job100.block.lo,6,true,0,0,0⟩,true⟩
private theorem check100_0 : tileCheck ActualS8Row254.row ActualS8Row254.job100 (64709698166666666666666782381/240622720000000000000000416000) (55917714166666666666666767181/481245440000000000000000832000) t100_0 160=true := by decide +kernel
noncomputable def t100_1 : Tile := ⟨⟨255,256,(13/25),ActualS8Row254.job100.block.lo,ActualS8Row254.job100.block.hi,(64709698166666666666666782381/240622720000000000000000416000),oddAmplitude ActualS8Row254.row ActualS8Row254.job100.block.lo,6,true,0,0,0⟩,true⟩
private theorem check100_1 : tileCheck ActualS8Row254.row ActualS8Row254.job100 (64709698166666666666666782381/240622720000000000000000416000) (55917714166666666666666767181/481245440000000000000000832000) t100_1 160=true := by decide +kernel
noncomputable def t100_2 : Tile := ⟨⟨256,257,(13/25),ActualS8Row254.job100.block.lo,ActualS8Row254.job100.block.hi,(64709698166666666666666782381/240622720000000000000000416000),oddAmplitude ActualS8Row254.row ActualS8Row254.job100.block.lo,6,true,0,0,0⟩,true⟩
private theorem check100_2 : tileCheck ActualS8Row254.row ActualS8Row254.job100 (64709698166666666666666782381/240622720000000000000000416000) (55917714166666666666666767181/481245440000000000000000832000) t100_2 160=true := by decide +kernel
noncomputable def t100_3 : Tile := ⟨⟨257,258,(13/25),ActualS8Row254.job100.block.lo,ActualS8Row254.job100.block.hi,(64709698166666666666666782381/240622720000000000000000416000),oddAmplitude ActualS8Row254.row ActualS8Row254.job100.block.lo,6,true,0,0,0⟩,true⟩
private theorem check100_3 : tileCheck ActualS8Row254.row ActualS8Row254.job100 (64709698166666666666666782381/240622720000000000000000416000) (55917714166666666666666767181/481245440000000000000000832000) t100_3 160=true := by decide +kernel
theorem paid100 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row254.row ActualS8Row254.job100 := by
  apply paid_list pe rosser ActualS8Row254.row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 ActualS8Row254.job100 (64709698166666666666666782381/240622720000000000000000416000) (55917714166666666666666767181/481245440000000000000000832000) 258 [t100_0, t100_1, t100_2, t100_3] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check100_0
  rcases hs with rfl | hs
  · exact check100_1
  rcases hs with rfl | hs
  · exact check100_2
  subst s
  exact check100_3
#print axioms paid100
noncomputable def t101_0 : Tile := ⟨⟨254,255,(13/25),ActualS8Row254.job101.block.lo,ActualS8Row254.job101.block.hi,(278878240740740740740741241/1113994074074074074074076000),oddAmplitude ActualS8Row254.row ActualS8Row254.job101.block.lo,3,true,0,0,0⟩,true⟩
private theorem check101_0 : tileCheck ActualS8Row254.row ActualS8Row254.job101 (278878240740740740740741241/1113994074074074074074076000) (246743796296296296296296741/2227988148148148148148152000) t101_0 160=true := by decide +kernel
noncomputable def t101_1 : Tile := ⟨⟨255,256,(13/25),ActualS8Row254.job101.block.lo,ActualS8Row254.job101.block.hi,(278878240740740740740741241/1113994074074074074074076000),oddAmplitude ActualS8Row254.row ActualS8Row254.job101.block.lo,3,true,0,0,0⟩,true⟩
private theorem check101_1 : tileCheck ActualS8Row254.row ActualS8Row254.job101 (278878240740740740740741241/1113994074074074074074076000) (246743796296296296296296741/2227988148148148148148152000) t101_1 160=true := by decide +kernel
noncomputable def t101_2 : Tile := ⟨⟨256,257,(13/25),ActualS8Row254.job101.block.lo,ActualS8Row254.job101.block.hi,(278878240740740740740741241/1113994074074074074074076000),oddAmplitude ActualS8Row254.row ActualS8Row254.job101.block.lo,3,true,0,0,0⟩,true⟩
private theorem check101_2 : tileCheck ActualS8Row254.row ActualS8Row254.job101 (278878240740740740740741241/1113994074074074074074076000) (246743796296296296296296741/2227988148148148148148152000) t101_2 160=true := by decide +kernel
noncomputable def t101_3 : Tile := ⟨⟨257,258,(13/25),ActualS8Row254.job101.block.lo,ActualS8Row254.job101.block.hi,(278878240740740740740741241/1113994074074074074074076000),oddAmplitude ActualS8Row254.row ActualS8Row254.job101.block.lo,3,true,0,0,0⟩,true⟩
private theorem check101_3 : tileCheck ActualS8Row254.row ActualS8Row254.job101 (278878240740740740740741241/1113994074074074074074076000) (246743796296296296296296741/2227988148148148148148152000) t101_3 160=true := by decide +kernel
theorem paid101 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row254.row ActualS8Row254.job101 := by
  apply paid_list pe rosser ActualS8Row254.row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 ActualS8Row254.job101 (278878240740740740740741241/1113994074074074074074076000) (246743796296296296296296741/2227988148148148148148152000) 258 [t101_0, t101_1, t101_2, t101_3] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check101_0
  rcases hs with rfl | hs
  · exact check101_1
  rcases hs with rfl | hs
  · exact check101_2
  subst s
  exact check101_3
#print axioms paid101
noncomputable def t102_0 : Tile := ⟨⟨254,255,(13/25),ActualS8Row254.job102.block.lo,ActualS8Row254.job102.block.hi,(55765701833333333333333433731/240622720000000000000000416000),oddAmplitude ActualS8Row254.row ActualS8Row254.job102.block.lo,3,true,0,0,0⟩,true⟩
private theorem check102_0 : tileCheck ActualS8Row254.row ActualS8Row254.job102 (55765701833333333333333433731/240622720000000000000000416000) (50675605833333333333333424931/481245440000000000000000832000) t102_0 160=true := by decide +kernel
noncomputable def t102_1 : Tile := ⟨⟨255,256,(13/25),ActualS8Row254.job102.block.lo,ActualS8Row254.job102.block.hi,(55765701833333333333333433731/240622720000000000000000416000),oddAmplitude ActualS8Row254.row ActualS8Row254.job102.block.lo,3,true,0,0,0⟩,true⟩
private theorem check102_1 : tileCheck ActualS8Row254.row ActualS8Row254.job102 (55765701833333333333333433731/240622720000000000000000416000) (50675605833333333333333424931/481245440000000000000000832000) t102_1 160=true := by decide +kernel
noncomputable def t102_2 : Tile := ⟨⟨256,257,(13/25),ActualS8Row254.job102.block.lo,ActualS8Row254.job102.block.hi,(55765701833333333333333433731/240622720000000000000000416000),oddAmplitude ActualS8Row254.row ActualS8Row254.job102.block.lo,3,true,0,0,0⟩,true⟩
private theorem check102_2 : tileCheck ActualS8Row254.row ActualS8Row254.job102 (55765701833333333333333433731/240622720000000000000000416000) (50675605833333333333333424931/481245440000000000000000832000) t102_2 160=true := by decide +kernel
noncomputable def t102_3 : Tile := ⟨⟨257,258,(13/25),ActualS8Row254.job102.block.lo,ActualS8Row254.job102.block.hi,(55765701833333333333333433731/240622720000000000000000416000),oddAmplitude ActualS8Row254.row ActualS8Row254.job102.block.lo,3,true,0,0,0⟩,true⟩
private theorem check102_3 : tileCheck ActualS8Row254.row ActualS8Row254.job102 (55765701833333333333333433731/240622720000000000000000416000) (50675605833333333333333424931/481245440000000000000000832000) t102_3 160=true := by decide +kernel
theorem paid102 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row254.row ActualS8Row254.job102 := by
  apply paid_list pe rosser ActualS8Row254.row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 ActualS8Row254.job102 (55765701833333333333333433731/240622720000000000000000416000) (50675605833333333333333424931/481245440000000000000000832000) 258 [t102_0, t102_1, t102_2, t102_3] 160 rfl (by decide +kernel)
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact check102_0
  rcases hs with rfl | hs
  · exact check102_1
  rcases hs with rfl | hs
  · exact check102_2
  subst s
  exact check102_3
#print axioms paid102
noncomputable def t103_0 : Tile := ⟨⟨254,255,(13/25),ActualS8Row254.job103.block.lo,ActualS8Row254.job103.block.hi,(25878219833333333333333380103/120311360000000000000000208000),oddAmplitude ActualS8Row254.row ActualS8Row254.job103.block.lo,3,true,0,0,0⟩,true⟩
private theorem check103_0 : tileCheck ActualS8Row254.row ActualS8Row254.job103 (25878219833333333333333380103/120311360000000000000000208000) (24027275833333333333333376903/240622720000000000000000416000) t103_0 160=true := by decide +kernel
noncomputable def t103_1 : Tile := ⟨⟨255,256,(13/25),ActualS8Row254.job103.block.lo,ActualS8Row254.job103.block.hi,(25878219833333333333333380103/120311360000000000000000208000),oddAmplitude ActualS8Row254.row ActualS8Row254.job103.block.lo,3,true,0,0,0⟩,true⟩
private theorem check103_1 : tileCheck ActualS8Row254.row ActualS8Row254.job103 (25878219833333333333333380103/120311360000000000000000208000) (24027275833333333333333376903/240622720000000000000000416000) t103_1 160=true := by decide +kernel
noncomputable def t103_2 : Tile := ⟨⟨256,257,(13/25),ActualS8Row254.job103.block.lo,ActualS8Row254.job103.block.hi,(25878219833333333333333380103/120311360000000000000000208000),oddAmplitude ActualS8Row254.row ActualS8Row254.job103.block.lo,3,true,0,0,0⟩,true⟩
private theorem check103_2 : tileCheck ActualS8Row254.row ActualS8Row254.job103 (25878219833333333333333380103/120311360000000000000000208000) (24027275833333333333333376903/240622720000000000000000416000) t103_2 160=true := by decide +kernel
noncomputable def t103_3 : Tile := ⟨⟨257,258,(13/25),ActualS8Row254.job103.block.lo,ActualS8Row254.job103.block.hi,(25878219833333333333333380103/120311360000000000000000208000),oddAmplitude ActualS8Row254.row ActualS8Row254.job103.block.lo,3,true,0,0,0⟩,true⟩
private theorem check103_3 : tileCheck ActualS8Row254.row ActualS8Row254.job103 (25878219833333333333333380103/120311360000000000000000208000) (24027275833333333333333376903/240622720000000000000000416000) t103_3 160=true := by decide +kernel
theorem paid103 (pe : LegendreInputs.PrimeEstimates) : OscillationJob ActualS8Row254.row ActualS8Row254.job103 := by
  apply paid_list pe rosser ActualS8Row254.row (S8RowBasis.geometry 45).1 (S8RowBasis.geometry 45).2 ActualS8Row254.job103 (25878219833333333333333380103/120311360000000000000000208000) (24027275833333333333333376903/240622720000000000000000416000) 258 [t103_0, t103_1, t103_2, t103_3] 160 rfl (by decide +kernel)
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
end ClosedCusp.S8Odd254Part4
