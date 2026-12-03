import FlexWindowJoin
import S8.RealRows.ActualS8Row237
import S8.S8RawGeometry
import S9High.FlexTree

section
namespace ClosedCusp.DyadicPure237J72K4End7PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨3700, 15, 95480767/10000000, 41080441/5000000, 82160879/10000000, 0, 524288/524287, 177685624968810660305979027046893698822078498768599071155942297432407573709819750793708446851076380853951631/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3700, 82160879/10000000, 41080441/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨3700, 15, 95480767/10000000, 41080441/5000000, 82160879/10000000, 0, 524288/524287, 845785895846204759764834295517814457160444884694741043776245891291777025702192695383236694415999906424102411/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3700, 82160879/10000000, 41080441/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨3700, 15, 95480767/10000000, 41080441/5000000, 82160879/10000000, 0, 524288/524287, 805190382438572538232375742334769407239521783478771766717870448668669942683685149316976230203883033187358179/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3700, 82160879/10000000, 41080441/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨3700, 15, 95480767/10000000, 41080441/5000000, 82160879/10000000, 0, 524288/524287, 383271673809907939598050611517103753007334884233664746872018142814371278482483492426329895953133112970616839/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3700, 82160879/10000000, 41080441/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := ActualS8Row237.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (1001/1200) (401/480) 1532509442841000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 237 (951/4)) (951/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (951/4) (477/2)) (477/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (477/2) (957/4)) (957/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (957/4) 240) 240 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job72 (priorityStep (1001/1200) (401/480) 1532509442841000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 240 certificate rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 237 240) 240 physicalStep=true
      exact (S8FlexTree.windowNode row 237 (477/2) 240 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 237 (951/4) (477/2) physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row (477/2) (957/4) 240 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
#print axioms paid
end ClosedCusp.DyadicPure237J72K4End7PureD2
end

section
namespace ClosedCusp.DyadicPure237J72K8End11PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨3364, 14, 3781869/400000, 40604431/5000000, 81208859/10000000, 0, 524288/524287, 5181975648246273397250363916046074806817051605874174583912538343193512094206609948588804038302190942753157/50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3364, 81208859/10000000, 40604431/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨3364, 14, 3781869/400000, 40604431/5000000, 81208859/10000000, 0, 524288/524287, 987131980541121074695644292329869456920187555636823842159825060875813577191696478329496963075103522579953307/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3364, 81208859/10000000, 40604431/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨3364, 14, 3781869/400000, 40604431/5000000, 81208859/10000000, 0, 524288/524287, 940210465227495502138962059099493684597177891021367059760265512846848326533920924448110918816281561933621583/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3364, 81208859/10000000, 40604431/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨3700, 15, 95480767/10000000, 41080441/5000000, 82160879/10000000, 0, 524288/524287, 179103855684772606923953973289020768100661388674094745305511691933485186521854256387962875724056591004936623/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3700, 82160879/10000000, 41080441/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := ActualS8Row237.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (401/480) (251/300) 1528504203940000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 237 (951/4)) (951/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (951/4) (477/2)) (477/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (477/2) (957/4)) (957/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (957/4) 240) 240 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job72 (priorityStep (401/480) (251/300) 1528504203940000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 240 certificate rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 237 240) 240 physicalStep=true
      exact (S8FlexTree.windowNode row 237 (477/2) 240 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 237 (951/4) (477/2) physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row (477/2) (957/4) 240 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
#print axioms paid
end ClosedCusp.DyadicPure237J72K8End11PureD2
end
