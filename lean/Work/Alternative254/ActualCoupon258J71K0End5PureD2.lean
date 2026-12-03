import FlexWindowJoin
import S8.RealRows.ActualS8Row258
import S9High.FlexTree
import S8.S8RawGeometry
namespace ClosedCusp.ActualCoupon258J71K0End5PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨31244, 31, 116462447/10000000, 25873957/2500000, 4139833/400000, 0, 524288/524287, 2738223598027477802908134371255288600119323221947945725042406530303240149900171185171863433071540753972567/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 31244, 4139833/400000, 25873957/2500000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨33430, 32, 29284839/2500000, 104172091/10000000, 13021511/1250000, 0, 524288/524287, 1195920730358465696237788035830664909274259063052569458375453156586139149327457987185668768671272244382503/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 33430, 13021511/1250000, 104172091/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨35769, 32, 14727033/1250000, 10484837/1000000, 104848367/10000000, 0, 524288/524287, 1671421012462440754199575439596507219390349997150616950531163908335891513900317205125162277597375371659303/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 35769, 104848367/10000000, 10484837/1000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨38271, 33, 59246493/5000000, 105524479/10000000, 26381119/2500000, 0, 524288/524287, 3649970439595421893393155682086167817456844489886986309755713992156178419506945232904323225867808110654327/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 38271, 26381119/2500000, 105524479/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := ActualS8Row258.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (65063074166666666666666777773/80207573333333333333333472000) (1951/2400) 1633551258864623625 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 258 (1039/4)) (1039/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (1039/4) (523/2)) (523/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (523/2) (1053/4)) (1053/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (1053/4) 265) 265 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job71 (priorityStep (65063074166666666666666777773/80207573333333333333333472000) (1951/2400) 1633551258864623625 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 265 certificate rfl rfl (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 258 265) 265 physicalStep=true
      exact (S8FlexTree.windowNode row 258 (523/2) 265 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 258 (1039/4) (523/2) physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row (523/2) (1053/4) 265 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
#print axioms paid
end ClosedCusp.ActualCoupon258J71K0End5PureD2
