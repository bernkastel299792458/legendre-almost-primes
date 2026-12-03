import FlexWindowJoin
import S8.RealRows.ActualS8Row250
import S9High.FlexTree
import S8.S8RawGeometry
namespace ClosedCusp.ActualCoupon250J105K24End27PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨15456, 24, 27445609/2500000, 96457527/10000000, 24114381/2500000, 0, 524288/524287, 4835342624177737633919926272219951725121563087782974313544941294906628532047657572171160852987308654505947/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 15456, 24114381/2500000, 96457527/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨15456, 24, 27445609/2500000, 96457527/10000000, 24114381/2500000, 0, 524288/524287, 44912691489684340095489565855067465861756147134934797686670438626179741127898038844948025988782192816660887/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 15456, 24114381/2500000, 96457527/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨15456, 24, 27445609/2500000, 96457527/10000000, 24114381/2500000, 0, 524288/524287, 1668671706332773672538822207823504419153192082475106753003332032286077434102724086199123426500478514445489/400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 15456, 24114381/2500000, 96457527/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨17002, 25, 110737871/10000000, 6088179/625000, 97410861/10000000, 0, 524288/524287, 19374153852446373655956068455618415392868835272670922042412400538142144693393419775671925931321826969743989/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 17002, 97410861/10000000, 6088179/625000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := ActualS8Row250.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (491/600) (1967/2400) 1594832612499000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 250 251) 251 physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row 251 252) 252 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 252 253) 253 physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row 253 254) 254 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job105 (priorityStep (491/600) (1967/2400) 1594832612499000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 254 certificate rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 250 254) 254 physicalStep=true
      exact (S8FlexTree.windowNode row 250 252 254 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 250 251 252 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 252 253 254 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
#print axioms paid
end ClosedCusp.ActualCoupon250J105K24End27PureD2
