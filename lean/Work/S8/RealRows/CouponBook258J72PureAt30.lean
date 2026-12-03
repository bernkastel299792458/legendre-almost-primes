import FlexWindowJoin
import S8.RealRows.ActualS8Row258
import S9High.FlexTree
import S8.S8RawGeometry

namespace ClosedCusp.GroupedCoupon258J72K30End31PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 306511896551564692221795585200177182859653513192513059139317948036812529029056091417802794864025310186728893/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 27514844044913212677716766346755952291723491420955190650708197200921683338451474377820950406660560220497607/500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 521383053670631453288329224617721354456794614293777770716043683777142875231873846303395919036648615092324337/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 123497105876368234990468857677011485631951289117758838306401047384711406678709559730304632409153606591847857/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 468033168395952316651751312793419192857164535355126751045294835747076166345615803008370127939881096569506297/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 110860415090439327834343179329367553515715950209215697385129051859303115895928988671135209762150255390061961/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 420142245085578710393889686067281613421679392302839604651094732406434411907040915442975373834902470952015387/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private abbrev row := ActualS8Row258.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))))
private def physicalStep : AbelStep := (priorityStep (2021/2400) (2023/2400) 1526005102932291309 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 258 (1039/4)) (1039/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (1039/4) (2085/8)) (2085/8) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (2085/8) (523/2)) (523/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (523/2) (2099/8)) (2099/8) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (2099/8) (1053/4)) (1053/4) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (1053/4) (2113/8)) (2113/8) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (2113/8) 265) 265 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job72 (priorityStep (2021/2400) (2023/2400) 1526005102932291309 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 265 certificate rfl rfl (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 258 265) 265 physicalStep=true
      exact (S8FlexTree.windowNode row 258 (523/2) 265 physicalStep (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))) (by decide +kernel) (S8FlexTree.windowNode row 258 (1039/4) (523/2) physicalStep (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2)) (by decide +kernel) leafCheck0 (S8FlexTree.windowNode row (1039/4) (2085/8) (523/2) physicalStep (.leaf base1 q1 s1) (.leaf base2 q2 s2) (by decide +kernel) leafCheck1 leafCheck2)) (S8FlexTree.windowNode row (523/2) (1053/4) 265 physicalStep (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6)) (by decide +kernel) (S8FlexTree.windowNode row (523/2) (2099/8) (1053/4) physicalStep (.leaf base3 q3 s3) (.leaf base4 q4 s4) (by decide +kernel) leafCheck3 leafCheck4) (S8FlexTree.windowNode row (1053/4) (2113/8) 265 physicalStep (.leaf base5 q5 s5) (.leaf base6 q6 s6) (by decide +kernel) leafCheck5 leafCheck6))))
#print axioms paid
end ClosedCusp.GroupedCoupon258J72K30End31PureD3
