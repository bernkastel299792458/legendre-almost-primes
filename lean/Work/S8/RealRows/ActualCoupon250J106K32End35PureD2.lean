import FlexWindowJoin
import S8.RealRows.ActualS8Row250
import S9High.FlexTree
import S8.S8RawGeometry
namespace ClosedCusp.ActualCoupon250J106K32End35PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 275533310451632434953580392526568562944917430167577832868926145502791196162148538751692336452136327712807809/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 25771454289293015984024128596580104550942085667989012236191228124922497939103735675242028835386505734169169/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 48209623373411218468778621602917051328282274233131987925038678594107873107305900073251669413280358774581247/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨7210, 19, 102151159/10000000, 22208061/2500000, 88832241/10000000, 0, 524288/524287, 112729755164212539460232658319047425530947225988216803314551770984544847282547047325916897083812982755516149/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7210, 88832241/10000000, 22208061/2500000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := ActualS8Row250.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (1331/1600) (200431330833333333333333675569/240622720000000000000000416000) 1552076714141000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 250 251) 251 physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row 251 252) 252 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 252 253) 253 physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row 253 254) 254 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job106 (priorityStep (1331/1600) (200431330833333333333333675569/240622720000000000000000416000) 1552076714141000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 254 certificate rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 250 254) 254 physicalStep=true
      exact (S8FlexTree.windowNode row 250 252 254 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 250 251 252 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 252 253 254 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
#print axioms paid
end ClosedCusp.ActualCoupon250J106K32End35PureD2
