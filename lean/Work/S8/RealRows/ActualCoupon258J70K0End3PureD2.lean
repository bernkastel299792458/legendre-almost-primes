import FlexWindowJoin
import S8.RealRows.ActualS8Row258
import S9High.FlexTree
import S8.S8RawGeometry
namespace ClosedCusp.ActualCoupon258J70K0End3PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨139375, 51, 131531421/10000000, 29612309/2500000, 118449233/10000000, 0, 524288/524287, 34402192785864626039883034548959523724170823988525040423591907172271292022787921337366017863248629994709/625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 139375, 118449233/10000000, 29612309/2500000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨150646, 53, 33077353/2500000, 119226881/10000000, 59613439/5000000, 0, 524288/524287, 58893824424664833478500366185357833011572837723436209680372026544221315130699397897977855247506256499909/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 150646, 59613439/5000000, 119226881/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨162829, 54, 33271857/2500000, 1500057/125000, 120004557/10000000, 0, 524288/524287, 80657243611248499084123263099235136983978064333862082690263123836118352384671525849249291361816018045851/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 162829, 120004557/10000000, 1500057/125000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨175997, 56, 133865421/10000000, 7548889/625000, 120782221/10000000, 0, 524288/524287, 345197003384775487756233980561806426924067799908774528072939546698747911968385429177721064164011900716247/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 175997, 120782221/10000000, 7548889/625000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := ActualS8Row258.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (189947114166666666666666991069/240622720000000000000000416000) (253/320) 1670618780531000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 258 (1039/4)) (1039/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (1039/4) (523/2)) (523/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (523/2) (1053/4)) (1053/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (1053/4) 265) 265 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job70 (priorityStep (189947114166666666666666991069/240622720000000000000000416000) (253/320) 1670618780531000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 265 certificate rfl rfl (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 258 265) 265 physicalStep=true
      exact (S8FlexTree.windowNode row 258 (523/2) 265 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 258 (1039/4) (523/2) physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row (523/2) (1053/4) 265 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
#print axioms paid
end ClosedCusp.ActualCoupon258J70K0End3PureD2
