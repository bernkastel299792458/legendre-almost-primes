import FlexWindowJoin
import S8.RealRows.ActualS8Row236
import S9High.FlexTree
import S8.S8RawGeometry
namespace ClosedCusp.ActualCoupon236J70K52End55PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨18702, 26, 2233903/200000, 98363859/10000000, 6147741/625000, 0, 524288/524287, 7142832370670441825040550239943968753648754562596207436433740819726308415345691165832065915041182195434889/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 18702, 6147741/625000, 98363859/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨20572, 27, 112644911/10000000, 775913/78125, 99316861/10000000, 0, 524288/524287, 5600520763762348882017899591568644253424318259864378177549516496020546754862844817853554357739412118625713/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 20572, 99316861/10000000, 775913/78125, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨20572, 27, 112644911/10000000, 775913/78125, 99316861/10000000, 0, 524288/524287, 13722599452514762917465976581714023828206029441336839914947291313613466321613414720230406708356673861794733/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 20572, 99316861/10000000, 775913/78125, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨20572, 27, 112644911/10000000, 775913/78125, 99316861/10000000, 0, 524288/524287, 26898889396514578891866988817558368429135214054362482002721021070865218696816213557608654580017549310591303/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 20572, 99316861/10000000, 775913/78125, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := ActualS8Row236.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (1289/1600) (1291/1600) 1605861628664000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 236 (945/4)) (945/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (945/4) (473/2)) (473/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (473/2) (947/4)) (947/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (947/4) 237) 237 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job70 (priorityStep (1289/1600) (1291/1600) 1605861628664000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 237 certificate rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 236 237) 237 physicalStep=true
      exact (S8FlexTree.windowNode row 236 (473/2) 237 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 236 (945/4) (473/2) physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row (473/2) (947/4) 237 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
#print axioms paid
end ClosedCusp.ActualCoupon236J70K52End55PureD2
