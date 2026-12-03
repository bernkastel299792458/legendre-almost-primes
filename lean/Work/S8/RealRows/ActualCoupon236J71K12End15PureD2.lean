import FlexWindowJoin
import S8.RealRows.ActualS8Row236
import S9High.FlexTree
import S8.S8RawGeometry
namespace ClosedCusp.ActualCoupon236J71K12End15PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨11613, 22, 53462059/5000000, 46799403/5000000, 93598803/10000000, 0, 524288/524287, 42889336795277616139613936597196553537821503572559277321506428123809001147230451744010094551896689376226487/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 11613, 93598803/10000000, 46799403/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨11613, 22, 53462059/5000000, 46799403/5000000, 93598803/10000000, 0, 524288/524287, 42084586986447435377176471967480875974126537558056889974705879588855587641088933042640606942112678332036089/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 11613, 93598803/10000000, 46799403/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨11613, 22, 53462059/5000000, 46799403/5000000, 93598803/10000000, 0, 524288/524287, 82589874041366449065219938115474860610136795070328988113357275503508381516110509424467775568358233455352723/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 11613, 93598803/10000000, 46799403/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨11613, 22, 53462059/5000000, 46799403/5000000, 93598803/10000000, 0, 524288/524287, 10130025893395040559518541866867708317569625026535217283710000083375263608491828863111654824443837699313497/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 11613, 93598803/10000000, 46799403/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := ActualS8Row236.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (391/480) (979/1200) 1585496543828000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 236 (945/4)) (945/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (945/4) (473/2)) (473/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (473/2) (947/4)) (947/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (947/4) 237) 237 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job71 (priorityStep (391/480) (979/1200) 1585496543828000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 237 certificate rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 236 237) 237 physicalStep=true
      exact (S8FlexTree.windowNode row 236 (473/2) 237 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 236 (945/4) (473/2) physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row (473/2) (947/4) 237 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
#print axioms paid
end ClosedCusp.ActualCoupon236J71K12End15PureD2
