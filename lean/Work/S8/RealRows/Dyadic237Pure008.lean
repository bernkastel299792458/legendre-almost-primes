import FlexWindowJoin
import S8.RealRows.ActualS8Row237
import S8.S8RawGeometry
import S9High.FlexTree

section
namespace ClosedCusp.DyadicPure237J71K24End27PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨9597, 21, 105020169/10000000, 4584603/500000, 91692057/10000000, 0, 524288/524287, 15779509127860706702408361476489447395760754845449863758183337604329626949458178881096901024988785961662943/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 9597, 91692057/10000000, 4584603/500000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨9597, 21, 105020169/10000000, 4584603/500000, 91692057/10000000, 0, 524288/524287, 3732414512357487890890760204931402151018934327554856163691154763855799986040777560563800680905910193070333/312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 9597, 91692057/10000000, 4584603/500000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨9597, 21, 105020169/10000000, 4584603/500000, 91692057/10000000, 0, 524288/524287, 113004625260166027907156223574899073545067790873078159308357867350905449283445789798355514644496661671506279/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 9597, 91692057/10000000, 4584603/500000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨9597, 21, 105020169/10000000, 4584603/500000, 91692057/10000000, 0, 524288/524287, 53459217250282834790835292898630750583504440026065657950449813272614886014961808288260667831921837102169913/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 9597, 91692057/10000000, 4584603/500000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := ActualS8Row237.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (491/600) (1967/2400) 1578596835309000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 237 (951/4)) (951/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (951/4) (477/2)) (477/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (477/2) (957/4)) (957/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (957/4) 240) 240 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job71 (priorityStep (491/600) (1967/2400) 1578596835309000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 240 certificate rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 237 240) 240 physicalStep=true
      exact (S8FlexTree.windowNode row 237 (477/2) 240 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 237 (951/4) (477/2) physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row (477/2) (957/4) 240 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
#print axioms paid
end ClosedCusp.DyadicPure237J71K24End27PureD2
end

section
namespace ClosedCusp.DyadicPure237J71K28End31PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨8725, 20, 20813423/2000000, 90739479/10000000, 22684869/2500000, 0, 524288/524287, 147260591609401332033744001361635401003997716882672101766741718820214772715562335398827869811166685138544911/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 8725, 22684869/2500000, 90739479/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨8725, 20, 20813423/2000000, 90739479/10000000, 22684869/2500000, 0, 524288/524287, 139397386421447822178137178580673671583131341233026863201080425313990237949539493450076209600146806210685711/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 8725, 22684869/2500000, 90739479/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨9597, 21, 105020169/10000000, 4584603/500000, 91692057/10000000, 0, 524288/524287, 65977024568363551181920467629198281118110656521190237286014893436700897542913165414446496833386230231298713/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 9597, 91692057/10000000, 4584603/500000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨9597, 21, 105020169/10000000, 4584603/500000, 91692057/10000000, 0, 524288/524287, 12490816026446520982497637627327379270702878758719364334832189965960827686972746735923878658810857654950353/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 9597, 91692057/10000000, 4584603/500000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := ActualS8Row237.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (1967/2400) (197/240) 1574006338944000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 237 (951/4)) (951/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (951/4) (477/2)) (477/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (477/2) (957/4)) (957/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (957/4) 240) 240 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job71 (priorityStep (1967/2400) (197/240) 1574006338944000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 240 certificate rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 237 240) 240 physicalStep=true
      exact (S8FlexTree.windowNode row 237 (477/2) 240 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 237 (951/4) (477/2) physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row (477/2) (957/4) 240 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
#print axioms paid
end ClosedCusp.DyadicPure237J71K28End31PureD2
end

section
namespace ClosedCusp.DyadicPure237J71K32End35PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨7932, 19, 103125251/10000000, 44893303/5000000, 89786603/10000000, 0, 524288/524287, 171786727215598943772841829889037732503394588931831228227134332118099528935880892689561112693708939255779439/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7932, 89786603/10000000, 44893303/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨8725, 20, 20813423/2000000, 90739479/10000000, 22684869/2500000, 0, 524288/524287, 16269320500170794275412447725001461808355036711767052298579441068568094293567775393732937494656333445790851/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 8725, 22684869/2500000, 90739479/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨8725, 20, 20813423/2000000, 90739479/10000000, 22684869/2500000, 0, 524288/524287, 154081047952604951868430146535328095246169595159862635834468692411039441946960364689992922974636552152734483/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 8725, 22684869/2500000, 90739479/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨8725, 20, 20813423/2000000, 90739479/10000000, 22684869/2500000, 0, 524288/524287, 145924775026244741233276195878504624649550931534483628719267199684892208050471470369348700067011033629933527/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 8725, 22684869/2500000, 90739479/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := ActualS8Row237.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (197/240) (1973/2400) 1570760516684000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 237 (951/4)) (951/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (951/4) (477/2)) (477/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (477/2) (957/4)) (957/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (957/4) 240) 240 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job71 (priorityStep (197/240) (1973/2400) 1570760516684000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 240 certificate rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 237 240) 240 physicalStep=true
      exact (S8FlexTree.windowNode row 237 (477/2) 240 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 237 (951/4) (477/2) physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row (477/2) (957/4) 240 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
#print axioms paid
end ClosedCusp.DyadicPure237J71K32End35PureD2
end

section
namespace ClosedCusp.DyadicPure237J71K36End39PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨7210, 19, 102151159/10000000, 22208061/2500000, 88832241/10000000, 0, 524288/524287, 50099417849891693734670767472159092540468671066898470450299194193265187740634511463369983726899751437997569/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7210, 88832241/10000000, 22208061/2500000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨7932, 19, 103125251/10000000, 44893303/5000000, 89786603/10000000, 0, 524288/524287, 189882175220289584930091190775490567803184971708637989858297635352369738637311708191994692948575562756163049/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7932, 89786603/10000000, 44893303/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨7932, 19, 103125251/10000000, 44893303/5000000, 89786603/10000000, 0, 524288/524287, 179918460202560527465525023776319002987702694805134625636920546233699324785999320172776839270583332986510131/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7932, 89786603/10000000, 44893303/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨7932, 19, 103125251/10000000, 44893303/5000000, 89786603/10000000, 0, 524288/524287, 85238786326588905318320061205338965417672053332209411057180660420117593747790818874490227132990616264489503/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7932, 89786603/10000000, 44893303/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := ActualS8Row237.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (1973/2400) (247/300) 1567463899771000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 237 (951/4)) (951/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (951/4) (477/2)) (477/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (477/2) (957/4)) (957/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (957/4) 240) 240 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job71 (priorityStep (1973/2400) (247/300) 1567463899771000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 240 certificate rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 237 240) 240 physicalStep=true
      exact (S8FlexTree.windowNode row 237 (477/2) 240 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 237 (951/4) (477/2) physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row (477/2) (957/4) 240 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
#print axioms paid
end ClosedCusp.DyadicPure237J71K36End39PureD2
end

section
namespace ClosedCusp.DyadicPure237J71K40End43PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨7210, 19, 102151159/10000000, 22208061/2500000, 88832241/10000000, 0, 524288/524287, 23377374581429444864918107290924141732038920942540746294610729288097135198505434930006106027059896081213941/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7210, 88832241/10000000, 22208061/2500000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨7210, 19, 102151159/10000000, 22208061/2500000, 88832241/10000000, 0, 524288/524287, 221614912964622392780074286360211286323231300624049719428350843899865371722957820929737201940871115604742227/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7210, 88832241/10000000, 22208061/2500000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨7210, 19, 102151159/10000000, 22208061/2500000, 88832241/10000000, 0, 524288/524287, 6565264829734633190563568907747963489320179598972086461477901122905121615920157991262812862118489077030061/312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7210, 88832241/10000000, 22208061/2500000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨7210, 19, 102151159/10000000, 22208061/2500000, 88832241/10000000, 0, 524288/524287, 19916153903607239674900616651017527711440151480340783071551956939140112230992076667835211384790350393372189/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7210, 88832241/10000000, 22208061/2500000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := ActualS8Row237.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (247/300) (1979/2400) 1564535641799000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 237 (951/4)) (951/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (951/4) (477/2)) (477/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (477/2) (957/4)) (957/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (957/4) 240) 240 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job71 (priorityStep (247/300) (1979/2400) 1564535641799000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 240 certificate rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 237 240) 240 physicalStep=true
      exact (S8FlexTree.windowNode row 237 (477/2) 240 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 237 (951/4) (477/2) physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row (477/2) (957/4) 240 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
#print axioms paid
end ClosedCusp.DyadicPure237J71K40End43PureD2
end

section
namespace ClosedCusp.DyadicPure237J71K44End47PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 272708579148510689581179835311923198143795675621510772016667900572495876501186388612574172456197226243395809/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 64662690944185175662059037530278133633381817588253526496974059973250094579650434675325047506954506994046523/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 245317612710156195716633844978750816135525180475258594578626716321444635664984077411293333271827710345203997/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨7210, 19, 102151159/10000000, 22208061/2500000, 88832241/10000000, 0, 524288/524287, 23267177033258763897360303006645208572238525658165513237889977762550671726936180912047673508891717841006189/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7210, 88832241/10000000, 22208061/2500000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := ActualS8Row237.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (1979/2400) (991/1200) 1560744773999000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 237 (951/4)) (951/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (951/4) (477/2)) (477/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (477/2) (957/4)) (957/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (957/4) 240) 240 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job71 (priorityStep (1979/2400) (991/1200) 1560744773999000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 240 certificate rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 237 240) 240 physicalStep=true
      exact (S8FlexTree.windowNode row 237 (477/2) 240 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 237 (951/4) (477/2) physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row (477/2) (957/4) 240 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
#print axioms paid
end ClosedCusp.DyadicPure237J71K44End47PureD2
end

section
namespace ClosedCusp.DyadicPure237J71K48End51PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 159063989162148415345092665252811024505752913822155471264101303909369699397847253360900468029496787397819653/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 301875973540512550512640655747565784879594104112371287175496152630851461904980136739715836752096506477246127/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 71613556186604907123912609266597459681483283103313236959885907779735967589308415755381506752431751777713577/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 67955079293566365798017370088284010962489180916388507179063042247341821558595130315333210846229840820810067/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := ActualS8Row237.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (991/1200) (397/480) 1557036772295000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 237 (951/4)) (951/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (951/4) (477/2)) (477/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (477/2) (957/4)) (957/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (957/4) 240) 240 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job71 (priorityStep (991/1200) (397/480) 1557036772295000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 240 certificate rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 237 240) 240 physicalStep=true
      exact (S8FlexTree.windowNode row 237 (477/2) 240 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 237 (951/4) (477/2) physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row (477/2) (957/4) 240 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
#print axioms paid
end ClosedCusp.DyadicPure237J71K48End51PureD2
end

section
namespace ClosedCusp.DyadicPure237J71K4End7PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨14051, 24, 54410817/5000000, 9550449/1000000, 95504487/10000000, 0, 524288/524287, 29217170545194328709712309420858028788859474868720797419002338656502959072083107084427553360008507775486923/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 14051, 95504487/10000000, 9550449/1000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨14051, 24, 54410817/5000000, 9550449/1000000, 95504487/10000000, 0, 524288/524287, 5515259231393371062783410160031379032741763169999264389440356960688297085509209068818602094067134326778303/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 14051, 95504487/10000000, 9550449/1000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨14051, 24, 54410817/5000000, 9550449/1000000, 95504487/10000000, 0, 524288/524287, 2602757541358928565898545070380372721047106718755315997015333222748043435771074094140056101866649986558481/500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 14051, 95504487/10000000, 9550449/1000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨15456, 24, 27445609/2500000, 96457527/10000000, 24114381/2500000, 0, 524288/524287, 24565832846226192394641923804236592341404213626159453809498605300986386954880503175841812958110581279127463/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 15456, 24114381/2500000, 96457527/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := ActualS8Row237.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (1949/2400) (61/75) 1597321991413000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 237 (951/4)) (951/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (951/4) (477/2)) (477/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (477/2) (957/4)) (957/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (957/4) 240) 240 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job71 (priorityStep (1949/2400) (61/75) 1597321991413000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 240 certificate rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 237 240) 240 physicalStep=true
      exact (S8FlexTree.windowNode row 237 (477/2) 240 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 237 (951/4) (477/2) physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row (477/2) (957/4) 240 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
#print axioms paid
end ClosedCusp.DyadicPure237J71K4End7PureD2
end
