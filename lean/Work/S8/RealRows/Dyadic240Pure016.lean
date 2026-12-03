import FlexWindowJoin
import S8.RealRows.ActualS8Row240
import S8.S8RawGeometry
import S9High.FlexTree

section
namespace ClosedCusp.DyadicPure240J71K60End63PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 25741771615764770205123470680860729122930895805796972602082111959814521354462483790343681383862804527125111/625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 7696102849433564218424115193768641261470005144993059204211320856557270977581588394370235040702911457860383/200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 89880054612021945615611027601400923060997604840724333786479914165810491840951577948913763978194399477611179/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 335896725918817368231014419975112353658853390486749737161677945257396654724206578121760800907191101185288273/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := ActualS8Row240.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (1991/2400) (997/1200) 1551472912796000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 240 241) 241 physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row 241 242) 242 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 242 243) 243 physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row 243 244) 244 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job71 (priorityStep (1991/2400) (997/1200) 1551472912796000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 244 certificate rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 240 244) 244 physicalStep=true
      exact (S8FlexTree.windowNode row 240 242 244 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 240 241 242 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 242 243 244 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
#print axioms paid
end ClosedCusp.DyadicPure240J71K60End63PureD2
end

section
namespace ClosedCusp.DyadicPure240J71K64End67PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 481402514855373911526380488741226342360707585904140151864480209579918672768952826364622821552485756966117863/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 1800251117424171777665743611851812119917495032175512843744985935695462386818500109690133056792628396873329/40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 420763288747129938236891748305939399745305831925320244717199904417947053289266679049332050630812373663000067/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 393371221256320781894050300336383772610064613144150161555737622178564839991294604823739971721608854009747931/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := ActualS8Row240.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (997/1200) (1997/2400) 1547527061167000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 240 241) 241 physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row 241 242) 242 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 242 243) 243 physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row 243 244) 244 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job71 (priorityStep (997/1200) (1997/2400) 1547527061167000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 244 certificate rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 240 244) 244 physicalStep=true
      exact (S8FlexTree.windowNode row 240 242 244 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 240 241 242 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 242 243 244 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
#print axioms paid
end ClosedCusp.DyadicPure240J71K64End67PureD2
end

section
namespace ClosedCusp.DyadicPure240J71K68End70PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 537682554772868412002082505615606522129881149538731124429265514882223987965811688498506184394245220547456651/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 12572764214756999921801281238385180781736886351549405539098103684225541885371443726642932463414494113680289/250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 470387290334607456308347625190422581789021781483987566327294811197029161487323969497078091408894269561129381/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 219983647916333310274529805206386582338825535447874077018121860231708093883034388022920970614503421850645249/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := ActualS8Row240.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (1997/2400) (200431330833333333333333675569/240622720000000000000000416000) 1540165288675000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 240 241) 241 physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row 241 242) 242 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 242 243) 243 physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row 243 244) 244 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job71 (priorityStep (1997/2400) (200431330833333333333333675569/240622720000000000000000416000) 1540165288675000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 244 certificate rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 240 244) 244 physicalStep=true
      exact (S8FlexTree.windowNode row 240 242 244 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 240 241 242 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 242 243 244 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
#print axioms paid
end ClosedCusp.DyadicPure240J71K68End70PureD2
end

section
namespace ClosedCusp.DyadicPure240J71K8End11PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨14051, 24, 54410817/5000000, 9550449/1000000, 95504487/10000000, 0, 524288/524287, 2168049519712536942244138044640145894683238998299761782077361428411567040299447866409348949554187894885467/400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 14051, 95504487/10000000, 9550449/1000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨14051, 24, 54410817/5000000, 9550449/1000000, 95504487/10000000, 0, 524288/524287, 50213659069945796860569567534246013646185774712281842260891118522556452635002372481835280779508125852371601/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 14051, 95504487/10000000, 9550449/1000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨15456, 24, 27445609/2500000, 96457527/10000000, 24114381/2500000, 0, 524288/524287, 46519445875517925934390855053581441291814105420724759298089088366077746732739899676172299042458809123698783/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 15456, 24114381/2500000, 96457527/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨15456, 24, 27445609/2500000, 96457527/10000000, 24114381/2500000, 0, 524288/524287, 43097015526209448289697868912612177590788559665977509953279953002648887009414969786458763592389221188127273/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 15456, 24114381/2500000, 96457527/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := ActualS8Row240.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (61/75) (391/480) 1598851962532000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 240 241) 241 physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row 241 242) 242 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 242 243) 243 physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row 243 244) 244 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job71 (priorityStep (61/75) (391/480) 1598851962532000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 244 certificate rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 240 244) 244 physicalStep=true
      exact (S8FlexTree.windowNode row 240 242 244 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 240 241 242 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 242 243 244 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
#print axioms paid
end ClosedCusp.DyadicPure240J71K8End11PureD2
end

section
namespace ClosedCusp.DyadicPure240J72K0End3PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 624345405312503034382252598226544910629203295532912862069559265520705793775814785814551563906535608594014263/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 23373305748003789063371583625505797474358746436592400027730960436910164317436679138819398214286812260168067/400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 546884201578510294380636019759334277155016198051020304147969666114546312574404688749975210595939572228582207/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 255917869008931061730193880643362234230561047967806054979230869931085708318016612602776776294713947498922291/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := ActualS8Row240.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (200431330833333333333333675569/240622720000000000000000416000) (1001/1200) 1540936911791000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 240 241) 241 physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row 241 242) 242 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 242 243) 243 physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row 243 244) 244 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job72 (priorityStep (200431330833333333333333675569/240622720000000000000000416000) (1001/1200) 1540936911791000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 244 certificate rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 240 244) 244 physicalStep=true
      exact (S8FlexTree.windowNode row 240 242 244 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 240 241 242 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 242 243 244 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
#print axioms paid
end ClosedCusp.DyadicPure240J72K0End3PureD2
end

section
namespace ClosedCusp.DyadicPure240J72K12End15PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨3364, 14, 3781869/400000, 40604431/5000000, 81208859/10000000, 0, 524288/524287, 996953121582594962993881423241804077914751839289635865138399762581210331360694666133457709129954926861173307/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3364, 81208859/10000000, 40604431/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨3364, 14, 3781869/400000, 40604431/5000000, 81208859/10000000, 0, 524288/524287, 934882091554295383893547150802930023952008658325826417660430776264552681196440321227174333470230842923080791/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3364, 81208859/10000000, 40604431/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨3700, 15, 95480767/10000000, 41080441/5000000, 82160879/10000000, 0, 524288/524287, 438337824611808982641407586596497449298972696788703553148951238370147588095277624673451793386634080310504291/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3700, 82160879/10000000, 41080441/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨3700, 15, 95480767/10000000, 41080441/5000000, 82160879/10000000, 0, 524288/524287, 822093182535860161566977994566440059405756234954282835724145879356987737535631404553101714396107419637567749/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3700, 82160879/10000000, 41080441/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := ActualS8Row240.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (251/300) (2011/2400) 1529311974584000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 240 241) 241 physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row 241 242) 242 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 242 243) 243 physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row 243 244) 244 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job72 (priorityStep (251/300) (2011/2400) 1529311974584000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 244 certificate rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 240 244) 244 physicalStep=true
      exact (S8FlexTree.windowNode row 240 242 244 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 240 241 242 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 242 243 244 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
#print axioms paid
end ClosedCusp.DyadicPure240J72K12End15PureD2
end

section
namespace ClosedCusp.DyadicPure240J72K16End19PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨3058, 14, 46788401/5000000, 16051033/2000000, 40127581/5000000, 0, 524288/524287, 145658116469746969631163307007403710706182788810395550225304686648457309630815596644464144756813168026273689/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3058, 40127581/5000000, 16051033/2000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨3364, 14, 3781869/400000, 40604431/5000000, 81208859/10000000, 0, 524288/524287, 1093425180839636243968479356239532336726362797268326244738623374372262748802655886701435338595685324565867337/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3364, 81208859/10000000, 40604431/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨3364, 14, 3781869/400000, 40604431/5000000, 81208859/10000000, 0, 524288/524287, 1026014422566105020134457055857083581986168196539457651177006321453899083767333498258785012653939098965017051/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3364, 81208859/10000000, 40604431/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨3364, 14, 3781869/400000, 40604431/5000000, 81208859/10000000, 0, 524288/524287, 240689901275478697470918754582410601128860948878675628874045648711976308412354363657357205953523229676268187/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3364, 81208859/10000000, 40604431/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := ActualS8Row240.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2011/2400) (1007/1200) 1525155945258000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 240 241) 241 physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row 241 242) 242 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 242 243) 243 physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row 243 244) 244 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job72 (priorityStep (2011/2400) (1007/1200) 1525155945258000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 244 certificate rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 240 244) 244 physicalStep=true
      exact (S8FlexTree.windowNode row 240 242 244 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 240 241 242 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 242 243 244 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
#print axioms paid
end ClosedCusp.DyadicPure240J72K16End19PureD2
end

section
namespace ClosedCusp.DyadicPure240J72K4End7PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 729751269508016848125553601979021234412887046965452185356802846367009163239475102466096784545853676085154763/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 683427388737364937182462464172454586172503258899655413200713228640404613269001725052885004794105745470841971/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 320022050794967628642783319792862009796820677475950761910490922160790498823182401457679208855813241800480437/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 599414742123387037361032878396857725480047437795277894615740072193952672316164774865337090315810739452472107/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := ActualS8Row240.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (1001/1200) (401/480) 1537403928416000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 240 241) 241 physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row 241 242) 242 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 242 243) 243 physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row 243 244) 244 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job72 (priorityStep (1001/1200) (401/480) 1537403928416000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 244 certificate rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 240 244) 244 physicalStep=true
      exact (S8FlexTree.windowNode row 240 242 244 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 240 241 242 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 242 243 244 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
#print axioms paid
end ClosedCusp.DyadicPure240J72K4End7PureD2
end
