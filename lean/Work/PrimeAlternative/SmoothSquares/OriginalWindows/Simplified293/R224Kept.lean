import CofactorWindow
import FlexWindowJoin
import PrimeAlternative.SmoothSquares.OriginalWindows.Packs.R224Basis00
import S8.S8RawGeometry
import S9High.FlexTree

namespace ClosedCusp.SimplifiedKeptCoupon224J52K102End104PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨153618, 53, 132504861/10000000, 29855561/2500000, 119422241/10000000, 0, 524288/524287, 48811190483863883413681448801115831599271407983624751064471142336083123401208145353908149470161659342509/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 153618, 119422241/10000000, 29855561/2500000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨157621, 54, 16595277/1250000, 934996/78125, 23935897/2000000, 0, 524288/524287, 463633324603989454839004499610883387890853181055144277805221281509084282228871109057932114355831756637407/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 157621, 23935897/2000000, 934996/78125, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨161729, 54, 66509807/5000000, 4797471/400000, 29984193/2500000, 0, 524288/524287, 440382333543798453490974528784990872215543214466167621573515921596060224821094854890418369541122754367483/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 161729, 29984193/2500000, 4797471/400000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨165943, 54, 133276947/10000000, 60096999/5000000, 24038799/2000000, 0, 524288/524287, 104574342160980083245319022012469370100281715776504473337152013895763301417378632500219722398039832306207/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 165943, 24038799/2000000, 60096999/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2441/3200) (24500242166666666666666708767/32083029333333333333333388800) 1669983224432000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (449/2) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 225 (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (451/2) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job52 (priorityStep (2441/3200) (24500242166666666666666708767/32083029333333333333333388800) 1669983224432000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon224J52K102End104PureD2

namespace ClosedCusp.SimplifiedKeptCoupon224J52K90End95PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨179920, 56, 67042983/5000000, 121002677/10000000, 60501337/5000000, 0, 524288/524287, 355832113513154107824880364738426403079239342731014063601679509080669442565564603230943530006061387349411/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 179920, 60501337/5000000, 121002677/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨184674, 56, 134346871/10000000, 4850539/400000, 7578967/625000, 0, 524288/524287, 168874459857960623286156608100224698079751961765950623467684172431587417226198497626754380273728651288077/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 184674, 7578967/625000, 4850539/400000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨189553, 57, 1051623/78125, 121524241/10000000, 60762119/5000000, 0, 524288/524287, 160292351978870524901079413476879035653936449477138763775166736631999721820922580307329056779948246411197/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 189553, 60762119/5000000, 121524241/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨194561, 57, 134868621/10000000, 30446253/2500000, 121785009/10000000, 0, 524288/524287, 304292764276242782208794899306405313565024061346308625978217970303129651473610155074787122350330596683211/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 194561, 121785009/10000000, 30446253/2500000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2429/3200) (487/640) 1683181690362000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (449/2) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 225 (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (451/2) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job52 (priorityStep (2429/3200) (487/640) 1683181690362000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon224J52K90End95PureD2

namespace ClosedCusp.SimplifiedKeptCoupon224J52K96End101PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨161308, 54, 66496769/5000000, 11991071/1000000, 119910707/10000000, 0, 524288/524287, 17707410131989471806076315327569081581262179195678759449714034904284199687768036110219589283996282266139/400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 161308, 119910707/10000000, 11991071/1000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨165529, 54, 133251957/10000000, 60084509/5000000, 24033803/2000000, 0, 524288/524287, 420393122043174023687300523132101571750509864586046259555051181231156159228685197551532924881013293039609/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 165529, 24033803/2000000, 60084509/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨169861, 55, 133510407/10000000, 120427359/10000000, 30106839/2500000, 0, 524288/524287, 39922354707746504927705869879458781025762696769336177622425196208145058944937854514743281000301155030283/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 169861, 30106839/2500000, 120427359/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨174307, 55, 33442223/2500000, 24137147/2000000, 30171433/2500000, 0, 524288/524287, 379120000266666636040722789163802838895944675223414742456804328354543016528139687050241198706799101645611/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 174307, 30171433/2500000, 24137147/2000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (487/640) (2441/3200) 1680504367184000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (449/2) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 225 (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (451/2) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job52 (priorityStep (487/640) (2441/3200) 1680504367184000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon224J52K96End101PureD2

namespace ClosedCusp.SimplifiedKeptCoupon224J53K0End5PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨139451, 51, 65768437/5000000, 118454687/10000000, 29613671/2500000, 0, 524288/524287, 592327107277044006783538140897154639005700011343347983412434348723229828508830481388433212617636113260029/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 139451, 29613671/2500000, 118454687/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨143054, 52, 65896039/5000000, 7419361/625000, 118709773/10000000, 0, 524288/524287, 140716315550234992167465785845962157708891601473529125153176590168766406841152677914467106157482321940823/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 143054, 118709773/10000000, 7419361/625000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨146750, 52, 66023637/5000000, 118964859/10000000, 14870607/1250000, 0, 524288/524287, 267434412084360936673163007761457185815394724931873391407177459685702242359149331641351975305028193189689/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 146750, 14870607/1250000, 118964859/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨150542, 53, 132302503/10000000, 4768799/400000, 29804993/2500000, 0, 524288/524287, 7941639141937149100207219671765234824090766307932645383987985699751270376715047488274556388034833594773/156250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 150542, 29804993/2500000, 4768799/400000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (24500242166666666666666708767/32083029333333333333333388800) (2449/3200) 1674932667063000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (449/2) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 225 (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (451/2) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job53 (priorityStep (24500242166666666666666708767/32083029333333333333333388800) (2449/3200) 1674932667063000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon224J53K0End5PureD2

namespace ClosedCusp.SimplifiedKeptCoupon224J53K12End17PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨112091, 48, 12935183/1000000, 23254133/2000000, 58135331/5000000, 0, 524288/524287, 916772205247709865627117266233887294159653690293330687522380827122978241274247050131221970192471620198507/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 112091, 58135331/5000000, 23254133/2000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨114931, 48, 1620027/125000, 58260437/5000000, 116520871/10000000, 0, 524288/524287, 872022545375104800140275948466066628468444521232888114644480447700050615817591913804251956233628888516507/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 114931, 116520871/10000000, 58260437/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨117843, 49, 129852493/10000000, 116771087/10000000, 29192771/2500000, 0, 524288/524287, 165891442888369852111142659939292236891496264526341197727326423880032692089057569111099728748565244785663/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 117843, 29192771/2500000, 116771087/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨120829, 49, 130102843/10000000, 58510659/5000000, 23404263/2000000, 0, 524288/524287, 394484795283409584224646643379466281231804880244650678908590657780268621579279099416878384199174754352353/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 120829, 23404263/2000000, 58510659/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (491/640) (2461/3200) 1671257927398000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (449/2) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 225 (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (451/2) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job53 (priorityStep (491/640) (2461/3200) 1671257927398000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon224J53K12End17PureD2

namespace ClosedCusp.SimplifiedKeptCoupon224J53K18End23PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨100495, 46, 64129629/5000000, 57589317/5000000, 115178631/10000000, 0, 524288/524287, 1140542184041064360401669374257281951856435834515975416849386691253853277217022248816863478115278479367349/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 100495, 115178631/10000000, 57589317/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨103017, 46, 128507243/10000000, 23085299/2000000, 28856623/2500000, 0, 524288/524287, 1085398824223077962089254464041002231341335383726721127025906236125892313794555440310392406743233990661227/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 103017, 28856623/2500000, 23085299/2000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨105601, 47, 25751021/2000000, 115674233/10000000, 11567423/1000000, 0, 524288/524287, 1032921556176675223786121222009441771065443254585562831635960661642804937409891453105792254917698014922239/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 105601, 11567423/1000000, 115674233/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨108250, 47, 64501491/5000000, 28980497/2500000, 23184397/2000000, 0, 524288/524287, 982981478700370275029445031846856864683102086843176164790721118899273712732847598699456085385863456419741/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 108250, 23184397/2000000, 28980497/2500000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2461/3200) (2467/3200) 1668383581069000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (449/2) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 225 (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (451/2) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job53 (priorityStep (2461/3200) (2467/3200) 1668383581069000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon224J53K18End23PureD2

namespace ClosedCusp.SimplifiedKeptCoupon224J53K24End29PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨90099, 44, 127066707/10000000, 22817329/2000000, 57043321/5000000, 0, 524288/524287, 1418930969035746496440318067806749548238979954628339526282063714172715651712661868237421125027414654216629/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 90099, 57043321/5000000, 22817329/2000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨92337, 45, 63656097/5000000, 28583001/2500000, 114332001/10000000, 0, 524288/524287, 1350986409552150991614645091059287070552796478503835865196942714686755625678669757779480801265247764083341/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 92337, 114332001/10000000, 28583001/2500000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨94630, 45, 127557617/10000000, 1145773/100000, 114577297/10000000, 0, 524288/524287, 643147664905411370489084797700418847780881715701704551198565624984446702865081990608281928324879965656209/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 94630, 114577297/10000000, 1145773/100000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨96981, 45, 31950787/2500000, 22964541/2000000, 57411351/5000000, 0, 524288/524287, 19135967798632579620376785137921882727301863223238875969676938999507751793581752474770933108568327458253/156250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 96981, 57411351/5000000, 22964541/2000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2467/3200) (2473/3200) 1666789231961000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (449/2) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 225 (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (451/2) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job53 (priorityStep (2467/3200) (2473/3200) 1666789231961000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon224J53K24End29PureD2

namespace ClosedCusp.SimplifiedKeptCoupon224J53K30End35PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨80778, 43, 62992169/5000000, 112994601/10000000, 56497299/5000000, 0, 524288/524287, 176527016980216754531362203153645096182399205830683938335610040758719728170792742074182964787740301800559/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 80778, 56497299/5000000, 112994601/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨82765, 43, 12622741/1000000, 113237607/10000000, 28309401/2500000, 0, 524288/524287, 336312190148366087603556365994952905102825909179811400928078467243006415218118879905431923990817438539921/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 82765, 28309401/2500000, 113237607/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨84800, 43, 126470379/10000000, 11348051/1000000, 113480507/10000000, 0, 524288/524287, 320364245590425514287920704890342224881507363257408439245429197237305318764680823388792610593078260381539/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 84800, 113480507/10000000, 11348051/1000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨86885, 44, 126713341/10000000, 7107713/625000, 22744681/2000000, 0, 524288/524287, 1525862767677930711434545409830499751131463572302717826256157912921369130935060254006387496265844218696763/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 86885, 22744681/2000000, 7107713/625000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2473/3200) (2479/3200) 1663692196283000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (449/2) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 225 (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (451/2) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job53 (priorityStep (2473/3200) (2479/3200) 1663692196283000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon224J53K30End35PureD2

namespace ClosedCusp.SimplifiedKeptCoupon224J53K36End41PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨72422, 41, 124892089/10000000, 22380531/2000000, 27975663/2500000, 0, 524288/524287, 1098072718263037108743155318293718604282859472632988066919277230112932385355243570835514173728324616580847/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 72422, 27975663/2500000, 22380531/2000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨74185, 42, 31283169/2500000, 56071587/5000000, 112143171/10000000, 0, 524288/524287, 1046512093336714884464581860043412189386680180042467205366510139338825581319172713013745446867341867131129/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 74185, 112143171/10000000, 56071587/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨75990, 42, 125373141/10000000, 28095893/2500000, 112383569/10000000, 0, 524288/524287, 1994745053373864232536556438547925111053609404611809450899218535251434827512523175044818713799778809147607/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 75990, 112383569/10000000, 28095893/2500000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨77840, 42, 25122749/2000000, 112624109/10000000, 56312053/5000000, 0, 524288/524287, 19010806723087031907970645530424274953600591235205785920721686743853708833476173319965125184611115369401/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 77840, 56312053/5000000, 112624109/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2479/3200) (497/640) 1660674759115000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (449/2) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 225 (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (451/2) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job53 (priorityStep (2479/3200) (497/640) 1660674759115000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon224J53K36End41PureD2

namespace ClosedCusp.SimplifiedKeptCoupon224J53K42End47PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨64930, 40, 123799771/10000000, 27702663/2500000, 110810649/10000000, 0, 524288/524287, 2732190721216809075803546475600776966401495836675203032045252995532678862017831868328903274673350505039907/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 64930, 110810649/10000000, 27702663/2500000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨66494, 40, 6201893/500000, 111048671/10000000, 27762167/2500000, 0, 524288/524287, 130258443622497911314039282574122876277826418450644493822436661748456390387249713077772729782446436939739/500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 66494, 27762167/2500000, 111048671/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨68096, 40, 124275997/10000000, 111286739/10000000, 6955421/625000, 0, 524288/524287, 2484052376460589604169038571904011349278851886498390892289850738314547722906884073733654800526948188662353/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 68096, 6955421/625000, 111286739/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨69736, 41, 124514047/10000000, 111524721/10000000, 55762359/5000000, 0, 524288/524287, 1184283344211120842173665055862171686810787129903841400948894008552478345831200742025676059519152466586711/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 69736, 55762359/5000000, 111524721/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (497/640) (2491/3200) 1657606012839000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (449/2) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 225 (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (451/2) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job53 (priorityStep (497/640) (2491/3200) 1657606012839000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon224J53K42End47PureD2

namespace ClosedCusp.SimplifiedKeptCoupon224J53K48End53PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨58213, 38, 1917041/156250, 109718641/10000000, 54859319/5000000, 0, 524288/524287, 3399076405846494985143661413073014356892211812300001803313010068218089666613302515685222390451879625295423/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 58213, 54859319/5000000, 109718641/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨59601, 39, 3073161/250000, 54977139/5000000, 4398171/400000, 0, 524288/524287, 3242630876984287842027074246128401114439211364879112485738204330079175720990117487331747415462196801924387/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 59601, 4398171/400000, 54977139/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨61022, 39, 123178833/10000000, 110189899/10000000, 13773737/1250000, 0, 524288/524287, 3093385893381633529483324056242892703588167934800156338660687061801123520563322774106930703751909374027687/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 61022, 13773737/1250000, 110189899/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨62476, 39, 123414383/10000000, 110425379/10000000, 3450793/312500, 0, 524288/524287, 2951010043508832563384289524538508663068798439904019945232296590014497373438387908356160051330537553143233/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 62476, 3450793/312500, 110425379/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2491/3200) (2497/3200) 1654484782735000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (449/2) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 225 (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (451/2) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job53 (priorityStep (2491/3200) (2497/3200) 1654484782735000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon224J53K48End53PureD2

namespace ClosedCusp.SimplifiedKeptCoupon224J53K54End59PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨52191, 37, 15199723/1250000, 21725331/2000000, 27156663/2500000, 0, 524288/524287, 1057184654338189581329377552952522787692052855874636166967931981475749525026743447811664399009387634861947/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 52191, 27156663/2500000, 21725331/2000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨53422, 37, 24366219/2000000, 108859781/10000000, 54429889/5000000, 0, 524288/524287, 4036074250527856971968816500399804951614447484165619725713813040806002266156389215422869882961414883738531/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 53422, 54429889/5000000, 108859781/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨54682, 37, 61032199/5000000, 1090929/100000, 109092897/10000000, 0, 524288/524287, 3852187810551335259838404861137349851414789204382396220497157071857914196881902784327385247165339068153931/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 54682, 109092897/10000000, 1090929/100000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨55972, 38, 489191/40000, 10932607/1000000, 109326067/10000000, 0, 524288/524287, 3676679368775095146024261612623597908248773882545743876350359615973711242478301145361348975708995004124423/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 55972, 109326067/10000000, 10932607/1000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2497/3200) (2503/3200) 1651544032853000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (449/2) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 225 (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (451/2) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job53 (priorityStep (2497/3200) (2503/3200) 1651544032853000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon224J53K54End59PureD2

namespace ClosedCusp.SimplifiedKeptCoupon224J53K60End65PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨46792, 36, 60252459/5000000, 107534677/10000000, 53767337/5000000, 0, 524288/524287, 5260908599504412994754207676932069786094439268093301300033029642208800356995851454064954487618762244014601/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 46792, 53767337/5000000, 107534677/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨47884, 36, 120735799/10000000, 13470671/1250000, 21553073/2000000, 0, 524288/524287, 5023666267843535300895585479260880218419343346063241555161534208686569813669702031561013784095466304537521/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 47884, 21553073/2000000, 13470671/1250000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨49001, 36, 120966581/10000000, 107995961/10000000, 53997979/5000000, 0, 524288/524287, 1199280613478363180329315070796427594759170907655925175030088257900540310665970741044099868070721829302711/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 49001, 53997979/5000000, 107995961/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨50145, 36, 2423951/200000, 54113371/5000000, 108226739/10000000, 0, 524288/524287, 286299669042791393136652588721790935523207227113997740554328348428165312981274953191706378713321795569129/625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 50145, 108226739/10000000, 54113371/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2503/3200) (2509/3200) 1648323679606000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (449/2) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 225 (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (451/2) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job53 (priorityStep (2503/3200) (2509/3200) 1648323679606000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon224J53K60End65PureD2

namespace ClosedCusp.SimplifiedKeptCoupon224J53K66End71PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨41951, 34, 29852973/2500000, 106442577/10000000, 53221287/5000000, 0, 524288/524287, 6545015380890516016990107544044713540931018105282727964513109776921846597329736024920873717911804231874243/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 41951, 53221287/5000000, 106442577/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨42920, 35, 23928089/2000000, 106670933/10000000, 10667093/1000000, 0, 524288/524287, 97701771898802576196017464158371385981018009366637037231177622252689358519141736715007425510404118008439/156250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 42920, 10667093/1000000, 106670933/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨43911, 35, 11986891/1000000, 106899203/10000000, 33406/3125, 0, 524288/524287, 2986923920844223505479641251088464087729617182447065586625480778474275100229498252112044639134861145960749/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 43911, 33406/3125, 106899203/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨44925, 35, 120097399/10000000, 107127499/10000000, 13390937/1250000, 0, 524288/524287, 5707236890079352952042843643062312776016859851150619050868440105889464678853596628143715216565237108205981/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 44925, 13390937/1250000, 107127499/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2509/3200) (503/640) 1645048071276000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (449/2) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 225 (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (451/2) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job53 (priorityStep (2509/3200) (503/640) 1645048071276000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon224J53K66End71PureD2

namespace ClosedCusp.SimplifiedKeptCoupon224J53K6End11PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨125025, 50, 16305547/1250000, 117362691/10000000, 916896/78125, 0, 524288/524287, 184226258369696753062641921284853616093494865064663562849149784784630895342608837723107028431741650324569/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 125025, 916896/78125, 117362691/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨128224, 50, 26139429/2000000, 58807671/5000000, 117615339/10000000, 0, 524288/524287, 14011869235011996915469868133329120252548479900877233692255587747795312202060815610642558623723705485511/200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 128224, 117615339/10000000, 58807671/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨131505, 50, 130949923/10000000, 117868003/10000000, 29467/2500, 0, 524288/524287, 83258896389024763783955182301162166459336226640905170445060389596455598040578912852974677980380858824521/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 131505, 29467/2500, 117868003/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨134870, 51, 8200169/625000, 29530167/2500000, 23624133/2000000, 0, 524288/524287, 19789062291837541066016731290554886649951679132078612391470547189064369416599283824296025992268488081429/312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 134870, 23624133/2000000, 29530167/2500000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2449/3200) (491/640) 1674085145137000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (449/2) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 225 (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (451/2) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job53 (priorityStep (2449/3200) (491/640) 1674085145137000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon224J53K6End11PureD2

namespace ClosedCusp.SimplifiedKeptCoupon224J53K72End77PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨37611, 33, 118318871/10000000, 2633763/250000, 105350517/10000000, 0, 524288/524287, 8142552854867843141745398224047031616590510619750013556431794864039399762584324066692855817120859786980367/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 37611, 105350517/10000000, 2633763/250000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨38470, 33, 23708979/2000000, 105576341/10000000, 52788169/5000000, 0, 524288/524287, 1556589308379123830600780754293775820711091239030198086317830990168904021546009035736238011638750270234101/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 38470, 52788169/5000000, 105576341/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨39349, 34, 23754203/2000000, 5290113/500000, 105802257/10000000, 0, 524288/524287, 7439221820683916433782174101002317004346116830020478465700222557647754924621654678608162659568270182304989/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 39349, 105802257/10000000, 5290113/500000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨40248, 34, 118997111/10000000, 106028157/10000000, 53014077/5000000, 0, 524288/524287, 7110677299327895595006117919638328486124498530320235280155106238255334703026397102223349478719372276392733/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 40248, 53014077/5000000, 106028157/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (503/640) (2521/3200) 1641716323864000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (449/2) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 225 (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (451/2) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job53 (priorityStep (503/640) (2521/3200) 1641716323864000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon224J53K72End77PureD2

namespace ClosedCusp.SimplifiedKeptCoupon224J53K78End83PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨33720, 32, 29306453/2500000, 52129233/5000000, 104258463/10000000, 0, 524288/524287, 10130024627275289531074803572070825862596956144840179918182049202426428565182400720887907362828627238369109/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 33720, 104258463/10000000, 52129233/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨34482, 32, 29362371/2500000, 104481929/10000000, 52240963/5000000, 0, 524288/524287, 9687365390227155109407815115436351592821578635290975055341093029483627807403567737713672147712094189046479/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 34482, 52240963/5000000, 104481929/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨35261, 32, 117673093/10000000, 10470533/1000000, 104705327/10000000, 0, 524288/524287, 1158006170477257451879430366157171216542384226096276345150360231979955716419913201674915264886087605145583/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 35261, 104705327/10000000, 10470533/1000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨36058, 33, 11789681/1000000, 52464421/5000000, 104928839/10000000, 0, 524288/524287, 4429615646677149679484662310280528321229464338446966708205126404324735716377413650287845192554827168592109/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 36058, 104928839/10000000, 52464421/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2521/3200) (2527/3200) 1638327344725000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (449/2) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 225 (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (451/2) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job53 (priorityStep (2521/3200) (2527/3200) 1638327344725000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon224J53K78End83PureD2

namespace ClosedCusp.SimplifiedKeptCoupon224J53K84End87PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨31852, 31, 116655361/10000000, 25922139/2500000, 103688553/10000000, 0, 524288/524287, 2838360288675689095895048251121004553567459976836583534878277398792570239720022719413349305375216603745399/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 31852, 103688553/10000000, 25922139/2500000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨32567, 31, 58438783/5000000, 103910549/10000000, 51955273/5000000, 0, 524288/524287, 10860084941147702024322049357023829580971257554428829320282679090582192054925504903016366764346686880412427/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 32567, 51955273/5000000, 103910549/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨33299, 32, 14637507/1250000, 26033207/2500000, 4165313/400000, 0, 524288/524287, 10388167192824183524780241286591182565384645550373285464777844941792880343906105737827875797863110005052821/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 33299, 4165313/400000, 26033207/2500000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨34047, 32, 117322411/10000000, 52177487/5000000, 104354971/10000000, 0, 524288/524287, 4968378157761601676223661432540938535052956026260967359133717049763097613847819194927088893991296209885113/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 34047, 104354971/10000000, 52177487/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2527/3200) (38050457833333333333333398713/48124544000000000000000083200) 1627364759651000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (449/2) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 225 (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (451/2) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job53 (priorityStep (2527/3200) (38050457833333333333333398713/48124544000000000000000083200) 1627364759651000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon224J53K84End87PureD2

namespace ClosedCusp.SimplifiedKeptCoupon224J54K0End5PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨28626, 30, 57793233/5000000, 25655177/2500000, 20524141/2000000, 0, 524288/524287, 7028382323027107789798204025011826766154413163894326783321697726368796562553401472283402664495766728339517/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 28626, 20524141/2000000, 25655177/2500000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨29262, 30, 115806429/10000000, 25710113/2500000, 102840449/10000000, 0, 524288/524287, 840771822371971272551287864438132274239438548486414506261804477837209213461416951841138810818219636400181/625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 29262, 102840449/10000000, 25710113/2500000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨29912, 31, 58013173/5000000, 12882519/1250000, 103060149/10000000, 0, 524288/524287, 12873922444041007932858948714592664432981373950023810951843278610048042397672856134352807372714905112958833/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 29912, 103060149/10000000, 12882519/1250000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨30576, 31, 116246117/10000000, 25819927/2500000, 20655941/2000000, 0, 524288/524287, 6160183516988811836834278990588894111009329680101606116463082090301612067368642000361719832418440096555531/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 30576, 20655941/2000000, 25819927/2500000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (38050457833333333333333398713/48124544000000000000000083200) (317/400) 1632707421598000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (449/2) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 225 (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (451/2) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job54 (priorityStep (38050457833333333333333398713/48124544000000000000000083200) (317/400) 1632707421598000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon224J54K0End5PureD2

namespace ClosedCusp.SimplifiedKeptCoupon224J54K12End17PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨20572, 27, 112644911/10000000, 775913/78125, 99316861/10000000, 0, 524288/524287, 870252329490888833681492517727458577453977779760733493203883613299518704904929957594928644423397187596729/400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 20572, 99316861/10000000, 775913/78125, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨20572, 27, 112644911/10000000, 775913/78125, 99316861/10000000, 0, 524288/524287, 20841136488191633797703073897747409258827872146884141019300520223119606534314755805648032610853219666307067/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 20572, 99316861/10000000, 775913/78125, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨24020, 28, 56915181/5000000, 50433211/5000000, 100866419/10000000, 0, 524288/524287, 19964461129269758584804848448977895466773387730628818497926420565472062305894730931562776062799433838885621/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 24020, 100866419/10000000, 50433211/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨24541, 29, 4561807/400000, 50540503/5000000, 101081003/10000000, 0, 524288/524287, 2390582852859020862789766115567965457380058489791274263832776667099686791561170994111985549963587467115567/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 24541, 101081003/10000000, 50540503/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (1271/1600) (637/800) 1626002179782000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (449/2) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 225 (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (451/2) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job54 (priorityStep (1271/1600) (637/800) 1626002179782000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon224J54K12End17PureD2

namespace ClosedCusp.SimplifiedKeptCoupon224J54K18End23PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨20572, 27, 112644911/10000000, 775913/78125, 99316861/10000000, 0, 524288/524287, 27066688073188675341570853758589955079019579276308683212996883277928149722903979741067777400308321721727069/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 20572, 99316861/10000000, 775913/78125, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨20572, 27, 112644911/10000000, 775913/78125, 99316861/10000000, 0, 524288/524287, 12970390020148726103384254978929551106296482718455068152245843027253991731478482522714506273371754038144683/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 20572, 99316861/10000000, 775913/78125, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨20572, 27, 112644911/10000000, 775913/78125, 99316861/10000000, 0, 524288/524287, 24861707028192710184114010106290338926966932468540406053601915624853222944386923321097962090240737249693077/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 20572, 99316861/10000000, 775913/78125, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨20572, 27, 112644911/10000000, 775913/78125, 99316861/10000000, 0, 524288/524287, 5956880203635920236412459514335695097969297055379464849375167170984187401573452182508568209788177494601841/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 20572, 99316861/10000000, 775913/78125, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (637/800) (1277/1600) 1618380207148000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (449/2) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 225 (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (451/2) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job54 (priorityStep (637/800) (1277/1600) 1618380207148000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon224J54K18End23PureD2

namespace ClosedCusp.SimplifiedKeptCoupon224J54K24End29PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨18702, 26, 2233903/200000, 98363859/10000000, 6147741/625000, 0, 524288/524287, 16836624928769428288522049106039740560689976556514546200859836794921670934298764712752962550457946012129521/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 18702, 6147741/625000, 98363859/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨18702, 26, 2233903/200000, 98363859/10000000, 6147741/625000, 0, 524288/524287, 6457652340412149648129917129119211208527065198811742698293500214301251543953793546778504207865402733786967/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 18702, 6147741/625000, 98363859/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨18702, 26, 2233903/200000, 98363859/10000000, 6147741/625000, 0, 524288/524287, 193501490083262277028892053448755441210169597650272585900169213461459189186508634004754030083511357774459/62500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 18702, 6147741/625000, 98363859/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨20572, 27, 112644911/10000000, 775913/78125, 99316861/10000000, 0, 524288/524287, 29686837013853857233739505042797715317798021079609715245429989445750819249750718138636464968994878476639361/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 20572, 99316861/10000000, 775913/78125, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (1277/1600) (4/5) 1613596151667000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (449/2) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 225 (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (451/2) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job54 (priorityStep (1277/1600) (4/5) 1613596151667000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon224J54K24End29PureD2

namespace ClosedCusp.SimplifiedKeptCoupon224J54K30End35PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨17002, 25, 110737871/10000000, 6088179/625000, 97410861/10000000, 0, 524288/524287, 20946185822627906425855250910818206453918796615916099496549847916751795029417952561499170040082049301429581/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 17002, 97410861/10000000, 6088179/625000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨17002, 25, 110737871/10000000, 6088179/625000, 97410861/10000000, 0, 524288/524287, 5023614566144717079657509821323963751156419827218835300957270810416281760095789975088465498068725531710221/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 17002, 97410861/10000000, 6088179/625000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨17002, 25, 110737871/10000000, 6088179/625000, 97410861/10000000, 0, 524288/524287, 1542189136928960491460931862812919177085857824173297174504435273802381249502185403982076835598676085591669/400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 17002, 97410861/10000000, 6088179/625000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨17002, 25, 110737871/10000000, 6088179/625000, 97410861/10000000, 0, 524288/524287, 9246747686704247337869921985772250213098607217753075903726219615301562164259466971002831271495046462124759/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 17002, 97410861/10000000, 6088179/625000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (4/5) (1283/1600) 1609894939629000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (449/2) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 225 (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (451/2) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job54 (priorityStep (4/5) (1283/1600) 1609894939629000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon224J54K30End35PureD2

namespace ClosedCusp.SimplifiedKeptCoupon224J54K36End41PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨15456, 24, 27445609/2500000, 96457527/10000000, 24114381/2500000, 0, 524288/524287, 52117654502876162720604758451364924031890642755841624410560695705467180194211592106437237653294029233656997/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 15456, 24114381/2500000, 96457527/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨15456, 24, 27445609/2500000, 96457527/10000000, 24114381/2500000, 0, 524288/524287, 2501139619548680113617590275647748240794938594767444004770787253686965832844768546753091007419152540182393/500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 15456, 24114381/2500000, 96457527/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨15456, 24, 27445609/2500000, 96457527/10000000, 24114381/2500000, 0, 524288/524287, 48012132979859173290020214941314113153144466829852434738346144250459492351981966865321053284709948603683711/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 15456, 24114381/2500000, 96457527/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨15456, 24, 27445609/2500000, 96457527/10000000, 24114381/2500000, 0, 524288/524287, 23041145876650800775828499500237953476730804276641239849472157662801349555292998758384734681119168055726707/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 15456, 24114381/2500000, 96457527/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (1283/1600) (643/800) 1605732275487000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (449/2) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 225 (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (451/2) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job54 (priorityStep (1283/1600) (643/800) 1605732275487000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon224J54K36End41PureD2

namespace ClosedCusp.SimplifiedKeptCoupon224J54K42End47PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨12774, 23, 53934029/5000000, 94551673/10000000, 9455167/1000000, 0, 524288/524287, 64838771456587523484979480216724522417831546750361352733781233319034174338552321485991910761327924450538141/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 12774, 9455167/1000000, 94551673/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨14051, 24, 54410817/5000000, 9550449/1000000, 95504487/10000000, 0, 524288/524287, 31131465770855024872987472999903458244198788528666153166151576698949893046457597927857041753148419472957711/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 14051, 95504487/10000000, 9550449/1000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨14051, 24, 54410817/5000000, 9550449/1000000, 95504487/10000000, 0, 524288/524287, 29894710811750027554870039332625338295123817416141203343964189477985129838110444490005798509119061561436071/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 14051, 95504487/10000000, 9550449/1000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨14051, 24, 54410817/5000000, 9550449/1000000, 95504487/10000000, 0, 524288/524287, 7176772056737137120985625211355239457829359407298159203404083239649384899702019484203971268662539831329811/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 14051, 95504487/10000000, 9550449/1000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (643/800) (1289/1600) 1601704317518000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (449/2) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 225 (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (451/2) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job54 (priorityStep (643/800) (1289/1600) 1601704317518000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon224J54K42End47PureD2

namespace ClosedCusp.SimplifiedKeptCoupon224J54K48End53PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨11613, 22, 53462059/5000000, 46799403/5000000, 93598803/10000000, 0, 524288/524287, 20166229294564720274314847143155170324932230809148774847824894082689670604720427457383416474776260188635493/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 11613, 93598803/10000000, 46799403/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨12774, 23, 53934029/5000000, 94551673/10000000, 9455167/1000000, 0, 524288/524287, 77498125531817136563730355758100299535098891193655688468855115682986225263974541852738077806723221709244923/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 12774, 9455167/1000000, 94551673/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨12774, 23, 53934029/5000000, 94551673/10000000, 9455167/1000000, 0, 524288/524287, 74455657689114871029473974154749171998198620003772066274258747737230311840623447015847792680396537146855183/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 12774, 9455167/1000000, 94551673/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨12774, 23, 53934029/5000000, 94551673/10000000, 9455167/1000000, 0, 524288/524287, 71532632871781184583785372694849334283663915334367269604190444869242210364007865540976830211226525983601537/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 12774, 9455167/1000000, 94551673/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (1289/1600) (323/400) 1597632468937000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (449/2) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 225 (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (451/2) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job54 (priorityStep (1289/1600) (323/400) 1597632468937000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon224J54K48End53PureD2

namespace ClosedCusp.SimplifiedKeptCoupon224J54K54End59PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨10557, 21, 105972897/10000000, 46322723/5000000, 92645443/10000000, 0, 524288/524287, 100353981378748496097506984734445698685066276375701811925230539221485053267278808112876583181987231210381287/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 10557, 92645443/10000000, 46322723/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨10557, 21, 105972897/10000000, 46322723/5000000, 92645443/10000000, 0, 524288/524287, 96461238046940248471522896442406595342854410398214352167909404777882785619387577869688464541955268315077579/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 10557, 92645443/10000000, 46322723/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨11613, 22, 53462059/5000000, 46799403/5000000, 93598803/10000000, 0, 524288/524287, 2317987367743563646052182350755767327966412230046302216705751975598631063757540438358754888585355311326899/250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 11613, 93598803/10000000, 46799403/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨11613, 22, 53462059/5000000, 46799403/5000000, 93598803/10000000, 0, 524288/524287, 89122894058715328993907651341318003543283317965772948782061396251144602343816154582071294675302535992927471/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 11613, 93598803/10000000, 46799403/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (323/400) (259/320) 1593417648041000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (449/2) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 225 (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (451/2) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job54 (priorityStep (323/400) (259/320) 1593417648041000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon224J54K54End59PureD2

namespace ClosedCusp.SimplifiedKeptCoupon224J54K60End65PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨9597, 21, 105020169/10000000, 4584603/500000, 91692057/10000000, 0, 524288/524287, 124848842977310577207834241256756154433686757188458018718406629223718591178776749584392043285776226954115649/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 9597, 91692057/10000000, 4584603/500000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨9597, 21, 105020169/10000000, 4584603/500000, 91692057/10000000, 0, 524288/524287, 24012891619496967570950300171482202978395118627401290481960569982995957352787061797783397696441439651990903/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 9597, 91692057/10000000, 4584603/500000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨9597, 21, 105020169/10000000, 4584603/500000, 91692057/10000000, 0, 524288/524287, 115463417637458530376749334989986731532446856942190040509421123140714522185716356873305438757316747833598701/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 9597, 91692057/10000000, 4584603/500000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨9597, 21, 105020169/10000000, 4584603/500000, 91692057/10000000, 0, 524288/524287, 55519347789408171967418264805854257936361455931218642871200091375802593540717648911630060130380073746053247/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 9597, 91692057/10000000, 4584603/500000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (259/320) (649/800) 1586571486248000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (449/2) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 225 (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (451/2) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job54 (priorityStep (259/320) (649/800) 1586571486248000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon224J54K60End65PureD2

namespace ClosedCusp.SimplifiedKeptCoupon224J54K66End69PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨9597, 21, 105020169/10000000, 4584603/500000, 91692057/10000000, 0, 524288/524287, 140738851929741670011876505432645685987708290022843468552663150392710843018630914117064235868867639232939603/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 9597, 91692057/10000000, 4584603/500000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨9597, 21, 105020169/10000000, 4584603/500000, 91692057/10000000, 0, 524288/524287, 5415269509468015226740206038742470111660558292099213984677842836590900535025464416071902899011977246180759/400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 9597, 91692057/10000000, 4584603/500000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨9597, 21, 105020169/10000000, 4584603/500000, 91692057/10000000, 0, 524288/524287, 1627856723756561173286321664322427393647791790595857773365468378051902121855623881334017537459050798457727/125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 9597, 91692057/10000000, 4584603/500000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨9597, 21, 105020169/10000000, 4584603/500000, 91692057/10000000, 0, 524288/524287, 62635745290448201965326203043618675934935487037474271962161206266673912133976585842102831459278478143957541/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 9597, 91692057/10000000, 4584603/500000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (649/800) (13030177833333333333333355721/16041514666666666666666694400) 1572567193958000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (449/2) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 225 (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (451/2) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job54 (priorityStep (649/800) (13030177833333333333333355721/16041514666666666666666694400) 1572567193958000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon224J54K66End69PureD2

namespace ClosedCusp.SimplifiedKeptCoupon224J54K6End11PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨25664, 29, 3577909/312500, 101528447/10000000, 25382111/2500000, 0, 524288/524287, 4371951112334930161824103433224349317523741029537777144008246070020063145115700806783842365974079181115083/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 25664, 25382111/2500000, 101528447/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨26228, 29, 114710697/10000000, 10174583/1000000, 101745827/10000000, 0, 524288/524287, 8372010584197766655586690530546420775108933490683278900796241304794770741636160350646058561688265645307639/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 26228, 101745827/10000000, 10174583/1000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨26804, 29, 114928157/10000000, 50981533/5000000, 101963063/10000000, 0, 524288/524287, 8015936068471512433502881706003074683456176534028583497994467964384648246286657202781404831358605314766449/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 26804, 101963063/10000000, 50981533/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨27393, 30, 57572871/5000000, 102180429/10000000, 51090213/5000000, 0, 524288/524287, 959375743849165154663205684881139546779758553797140501167339778706339794735291237849423053422059258659021/625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 27393, 51090213/5000000, 102180429/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (317/400) (1271/1600) 1629598555347000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (449/2) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 225 (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (451/2) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job54 (priorityStep (317/400) (1271/1600) 1629598555347000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon224J54K6End11PureD2

namespace ClosedCusp.SimplifiedKeptCoupon224J55K0End5PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨8725, 20, 20813423/2000000, 90739479/10000000, 22684869/2500000, 0, 524288/524287, 173244475372639331261500412571427106879753193039597238659150305904601303981363106287807336355211786858838297/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 8725, 22684869/2500000, 90739479/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨8725, 20, 20813423/2000000, 90739479/10000000, 22684869/2500000, 0, 524288/524287, 166727375991928569068475183861058151432067567399859671020214580091144096332483703286534762309612311301311493/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 8725, 22684869/2500000, 90739479/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨8725, 20, 20813423/2000000, 90739479/10000000, 22684869/2500000, 0, 524288/524287, 5014232388464681340902632999739669880767271903209622270777397501455501279624776551185947317979868431822497/312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 8725, 22684869/2500000, 90739479/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨8725, 20, 20813423/2000000, 90739479/10000000, 22684869/2500000, 0, 524288/524287, 30883886856669880615004821114208363387029511663378188382708097214041248700564429549677950441165317605077297/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 8725, 22684869/2500000, 90739479/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (13030177833333333333333355721/16041514666666666666666694400) (521/640) 1576770041633000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (449/2) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 225 (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (451/2) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job55 (priorityStep (13030177833333333333333355721/16041514666666666666666694400) (521/640) 1576770041633000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon224J55K0End5PureD2

namespace ClosedCusp.SimplifiedKeptCoupon224J55K6End11PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨7210, 19, 102151159/10000000, 22208061/2500000, 88832241/10000000, 0, 524288/524287, 215530784183373780454545064314992740347662106027545806317529222903723072348409994698213978656860844282373011/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7210, 88832241/10000000, 22208061/2500000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨7932, 19, 103125251/10000000, 44893303/5000000, 89786603/10000000, 0, 524288/524287, 51881026134936778963497527853000162367483884383353475562597737852596910133354386731970184339060211073154547/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7932, 89786603/10000000, 44893303/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨7932, 19, 103125251/10000000, 44893303/5000000, 89786603/10000000, 0, 524288/524287, 24976857788666737201061884768179907080580022908431391879268648925149823720545977921996938241603661368776271/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7932, 89786603/10000000, 44893303/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨7932, 19, 103125251/10000000, 44893303/5000000, 89786603/10000000, 0, 524288/524287, 48098002022761767911917663133031670594787121136928105577782518301499416399379661423491919969617765589192781/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7932, 89786603/10000000, 44893303/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (521/640) (2611/3200) 1572928706364000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (449/2) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 225 (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (451/2) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job55 (priorityStep (521/640) (2611/3200) 1572928706364000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon224J55K6End11PureD2

namespace ClosedCusp.SimplifiedKeptCoupon224J7K12End17MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨173/640, 871/3200, 1994041425109/1000000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨349427191176868288, 47227619675697, 80790143/2000000, 201975359/5000000, 157429999/5000000, 401972513/10000000⟩, ⟨397855725, 2753, 99007999/5000000, 198016001/10000000, 4950279/625000, 33131923/2500000⟩, 0, 1/20, 13429628494415955422227274314780247987789717263513515338335269143/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2753, 3500, 4950279/625000, 1275081/156250, ⟨6334659690702748, 47227619675698, 363848123/10000000, 181924063/5000000, 157429999/5000000, 92838109/2500000⟩⟩,
⟨3500, 4449, 81605181/10000000, 21001087/2500000, ⟨6209484627467795, 47227619675698, 363648541/10000000, 11364017/312500, 157429999/5000000, 185594897/5000000⟩⟩,
⟨4449, 5656, 16800869/2000000, 21601181/2500000, ⟨5507215344926998, 47227619675698, 181224177/5000000, 362448357/10000000, 157429999/5000000, 46276191/1250000⟩⟩,
⟨5656, 7191, 86404721/10000000, 88805857/10000000, ⟨4884185103976286, 47227619675698, 361247787/10000000, 36124779/1000000, 157429999/5000000, 369225137/10000000⟩⟩,
⟨7191, 9142, 44402927/5000000, 45603173/5000000, ⟨4331777594651807, 47227619675698, 180023771/5000000, 72009509/2000000, 157429999/5000000, 73647437/2000000⟩⟩,
⟨9142, 11621, 91206343/10000000, 23401423/2500000, ⟨3842067658987053, 47227619675698, 358847869/10000000, 2803499/78125, 157429999/5000000, 36724587/1000000⟩⟩,
⟨11621, 14774, 93605689/10000000, 96006243/10000000, ⟨3407514493919551, 47227619675698, 178823797/5000000, 357647597/10000000, 157429999/5000000, 36625021/1000000⟩⟩,
⟨14774, 18781, 600039/62500, 98406011/10000000, ⟨3022229238175271, 47227619675698, 35644771/1000000, 356447713/10000000, 157429999/5000000, 182625507/5000000⟩⟩,
⟨18781, 23876, 12300751/1250000, 25201573/2500000, ⟨2680439282615066, 47227619675698, 355247569/10000000, 88811893/2500000, 157429999/5000000, 364247731/10000000⟩⟩,
⟨23876, 30352, 100806289/10000000, 51603089/5000000, ⟨2377349879008954, 47227619675698, 177023813/5000000, 354047629/10000000, 157429999/5000000, 36324073/1000000⟩⟩,
⟨30352, 38585, 4128247/400000, 10560619/1000000, ⟨2108518941812190, 47227619675698, 17642381/500000, 352847623/10000000, 157429999/5000000, 181114889/5000000⟩⟩,
⟨38585, 49052, 105606187/10000000, 27001591/2500000, ⟨1870072308409527, 47227619675698, 351647533/10000000, 21977971/625000, 157429999/5000000, 361214847/10000000⟩⟩,
⟨49052, 59868, 108006361/10000000, 859367/78125, ⟨1692736598467381, 47227619675698, 87662807/2500000, 350651231/10000000, 157429999/5000000, 180184639/5000000⟩⟩,
⟨59868, 73177, 109998973/10000000, 56003183/5000000, ⟨1531085553170272, 47227619675698, 87411883/2500000, 69929507/2000000, 157429999/5000000, 71902939/2000000⟩⟩,
⟨73177, 89997, 112006363/10000000, 57037659/5000000, ⟨1380615493400445, 47227619675698, 348613057/10000000, 17430653/500000, 157429999/5000000, 358631017/10000000⟩⟩,
⟨89997, 109167, 22815063/2000000, 58003171/5000000, ⟨1253548297197956, 47227619675698, 43455943/1250000, 347647547/10000000, 157429999/5000000, 357803597/10000000⟩⟩,
⟨109167, 138779, 116006339/10000000, 59203191/5000000, ⟨1111795424098725, 47227619675698, 13857901/400000, 43305941/1250000, 157429999/5000000, 22298227/625000⟩⟩,
⟨138779, 176423, 118406379/10000000, 120806399/10000000, ⟨986073205099280, 47227619675698, 86311879/2500000, 345247519/10000000, 157429999/5000000, 355735697/10000000⟩⟩,
⟨176423, 224277, 30201599/2500000, 123206373/10000000, ⟨874569625806137, 47227619675698, 344047529/10000000, 86011883/2500000, 157429999/5000000, 88673947/2500000⟩⟩,
⟨224277, 285112, 12320637/1000000, 1004851/80000, ⟨775673600577260, 47227619675698, 42855941/1250000, 342847531/10000000, 157429999/5000000, 176825931/5000000⟩⟩,
⟨285112, 362449, 31401593/2500000, 16000799/1250000, ⟨687960187517573, 47227619675698, 341647519/10000000, 170823761/5000000, 157429999/5000000, 35260391/1000000⟩⟩,
⟨362449, 460763, 128006389/10000000, 16300799/1250000, ⟨610165938889566, 47227619675698, 340447519/10000000, 170223761/5000000, 157429999/5000000, 175775967/5000000⟩⟩,
⟨460763, 585745, 130406389/10000000, 41502/3125, ⟨541168443390935, 47227619675698, 84811879/2500000, 339247519/10000000, 157429999/5000000, 350495909/10000000⟩⟩,
⟨585745, 744627, 132806397/10000000, 135206389/10000000, ⟨479973620797142, 47227619675698, 338047521/10000000, 84511881/2500000, 157429999/5000000, 43679479/1250000⟩⟩,
⟨744627, 946607, 67603193/5000000, 68803197/5000000, ⟨425698287688894, 47227619675698, 168423759/5000000, 336847521/10000000, 157429999/5000000, 174185837/5000000⟩⟩,
⟨946607, 1203374, 137606391/10000000, 43752/3125, ⟨377560408385001, 47227619675698, 67129503/2000000, 167823759/5000000, 157429999/5000000, 34730343/1000000⟩⟩,
⟨1203374, 1529788, 140006397/10000000, 142406399/10000000, ⟨334866061447488, 47227619675698, 83611879/2500000, 334447519/10000000, 157429999/5000000, 346231087/10000000⟩⟩,
⟨1529788, 1944742, 35601599/2500000, 45252/3125, ⟨296999530184198, 47227619675698, 66649503/2000000, 166623759/5000000, 157429999/5000000, 86288657/2500000⟩⟩,
⟨1944742, 2472251, 144806397/10000000, 73603199/5000000, ⟨263414985784486, 47227619675698, 83011879/2500000, 332047519/10000000, 157429999/5000000, 172037021/5000000⟩⟩,
⟨2472251, 3142848, 29441279/2000000, 149606401/10000000, ⟨233628096434616, 47227619675698, 66169503/2000000, 165423759/5000000, 157429999/5000000, 34298931/1000000⟩⟩,
⟨3142848, 3995343, 74803199/5000000, 152006401/10000000, ⟨207209529418831, 47227619675698, 65929503/2000000, 164823759/5000000, 157429999/5000000, 341900421/10000000⟩⟩,
⟨3995343, 5079076, 76003199/5000000, 154406401/10000000, ⟨183778373452106, 47227619675698, 65689503/2000000, 164223759/5000000, 157429999/5000000, 1065023/31250⟩⟩,
⟨5079076, 6456771, 77203199/5000000, 156806401/10000000, ⟨162996795865070, 47227619675698, 65449503/2000000, 163623759/5000000, 157429999/5000000, 339710113/10000000⟩⟩,
⟨6456771, 8208165, 78403199/5000000, 159206401/10000000, ⟨144565186268582, 47227619675698, 65209503/2000000, 163023759/5000000, 157429999/5000000, 42326083/1250000⟩⟩,
⟨8208165, 10434623, 79603199/5000000, 161606401/10000000, ⟨128217816799746, 47227619675698, 64969503/2000000, 162423759/5000000, 157429999/5000000, 337502999/10000000⟩⟩,
⟨10434623, 13265006, 80803199/5000000, 164006401/10000000, ⟨113719000453570, 47227619675698, 64729503/2000000, 161823759/5000000, 157429999/5000000, 336393103/10000000⟩⟩,
⟨13265006, 16863127, 82003199/5000000, 166406401/10000000, ⟨100859707359107, 47227619675698, 64489503/2000000, 161223759/5000000, 157429999/5000000, 335278961/10000000⟩⟩,
⟨16863127, 21437236, 83203199/5000000, 168806401/10000000, ⟨89454535427936, 47227619675698, 64249503/2000000, 160623759/5000000, 157429999/5000000, 334160559/10000000⟩⟩,
⟨21437236, 27252068, 84403199/5000000, 171206401/10000000, ⟨79339055701206, 47227619675698, 64009503/2000000, 160023759/5000000, 157429999/5000000, 8325947/250000⟩⟩,
⟨27252068, 34644169, 85603199/5000000, 173606401/10000000, ⟨70367429209677, 47227619675698, 63769503/2000000, 159423759/5000000, 157429999/5000000, 33191091/1000000⟩⟩,
⟨34644169, 44041370, 86803199/5000000, 176006401/10000000, ⟨62410311332157, 47227619675698, 63529503/2000000, 158823759/5000000, 157429999/5000000, 165389817/5000000⟩⟩,
⟨44041370, 55987555, 88003199/5000000, 178406401/10000000, ⟨55352980182698, 47227619675698, 63289503/2000000, 158223759/5000000, 157429999/5000000, 65928807/2000000⟩⟩,
⟨55987555, 71174132, 89203199/5000000, 180806401/10000000, ⟨49093689261468, 47227619675698, 63049503/2000000, 157623759/5000000, 157429999/5000000, 328504099/10000000⟩⟩,
⟨71174132, 90480055, 90403199/5000000, 183206401/10000000, ⟨43542196278900, 43542196278900, 62809503/2000000, 157023759/5000000, 62809503/2000000, 65464703/2000000⟩⟩,
⟨90480055, 115022693, 91603199/5000000, 185606401/10000000, ⟨38618463745984, 38618463745984, 62569503/2000000, 156423759/5000000, 62569503/2000000, 65224703/2000000⟩⟩,
⟨115022693, 158400944, 92803199/5000000, 188806401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨158400944, 277308177, 94403199/5000000, 194406401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨277308177, 668562203, 97203199/5000000, 203206401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨668562203, 3311410273, 101603199/5000000, 219206401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3311410273, 74991454200, 109603199/5000000, 250406401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨74991454200, 47227619675697, 125203199/5000000, 314860001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨201975359/5000000,[]⟩,⟨198016001/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2753 bins0 (restrictWindow PackedActualS8Row224.row (224) (449/2)) (449/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨382187315127235712, 50666256364248, 404846871/10000000, 202423437/5000000, 315562811/10000000, 16113779/400000⟩, ⟨415835372, 2802, 99228999/5000000, 198458001/10000000, 39690443/5000000, 132833471/10000000⟩, 0, 1/20, 56129976496459079225331672975032896205980669026666820790516443613/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2802, 3562, 39690443/5000000, 10222597/1250000, ⟨6867994280321879, 50666256364249, 91164121/2500000, 364656487/10000000, 315562811/10000000, 14886137/400000⟩⟩,
⟨3562, 4529, 81780773/10000000, 42091283/5000000, ⟨6731396463213083, 50666256364249, 364455589/10000000, 45556949/1250000, 315562811/10000000, 92997423/2500000⟩⟩,
⟨4529, 5757, 84182563/10000000, 86581719/10000000, ⟨5970465811996028, 50666256364249, 90814003/2500000, 72651203/2000000, 315562811/10000000, 74201961/2000000⟩⟩,
⟨5757, 7319, 21645429/2500000, 88982291/10000000, ⟨5295176698710948, 50666256364249, 181027863/5000000, 362055729/10000000, 315562811/10000000, 74005107/2000000⟩⟩,
⟨7319, 9305, 5561393/625000, 91383073/10000000, ⟨4696216843250528, 50666256364249, 72171067/2000000, 180427669/5000000, 315562811/10000000, 184518681/5000000⟩⟩,
⟨9305, 11829, 9138307/1000000, 11722887/1250000, ⟨4165166000494553, 50666256364249, 89913831/2500000, 359655327/10000000, 315562811/10000000, 184022837/5000000⟩⟩,
⟨11829, 15037, 93783093/10000000, 96182693/10000000, ⟨3694245310506500, 50666256364249, 14338221/400000, 44806941/1250000, 315562811/10000000, 367050323/10000000⟩⟩,
⟨15037, 19116, 9618269/1000000, 98582811/10000000, ⟨3276482250631994, 50666256364249, 178627733/5000000, 357255469/10000000, 315562811/10000000, 73210181/2000000⟩⟩,
⟨19116, 24302, 12322851/1250000, 100983141/10000000, ⟨2905931162836922, 50666256364249, 356055301/10000000, 44506913/1250000, 315562811/10000000, 182523767/5000000⟩⟩,
⟨24302, 30894, 50491569/5000000, 51691587/5000000, ⟨2577325433415388, 50666256364249, 70971057/2000000, 44356911/1250000, 315562811/10000000, 364040411/10000000⟩⟩,
⟨30894, 39274, 103383171/10000000, 52891591/5000000, ⟨2285881762293011, 50666256364249, 353655281/10000000, 88413821/2500000, 315562811/10000000, 363029409/10000000⟩⟩,
⟨39274, 49927, 105783179/10000000, 54091587/5000000, ⟨2027396045370620, 50666256364249, 70491057/2000000, 44056911/1250000, 315562811/10000000, 362014513/10000000⟩⟩,
⟨49927, 59874, 108183171/10000000, 54999989/5000000, ⟨1851344303230221, 50666256364249, 351546883/10000000, 175773443/5000000, 315562811/10000000, 36124363/1000000⟩⟩,
⟨59874, 74482, 4399999/400000, 112183129/10000000, ⟨1659895186878136, 50666256364249, 350455307/10000000, 35045531/1000000, 315562811/10000000, 45039291/1250000⟩⟩,
⟨74482, 89997, 56091563/5000000, 57037659/5000000, ⟨1510053430211433, 50666256364249, 349509213/10000000, 10922163/312500, 315562811/10000000, 179753123/5000000⟩⟩,
⟨89997, 111114, 22815063/2000000, 116183121/10000000, ⟨1359007769213917, 50666256364249, 348455311/10000000, 174227657/5000000, 315562811/10000000, 71720639/2000000⟩⟩,
⟨111114, 141254, 58091559/5000000, 118583151/10000000, ⟨1205329964070788, 50666256364249, 2712932/78125, 347255299/10000000, 315562811/10000000, 357571229/10000000⟩⟩,
⟨141254, 179569, 29645787/2500000, 2419663/200000, ⟨1069031859919071, 50666256364249, 346055297/10000000, 3460553/100000, 315562811/10000000, 178267653/5000000⟩⟩,
⟨179569, 228278, 120983147/10000000, 30845799/2500000, ⟨948143999967815, 50666256364249, 172427637/5000000, 344855277/10000000, 315562811/10000000, 355495379/10000000⟩⟩,
⟨228278, 290198, 123383193/10000000, 125783189/10000000, ⟨840928599913265, 50666256364249, 343655277/10000000, 4295691/125000, 315562811/10000000, 354451477/10000000⟩⟩,
⟨290198, 368914, 62891593/5000000, 12818319/1000000, ⟨745836721583850, 50666256364249, 342455277/10000000, 4280691/125000, 315562811/10000000, 88350891/2500000⟩⟩,
⟨368914, 468982, 128183187/10000000, 65291599/5000000, ⟨661497555103954, 50666256364249, 341255273/10000000, 85313819/2500000, 315562811/10000000, 44043953/1250000⟩⟩,
⟨468982, 596193, 26116639/2000000, 132983199/10000000, ⟨586695685214931, 50666256364249, 42506909/1250000, 13602211/400000, 315562811/10000000, 7025913/200000⟩⟩,
⟨596193, 757910, 33245799/2500000, 135383201/10000000, ⟨520352340031637, 50666256364249, 338855271/10000000, 169427637/5000000, 315562811/10000000, 560377/16000⟩⟩,
⟨757910, 963492, 67691599/5000000, 34445799/2500000, ⟨461511230890352, 50666256364249, 168827637/5000000, 337655277/10000000, 315562811/10000000, 17458577/500000⟩⟩,
⟨963492, 1224839, 137783193/10000000, 140183201/10000000, ⟨409323639913161, 50666256364249, 336455271/10000000, 168227637/5000000, 315562811/10000000, 87025843/2500000⟩⟩,
⟨1224839, 1557075, 70091599/5000000, 71291599/5000000, ⟨363037564192286, 50666256364249, 335255273/10000000, 83813819/2500000, 315562811/10000000, 86757779/2500000⟩⟩,
⟨1557075, 1979431, 28516639/2000000, 144983201/10000000, ⟨321985375665102, 50666256364249, 334055271/10000000, 167027637/5000000, 315562811/10000000, 5405543/156250⟩⟩,
⟨1979431, 2516350, 72491599/5000000, 147383201/10000000, ⟨285575408688934, 50666256364249, 332855271/10000000, 166427637/5000000, 315562811/10000000, 344874269/10000000⟩⟩,
⟨2516350, 3198907, 73691599/5000000, 149783199/10000000, ⟨253282697837912, 50666256364249, 41456909/1250000, 13266211/400000, 315562811/10000000, 171894827/5000000⟩⟩,
⟨3198907, 4066608, 37445799/2500000, 152183199/10000000, ⟨224641595612881, 50666256364249, 41306909/1250000, 13218211/400000, 315562811/10000000, 342700889/10000000⟩⟩,
⟨4066608, 5169673, 38045799/2500000, 154583201/10000000, ⟨199239202135393, 50666256364249, 329255271/10000000, 164627637/5000000, 315562811/10000000, 170803981/5000000⟩⟩,
⟨5169673, 6571942, 77291599/5000000, 156983201/10000000, ⟨176709325663614, 50666256364249, 328055271/10000000, 164027637/5000000, 315562811/10000000, 170255429/5000000⟩⟩,
⟨6571942, 8354576, 78491599/5000000, 159383201/10000000, ⟨156727109320525, 50666256364249, 326855271/10000000, 163427637/5000000, 315562811/10000000, 169704781/5000000⟩⟩,
⟨8354576, 10620747, 79691599/5000000, 161783201/10000000, ⟨139004480440621, 50666256364249, 325655271/10000000, 162827637/5000000, 315562811/10000000, 338304061/10000000⟩⟩,
⟨10620747, 13501616, 80891599/5000000, 164183201/10000000, ⟨123285912669646, 50666256364249, 324455271/10000000, 162227637/5000000, 315562811/10000000, 168597169/5000000⟩⟩,
⟨13501616, 17163918, 82091599/5000000, 166583201/10000000, ⟨109344795085466, 50666256364249, 323255271/10000000, 161627637/5000000, 315562811/10000000, 16804019/500000⟩⟩,
⟨17163918, 21819617, 83291599/5000000, 168983201/10000000, ⟨96980131573620, 50666256364249, 322055271/10000000, 161027637/5000000, 315562811/10000000, 334962171/10000000⟩⟩,
⟨21819617, 27738169, 84491599/5000000, 171383201/10000000, ⟨86013661534385, 50666256364249, 320855271/10000000, 160427637/5000000, 315562811/10000000, 333839697/10000000⟩⟩,
⟨27738169, 35262125, 85691599/5000000, 173783201/10000000, ⟨76287272924151, 50666256364249, 319655271/10000000, 159827637/5000000, 315562811/10000000, 332712941/10000000⟩⟩,
⟨35262125, 44826946, 86891599/5000000, 176183201/10000000, ⟨67660741753517, 50666256364249, 318455271/10000000, 159227637/5000000, 315562811/10000000, 331581889/10000000⟩⟩,
⟨44826946, 56986217, 88091599/5000000, 178583201/10000000, ⟨60009694632009, 50666256364249, 317255271/10000000, 158627637/5000000, 315562811/10000000, 13217861/400000⟩⟩,
⟨56986217, 72443680, 89291599/5000000, 180983201/10000000, ⟨53223824548715, 50666256364249, 316055271/10000000, 158027637/5000000, 315562811/10000000, 164653417/5000000⟩⟩,
⟨72443680, 92093967, 90491599/5000000, 183383201/10000000, ⟨47205297621817, 47205297621817, 314855271/10000000, 157427637/5000000, 314855271/10000000, 328131271/10000000⟩⟩,
⟨92093967, 117074377, 91691599/5000000, 185783201/10000000, ⟨41867343235475, 41867343235475, 313655271/10000000, 156827637/5000000, 313655271/10000000, 326931271/10000000⟩⟩,
⟨117074377, 161226376, 92891599/5000000, 188983201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨161226376, 282254583, 94491599/5000000, 194583201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨282254583, 737163300, 97291599/5000000, 204183201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨737163300, 3651193728, 102091599/5000000, 220183201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3651193728, 76329092994, 110091599/5000000, 250583201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨76329092994, 50666256364248, 125291599/5000000, 157781407/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨202423437/5000000,[]⟩,⟨198458001/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2802 bins1 (restrictWindow PackedActualS8Row224.row (449/2) (225)) (225) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨418018824900866624, 54355259731388, 405743027/10000000, 40574303/1000000, 316265623/10000000, 100929109/2500000⟩, ⟨434627543, 2852, 99449999/5000000, 198900001/10000000, 19889439/2500000, 133140033/10000000⟩, 0, 1/20, 46919753034167086848014964896583863414391052534253048383430417979/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2852, 3626, 19889439/2500000, 16391771/2000000, ⟨7445306035733627, 54355259731389, 913659/25000, 365463603/10000000, 316265623/10000000, 186476699/5000000⟩⟩,
⟨3626, 4610, 20489713/2500000, 84359833/10000000, ⟨7297522442890660, 54355259731389, 365263111/10000000, 182631557/5000000, 316265623/10000000, 14911599/400000⟩⟩,
⟨4610, 5860, 8435983/1000000, 1735181/200000, ⟨6472575037612747, 54355259731389, 364063503/10000000, 182031753/5000000, 316265623/10000000, 74361989/2000000⟩⟩,
⟨5860, 7450, 86759047/10000000, 17831939/2000000, ⟨5740474150127604, 54355259731389, 362863181/10000000, 22678949/625000, 316265623/10000000, 74165107/2000000⟩⟩,
⟨7450, 9471, 22289923/2500000, 91559899/10000000, ⟨5091291741115273, 54355259731389, 180831539/5000000, 361663081/10000000, 316265623/10000000, 184918749/5000000⟩⟩,
⟨9471, 12040, 11444987/1250000, 93959899/10000000, ⟨4515570826256196, 54355259731389, 360463079/10000000, 180231541/5000000, 316265623/10000000, 368845727/10000000⟩⟩,
⟨12040, 15305, 11744987/1250000, 1927187/200000, ⟨4005061921577348, 54355259731389, 359263353/10000000, 89815839/2500000, 316265623/10000000, 22990647/625000⟩⟩,
⟨15305, 19457, 96359347/10000000, 98759623/10000000, ⟨3552122728312752, 54355259731389, 22378951/625000, 358063219/10000000, 316265623/10000000, 366850793/10000000⟩⟩,
⟨19457, 24735, 4937981/500000, 101159747/10000000, ⟨3150430799799650, 54355259731389, 71372631/2000000, 178431579/5000000, 316265623/10000000, 365847441/10000000⟩⟩,
⟨24735, 31445, 1580621/156250, 51779977/5000000, ⟨2794152480661559, 54355259731389, 355663051/10000000, 177831527/5000000, 316265623/10000000, 72968037/2000000⟩⟩,
⟨31445, 39974, 103559951/10000000, 105959847/10000000, ⟨2478204252795738, 54355259731389, 70892621/2000000, 88615777/2500000, 316265623/10000000, 363829181/10000000⟩⟩,
⟨39974, 50817, 26489961/2500000, 13544983/1250000, ⟨2197968128241726, 54355259731389, 44157887/1250000, 353263099/10000000, 316265623/10000000, 362814231/10000000⟩⟩,
⟨50817, 59874, 108359861/10000000, 54999989/5000000, ⟨2024914850629120, 54355259731389, 352443039/10000000, 176221521/5000000, 316265623/10000000, 362118393/10000000⟩⟩,
⟨59874, 75811, 4399999/400000, 28089997/2500000, ⟨1799532892828422, 54355259731389, 175631517/5000000, 351263037/10000000, 316265623/10000000, 180556961/5000000⟩⟩,
⟨75811, 89997, 22471997/2000000, 57037659/5000000, ⟨1651626664334373, 54355259731389, 350405369/10000000, 87601343/2500000, 316265623/10000000, 360381459/10000000⟩⟩,
⟨89997, 113096, 22815063/2000000, 29089981/2500000, ⟨1473337624369322, 54355259731389, 174631533/5000000, 349263069/10000000, 316265623/10000000, 179701393/5000000⟩⟩,
⟨113096, 143774, 116359921/10000000, 118759981/10000000, ⟨1306729586012740, 54355259731389, 174031519/5000000, 348063041/10000000, 316265623/10000000, 358370803/10000000⟩⟩,
⟨143774, 182772, 59379989/5000000, 121159949/10000000, ⟨1158966999218795, 54355259731389, 346863053/10000000, 21678941/625000, 316265623/10000000, 22333431/625000⟩⟩,
⟨182772, 232349, 60579973/5000000, 3088999/250000, ⟨1027910963430033, 54355259731389, 43207881/1250000, 345663051/10000000, 316265623/10000000, 356294997/10000000⟩⟩,
⟨232349, 295374, 123559957/10000000, 62979989/5000000, ⟨911674420857158, 54355259731389, 344463039/10000000, 172231521/5000000, 316265623/10000000, 355251107/10000000⟩⟩,
⟨295374, 375494, 5038399/400000, 128359979/10000000, ⟨808582617916584, 54355259731389, 171631519/5000000, 343263041/10000000, 316265623/10000000, 354203223/10000000⟩⟩,
⟨375494, 477347, 16044997/1250000, 130759991/10000000, ⟨717148019267167, 54355259731389, 42757879/1250000, 68412607/2000000, 316265623/10000000, 353151321/10000000⟩⟩,
⟨477347, 606827, 32689997/2500000, 16644999/1250000, ⟨636053217751734, 54355259731389, 42607879/1250000, 68172607/2000000, 316265623/10000000, 88023849/2500000⟩⟩,
⟨606827, 771429, 133159989/10000000, 135560001/10000000, ⟨564128344693632, 54355259731389, 84915757/2500000, 339663031/10000000, 316265623/10000000, 175517713/5000000⟩⟩,
⟨771429, 980678, 67779999/5000000, 34489999/2500000, ⟨500337075384842, 54355259731389, 33846303/1000000, 338463033/10000000, 316265623/10000000, 349971407/10000000⟩⟩,
⟨980678, 1246686, 137959993/10000000, 28071999/2000000, ⟨443759190618817, 54355259731389, 33726303/1000000, 337263033/10000000, 316265623/10000000, 174451659/5000000⟩⟩,
⟨1246686, 1584849, 17544999/1250000, 71379999/5000000, ⟨393579035318318, 54355259731389, 336063029/10000000, 42007879/1250000, 316265623/10000000, 173915573/5000000⟩⟩,
⟨1584849, 2014738, 28551999/2000000, 145159999/10000000, ⟨349073285091209, 54355259731389, 334863029/10000000, 41857879/1250000, 316265623/10000000, 173377439/5000000⟩⟩,
⟨2014738, 2561234, 36289999/2500000, 147559999/10000000, ⟨309600228683685, 54355259731389, 83415757/2500000, 333663031/10000000, 316265623/10000000, 345674499/10000000⟩⟩,
⟨2561234, 3255967, 36889999/2500000, 3749/250, ⟨274590750899470, 54355259731389, 83115757/2500000, 332463031/10000000, 316265623/10000000, 344589997/10000000⟩⟩,
⟨3255967, 4139145, 149959997/10000000, 3809/250, ⟨243540157009053, 54355259731389, 82815757/2500000, 331263031/10000000, 316265623/10000000, 85875339/2500000⟩⟩,
⟨4139145, 5261885, 152359997/10000000, 3869/250, ⟨216000733470022, 54355259731389, 82515757/2500000, 330063031/10000000, 316265623/10000000, 171204281/5000000⟩⟩,
⟨5261885, 6689167, 154759997/10000000, 157160001/10000000, ⟨191575462502540, 54355259731389, 82215757/2500000, 328863031/10000000, 316265623/10000000, 170655801/5000000⟩⟩,
⟨6689167, 8503598, 78579999/5000000, 159560001/10000000, ⟨169912191519391, 54355259731389, 327663027/10000000, 32766303/1000000, 316265623/10000000, 170105229/5000000⟩⟩,
⟨8503598, 10810192, 79779999/5000000, 161960001/10000000, ⟨150698593239150, 54355259731389, 326463027/10000000, 32646303/1000000, 316265623/10000000, 339105119/10000000⟩⟩,
⟨10810192, 13742448, 80979999/5000000, 164360001/10000000, ⟨133657659185326, 54355259731389, 325263027/10000000, 32526303/1000000, 316265623/10000000, 33799557/1000000⟩⟩,
⟨13742448, 17470075, 82179999/5000000, 166760001/10000000, ⟨118543710620100, 54355259731389, 324063027/10000000, 32406303/1000000, 316265623/10000000, 168440897/5000000⟩⟩,
⟨17470075, 22208818, 83379999/5000000, 169160001/10000000, ⟨105138839592781, 54355259731389, 322863027/10000000, 32286303/1000000, 316265623/10000000, 167881889/5000000⟩⟩,
⟨22208818, 28232941, 84579999/5000000, 171560001/10000000, ⟨93249785547618, 54355259731389, 321663027/10000000, 32166303/1000000, 316265623/10000000, 334641507/10000000⟩⟩,
⟨28232941, 35891103, 85779999/5000000, 173960001/10000000, ⟨82705139665987, 54355259731389, 320463027/10000000, 32046303/1000000, 316265623/10000000, 83378741/2500000⟩⟩,
⟨35891103, 45626534, 86979999/5000000, 176360001/10000000, ⟨73352878746330, 54355259731389, 319263027/10000000, 31926303/1000000, 316265623/10000000, 41548017/1250000⟩⟩,
⟨45626534, 58002693, 88179999/5000000, 178760001/10000000, ⟨65058167016393, 54355259731389, 318063027/10000000, 31806303/1000000, 316265623/10000000, 165624503/5000000⟩⟩,
⟨58002693, 73735874, 89379999/5000000, 181160001/10000000, ⟨57701417977557, 54355259731389, 316863027/10000000, 31686303/1000000, 316265623/10000000, 330109559/10000000⟩⟩,
⟨73735874, 93736667, 90579999/5000000, 183560001/10000000, ⟨51176566878453, 51176566878453, 315663027/10000000, 31566303/1000000, 315663027/10000000, 328939027/10000000⟩⟩,
⟨93736667, 119162658, 91779999/5000000, 185960001/10000000, ⟨45389543098413, 45389543098413, 314463027/10000000, 31446303/1000000, 314463027/10000000, 327739027/10000000⟩⟩,
⟨119162658, 164102206, 92979999/5000000, 189160001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨164102206, 287289219, 94579999/5000000, 194760001/10000000, ⟨29232518799517, 29232518799517, 310063027/10000000, 31006303/1000000, 310063027/10000000, 323339027/10000000⟩⟩,
⟨287289219, 750312241, 97379999/5000000, 204360001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨750312241, 3716320861, 102179999/5000000, 220360001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3716320861, 84161213096, 110179999/5000000, 251560001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨84161213096, 54355259731388, 125779999/5000000, 158132813/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨40574303/1000000,[]⟩,⟨198900001/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2852 bins2 (restrictWindow PackedActualS8Row224.row (225) (451/2)) (451/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨457209674563186432, 58312858941586, 406639183/10000000, 203319593/5000000, 79242109/2500000, 80917679/2000000⟩, ⟨454268958, 2903, 99670999/5000000, 199342001/10000000, 39867499/5000000, 133447233/10000000⟩, 0, 1/20, 4902601431086715218173439207001190083032572570082311136413594083/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2903, 3691, 39867499/5000000, 82136529/10000000, ⟨8071309531217241, 58312858941587, 9156773/250000, 366270923/10000000, 79242109/2500000, 5839899/156250⟩⟩,
⟨3691, 4692, 41068263/5000000, 5283509/625000, ⟨7911639165260340, 58312858941587, 45758889/1250000, 73214223/2000000, 79242109/2500000, 46698831/1250000⟩⟩,
⟨4692, 5965, 84536141/10000000, 17387329/2000000, ⟨7016818603228038, 58312858941587, 182435431/5000000, 72974173/2000000, 79242109/2500000, 372609977/10000000⟩⟩,
⟨5965, 7000, 43468321/5000000, 5533541/625000, ⟨6477336410767411, 58312858941587, 45508857/1250000, 364070859/10000000, 79242109/2500000, 371954223/10000000⟩⟩,
⟨7000, 8898, 88536653/10000000, 4546791/500000, ⟨5745122227179692, 58312858941587, 181435637/5000000, 362871277/10000000, 79242109/2500000, 185483891/5000000⟩⟩,
⟨8898, 11312, 90935817/10000000, 18667239/2000000, ⟨5095370580039180, 58312858941587, 180835543/5000000, 361671089/10000000, 79242109/2500000, 73995407/2000000⟩⟩,
⟨11312, 14381, 729189/78125, 95736633/10000000, ⟨4519089372180700, 58312858941587, 90117717/2500000, 360470871/10000000, 79242109/2500000, 92245611/2500000⟩⟩,
⟨14381, 18282, 9573663/1000000, 24534181/2500000, ⟨4008054526281488, 58312858941587, 179635411/5000000, 14370833/400000, 79242109/2500000, 91996041/2500000⟩⟩,
⟨18282, 23241, 98136721/10000000, 50268367/5000000, ⟨3554823709266875, 58312858941587, 358070817/10000000, 17903541/500000, 79242109/2500000, 183491037/5000000⟩⟩,
⟨23241, 29545, 100536731/10000000, 1029367/100000, ⟨3152851212512919, 58312858941587, 178435417/5000000, 356870837/10000000, 79242109/2500000, 91494037/2500000⟩⟩,
⟨29545, 37559, 102936697/10000000, 21067337/2000000, ⟨2796330264394709, 58312858941587, 177835421/5000000, 71134169/2000000, 79242109/2500000, 182483173/5000000⟩⟩,
⟨37559, 47747, 52668341/5000000, 107736717/10000000, ⟨2480118481424219, 58312858941587, 177235413/5000000, 354470829/10000000, 79242109/2500000, 90988161/2500000⟩⟩,
⟨47747, 59868, 53868357/5000000, 859367/78125, ⟨2214869274196583, 58312858941587, 22083731/625000, 353339699/10000000, 79242109/2500000, 362993569/10000000⟩⟩,
⟨59868, 71230, 109998973/10000000, 22347339/2000000, ⟨2030551464747089, 58312858941587, 352470837/10000000, 8811771/250000, 79242109/2500000, 90563629/2500000⟩⟩,
⟨71230, 89997, 27934173/2500000, 57037659/5000000, ⟨1806472925900601, 58312858941587, 14052061/400000, 43912691/1250000, 79242109/2500000, 361256657/10000000⟩⟩,
⟨89997, 115114, 22815063/2000000, 7283549/625000, ⟨1597281276570345, 58312858941587, 43758849/1250000, 70014159/2000000, 79242109/2500000, 72040471/2000000⟩⟩,
⟨115114, 146338, 116536781/10000000, 14867093/1250000, ⟨1416664189088397, 58312858941587, 87217703/2500000, 69774163/2000000, 79242109/2500000, 44896301/1250000⟩⟩,
⟨146338, 186033, 118936741/10000000, 24267359/2000000, ⟨1256465240665338, 58312858941587, 347670787/10000000, 34767079/1000000, 79242109/2500000, 35813447/1000000⟩⟩,
⟨186033, 236494, 15167099/1250000, 123736783/10000000, ⟨1114385390722283, 58312858941587, 346470793/10000000, 86617699/2500000, 79242109/2500000, 357094593/10000000⟩⟩,
⟨236494, 300643, 6186839/500000, 126136789/10000000, ⟨988370842997203, 58312858941587, 345270789/10000000, 43158849/1250000, 79242109/2500000, 356050729/10000000⟩⟩,
⟨300643, 382192, 63068393/5000000, 25707357/2000000, ⟨876606481250312, 58312858941587, 344070791/10000000, 172035397/5000000, 79242109/2500000, 177501439/5000000⟩⟩,
⟨382192, 485862, 64268391/5000000, 130936801/10000000, ⟨777479607309690, 58312858941587, 2678678/78125, 342870787/10000000, 79242109/2500000, 176975507/5000000⟩⟩,
⟨485862, 617651, 65468399/5000000, 13333679/1000000, ⟨689562918301419, 58312858941587, 341670789/10000000, 42708849/1250000, 79242109/2500000, 176447571/5000000⟩⟩,
⟨617651, 785189, 133336787/10000000, 135736799/10000000, ⟨611587175510846, 58312858941587, 68094157/2000000, 85117697/2500000, 79242109/2500000, 35183523/1000000⟩⟩,
⟨785189, 998171, 33934199/2500000, 172671/12500, ⟨542429123791167, 58312858941587, 2650553/78125, 339270787/10000000, 79242109/2500000, 14030851/400000⟩⟩,
⟨998171, 1268924, 138136797/10000000, 175671/12500, ⟨481091482114370, 58312858941587, 2641178/78125, 338070787/10000000, 79242109/2500000, 174851631/5000000⟩⟩,
⟨1268924, 1613118, 140536797/10000000, 142936797/10000000, ⟨426689941061021, 58312858941587, 168435393/5000000, 336870789/10000000, 79242109/2500000, 348631177/10000000⟩⟩,
⟨1613118, 2050675, 71468397/5000000, 145336797/10000000, ⟨378440018429751, 58312858941587, 167835393/5000000, 335670789/10000000, 79242109/2500000, 86888751/2500000⟩⟩,
⟨2050675, 2606919, 72668397/5000000, 73868399/5000000, ⟨335646176846523, 58312858941587, 66894157/2000000, 83617697/2500000, 79242109/2500000, 346474729/10000000⟩⟩,
⟨2606919, 3314044, 29547359/2000000, 150136799/10000000, ⟨297691434155649, 58312858941587, 66654157/2000000, 83317697/2500000, 79242109/2500000, 345390341/10000000⟩⟩,
⟨3314044, 4212976, 37534199/2500000, 190671/12500, ⟨264028604853590, 58312858941587, 2594303/78125, 332070787/10000000, 79242109/2500000, 172150911/5000000⟩⟩,
⟨4212976, 5355742, 152536797/10000000, 193671/12500, ⟨234172369027551, 58312858941587, 2584928/78125, 330870787/10000000, 79242109/2500000, 343209161/10000000⟩⟩,
⟨5355742, 6808483, 154936797/10000000, 196671/12500, ⟨207692251673014, 58312858941587, 2575553/78125, 329670787/10000000, 79242109/2500000, 342112343/10000000⟩⟩,
⟨6808483, 8655279, 157336797/10000000, 159736801/10000000, ⟨184206494349273, 58312858941587, 328470783/10000000, 164235393/5000000, 79242109/2500000, 42626419/1250000⟩⟩,
⟨8655279, 11003016, 79868399/5000000, 162136801/10000000, ⟨163376504967826, 58312858941587, 327270783/10000000, 163635393/5000000, 79242109/2500000, 13596247/400000⟩⟩,
⟨11003016, 13987575, 81068399/5000000, 164536801/10000000, ⟨144901959793713, 58312858941587, 326070783/10000000, 163035393/5000000, 79242109/2500000, 338796797/10000000⟩⟩,
⟨13987575, 17781692, 82268399/5000000, 166936801/10000000, ⟨128516512474566, 58312858941587, 2538053/78125, 324870787/10000000, 79242109/2500000, 67536641/2000000⟩⟩,
⟨17781692, 22604962, 83468399/5000000, 169336801/10000000, ⟨113983918460525, 58312858941587, 323670783/10000000, 161835393/5000000, 79242109/2500000, 336565379/10000000⟩⟩,
⟨22604962, 28736538, 84668399/5000000, 171736801/10000000, ⟨101094668033564, 58312858941587, 2519303/78125, 322470787/10000000, 79242109/2500000, 335443311/10000000⟩⟩,
⟨28736538, 36531300, 85868399/5000000, 174136801/10000000, ⟨89662926527742, 58312858941587, 321270783/10000000, 160635393/5000000, 79242109/2500000, 16715849/500000⟩⟩,
⟨36531300, 46440384, 87068399/5000000, 176536801/10000000, ⟨79523882026217, 58312858941587, 320070783/10000000, 160035393/5000000, 79242109/2500000, 166593187/5000000⟩⟩,
⟨46440384, 59037299, 88268399/5000000, 178936801/10000000, ⟨70531355997290, 58312858941587, 318870783/10000000, 159435393/5000000, 79242109/2500000, 332051477/10000000⟩⟩,
⟨59037299, 75051117, 89468399/5000000, 181336801/10000000, ⟨62555700726224, 58312858941587, 317670783/10000000, 158835393/5000000, 79242109/2500000, 330912273/10000000⟩⟩,
⟨75051117, 95408668, 90668399/5000000, 183736801/10000000, ⟨55481929615703, 55481929615703, 316470783/10000000, 158235393/5000000, 316470783/10000000, 329746783/10000000⟩⟩,
⟨95408668, 121288189, 91868399/5000000, 186136801/10000000, ⟨49208057067839, 49208057067839, 315270783/10000000, 157635393/5000000, 315270783/10000000, 328546783/10000000⟩⟩,
⟨121288189, 167029332, 93068399/5000000, 189336801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨167029332, 292413659, 94668399/5000000, 194936801/10000000, ⟨31691780976081, 31691780976081, 310870783/10000000, 155435393/5000000, 310870783/10000000, 324146783/10000000⟩⟩,
⟨292413659, 763695723, 97468399/5000000, 204536801/10000000, ⟨19610347711802, 19610347711802, 306070783/10000000, 153035393/5000000, 306070783/10000000, 319346783/10000000⟩⟩,
⟨763695723, 3782609680, 102268399/5000000, 220536801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3782609680, 85662414863, 110268399/5000000, 251736801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨85662414863, 58312858941586, 125868399/5000000, 316968439/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨203319593/5000000,[]⟩,⟨199342001/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2903 bins3 (restrictWindow PackedActualS8Row224.row (451/2) (226)) (226) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2753 bins0) (.leaf rules1 v1 2802 bins1)) (.split (.leaf rules2 v2 2852 bins2) (.leaf rules3 v3 2903 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job7 entry :=
  priceJob pe _ _ _ 226 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 33).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row224.row 224 226) 226 entry=true
    exact (windowNode PackedActualS8Row224.row (224) (225) (226) entry (.split (.leaf rules0 v0 2753 bins0) (.leaf rules1 v1 2802 bins1)) (.split (.leaf rules2 v2 2852 bins2) (.leaf rules3 v3 2903 bins3)) (by decide +kernel) (windowNode PackedActualS8Row224.row (224) (449/2) (225) entry (.leaf rules0 v0 2753 bins0) (.leaf rules1 v1 2802 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row224.row (225) (451/2) (226) entry (.leaf rules2 v2 2852 bins2) (.leaf rules3 v3 2903 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon224J7K12End17MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon224J7K18End23MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨871/3200, 877/3200, 993278520923/500000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨313279328897484672, 58755154425113, 80571743/2000000, 201429359/5000000, 158521999/5000000, 401894661/10000000⟩, ⟨397855725, 2753, 99007999/5000000, 198016001/10000000, 4950279/625000, 33131923/2500000⟩, 0, 1/20, 8353797009881334378446764601549328441274041022509080269354334489/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2753, 3500, 4950279/625000, 1275081/156250, ⟨6276648084113217, 58755154425114, 363756123/10000000, 181878063/5000000, 158521999/5000000, 185855229/5000000⟩⟩,
⟨3500, 4449, 81605181/10000000, 21001087/2500000, ⟨5567120207046866, 58755154425114, 362556541/10000000, 2832473/78125, 158521999/5000000, 185361367/5000000⟩⟩,
⟨4449, 5656, 16800869/2000000, 21601181/2500000, ⟨4937499916769133, 58755154425114, 180678177/5000000, 361356357/10000000, 158521999/5000000, 369730701/10000000⟩⟩,
⟨5656, 7191, 86404721/10000000, 88805857/10000000, ⟨4378921475547964, 58755154425114, 360155787/10000000, 36015579/1000000, 158521999/5000000, 36873453/1000000⟩⟩,
⟨7191, 9142, 44402927/5000000, 45603173/5000000, ⟨3883659921298976, 58755154425114, 179477771/5000000, 71791109/2000000, 158521999/5000000, 367734789/10000000⟩⟩,
⟨9142, 11621, 91206343/10000000, 23401423/2500000, ⟨3444609945014153, 58755154425114, 357755869/10000000, 11179871/312500, 158521999/5000000, 2292073/62500⟩⟩,
⟨11621, 14774, 93605689/10000000, 96006243/10000000, ⟨3055010831493175, 58755154425114, 178277797/5000000, 356555597/10000000, 158521999/5000000, 22857763/625000⟩⟩,
⟨14774, 18781, 600039/62500, 98406011/10000000, ⟨2709582915745880, 58755154425114, 35535571/1000000, 355355713/10000000, 158521999/5000000, 182356597/5000000⟩⟩,
⟨18781, 23876, 12300751/1250000, 25201573/2500000, ⟨2403150758760121, 58755154425114, 354155569/10000000, 88538893/2500000, 158521999/5000000, 363698079/10000000⟩⟩,
⟨23876, 30352, 100806289/10000000, 51603089/5000000, ⟨2131415623787164, 58755154425114, 176477813/5000000, 352955629/10000000, 158521999/5000000, 72535847/2000000⟩⟩,
⟨30352, 38585, 4128247/400000, 10560619/1000000, ⟨1890394954192922, 58755154425114, 17587781/500000, 351755623/10000000, 158521999/5000000, 361656429/10000000⟩⟩,
⟨38585, 49052, 105606187/10000000, 27001591/2500000, ⟨1676615365264378, 58755154425114, 350555533/10000000, 21909721/625000, 158521999/5000000, 2817419/78125⟩⟩,
⟨49052, 59874, 108006361/10000000, 54999989/5000000, ⟨1517548798502281, 58755154425114, 174779363/5000000, 349558729/10000000, 158521999/5000000, 35977377/1000000⟩⟩,
⟨59874, 73177, 4399999/400000, 56003183/5000000, ⟨1372696420580019, 58755154425114, 87138883/2500000, 69711107/2000000, 158521999/5000000, 358909677/10000000⟩⟩,
⟨73177, 93026, 112006363/10000000, 22881269/2000000, ⟨1217473811498979, 58755154425114, 347355543/10000000, 173677773/5000000, 158521999/5000000, 357872443/10000000⟩⟩,
⟨93026, 118259, 57203171/5000000, 58403163/5000000, ⟨1079803424763082, 58755154425114, 346155553/10000000, 86538889/2500000, 158521999/5000000, 8920781/250000⟩⟩,
⟨118259, 150337, 116806323/10000000, 119206349/10000000, ⟨957698620655886, 58755154425114, 344955541/10000000, 43119443/1250000, 158521999/5000000, 71157207/2000000⟩⟩,
⟨150337, 191116, 59603173/5000000, 3040159/250000, ⟨849401997791780, 58755154425114, 68751107/2000000, 171877769/5000000, 158521999/5000000, 8868421/250000⟩⟩,
⟨191116, 242957, 121606357/10000000, 124006399/10000000, ⟨753350522017099, 58755154425114, 85638879/2500000, 342555519/10000000, 158521999/5000000, 2829469/80000⟩⟩,
⟨242957, 308858, 31001599/2500000, 126406371/10000000, ⟨668162925652807, 58755154425114, 34135553/1000000, 341355533/10000000, 158521999/5000000, 352626417/10000000⟩⟩,
⟨308858, 392636, 3950199/312500, 8050399/625000, ⟨592606953905127, 58755154425114, 340155523/10000000, 170077763/5000000, 158521999/5000000, 175782577/5000000⟩⟩,
⟨392636, 499139, 128806381/10000000, 41002/3125, ⟨525594787356979, 58755154425114, 67791103/2000000, 169477759/5000000, 158521999/5000000, 175249921/5000000⟩⟩,
⟨499139, 634530, 131206397/10000000, 41752/3125, ⟨466160769227341, 58755154425114, 67551103/2000000, 168877759/5000000, 158521999/5000000, 174715237/5000000⟩⟩,
⟨634530, 806645, 133606397/10000000, 136006391/10000000, ⟨413447698401606, 58755154425114, 525868/15625, 336555523/10000000, 158521999/5000000, 174178517/5000000⟩⟩,
⟨806645, 1025447, 34001597/2500000, 138406393/10000000, ⟨366695172256520, 58755154425114, 335355519/10000000, 167677761/5000000, 158521999/5000000, 347279497/10000000⟩⟩,
⟨1025447, 1303599, 13840639/1000000, 35201599/2500000, ⟨325229395846808, 58755154425114, 334155517/10000000, 522118/15625, 158521999/5000000, 10818683/312500⟩⟩,
⟨1303599, 1657200, 140806393/10000000, 143206401/10000000, ⟨288452521307790, 58755154425114, 66591103/2000000, 166477759/5000000, 158521999/5000000, 10784753/312500⟩⟩,
⟨1657200, 2106714, 71603199/5000000, 145606401/10000000, ⟨255834441751299, 58755154425114, 66351103/2000000, 165877759/5000000, 158521999/5000000, 68804441/2000000⟩⟩,
⟨2106714, 2678158, 72803199/5000000, 46252/3125, ⟨226904811007593, 58755154425114, 82638879/2500000, 330555519/10000000, 158521999/5000000, 42866021/1250000⟩⟩,
⟨2678158, 3404606, 148006397/10000000, 150406399/10000000, ⟨201246516493417, 58755154425114, 82338879/2500000, 329355519/10000000, 158521999/5000000, 341829969/10000000⟩⟩,
⟨3404606, 4328103, 37601599/2500000, 47752/3125, ⟨178489637670311, 58755154425114, 65631103/2000000, 164077759/5000000, 158521999/5000000, 340727593/10000000⟩⟩,
⟨4328103, 5502097, 152806397/10000000, 48502/3125, ⟨158306111150427, 58755154425114, 65391103/2000000, 163477759/5000000, 158521999/5000000, 84905257/2500000⟩⟩,
⟨5502097, 6994537, 155206397/10000000, 157606401/10000000, ⟨140404916567143, 58755154425114, 65151103/2000000, 162877759/5000000, 158521999/5000000, 169255129/5000000⟩⟩,
⟨6994537, 8891799, 78803199/5000000, 160006401/10000000, ⟨124527991446483, 58755154425114, 64911103/2000000, 162277759/5000000, 158521999/5000000, 84348817/2500000⟩⟩,
⟨8891799, 11303692, 80003199/5000000, 162406401/10000000, ⟨110446420183875, 58755154425114, 64671103/2000000, 161677759/5000000, 158521999/5000000, 84069011/2500000⟩⟩,
⟨11303692, 14369809, 81203199/5000000, 164806401/10000000, ⟨97957186713750, 58755154425114, 64431103/2000000, 161077759/5000000, 158521999/5000000, 335152571/10000000⟩⟩,
⟨14369809, 18267608, 82403199/5000000, 167206401/10000000, ⟨86880229586831, 58755154425114, 64191103/2000000, 160477759/5000000, 158521999/5000000, 2609569/78125⟩⟩,
⟨18267608, 23222681, 83603199/5000000, 169606401/10000000, ⟨77055851413452, 58755154425114, 63951103/2000000, 159877759/5000000, 158521999/5000000, 166446407/5000000⟩⟩,
⟨23222681, 29521813, 84803199/5000000, 172006401/10000000, ⟨68342409953747, 58755154425114, 63711103/2000000, 159277759/5000000, 158521999/5000000, 331756501/10000000⟩⟩,
⟨29521813, 37529580, 86003199/5000000, 174406401/10000000, ⟨60614279833913, 58755154425114, 63471103/2000000, 158677759/5000000, 158521999/5000000, 165307939/5000000⟩⟩,
⟨37529580, 47709447, 87203199/5000000, 176806401/10000000, ⟨53760043365197, 53760043365197, 63231103/2000000, 158077759/5000000, 63231103/2000000, 65886303/2000000⟩⟩,
⟨47709447, 60650594, 88403199/5000000, 179206401/10000000, ⟨47680881124085, 47680881124085, 62991103/2000000, 157477759/5000000, 62991103/2000000, 65646303/2000000⟩⟩,
⟨60650594, 77102017, 89603199/5000000, 181606401/10000000, ⟨42289147659795, 42289147659795, 62751103/2000000, 156877759/5000000, 62751103/2000000, 65406303/2000000⟩⟩,
⟨77102017, 98015873, 90803199/5000000, 184006401/10000000, ⟨37507109425490, 37507109425490, 62511103/2000000, 156277759/5000000, 62511103/2000000, 65166303/2000000⟩⟩,
⟨98015873, 134980381, 92003199/5000000, 187206401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨134980381, 236306441, 93603199/5000000, 192806401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨236306441, 617160698, 96403199/5000000, 202406401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨617160698, 3311410273, 101203199/5000000, 219206401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3311410273, 74991454200, 109603199/5000000, 250406401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨74991454200, 58755154425113, 125203199/5000000, 317044001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨201429359/5000000,[]⟩,⟨198016001/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2753 bins0 (restrictWindow PackedActualS8Row224.row (224) (449/2)) (449/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨342566942842574272, 63063845513174, 403752433/10000000, 100938109/2500000, 158875843/5000000, 402766077/10000000⟩, ⟨415835372, 2802, 99228999/5000000, 198458001/10000000, 39690443/5000000, 132833471/10000000⟩, 0, 1/20, 6986449010526341910034098474854737271750493956333799188403172089/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2802, 3562, 39690443/5000000, 10222597/1250000, ⟨6803439956553862, 63063845513175, 182281023/5000000, 364562049/10000000, 158875843/5000000, 74502029/2000000⟩⟩,
⟨3562, 4529, 81780773/10000000, 42091283/5000000, ⟨6033569969993781, 63063845513175, 363361151/10000000, 181680577/5000000, 158875843/5000000, 371521213/10000000⟩⟩,
⟨4529, 5757, 84182563/10000000, 86581719/10000000, ⟨5351523034930389, 63063845513175, 181080787/5000000, 362161577/10000000, 158875843/5000000, 185264783/5000000⟩⟩,
⟨5757, 7319, 21645429/2500000, 88982291/10000000, ⟨4746239400658199, 63063845513175, 45120161/1250000, 360961291/10000000, 158875843/5000000, 369533517/10000000⟩⟩,
⟨7319, 9305, 5561393/625000, 91383073/10000000, ⟨4209372167107553, 63063845513175, 179880449/5000000, 359760901/10000000, 158875843/5000000, 73706711/2000000⟩⟩,
⟨9305, 11829, 9138307/1000000, 11722887/1250000, ⟨3733373994231710, 63063845513175, 179280443/5000000, 358560889/10000000, 158875843/5000000, 91882517/2500000⟩⟩,
⟨11829, 15037, 93783093/10000000, 96182693/10000000, ⟨3311272436421434, 63063845513175, 5583767/156250, 357361091/10000000, 158875843/5000000, 11453841/312500⟩⟩,
⟨15037, 19116, 9618269/1000000, 98582811/10000000, ⟨2936817794445374, 63063845513175, 356161029/10000000, 44520129/1250000, 158875843/5000000, 365511673/10000000⟩⟩,
⟨19116, 24302, 12322851/1250000, 100983141/10000000, ⟨2604680781288123, 63063845513175, 11092527/312500, 354960867/10000000, 158875843/5000000, 364496469/10000000⟩⟩,
⟨24302, 30894, 50491569/5000000, 51691587/5000000, ⟨2310140759490137, 63063845513175, 353760847/10000000, 7075217/200000, 158875843/5000000, 181738751/5000000⟩⟩,
⟨30894, 39274, 103383171/10000000, 52891591/5000000, ⟨2048910301346930, 63063845513175, 352560843/10000000, 176280423/5000000, 158875843/5000000, 181227323/5000000⟩⟩,
⟨39274, 49927, 105783179/10000000, 54091587/5000000, ⟨1817221131377758, 63063845513175, 351360847/10000000, 7027217/200000, 158875843/5000000, 361427883/10000000⟩⟩,
⟨49927, 59874, 108183171/10000000, 54999989/5000000, ⟨1659420218840753, 63063845513175, 70090489/2000000, 10951639/312500, 158875843/5000000, 36064801/1000000⟩⟩,
⟨59874, 74482, 4399999/400000, 112183129/10000000, ⟨1487818138125916, 63063845513175, 34936087/1000000, 349360873/10000000, 158875843/5000000, 359707897/10000000⟩⟩,
⟨74482, 94685, 56091563/5000000, 11458311/1000000, ⟨1319577561630254, 63063845513175, 348160879/10000000, 174080441/5000000, 158875843/5000000, 179335321/5000000⟩⟩,
⟨94685, 120369, 114583107/10000000, 4679327/400000, ⟨1170356543414811, 63063845513175, 346960847/10000000, 6939217/200000, 158875843/5000000, 357629391/10000000⟩⟩,
⟨120369, 153019, 29245793/2500000, 4775327/400000, ⟨1038013099206012, 63063845513175, 172880423/5000000, 345760849/10000000, 158875843/5000000, 356584193/10000000⟩⟩,
⟨153019, 194525, 29845793/2500000, 121783161/10000000, ⟨920635679018476, 63063845513175, 172280427/5000000, 344560857/10000000, 158875843/5000000, 355535017/10000000⟩⟩,
⟨194525, 247290, 60891579/5000000, 31045793/2500000, ⟨816530170838654, 63063845513175, 21460053/625000, 343360851/10000000, 158875843/5000000, 354481829/10000000⟩⟩,
⟨247290, 314368, 124183169/10000000, 126583197/10000000, ⟨724196376992768, 63063845513175, 85540209/2500000, 342160839/10000000, 158875843/5000000, 353424623/10000000⟩⟩,
⟨314368, 399640, 63291597/5000000, 32245799/2500000, ⟨642304609452606, 63063845513175, 85240209/2500000, 340960839/10000000, 158875843/5000000, 1761817/50000⟩⟩,
⟨399640, 508042, 128983193/10000000, 32845799/2500000, ⟨569673090571280, 63063845513175, 84940209/2500000, 339760839/10000000, 158875843/5000000, 175649069/5000000⟩⟩,
⟨508042, 645848, 131383193/10000000, 33445799/2500000, ⟨505254690952964, 63063845513175, 84640209/2500000, 338560839/10000000, 158875843/5000000, 175114411/5000000⟩⟩,
⟨645848, 821034, 133783193/10000000, 170229/12500, ⟨448120635078845, 63063845513175, 168680417/5000000, 337360837/10000000, 158875843/5000000, 87288859/2500000⟩⟩,
⟨821034, 1043738, 136183197/10000000, 17322899/1250000, ⟨397447496901174, 63063845513175, 168080419/5000000, 336160841/10000000, 158875843/5000000, 13923119/400000⟩⟩,
⟨1043738, 1326852, 138583189/10000000, 140983199/10000000, ⟨352504180753875, 63063845513175, 167480417/5000000, 334960837/10000000, 158875843/5000000, 86749103/2500000⟩⟩,
⟨1326852, 1686759, 35245799/2500000, 35845799/2500000, ⟨312643206200975, 63063845513175, 83440209/2500000, 333760839/10000000, 158875843/5000000, 69182149/2000000⟩⟩,
⟨1686759, 2144292, 143383193/10000000, 145783201/10000000, ⟨277289580801985, 63063845513175, 332560833/10000000, 83140209/2500000, 158875843/5000000, 6896419/200000⟩⟩,
⟨2144292, 2725929, 72891599/5000000, 185229/12500, ⟨245933813381027, 63063845513175, 165680417/5000000, 331360837/10000000, 158875843/5000000, 171863511/5000000⟩⟩,
⟨2725929, 3465335, 148183197/10000000, 188229/12500, ⟨218123722809720, 63063845513175, 165080417/5000000, 330160837/10000000, 158875843/5000000, 342628941/10000000⟩⟩,
⟨3465335, 4405304, 150583197/10000000, 191229/12500, ⟨193458391320588, 63063845513175, 164480417/5000000, 328960837/10000000, 158875843/5000000, 170763347/5000000⟩⟩,
⟨4405304, 5600239, 152983197/10000000, 194229/12500, ⟨171582200409704, 63063845513175, 163880417/5000000, 327760837/10000000, 158875843/5000000, 170210133/5000000⟩⟩,
⟨5600239, 7119300, 155383197/10000000, 157783201/10000000, ⟨152179750184288, 63063845513175, 163280417/5000000, 326560837/10000000, 158875843/5000000, 84827411/2500000⟩⟩,
⟨7119300, 9050404, 78891599/5000000, 160183201/10000000, ⟨134971331058791, 63063845513175, 162680417/5000000, 325360837/10000000, 158875843/5000000, 338194811/10000000⟩⟩,
⟨9050404, 11505318, 80091599/5000000, 162583201/10000000, ⟨119708833942218, 63063845513175, 162080417/5000000, 324160837/10000000, 158875843/5000000, 168537877/5000000⟩⟩,
⟨11505318, 14626126, 81291599/5000000, 164983201/10000000, ⟨106172210305047, 63063845513175, 161480417/5000000, 322960837/10000000, 158875843/5000000, 167976229/5000000⟩⟩,
⟨14626126, 18593451, 82491599/5000000, 167383201/10000000, ⟨94166301231779, 63063845513175, 321760833/10000000, 80440209/2500000, 158875843/5000000, 167412453/5000000⟩⟩,
⟨18593451, 23636909, 83691599/5000000, 169783201/10000000, ⟨83518016633208, 63063845513175, 320560833/10000000, 80140209/2500000, 158875843/5000000, 166846543/5000000⟩⟩,
⟨23636909, 30048400, 84891599/5000000, 172183201/10000000, ⟨74073836380762, 63063845513175, 159680417/5000000, 319360837/10000000, 158875843/5000000, 166278491/5000000⟩⟩,
⟨30048400, 38199004, 86091599/5000000, 174583201/10000000, ⟨65697598425129, 63063845513175, 318160833/10000000, 79540209/2500000, 158875843/5000000, 2589192/78125⟩⟩,
⟨38199004, 48560451, 87291599/5000000, 176983201/10000000, ⟨58268542913343, 58268542913343, 316960833/10000000, 79240209/2500000, 316960833/10000000, 330236833/10000000⟩⟩,
⟨48560451, 61732432, 88491599/5000000, 179383201/10000000, ⟨51679561558120, 51679561558120, 315760833/10000000, 78940209/2500000, 315760833/10000000, 329036833/10000000⟩⟩,
⟨61732432, 78477302, 89691599/5000000, 181783201/10000000, ⟨45835659226834, 45835659226834, 314560833/10000000, 78640209/2500000, 314560833/10000000, 327836833/10000000⟩⟩,
⟨78477302, 99764204, 90891599/5000000, 184183201/10000000, ⟨40652582794165, 40652582794165, 313360833/10000000, 78340209/2500000, 313360833/10000000, 326636833/10000000⟩⟩,
⟨99764204, 137388055, 92091599/5000000, 187383201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨137388055, 240521490, 93691599/5000000, 192983201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨240521490, 628169127, 96491599/5000000, 202583201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨628169127, 3370476614, 101291599/5000000, 219383201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3370476614, 76329092994, 109691599/5000000, 250583201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨76329092994, 63063845513174, 125291599/5000000, 317751689/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨100938109/2500000,[]⟩,⟨198458001/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2802 bins1 (restrictWindow PackedActualS8Row224.row (449/2) (225)) (225) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨374592574433498688, 67688505797027, 50580769/1250000, 80929231/2000000, 318459373/10000000, 403637491/10000000⟩, ⟨434627543, 2852, 99449999/5000000, 198900001/10000000, 19889439/2500000, 133140033/10000000⟩, 0, 1/20, 58429082869680429045690952006487010677172553247975457672250615189/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2852, 3626, 19889439/2500000, 16391771/2000000, ⟨7373527870351213, 67688505797028, 14614669/400000, 45670841/1250000, 318459373/10000000, 46663601/1250000⟩⟩,
⟨3626, 4610, 20489713/2500000, 84359833/10000000, ⟨6539412954708297, 67688505797028, 91041559/2500000, 364166239/10000000, 318459373/10000000, 372320083/10000000⟩⟩,
⟨4610, 5860, 8435983/1000000, 1735181/200000, ⟨5800165930633305, 67688505797028, 90741657/2500000, 362966631/10000000, 318459373/10000000, 92832073/2500000⟩⟩,
⟨5860, 7450, 86759047/10000000, 17831939/2000000, ⟨5144119982814695, 67688505797028, 180883153/5000000, 361766309/10000000, 318459373/10000000, 46291513/1250000⟩⟩,
⟨7450, 9471, 22289923/2500000, 91559899/10000000, ⟨4562378454962352, 67688505797028, 360566203/10000000, 180283103/5000000, 318459373/10000000, 184666139/5000000⟩⟩,
⟨9471, 12040, 11444987/1250000, 93959899/10000000, ⟨4046466809826713, 67688505797028, 89841551/2500000, 359366207/10000000, 318459373/10000000, 36832871/1000000⟩⟩,
⟨12040, 15305, 11744987/1250000, 1927187/200000, ⟨3588992568277359, 67688505797028, 179083239/5000000, 358166481/10000000, 318459373/10000000, 45915191/1250000⟩⟩,
⟨15305, 19457, 96359347/10000000, 98759623/10000000, ⟨3183107358425733, 67688505797028, 356966341/10000000, 44620793/1250000, 318459373/10000000, 91577537/2500000⟩⟩,
⟨19457, 24735, 4937981/500000, 101159747/10000000, ⟨2823145546498805, 67688505797028, 8894157/250000, 355766283/10000000, 318459373/10000000, 365294963/10000000⟩⟩,
⟨24735, 31445, 1580621/156250, 51779977/5000000, ⟨2503879511500452, 67688505797028, 11080193/312500, 354566179/10000000, 318459373/10000000, 364275863/10000000⟩⟩,
⟨31445, 39974, 103559951/10000000, 105959847/10000000, ⟨2220753841042824, 67688505797028, 35336623/1000000, 353366233/10000000, 318459373/10000000, 72650601/2000000⟩⟩,
⟨39974, 50817, 26489961/2500000, 13544983/1250000, ⟨1969630290875317, 67688505797028, 352166221/10000000, 22010389/625000, 318459373/10000000, 362226189/10000000⟩⟩,
⟨50817, 59874, 108359861/10000000, 54999989/5000000, ⟨1814554804046621, 67688505797028, 87836541/2500000, 351346167/10000000, 318459373/10000000, 90380559/2500000⟩⟩,
⟨59874, 75811, 4399999/400000, 28089997/2500000, ⟨1612586847643107, 67688505797028, 350166159/10000000, 175083081/5000000, 318459373/10000000, 360506077/10000000⟩⟩,
⟨75811, 96374, 22471997/2000000, 114759919/10000000, ⟨1430241197773156, 67688505797028, 348966193/10000000, 87241549/2500000, 318459373/10000000, 44933603/1250000⟩⟩,
⟨96374, 122516, 28689979/2500000, 117159971/10000000, ⟨1268506863567592, 67688505797028, 43470771/1250000, 347766171/10000000, 318459373/10000000, 22401723/625000⟩⟩,
⟨122516, 155748, 3661249/312500, 119559947/10000000, ⟨1125065964918704, 67688505797028, 346566179/10000000, 173283091/5000000, 318459373/10000000, 357382379/10000000⟩⟩,
⟨155748, 197995, 14944993/1250000, 30489993/2500000, ⟨997842768917004, 67688505797028, 345366167/10000000, 34536617/1000000, 318459373/10000000, 44541649/1250000⟩⟩,
⟨197995, 251701, 121959969/10000000, 124359973/10000000, ⟨885007101342084, 67688505797028, 172083083/5000000, 344166169/10000000, 318459373/10000000, 44410003/1250000⟩⟩,
⟨251701, 319975, 12435997/1000000, 126759983/10000000, ⟨784930495249283, 67688505797028, 342966161/10000000, 85741541/2500000, 318459373/10000000, 2767366/78125⟩⟩,
⟨319975, 406768, 6337999/500000, 8072499/625000, ⟨696170852177431, 67688505797028, 341766161/10000000, 85441541/2500000, 318459373/10000000, 353161659/10000000⟩⟩,
⟨406768, 517104, 129159981/10000000, 65779997/5000000, ⟨617447842433308, 67688505797028, 85141539/2500000, 340566159/10000000, 318459373/10000000, 70419287/2000000⟩⟩,
⟨517104, 657368, 131559991/10000000, 66979997/5000000, ⟨547627118653115, 67688505797028, 84841539/2500000, 339366159/10000000, 318459373/10000000, 351027171/10000000⟩⟩,
⟨657368, 835679, 133959991/10000000, 3409/250, ⟨485701541259410, 67688505797028, 338166153/10000000, 84541539/2500000, 318459373/10000000, 174976923/5000000⟩⟩,
⟨835679, 1062356, 136359997/10000000, 69379999/5000000, ⟨430778667426987, 67688505797028, 168483077/5000000, 336966157/10000000, 318459373/10000000, 87219113/2500000⟩⟩,
⟨1062356, 1350519, 27751999/2000000, 141159997/10000000, ⟨382066426805883, 67688505797028, 67153231/2000000, 167883079/5000000, 318459373/10000000, 347794973/10000000⟩⟩,
⟨1350519, 1716846, 70579997/5000000, 35889999/2500000, ⟨338862535069675, 67688505797028, 66913231/2000000, 167283079/5000000, 318459373/10000000, 346709393/10000000⟩⟩,
⟨1716846, 2182540, 143559993/10000000, 3649/250, ⟨300544040028940, 67688505797028, 333366153/10000000, 83341539/2500000, 318459373/10000000, 172809849/5000000⟩⟩,
⟨2182540, 2774552, 145959997/10000000, 3709/250, ⟨266558657025625, 67688505797028, 332166153/10000000, 83041539/2500000, 318459373/10000000, 86131469/2500000⟩⟩,
⟨2774552, 3527147, 148359997/10000000, 3769/250, ⟨236416316227652, 67688505797028, 330966153/10000000, 82741539/2500000, 318459373/10000000, 343427913/10000000⟩⟩,
⟨3527147, 4483883, 150759997/10000000, 153160001/10000000, ⟨209682453709807, 67688505797028, 41220769/1250000, 65953231/2000000, 318459373/10000000, 10697681/312500⟩⟩,
⟨4483883, 5700132, 76579999/5000000, 3889/250, ⟨185971660820511, 67688505797028, 328566153/10000000, 82141539/2500000, 318459373/10000000, 341219503/10000000⟩⟩,
⟨5700132, 7246288, 155559997/10000000, 3949/250, ⟨164942066196271, 67688505797028, 327366153/10000000, 81841539/2500000, 318459373/10000000, 340109027/10000000⟩⟩,
⟨7246288, 9211838, 157959997/10000000, 160360001/10000000, ⟨146290485119731, 67688505797028, 40770769/1250000, 65233231/2000000, 318459373/10000000, 6779887/200000⟩⟩,
⟨9211838, 11710541, 80179999/5000000, 162760001/10000000, ⟨129748022226317, 67688505797028, 40620769/1250000, 64993231/2000000, 318459373/10000000, 16893773/500000⟩⟩,
⟨11710541, 14887016, 81379999/5000000, 165160001/10000000, ⟨115076169815412, 67688505797028, 40470769/1250000, 64753231/2000000, 318459373/10000000, 16837617/500000⟩⟩,
⟨14887016, 18925106, 82579999/5000000, 167560001/10000000, ⟨102063407977101, 67688505797028, 40320769/1250000, 64513231/2000000, 318459373/10000000, 20976561/625000⟩⟩,
⟨18925106, 24058525, 83779999/5000000, 169960001/10000000, ⟨90522122229607, 67688505797028, 40170769/1250000, 64273231/2000000, 318459373/10000000, 334493353/10000000⟩⟩,
⟨24058525, 30584380, 84979999/5000000, 172360001/10000000, ⟨80285919477240, 67688505797028, 40020769/1250000, 64033231/2000000, 318459373/10000000, 66671491/2000000⟩⟩,
⟨30584380, 38880367, 86179999/5000000, 174760001/10000000, ⟨71207222845674, 67688505797028, 39870769/1250000, 63793231/2000000, 318459373/10000000, 332217267/10000000⟩⟩,
⟨38880367, 49426634, 87379999/5000000, 177160001/10000000, ⟨63155140872526, 63155140872526, 39720769/1250000, 63553231/2000000, 39720769/1250000, 41380269/1250000⟩⟩,
⟨49426634, 62833567, 88579999/5000000, 179560001/10000000, ⟨56013584889919, 56013584889919, 39570769/1250000, 63313231/2000000, 39570769/1250000, 41230269/1250000⟩⟩,
⟨62833567, 79877119, 89779999/5000000, 181960001/10000000, ⟨49679593067057, 49679593067057, 39420769/1250000, 63073231/2000000, 39420769/1250000, 41080269/1250000⟩⟩,
⟨79877119, 101543719, 90979999/5000000, 184360001/10000000, ⟨44061846521914, 44061846521914, 39270769/1250000, 62833231/2000000, 39270769/1250000, 40930269/1250000⟩⟩,
⟨101543719, 139838675, 92179999/5000000, 187560001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨139838675, 244811724, 93779999/5000000, 193160001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨244811724, 639373916, 96579999/5000000, 202760001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨639373916, 3430596535, 101379999/5000000, 219560001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3430596535, 84161213096, 109779999/5000000, 251560001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨84161213096, 67688505797027, 125779999/5000000, 19903711/625000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨80929231/2000000,[]⟩,⟨198900001/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2852 bins2 (restrictWindow PackedActualS8Row224.row (225) (451/2)) (451/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨409612193331803072, 72652306242203, 405539871/10000000, 202769937/5000000, 319167061/10000000, 80901781/2000000⟩, ⟨454268958, 2903, 99670999/5000000, 199342001/10000000, 39867499/5000000, 133447233/10000000⟩, 0, 1/20, 48865421043626626222802301470409018346592701848153112359251943681/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2903, 3691, 39867499/5000000, 82136529/10000000, ⟨7991548059563005, 72652306242204, 366171607/10000000, 36617161/1000000, 319167061/10000000, 93526909/2500000⟩⟩,
⟨3691, 4692, 41068263/5000000, 5283509/625000, ⟨7088003713893944, 72652306242204, 1824859/50000, 364971803/10000000, 319167061/10000000, 93279837/2500000⟩⟩,
⟨4692, 5965, 84536141/10000000, 17387329/2000000, ⟨6286337796822899, 72652306242204, 363771549/10000000, 11367861/312500, 319167061/10000000, 93031727/2500000⟩⟩,
⟨5965, 7583, 43468321/5000000, 89336643/10000000, ⟨5575481898526404, 72652306242204, 7251431/200000, 362571553/10000000, 319167061/10000000, 185565439/5000000⟩⟩,
⟨7583, 9640, 279177/31250, 18347353/2000000, ⟨4944978653873540, 72652306242204, 361371489/10000000, 90342873/2500000, 319167061/10000000, 370130987/10000000⟩⟩,
⟨9640, 12254, 45868381/5000000, 47068039/5000000, ⟨4385953269699946, 72652306242204, 45021479/1250000, 72034367/2000000, 319167061/10000000, 92281903/2500000⟩⟩,
⟨12254, 15579, 3765443/400000, 96536793/10000000, ⟨3889852642869117, 72652306242204, 14358859/400000, 179485739/5000000, 319167061/10000000, 46014977/1250000⟩⟩,
⟨15579, 19804, 9653679/1000000, 49468197/5000000, ⟨3450058660416178, 72652306242204, 14310867/400000, 178885839/5000000, 319167061/10000000, 367108643/10000000⟩⟩,
⟨19804, 25176, 98936391/10000000, 50668233/5000000, ⟨3059916484015478, 72652306242204, 356571639/10000000, 178285821/5000000, 319167061/10000000, 91523353/2500000⟩⟩,
⟨25176, 32006, 101336463/10000000, 25934197/2500000, ⟨2713858736293380, 72652306242204, 177685739/5000000, 355371481/10000000, 319167061/10000000, 91268551/2500000⟩⟩,
⟨32006, 40687, 20747357/2000000, 106136641/10000000, ⟨2406994532055985, 72652306242204, 354171551/10000000, 177085777/5000000, 319167061/10000000, 364051311/10000000⟩⟩,
⟨40687, 51724, 53068319/5000000, 108536773/10000000, ⟨2134798488504568, 72652306242204, 70594297/2000000, 11030359/312500, 319167061/10000000, 90756101/2500000⟩⟩,
⟨51724, 60698, 10853677/1000000, 55068331/5000000, ⟨1970678359441090, 72652306242204, 352171541/10000000, 44021443/1250000, 319167061/10000000, 181168857/5000000⟩⟩,
⟨60698, 77163, 110136659/10000000, 22507351/2000000, ⟨1747826767221744, 72652306242204, 175485747/5000000, 350971497/10000000, 319167061/10000000, 361304301/10000000⟩⟩,
⟨77163, 98093, 7033547/625000, 57468357/5000000, ⟨1550186425995497, 72652306242204, 174885757/5000000, 349771517/10000000, 319167061/10000000, 45033377/1250000⟩⟩,
⟨98093, 124701, 114936711/10000000, 117336743/10000000, ⟨1374890053344513, 72652306242204, 697143/20000, 348571503/10000000, 319167061/10000000, 359225759/10000000⟩⟩,
⟨124701, 158526, 5866837/500000, 5986837/500000, ⟨1219418241526575, 72652306242204, 347371501/10000000, 21710719/625000, 319167061/10000000, 179090279/5000000⟩⟩,
⟨158526, 201527, 119736737/10000000, 30534197/2500000, ⟨1081524390839257, 72652306242204, 173085739/5000000, 346171481/10000000, 319167061/10000000, 357131369/10000000⟩⟩,
⟨201527, 256191, 24427357/2000000, 124536787/10000000, ⟨959226136557427, 72652306242204, 172485739/5000000, 344971481/10000000, 319167061/10000000, 356078217/10000000⟩⟩,
⟨256191, 325683, 7783549/625000, 126936799/10000000, ⟨850756729837267, 72652306242204, 21485717/625000, 13750859/400000, 319167061/10000000, 71004213/2000000⟩⟩,
⟨325683, 414024, 31734199/2500000, 64668397/5000000, ⟨754553746354043, 72652306242204, 13702859/400000, 171285739/5000000, 319167061/10000000, 44244989/1250000⟩⟩,
⟨414024, 526328, 129336791/10000000, 164671/12500, ⟨669228920950562, 72652306242204, 21335717/625000, 13654859/400000, 319167061/10000000, 88223683/2500000⟩⟩,
⟨526328, 669094, 131736797/10000000, 167671/12500, ⟨593552816941884, 72652306242204, 21260717/625000, 13606859/400000, 319167061/10000000, 351825519/10000000⟩⟩,
⟨669094, 850585, 134136797/10000000, 68268399/5000000, ⟨526434179004489, 72652306242204, 338971473/10000000, 84742869/2500000, 319167061/10000000, 175376129/5000000⟩⟩,
⟨850585, 1081305, 27307359/2000000, 69468397/5000000, ⟨466905330940801, 72652306242204, 13510859/400000, 168885739/5000000, 319167061/10000000, 69934987/2000000⟩⟩,
⟨1081305, 1374609, 138936791/10000000, 176671/12500, ⟨414107738808498, 72652306242204, 336571471/10000000, 168285737/5000000, 319167061/10000000, 348593531/10000000⟩⟩,
⟨1374609, 1747470, 141336797/10000000, 143736797/10000000, ⟨367280671542472, 72652306242204, 335371473/10000000, 83842869/2500000, 319167061/10000000, 347508041/10000000⟩⟩,
⟨1747470, 2221470, 71868397/5000000, 73068399/5000000, ⟨325748715471497, 72652306242204, 20885717/625000, 13366859/400000, 319167061/10000000, 69283689/2000000⟩⟩,
⟨2221470, 2824042, 29227359/2000000, 148536799/10000000, ⟨288913185311353, 72652306242204, 20810717/625000, 13318859/400000, 319167061/10000000, 345324731/10000000⟩⟩,
⟨2824042, 3590061, 37134199/2500000, 150936799/10000000, ⟨256243008238875, 72652306242204, 20735717/625000, 13270859/400000, 319167061/10000000, 68845377/2000000⟩⟩,
⟨3590061, 4563863, 37734199/2500000, 153336801/10000000, ⟨227267135771108, 72652306242204, 330571471/10000000, 165285737/5000000, 319167061/10000000, 343124891/10000000⟩⟩,
⟨4563863, 5801807, 76668399/5000000, 155736801/10000000, ⟨201567866630936, 72652306242204, 329371471/10000000, 164685737/5000000, 319167061/10000000, 342018737/10000000⟩⟩,
⟨5801807, 7375542, 77868399/5000000, 158136801/10000000, ⟨178774662955565, 72652306242204, 328171471/10000000, 164085737/5000000, 319167061/10000000, 340908407/10000000⟩⟩,
⟨7375542, 9376151, 79068399/5000000, 200671/12500, ⟨158558906375809, 72652306242204, 326971471/10000000, 163485737/5000000, 319167061/10000000, 10618559/312500⟩⟩,
⟨9376151, 11919425, 160536797/10000000, 162936801/10000000, ⟨140629128542085, 72652306242204, 325771471/10000000, 162885737/5000000, 319167061/10000000, 338675163/10000000⟩⟩,
⟨11919425, 15152559, 81468399/5000000, 165336801/10000000, ⟨124726847704821, 72652306242204, 324571471/10000000, 162285737/5000000, 319167061/10000000, 337552219/10000000⟩⟩,
⟨15152559, 19262678, 82668399/5000000, 167736801/10000000, ⟨110622789530184, 72652306242204, 323371471/10000000, 161685737/5000000, 319167061/10000000, 336425041/10000000⟩⟩,
⟨19262678, 24487663, 83868399/5000000, 170136801/10000000, ⟨98113612881946, 72652306242204, 322171471/10000000, 161085737/5000000, 319167061/10000000, 167646807/5000000⟩⟩,
⟨24487663, 31129920, 85068399/5000000, 172536801/10000000, ⟨87018969478284, 72652306242204, 320971471/10000000, 160485737/5000000, 319167061/10000000, 167078961/5000000⟩⟩,
⟨31129920, 39573885, 86268399/5000000, 174936801/10000000, ⟨77178901778109, 72652306242204, 319771471/10000000, 159885737/5000000, 319167061/10000000, 6660359/200000⟩⟩,
⟨39573885, 50308268, 87468399/5000000, 177336801/10000000, ⟨68451545053482, 68451545053482, 318571471/10000000, 159285737/5000000, 318571471/10000000, 331847471/10000000⟩⟩,
⟨50308268, 63954343, 88668399/5000000, 179736801/10000000, ⟨60711074208659, 60711074208659, 317371471/10000000, 158685737/5000000, 317371471/10000000, 330647471/10000000⟩⟩,
⟨63954343, 81301904, 89868399/5000000, 182136801/10000000, ⟨53845892516317, 53845892516317, 316171471/10000000, 158085737/5000000, 316171471/10000000, 329447471/10000000⟩⟩,
⟨81301904, 103354977, 91068399/5000000, 184536801/10000000, ⟨47757022362643, 47757022362643, 314971471/10000000, 157485737/5000000, 314971471/10000000, 328247471/10000000⟩⟩,
⟨103354977, 142333008, 92268399/5000000, 187736801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨142333008, 249178483, 93868399/5000000, 193336801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨249178483, 650778567, 96668399/5000000, 202936801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨650778567, 3491788827, 101468399/5000000, 219736801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3491788827, 85662414863, 109868399/5000000, 251736801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨85662414863, 72652306242203, 125868399/5000000, 39895883/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨202769937/5000000,[]⟩,⟨199342001/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2903 bins3 (restrictWindow PackedActualS8Row224.row (451/2) (226)) (226) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2753 bins0) (.leaf rules1 v1 2802 bins1)) (.split (.leaf rules2 v2 2852 bins2) (.leaf rules3 v3 2903 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job7 entry :=
  priceJob pe _ _ _ 226 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 33).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row224.row 224 226) 226 entry=true
    exact (windowNode PackedActualS8Row224.row (224) (225) (226) entry (.split (.leaf rules0 v0 2753 bins0) (.leaf rules1 v1 2802 bins1)) (.split (.leaf rules2 v2 2852 bins2) (.leaf rules3 v3 2903 bins3)) (by decide +kernel) (windowNode PackedActualS8Row224.row (224) (449/2) (225) entry (.leaf rules0 v0 2753 bins0) (.leaf rules1 v1 2802 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row224.row (225) (451/2) (226) entry (.leaf rules2 v2 2852 bins2) (.leaf rules3 v3 2903 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon224J7K18End23MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon224J7K24End29MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨877/3200, 883/3200, 396043488297/200000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨280870923593296416, 73096382905263, 80353343/2000000, 200883359/5000000, 159613999/5000000, 50222383/1250000⟩, ⟨397855725, 2753, 99007999/5000000, 198016001/10000000, 4950279/625000, 33131923/2500000⟩, 0, 1/20, 25982075569447088712250642333086473860890381524716812227698472943/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2753, 3791, 4950279/625000, 82403853/10000000, ⟨5407044602529800, 73096382905264, 362264789/10000000, 45283099/1250000, 159613999/5000000, 370886701/10000000⟩⟩,
⟨3791, 5222, 1648077/200000, 85606359/10000000, ⟨4607002103442611, 73096382905264, 22541471/625000, 360663539/10000000, 159613999/5000000, 14782003/400000⟩⟩,
⟨5222, 7191, 21401589/2500000, 88805857/10000000, ⟨3925926819072497, 73096382905264, 359063787/10000000, 35906379/1000000, 159613999/5000000, 184103949/5000000⟩⟩,
⟨7191, 9142, 44402927/5000000, 45603173/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9142, 11621, 91206343/10000000, 23401423/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨11621, 14774, 93605689/10000000, 96006243/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨14774, 18781, 600039/62500, 98406011/10000000, ⟨2429279514791081, 73096382905264, 35426371/1000000, 354263713/10000000, 159613999/5000000, 22758721/625000⟩⟩,
⟨18781, 23876, 12300751/1250000, 25201573/2500000, ⟨2154547430634198, 73096382905264, 353063569/10000000, 88265893/2500000, 159613999/5000000, 72622527/2000000⟩⟩,
⟨23876, 30352, 100806289/10000000, 51603089/5000000, ⟨1910922999360043, 73096382905264, 175931813/5000000, 351863629/10000000, 159613999/5000000, 90520499/2500000⟩⟩,
⟨30352, 38585, 4128247/400000, 10560619/1000000, ⟨1694835655479905, 73096382905264, 17533181/500000, 350663623/10000000, 159613999/5000000, 180523691/5000000⟩⟩,
⟨38585, 49052, 105606187/10000000, 27001591/2500000, ⟨1503171332145609, 73096382905264, 349463533/10000000, 21841471/625000, 159613999/5000000, 72001753/2000000⟩⟩,
⟨49052, 59874, 108006361/10000000, 54999989/5000000, ⟨1360560028436183, 73096382905264, 174233363/5000000, 348466729/10000000, 159613999/5000000, 359143077/10000000⟩⟩,
⟨59874, 73177, 4399999/400000, 56003183/5000000, ⟨1230692471215318, 73096382905264, 86865883/2500000, 69492707/2000000, 159613999/5000000, 71653817/2000000⟩⟩,
⟨73177, 89997, 112006363/10000000, 57037659/5000000, ⟨1109744056988167, 73096382905264, 346429057/10000000, 17321453/500000, 159613999/5000000, 357364937/10000000⟩⟩,
⟨89997, 109167, 22815063/2000000, 58003171/5000000, ⟨1007606954733469, 73096382905264, 43182943/1250000, 345463547/10000000, 159613999/5000000, 178259197/5000000⟩⟩,
⟨109167, 138779, 116006339/10000000, 59203191/5000000, ⟨893665448763970, 73096382905264, 13770541/400000, 43032941/1250000, 159613999/5000000, 355462641/10000000⟩⟩,
⟨138779, 176423, 118406379/10000000, 120806399/10000000, ⟨792609444371057, 73096382905264, 85765879/2500000, 343063519/10000000, 159613999/5000000, 177201447/5000000⟩⟩,
⟨176423, 224277, 30201599/2500000, 123206373/10000000, ⟨702982437398462, 73096382905264, 341863529/10000000, 85465883/2500000, 159613999/5000000, 7066783/200000⟩⟩,
⟨224277, 285112, 12320637/1000000, 1004851/80000, ⟨623489430995075, 73096382905264, 42582941/1250000, 340663531/10000000, 159613999/5000000, 88067841/2500000⟩⟩,
⟨285112, 362449, 31401593/2500000, 16000799/1250000, ⟨552985051371324, 73096382905264, 339463519/10000000, 169731761/5000000, 159613999/5000000, 175599763/5000000⟩⟩,
⟨362449, 460763, 128006389/10000000, 16300799/1250000, ⟨490453734364185, 73096382905264, 338263519/10000000, 169131761/5000000, 159613999/5000000, 8753091/250000⟩⟩,
⟨460763, 585745, 130406389/10000000, 41502/3125, ⟨434993281441060, 73096382905264, 84265879/2500000, 337063519/10000000, 159613999/5000000, 349043681/10000000⟩⟩,
⟨585745, 744627, 132806397/10000000, 135206389/10000000, ⟨385804647084478, 73096382905264, 335863521/10000000, 83965881/2500000, 159613999/5000000, 86989911/2500000⟩⟩,
⟨744627, 946607, 67603193/5000000, 68803197/5000000, ⟨342177925056622, 73096382905264, 167331759/5000000, 334663521/10000000, 159613999/5000000, 346871501/10000000⟩⟩,
⟨946607, 1203374, 137606391/10000000, 43752/3125, ⟨303484512061572, 73096382905264, 66692703/2000000, 166731759/5000000, 159613999/5000000, 172889623/5000000⟩⟩,
⟨1203374, 1529788, 140006397/10000000, 142406399/10000000, ⟨269166631371851, 73096382905264, 83065879/2500000, 332263519/10000000, 159613999/5000000, 344682867/10000000⟩⟩,
⟨1529788, 1944742, 35601599/2500000, 45252/3125, ⟨238729367536218, 73096382905264, 66212703/2000000, 165531759/5000000, 159613999/5000000, 171791173/5000000⟩⟩,
⟨1944742, 2472251, 144806397/10000000, 73603199/5000000, ⟨211733981252063, 73096382905264, 82465879/2500000, 329863519/10000000, 159613999/5000000, 42809709/1250000⟩⟩,
⟨2472251, 3142848, 29441279/2000000, 149606401/10000000, ⟨187791164740010, 73096382905264, 65732703/2000000, 164331759/5000000, 159613999/5000000, 170684413/5000000⟩⟩,
⟨3142848, 3995343, 74803199/5000000, 152006401/10000000, ⟨166555818707712, 73096382905264, 65492703/2000000, 163731759/5000000, 159613999/5000000, 340255797/10000000⟩⟩,
⟨3995343, 5079076, 76003199/5000000, 154406401/10000000, ⟨147721765195541, 73096382905264, 65252703/2000000, 163131759/5000000, 159613999/5000000, 33913857/1000000⟩⟩,
⟨5079076, 6456771, 77203199/5000000, 156806401/10000000, ⟨131017453001239, 73096382905264, 65012703/2000000, 162531759/5000000, 159613999/5000000, 338017129/10000000⟩⟩,
⟨6456771, 8208165, 78403199/5000000, 159206401/10000000, ⟨116202054138772, 73096382905264, 64772703/2000000, 161931759/5000000, 159613999/5000000, 336891459/10000000⟩⟩,
⟨8208165, 10434623, 79603199/5000000, 161606401/10000000, ⟨103061975527349, 73096382905264, 64532703/2000000, 161331759/5000000, 159613999/5000000, 335761547/10000000⟩⟩,
⟨10434623, 13265006, 80803199/5000000, 164006401/10000000, ⟨91407771043592, 73096382905264, 64292703/2000000, 160731759/5000000, 159613999/5000000, 20914211/625000⟩⟩,
⟨13265006, 16863127, 82003199/5000000, 166406401/10000000, ⟨81071421671254, 73096382905264, 64052703/2000000, 160131759/5000000, 159613999/5000000, 83372233/2500000⟩⟩,
⟨16863127, 21437236, 83203199/5000000, 168806401/10000000, ⟨71903900496788, 71903900496788, 63812703/2000000, 159531759/5000000, 63812703/2000000, 66467903/2000000⟩⟩,
⟨21437236, 27252068, 84403199/5000000, 171206401/10000000, ⟨63773038889061, 63773038889061, 63572703/2000000, 158931759/5000000, 63572703/2000000, 66227903/2000000⟩⟩,
⟨27252068, 31980599, 85603199/5000000, 172806401/10000000, ⟨58869933787471, 58869933787471, 63412703/2000000, 158531759/5000000, 63412703/2000000, 66067903/2000000⟩⟩,
⟨31980599, 40655309, 86403199/5000000, 175206401/10000000, ⟨52212947580481, 52212947580481, 63172703/2000000, 157931759/5000000, 63172703/2000000, 65827903/2000000⟩⟩,
⟨40655309, 51683027, 87603199/5000000, 177606401/10000000, ⟨46308730280363, 46308730280363, 62932703/2000000, 157331759/5000000, 62932703/2000000, 65587903/2000000⟩⟩,
⟨51683027, 65702004, 88803199/5000000, 180006401/10000000, ⟨41072159334020, 41072159334020, 62692703/2000000, 156731759/5000000, 62692703/2000000, 65347903/2000000⟩⟩,
⟨65702004, 83523617, 90003199/5000000, 182406401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨83523617, 115022693, 91203199/5000000, 185606401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨115022693, 201367066, 92803199/5000000, 191206401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨201367066, 525909656, 95603199/5000000, 200806401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨525909656, 3056816952, 100403199/5000000, 218406401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3056816952, 74991454200, 109203199/5000000, 250406401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨74991454200, 73096382905263, 125203199/5000000, 319228001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨200883359/5000000,[]⟩,⟨198016001/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2753 bins0 (restrictWindow PackedActualS8Row224.row (224) (449/2)) (449/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨320384982231386176, 78495016136929, 100770749/2500000, 403082999/10000000, 319940561/10000000, 100740313/2500000⟩, ⟨415835372, 2802, 99228999/5000000, 198458001/10000000, 39690443/5000000, 132833471/10000000⟩, 0, 1/20, 86959718894170004580891317632770468788358797243805824899729091983/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2802, 3562, 39690443/5000000, 10222597/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3562, 4529, 81780773/10000000, 42091283/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4529, 6002, 84182563/10000000, 43499241/5000000, ⟨4697823560159376, 78495016136930, 90214689/2500000, 360858759/10000000, 319940561/10000000, 369838491/10000000⟩⟩,
⟨6002, 7929, 86998479/10000000, 11222853/1250000, ⟨4087290334199640, 78495016136930, 71893317/2000000, 89866647/2500000, 319940561/10000000, 184334237/5000000⟩⟩,
⟨7929, 10080, 89782821/10000000, 92183087/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨10080, 12814, 23045771/2500000, 47291469/5000000, ⟨3215158128421542, 78495016136930, 11158329/312500, 357066531/10000000, 319940561/10000000, 183319627/5000000⟩⟩,
⟨12814, 16290, 18916587/2000000, 96983069/10000000, ⟨2851570774384197, 78495016136930, 177933231/5000000, 71173293/2000000, 319940561/10000000, 365618819/10000000⟩⟩,
⟨16290, 20708, 48491533/5000000, 19876551/2000000, ⟨2529156007339578, 78495016136930, 354666619/10000000, 177333311/5000000, 319940561/10000000, 364594697/10000000⟩⟩,
⟨20708, 26326, 3105711/312500, 162853/16000, ⟨2243118714203143, 78495016136930, 176733217/5000000, 353466437/10000000, 319940561/10000000, 36356639/1000000⟩⟩,
⟨26326, 33467, 50891561/5000000, 104183153/10000000, ⟨1989465009843173, 78495016136930, 17613321/500000, 352266423/10000000, 319940561/10000000, 362534327/10000000⟩⟩,
⟨33467, 42545, 2083663/200000, 53291589/5000000, ⟨1764495004502094, 78495016136930, 43883301/1250000, 351066411/10000000, 319940561/10000000, 361498349/10000000⟩⟩,
⟨42545, 54085, 4263327/400000, 108983123/10000000, ⟨1564970949384735, 78495016136930, 69973287/2000000, 174933219/5000000, 319940561/10000000, 360458477/10000000⟩⟩,
⟨54085, 68756, 1362289/125000, 55691597/5000000, ⟨1387999774935714, 78495016136930, 348666399/10000000, 174333201/5000000, 319940561/10000000, 359414607/10000000⟩⟩,
⟨68756, 87406, 111383191/10000000, 56891597/5000000, ⟨1231045412882851, 78495016136930, 434333/12500, 347466403/10000000, 319940561/10000000, 71673363/2000000⟩⟩,
⟨87406, 111114, 113783191/10000000, 116183121/10000000, ⟨1091843281609169, 78495016136930, 86566609/2500000, 346266439/10000000, 319940561/10000000, 178657543/5000000⟩⟩,
⟨111114, 141254, 58091559/5000000, 118583151/10000000, ⟨968376673927438, 78495016136930, 345066421/10000000, 43133303/1250000, 319940561/10000000, 89064833/2500000⟩⟩,
⟨141254, 179569, 29645787/2500000, 2419663/200000, ⟨858873128263231, 78495016136930, 171933211/5000000, 13754657/400000, 319940561/10000000, 355199597/10000000⟩⟩,
⟨179569, 228278, 120983147/10000000, 30845799/2500000, ⟨761750359206342, 78495016136930, 342666399/10000000, 171333201/5000000, 319940561/10000000, 177067917/5000000⟩⟩,
⟨228278, 290198, 123383193/10000000, 125783189/10000000, ⟨675612209825254, 78495016136930, 170733201/5000000, 68293281/2000000, 319940561/10000000, 44133509/1250000⟩⟩,
⟨290198, 368914, 62891593/5000000, 12818319/1000000, ⟨599214244455546, 78495016136930, 170133201/5000000, 68053281/2000000, 319940561/10000000, 175998137/5000000⟩⟩,
⟨368914, 468982, 128183187/10000000, 65291599/5000000, ⟨531455137860552, 78495016136930, 169533199/5000000, 339066401/10000000, 319940561/10000000, 43865053/1250000⟩⟩,
⟨468982, 596193, 26116639/2000000, 132983199/10000000, ⟨471358410718683, 78495016136930, 337866397/10000000, 422333/12500, 319940561/10000000, 87460129/2500000⟩⟩,
⟨596193, 757910, 33245799/2500000, 135383201/10000000, ⟨418057364647580, 78495016136930, 84166599/2500000, 336666399/10000000, 319940561/10000000, 348756531/10000000⟩⟩,
⟨757910, 963492, 67691599/5000000, 34445799/2500000, ⟨370783705766653, 78495016136930, 335466399/10000000, 167733201/5000000, 319940561/10000000, 173834231/5000000⟩⟩,
⟨963492, 1224839, 137783193/10000000, 140183201/10000000, ⟨328855563865912, 78495016136930, 83566599/2500000, 334266399/10000000, 319940561/10000000, 86644071/2500000⟩⟩,
⟨1224839, 1557075, 70091599/5000000, 71291599/5000000, ⟨291668770712312, 78495016136930, 166533199/5000000, 333066401/10000000, 319940561/10000000, 345479993/10000000⟩⟩,
⟨1557075, 1979431, 28516639/2000000, 144983201/10000000, ⟨258686945844098, 78495016136930, 82966599/2500000, 331866399/10000000, 319940561/10000000, 344379567/10000000⟩⟩,
⟨1979431, 2516350, 72491599/5000000, 147383201/10000000, ⟨229434737926599, 78495016136930, 82666599/2500000, 330666399/10000000, 319940561/10000000, 343274997/10000000⟩⟩,
⟨2516350, 3198907, 73691599/5000000, 149783199/10000000, ⟨203490383386204, 78495016136930, 329466397/10000000, 411833/12500, 319940561/10000000, 85541567/2500000⟩⟩,
⟨3198907, 4066608, 37445799/2500000, 152183199/10000000, ⟨180479775389188, 78495016136930, 328266397/10000000, 410333/12500, 319940561/10000000, 85263341/2500000⟩⟩,
⟨4066608, 5169673, 38045799/2500000, 154583201/10000000, ⟨160071185178382, 78495016136930, 81766599/2500000, 327066399/10000000, 319940561/10000000, 33993627/1000000⟩⟩,
⟨5169673, 6571942, 77291599/5000000, 156983201/10000000, ⟨141970409878602, 78495016136930, 81466599/2500000, 325866399/10000000, 319940561/10000000, 169407487/5000000⟩⟩,
⟨6571942, 8354576, 78491599/5000000, 159383201/10000000, ⟨125916455545080, 78495016136930, 81166599/2500000, 324666399/10000000, 319940561/10000000, 337689459/10000000⟩⟩,
⟨8354576, 10620747, 79691599/5000000, 161783201/10000000, ⟨111677881113552, 78495016136930, 80866599/2500000, 323466399/10000000, 319940561/10000000, 336559711/10000000⟩⟩,
⟨10620747, 13501616, 80891599/5000000, 164183201/10000000, ⟨99049393619926, 78495016136930, 80566599/2500000, 322266399/10000000, 319940561/10000000, 67085143/2000000⟩⟩,
⟨13501616, 17163918, 82091599/5000000, 166583201/10000000, ⟨87848931108064, 78495016136930, 80266599/2500000, 321066399/10000000, 319940561/10000000, 10446483/312500⟩⟩,
⟨17163918, 21819617, 83291599/5000000, 168983201/10000000, ⟨77915010868170, 77915010868170, 79966599/2500000, 319866399/10000000, 79966599/2500000, 83285599/2500000⟩⟩,
⟨21819617, 27738169, 84491599/5000000, 171383201/10000000, ⟨69104416178022, 69104416178022, 79666599/2500000, 318666399/10000000, 79666599/2500000, 82985599/2500000⟩⟩,
⟨27738169, 35262125, 85691599/5000000, 173783201/10000000, ⟨61290117909111, 61290117909111, 79366599/2500000, 317466399/10000000, 79366599/2500000, 82685599/2500000⟩⟩,
⟨35262125, 44826946, 86891599/5000000, 176183201/10000000, ⟨54359458412075, 54359458412075, 79066599/2500000, 316266399/10000000, 79066599/2500000, 82385599/2500000⟩⟩,
⟨44826946, 56986217, 88091599/5000000, 178583201/10000000, ⟨48212514600469, 48212514600469, 78766599/2500000, 315066399/10000000, 78766599/2500000, 82085599/2500000⟩⟩,
⟨56986217, 72443680, 89291599/5000000, 180983201/10000000, ⟨42760664487351, 42760664487351, 78466599/2500000, 313866399/10000000, 78466599/2500000, 81785599/2500000⟩⟩,
⟨72443680, 92093967, 90491599/5000000, 183383201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨92093967, 126825159, 91691599/5000000, 186583201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨126825159, 222029319, 93291599/5000000, 192183201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨222029319, 579873190, 96091599/5000000, 201783201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨579873190, 3370476614, 100891599/5000000, 219383201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3370476614, 82686319328, 109691599/5000000, 251383201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨82686319328, 78495016136929, 125691599/5000000, 79985141/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨403082999/10000000,[]⟩,⟨198458001/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2802 bins1 (restrictWindow PackedActualS8Row224.row (449/2) (225)) (225) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨365458038611496640, 84292372802119, 404399277/10000000, 5054991/125000, 320653123/10000000, 404143089/10000000⟩, ⟨434627543, 2852, 99449999/5000000, 198900001/10000000, 19889439/2500000, 133140033/10000000⟩, 0, 1/20, 72761630320303061026164897771750968063846273697244033592293817357/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2852, 3626, 19889439/2500000, 16391771/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3626, 4610, 20489713/2500000, 84359833/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4610, 5860, 8435983/1000000, 1735181/200000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5860, 7450, 86759047/10000000, 17831939/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7450, 9471, 22289923/2500000, 91559899/10000000, ⟨4088411787171541, 84292372802120, 22466833/625000, 359469331/10000000, 320653123/10000000, 368790923/10000000⟩⟩,
⟨9471, 12040, 11444987/1250000, 93959899/10000000, ⟨3626096073573203, 84292372802120, 358269329/10000000, 89567333/2500000, 320653123/10000000, 367775603/10000000⟩⟩,
⟨12040, 15305, 11744987/1250000, 1927187/200000, ⟨3216146942885999, 84292372802120, 357069603/10000000, 178534803/5000000, 320653123/10000000, 183378331/5000000⟩⟩,
⟨15305, 19457, 96359347/10000000, 98759623/10000000, ⟨2852427472312253, 84292372802120, 177934733/5000000, 355869469/10000000, 320653123/10000000, 182866753/5000000⟩⟩,
⟨19457, 24735, 4937981/500000, 101159747/10000000, ⟨2529860607388346, 84292372802120, 70933881/2000000, 11083419/312500, 320653123/10000000, 364706537/10000000⟩⟩,
⟨24735, 31445, 1580621/156250, 51779977/5000000, ⟨2243761803087896, 84292372802120, 353469301/10000000, 44183663/1250000, 320653123/10000000, 363675639/10000000⟩⟩,
⟨31445, 39974, 103559951/10000000, 105959847/10000000, ⟨1990048890014937, 84292372802120, 70453871/2000000, 176134679/5000000, 320653123/10000000, 362640973/10000000⟩⟩,
⟨39974, 50817, 26489961/2500000, 13544983/1250000, ⟨1765013529034639, 84292372802120, 175534673/5000000, 351069349/10000000, 320653123/10000000, 180801169/5000000⟩⟩,
⟨50817, 59874, 108359861/10000000, 54999989/5000000, ⟨1626048194503434, 84292372802120, 350249289/10000000, 87562323/2500000, 320653123/10000000, 3608903/100000⟩⟩,
⟨59874, 75811, 4399999/400000, 28089997/2500000, ⟨1445061855526469, 84292372802120, 87267321/2500000, 349069287/10000000, 320653123/10000000, 28789/800⟩⟩,
⟨75811, 89997, 22471997/2000000, 57037659/5000000, ⟨1326290117680870, 84292372802120, 348211619/10000000, 174105811/5000000, 320653123/10000000, 179556533/5000000⟩⟩,
⟨89997, 113096, 22815063/2000000, 29089981/2500000, ⟨1183120358495769, 84292372802120, 86767329/2500000, 347069319/10000000, 320653123/10000000, 358111771/10000000⟩⟩,
⟨113096, 143774, 116359921/10000000, 118759981/10000000, ⟨1049330683401369, 84292372802120, 43233661/1250000, 345869291/10000000, 320653123/10000000, 357055999/10000000⟩⟩,
⟨143774, 182772, 59379989/5000000, 121159949/10000000, ⟨930674292789782, 84292372802120, 344669303/10000000, 172334653/5000000, 320653123/10000000, 355996281/10000000⟩⟩,
⟨182772, 232349, 60579973/5000000, 3088999/250000, ⟨825433605603907, 84292372802120, 171734649/5000000, 343469301/10000000, 320653123/10000000, 177466273/5000000⟩⟩,
⟨232349, 295374, 123559957/10000000, 62979989/5000000, ⟨732093275699554, 84292372802120, 342269289/10000000, 85567323/2500000, 320653123/10000000, 88466199/2500000⟩⟩,
⟨295374, 375494, 5038399/400000, 128359979/10000000, ⟨649308441568112, 84292372802120, 42633661/1250000, 341069291/10000000, 320653123/10000000, 352793027/10000000⟩⟩,
⟨375494, 477347, 16044997/1250000, 130759991/10000000, ⟨575884581793052, 84292372802120, 169934641/5000000, 67973857/2000000, 320653123/10000000, 70343443/2000000⟩⟩,
⟨477347, 606827, 32689997/2500000, 16644999/1250000, ⟨510763791382129, 84292372802120, 169334641/5000000, 67733857/2000000, 320653123/10000000, 87659339/2500000⟩⟩,
⟨606827, 771429, 133159989/10000000, 135560001/10000000, ⟨453006641771778, 84292372802120, 168734639/5000000, 337469281/10000000, 320653123/10000000, 87388357/2500000⟩⟩,
⟨771429, 980678, 67779999/5000000, 34489999/2500000, ⟨401780942946756, 84292372802120, 2101683/62500, 336269283/10000000, 320653123/10000000, 21779089/625000⟩⟩,
⟨980678, 1246686, 137959993/10000000, 28071999/2000000, ⟨356347739993041, 84292372802120, 2094183/62500, 335069283/10000000, 320653123/10000000, 173686663/5000000⟩⟩,
⟨1246686, 1584849, 17544999/1250000, 71379999/5000000, ⟨316052045139043, 84292372802120, 333869279/10000000, 166934641/5000000, 320653123/10000000, 173138559/5000000⟩⟩,
⟨1584849, 2014738, 28551999/2000000, 145159999/10000000, ⟨280313014048760, 84292372802120, 332669279/10000000, 166334641/5000000, 320653123/10000000, 34517679/1000000⟩⟩,
⟨2014738, 2561234, 36289999/2500000, 147559999/10000000, ⟨248615339411703, 84292372802120, 165734639/5000000, 331469281/10000000, 320653123/10000000, 86018081/2500000⟩⟩,
⟨2561234, 3255967, 36889999/2500000, 3749/250, ⟨220502010041907, 84292372802120, 165134639/5000000, 330269281/10000000, 320653123/10000000, 342963709/10000000⟩⟩,
⟨3255967, 4139145, 149959997/10000000, 3809/250, ⟨195567745710699, 84292372802120, 164534639/5000000, 329069281/10000000, 320653123/10000000, 34185093/1000000⟩⟩,
⟨4139145, 5261885, 152359997/10000000, 3869/250, ⟨173453023252422, 84292372802120, 163934639/5000000, 327869281/10000000, 320653123/10000000, 340733971/10000000⟩⟩,
⟨5261885, 6689167, 154759997/10000000, 157160001/10000000, ⟨153839029239492, 84292372802120, 163334639/5000000, 326669281/10000000, 320653123/10000000, 339612819/10000000⟩⟩,
⟨6689167, 8503598, 78579999/5000000, 159560001/10000000, ⟨136442977915041, 84292372802120, 325469277/10000000, 2034183/62500, 320653123/10000000, 338487457/10000000⟩⟩,
⟨8503598, 10810192, 79779999/5000000, 161960001/10000000, ⟨121014064060321, 84292372802120, 324269277/10000000, 2026683/62500, 320653123/10000000, 337357873/10000000⟩⟩,
⟨10810192, 13742448, 80979999/5000000, 164360001/10000000, ⟨107329844182006, 84292372802120, 323069277/10000000, 2019183/62500, 320653123/10000000, 6724481/200000⟩⟩,
⟨13742448, 17470075, 82179999/5000000, 166760001/10000000, ⟨95193033210095, 84292372802120, 321869277/10000000, 2011683/62500, 320653123/10000000, 13403439/400000⟩⟩,
⟨17470075, 22208818, 83379999/5000000, 169160001/10000000, ⟨84428646586751, 84292372802120, 320669277/10000000, 2004183/62500, 320653123/10000000, 20871477/625000⟩⟩,
⟨22208818, 28232941, 84579999/5000000, 171560001/10000000, ⟨74881492118262, 74881492118262, 319469277/10000000, 1996683/62500, 319469277/10000000, 332745277/10000000⟩⟩,
⟨28232941, 35891103, 85779999/5000000, 173960001/10000000, ⟨66413925004427, 66413925004427, 318269277/10000000, 1989183/62500, 318269277/10000000, 331545277/10000000⟩⟩,
⟨35891103, 45626534, 86979999/5000000, 176360001/10000000, ⟨58903867493510, 58903867493510, 317069277/10000000, 1981683/62500, 317069277/10000000, 330345277/10000000⟩⟩,
⟨45626534, 58002693, 88179999/5000000, 178760001/10000000, ⟨52243043692351, 52243043692351, 315869277/10000000, 1974183/62500, 315869277/10000000, 329145277/10000000⟩⟩,
⟨58002693, 73735874, 89379999/5000000, 181160001/10000000, ⟨46335423187569, 46335423187569, 314669277/10000000, 1966683/62500, 314669277/10000000, 327945277/10000000⟩⟩,
⟨73735874, 93736667, 90579999/5000000, 183560001/10000000, ⟨41095833806414, 41095833806414, 313469277/10000000, 1959183/62500, 313469277/10000000, 326745277/10000000⟩⟩,
⟨93736667, 139838675, 91779999/5000000, 187560001/10000000, ⟨33646422949285, 33646422949285, 311469277/10000000, 1946683/62500, 311469277/10000000, 324745277/10000000⟩⟩,
⟨139838675, 244811724, 93779999/5000000, 193160001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨244811724, 639373916, 96579999/5000000, 202760001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨639373916, 3716320861, 101379999/5000000, 220360001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3716320861, 91170753747, 110179999/5000000, 252360001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨91170753747, 84292372802119, 126179999/5000000, 160326563/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨5054991/125000,[]⟩,⟨198900001/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2852 bins2 (restrictWindow PackedActualS8Row224.row (225) (451/2)) (451/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨416872155041601408, 90517901164792, 202857779/5000000, 405715561/10000000, 160682843/5000000, 202662289/5000000⟩, ⟨454268958, 2903, 99670999/5000000, 199342001/10000000, 39867499/5000000, 133447233/10000000⟩, 0, 1/20, 60881692284580121852876181816069326228425381106669218970086773989/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2903, 3691, 39867499/5000000, 82136529/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3691, 4692, 41068263/5000000, 5283509/625000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4692, 5965, 84536141/10000000, 17387329/2000000, ⟨5631903164431799, 90517901164793, 362672237/10000000, 4533403/125000, 160682843/5000000, 371607531/10000000⟩⟩,
⟨5965, 7583, 43468321/5000000, 89336643/10000000, ⟨4995050403338661, 90517901164793, 361472237/10000000, 4518403/125000, 160682843/5000000, 370599771/10000000⟩⟩,
⟨7583, 9640, 279177/31250, 18347353/2000000, ⟨4430185241218382, 90517901164793, 22517011/625000, 360272179/10000000, 160682843/5000000, 369588139/10000000⟩⟩,
⟨9640, 12254, 45868381/5000000, 47068039/5000000, ⟨3929356788805890, 90517901164793, 8976813/250000, 359072523/10000000, 160682843/5000000, 368573017/10000000⟩⟩,
⟨12254, 15579, 3765443/400000, 96536793/10000000, ⟨3484902357557053, 90517901164793, 357872163/10000000, 178936083/5000000, 160682843/5000000, 22972091/625000⟩⟩,
⟨15579, 19804, 9653679/1000000, 49468197/5000000, ⟨3090892808352332, 90517901164793, 178336181/5000000, 71334473/2000000, 160682843/5000000, 366530509/10000000⟩⟩,
⟨19804, 25176, 98936391/10000000, 50668233/5000000, ⟨2741366099978514, 90517901164793, 177736163/5000000, 355472329/10000000, 160682843/5000000, 365503493/10000000⟩⟩,
⟨25176, 32006, 101336463/10000000, 25934197/2500000, ⟨2431334442841470, 90517901164793, 70854433/2000000, 44284021/1250000, 160682843/5000000, 364472487/10000000⟩⟩,
⟨32006, 40687, 20747357/2000000, 106136641/10000000, ⟨2156416113799563, 90517901164793, 353072239/10000000, 176536121/5000000, 160682843/5000000, 363437787/10000000⟩⟩,
⟨40687, 51724, 53068319/5000000, 108536773/10000000, ⟨1912556841744898, 90517901164793, 351872173/10000000, 21992011/625000, 160682843/5000000, 362399059/10000000⟩⟩,
⟨51724, 60698, 10853677/1000000, 55068331/5000000, ⟨1765522319564638, 90517901164793, 87768057/2500000, 351072231/10000000, 160682843/5000000, 361704483/10000000⟩⟩,
⟨60698, 77163, 110136659/10000000, 22507351/2000000, ⟨1565870530560681, 90517901164793, 174936091/5000000, 69974437/2000000, 160682843/5000000, 360659231/10000000⟩⟩,
⟨77163, 98093, 7033547/625000, 57468357/5000000, ⟨1388805393568833, 90517901164793, 174336101/5000000, 69734441/2000000, 160682843/5000000, 71922019/2000000⟩⟩,
⟨98093, 124701, 114936711/10000000, 117336743/10000000, ⟨1231758122525685, 90517901164793, 86868047/2500000, 347472191/10000000, 160682843/5000000, 14342279/400000⟩⟩,
⟨124701, 158526, 5866837/500000, 5986837/500000, ⟨1092471590802887, 90517901164793, 346272189/10000000, 5410503/156250, 160682843/5000000, 3574999/100000⟩⟩,
⟨158526, 201527, 119736737/10000000, 30534197/2500000, ⟨968933079328990, 90517901164793, 69014433/2000000, 43134021/1250000, 160682843/5000000, 178219411/5000000⟩⟩,
⟨201527, 256191, 24427357/2000000, 124536787/10000000, ⟨859366596019354, 90517901164793, 171936083/5000000, 343872169/10000000, 160682843/5000000, 355373773/10000000⟩⟩,
⟨256191, 325683, 7783549/625000, 126936799/10000000, ⟨762189318135869, 90517901164793, 342672159/10000000, 171336081/5000000, 160682843/5000000, 88576177/2500000⟩⟩,
⟨325683, 414024, 31734199/2500000, 64668397/5000000, ⟨676001476403791, 90517901164793, 170736081/5000000, 68294433/2000000, 160682843/5000000, 22076977/625000⟩⟩,
⟨414024, 526328, 129336791/10000000, 164671/12500, ⟨599559330002221, 90517901164793, 340272159/10000000, 170136081/5000000, 160682843/5000000, 88038629/2500000⟩⟩,
⟨526328, 669094, 131736797/10000000, 167671/12500, ⟨531761431859717, 90517901164793, 339072159/10000000, 169536081/5000000, 160682843/5000000, 70214671/2000000⟩⟩,
⟨669094, 850585, 134136797/10000000, 68268399/5000000, ⟨471630130995963, 90517901164793, 2111701/62500, 337872163/10000000, 160682843/5000000, 349988133/10000000⟩⟩,
⟨850585, 1081305, 27307359/2000000, 69468397/5000000, ⟨418298490441374, 90517901164793, 168336081/5000000, 67334433/2000000, 160682843/5000000, 348898837/10000000⟩⟩,
⟨1081305, 1374609, 138936791/10000000, 176671/12500, ⟨370997353306400, 90517901164793, 335472159/10000000, 167736081/5000000, 160682843/5000000, 347805447/10000000⟩⟩,
⟨1374609, 1747470, 141336797/10000000, 143736797/10000000, ⟨329045183881161, 90517901164793, 2089201/62500, 334272163/10000000, 160682843/5000000, 173353979/5000000⟩⟩,
⟨1747470, 2221470, 71868397/5000000, 73068399/5000000, ⟨291836881944321, 90517901164793, 2081701/62500, 333072163/10000000, 160682843/5000000, 345606351/10000000⟩⟩,
⟨2221470, 2824042, 29227359/2000000, 148536799/10000000, ⟨258836087908518, 90517901164793, 2074201/62500, 331872163/10000000, 160682843/5000000, 344500613/10000000⟩⟩,
⟨2824042, 3590061, 37134199/2500000, 150936799/10000000, ⟨229567015901279, 90517901164793, 2066701/62500, 330672163/10000000, 160682843/5000000, 42923841/1250000⟩⟩,
⟨3590061, 4563863, 37734199/2500000, 153336801/10000000, ⟨203607655599982, 90517901164793, 329472159/10000000, 164736081/5000000, 160682843/5000000, 85569171/2500000⟩⟩,
⟨4563863, 5801807, 76668399/5000000, 155736801/10000000, ⟨180583790215708, 90517901164793, 164136079/5000000, 328272161/10000000, 160682843/5000000, 5330601/156250⟩⟩,
⟨5801807, 7375542, 77868399/5000000, 158136801/10000000, ⟨160163456460856, 90517901164793, 327072159/10000000, 163536081/5000000, 160682843/5000000, 170018029/5000000⟩⟩,
⟨7375542, 9376151, 79068399/5000000, 200671/12500, ⟨142052246542985, 90517901164793, 325872159/10000000, 162936081/5000000, 160682843/5000000, 42363681/1250000⟩⟩,
⟨9376151, 11919425, 160536797/10000000, 162936801/10000000, ⟨125989035213433, 90517901164793, 162336079/5000000, 324672161/10000000, 160682843/5000000, 168889309/5000000⟩⟩,
⟨11919425, 15152559, 81468399/5000000, 165336801/10000000, ⟨111742249777509, 90517901164793, 161736079/5000000, 323472161/10000000, 160682843/5000000, 84160889/2500000⟩⟩,
⟨15152559, 19262678, 82668399/5000000, 167736801/10000000, ⟨99106484339450, 90517901164793, 161136079/5000000, 322272161/10000000, 160682843/5000000, 167752123/5000000⟩⟩,
⟨19262678, 24487663, 83868399/5000000, 170136801/10000000, ⟨87899566444382, 87899566444382, 160536079/5000000, 321072161/10000000, 160536079/5000000, 167174079/5000000⟩⟩,
⟨24487663, 31129920, 85068399/5000000, 172536801/10000000, ⟨77959922837431, 77959922837431, 319872159/10000000, 159936081/5000000, 319872159/10000000, 333148159/10000000⟩⟩,
⟨31129920, 39573885, 86268399/5000000, 174936801/10000000, ⟨69144248241191, 69144248241191, 159336079/5000000, 318672161/10000000, 159336079/5000000, 165974079/5000000⟩⟩,
⟨39573885, 50308268, 87468399/5000000, 177336801/10000000, ⟨61325446652229, 61325446652229, 158736079/5000000, 317472161/10000000, 158736079/5000000, 165374079/5000000⟩⟩,
⟨50308268, 63954343, 88668399/5000000, 179736801/10000000, ⟨54390791905043, 54390791905043, 158136079/5000000, 316272161/10000000, 158136079/5000000, 164774079/5000000⟩⟩,
⟨63954343, 81301904, 89868399/5000000, 182136801/10000000, ⟨48240304968588, 48240304968588, 157536079/5000000, 315072161/10000000, 157536079/5000000, 164174079/5000000⟩⟩,
⟨81301904, 103354977, 91068399/5000000, 184536801/10000000, ⟨42785312221679, 42785312221679, 156936079/5000000, 313872161/10000000, 156936079/5000000, 163574079/5000000⟩⟩,
⟨103354977, 154187507, 92268399/5000000, 188536801/10000000, ⟨35029650931458, 35029650931458, 155936079/5000000, 311872161/10000000, 155936079/5000000, 162574079/5000000⟩⟩,
⟨154187507, 269931829, 94268399/5000000, 194136801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨269931829, 704980005, 97068399/5000000, 203736801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨704980005, 3782609680, 101868399/5000000, 220536801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3782609680, 100525775077, 110268399/5000000, 253336801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨100525775077, 90517901164792, 126668399/5000000, 321365689/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨405715561/10000000,[]⟩,⟨199342001/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2903 bins3 (restrictWindow PackedActualS8Row224.row (451/2) (226)) (226) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2753 bins0) (.leaf rules1 v1 2802 bins1)) (.split (.leaf rules2 v2 2852 bins2) (.leaf rules3 v3 2903 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job7 entry :=
  priceJob pe _ _ _ 226 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 33).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row224.row 224 226) 226 entry=true
    exact (windowNode PackedActualS8Row224.row (224) (225) (226) entry (.split (.leaf rules0 v0 2753 bins0) (.leaf rules1 v1 2802 bins1)) (.split (.leaf rules2 v2 2852 bins2) (.leaf rules3 v3 2903 bins3)) (by decide +kernel) (windowNode PackedActualS8Row224.row (224) (449/2) (225) entry (.leaf rules0 v0 2753 bins0) (.leaf rules1 v1 2802 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row224.row (225) (451/2) (226) entry (.leaf rules2 v2 2852 bins2) (.leaf rules3 v3 2903 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon224J7K24End29MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon224J7K30End34MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨883/3200, 8899107166666666666666682017/32083029333333333333333388800, 1973653401371/1000000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨306137887034564416, 90938084430412, 402628119/10000000, 201314061/5000000, 160705999/5000000, 403072091/10000000⟩, ⟨397855725, 2753, 99007999/5000000, 198016001/10000000, 4950279/625000, 33131923/2500000⟩, 0, 1/20, 12290607812087792029738415100502990892387362894060472285020611607/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2753, 3791, 4950279/625000, 82403853/10000000, ⟨4972103817810869, 90938084430413, 361426193/10000000, 90356549/2500000, 160705999/5000000, 185284467/5000000⟩⟩,
⟨3791, 5222, 1648077/200000, 85606359/10000000, ⟨4236416458719875, 90938084430413, 17991247/500000, 359824943/10000000, 160705999/5000000, 184608911/5000000⟩⟩,
⟨5222, 7191, 21401589/2500000, 88805857/10000000, ⟨3610126633026764, 90938084430413, 358225191/10000000, 179112597/5000000, 160705999/5000000, 91965289/2500000⟩⟩,
⟨7191, 9142, 44402927/5000000, 45603173/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9142, 11621, 91206343/10000000, 23401423/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨11621, 14774, 93605689/10000000, 96006243/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨14774, 18781, 600039/62500, 98406011/10000000, ⟨2233869116665179, 90938084430413, 176712557/5000000, 353425117/10000000, 160705999/5000000, 36374923/1000000⟩⟩,
⟨18781, 23876, 12300751/1250000, 25201573/2500000, ⟨1981236385677093, 90938084430413, 352224973/10000000, 22014061/625000, 160705999/5000000, 72542283/2000000⟩⟩,
⟨23876, 30352, 100806289/10000000, 51603089/5000000, ⟨1757209018807664, 90938084430413, 35102503/1000000, 351025033/10000000, 160705999/5000000, 72333971/2000000⟩⟩,
⟨30352, 38585, 4128247/400000, 10560619/1000000, ⟨1558503665612620, 90938084430413, 2733008/78125, 349825027/10000000, 160705999/5000000, 36062431/1000000⟩⟩,
⟨38585, 49052, 105606187/10000000, 27001591/2500000, ⟨1382256753696502, 90938084430413, 348624937/10000000, 17431247/500000, 160705999/5000000, 11236711/312500⟩⟩,
⟨49052, 59874, 108006361/10000000, 54999989/5000000, ⟨1251117053590298, 90938084430413, 34762813/1000000, 347628133/10000000, 160705999/5000000, 35869997/1000000⟩⟩,
⟨59874, 73177, 4399999/400000, 56003183/5000000, ⟨1131695997443375, 90938084430413, 43328117/1250000, 346624939/10000000, 160705999/5000000, 357816819/10000000⟩⟩,
⟨73177, 89997, 112006363/10000000, 57037659/5000000, ⟨1020476631534015, 90938084430413, 17279523/500000, 345590463/10000000, 160705999/5000000, 356903219/10000000⟩⟩,
⟨89997, 109167, 22815063/2000000, 58003171/5000000, ⟨926555402213450, 90938084430413, 86156237/2500000, 344624951/10000000, 160705999/5000000, 356047851/10000000⟩⟩,
⟨109167, 138779, 116006339/10000000, 59203191/5000000, ⟨821779311301790, 90938084430413, 10732029/312500, 343424931/10000000, 160705999/5000000, 354981117/10000000⟩⟩,
⟨138779, 176423, 118406379/10000000, 120806399/10000000, ⟨728852216707522, 90938084430413, 8555623/250000, 342224923/10000000, 160705999/5000000, 176955191/5000000⟩⟩,
⟨176423, 224277, 30201599/2500000, 123206373/10000000, ⟨646434774961456, 90938084430413, 341024933/10000000, 42628117/1250000, 160705999/5000000, 8820891/250000⟩⟩,
⟨224277, 285112, 12320637/1000000, 1004851/80000, ⟨573336158308165, 90938084430413, 84956233/2500000, 67964987/2000000, 160705999/5000000, 175878423/5000000⟩⟩,
⟨285112, 362449, 31401593/2500000, 16000799/1250000, ⟨508503126426826, 90938084430413, 338624923/10000000, 169312463/5000000, 160705999/5000000, 43834249/1250000⟩⟩,
⟨362449, 460763, 128006389/10000000, 16300799/1250000, ⟨451001806781993, 90938084430413, 337424923/10000000, 168712463/5000000, 160705999/5000000, 349587079/10000000⟩⟩,
⟨460763, 585745, 130406389/10000000, 41502/3125, ⟨400002573376821, 90938084430413, 336224919/10000000, 168112461/5000000, 160705999/5000000, 174248041/5000000⟩⟩,
⟨585745, 744627, 132806397/10000000, 135206389/10000000, ⟨354770655636983, 90938084430413, 13400997/400000, 10469529/312500, 160705999/5000000, 347401/10000⟩⟩,
⟨744627, 946607, 67603193/5000000, 68803197/5000000, ⟨314653251935193, 90938084430413, 166912461/5000000, 13352997/400000, 160705999/5000000, 346301801/10000000⟩⟩,
⟨946607, 1203374, 137606391/10000000, 43752/3125, ⟨279072323605730, 90938084430413, 332624919/10000000, 166312461/5000000, 160705999/5000000, 4314981/125000⟩⟩,
⟨1203374, 1529788, 140006397/10000000, 142406399/10000000, ⟨247514961286820, 90938084430413, 8285623/250000, 331424923/10000000, 160705999/5000000, 172045513/5000000⟩⟩,
⟨1529788, 1944742, 35601599/2500000, 45252/3125, ⟨219526060353755, 90938084430413, 330224919/10000000, 165112461/5000000, 160705999/5000000, 17148971/500000⟩⟩,
⟨1944742, 2472251, 144806397/10000000, 73603199/5000000, ⟨194702173540629, 90938084430413, 8225623/250000, 329024923/10000000, 160705999/5000000, 6837273/200000⟩⟩,
⟨2472251, 3142848, 29441279/2000000, 149606401/10000000, ⟨172685308850253, 90938084430413, 327824919/10000000, 163912461/5000000, 160705999/5000000, 170371849/5000000⟩⟩,
⟨3142848, 3995343, 74803199/5000000, 152006401/10000000, ⟨153158126657170, 90938084430413, 326624919/10000000, 163312461/5000000, 160705999/5000000, 339619553/10000000⟩⟩,
⟨3995343, 5079076, 76003199/5000000, 154406401/10000000, ⟨135839077850192, 90938084430413, 325424919/10000000, 162712461/5000000, 160705999/5000000, 338491199/10000000⟩⟩,
⟨5079076, 6456771, 77203199/5000000, 156806401/10000000, ⟨120478454711198, 90938084430413, 324224919/10000000, 162112461/5000000, 160705999/5000000, 168679311/5000000⟩⟩,
⟨6456771, 8208165, 78403199/5000000, 159206401/10000000, ⟨106854801373477, 90938084430413, 323024919/10000000, 161512461/5000000, 160705999/5000000, 67244361/2000000⟩⟩,
⟨8208165, 10434623, 79603199/5000000, 161606401/10000000, ⟨94771706109268, 90938084430413, 321824919/10000000, 160912461/5000000, 160705999/5000000, 67016147/2000000⟩⟩,
⟨10434623, 13265006, 80803199/5000000, 164006401/10000000, ⟨84054961775382, 84054961775382, 320624919/10000000, 160312461/5000000, 320624919/10000000, 333900919/10000000⟩⟩,
⟨13265006, 16863127, 82003199/5000000, 166406401/10000000, ⟨74550064746720, 74550064746720, 319424919/10000000, 159712461/5000000, 319424919/10000000, 332700919/10000000⟩⟩,
⟨16863127, 21437236, 83203199/5000000, 168806401/10000000, ⟨66119975782760, 66119975782760, 318224919/10000000, 159112461/5000000, 318224919/10000000, 331500919/10000000⟩⟩,
⟨21437236, 27252068, 84403199/5000000, 171206401/10000000, ⟨58643157851028, 58643157851028, 317024919/10000000, 158512461/5000000, 317024919/10000000, 330300919/10000000⟩⟩,
⟨27252068, 34644169, 85603199/5000000, 173606401/10000000, ⟨52011814638365, 52011814638365, 315824919/10000000, 157912461/5000000, 315824919/10000000, 329100919/10000000⟩⟩,
⟨34644169, 44041370, 86803199/5000000, 176006401/10000000, ⟨46130341565532, 46130341565532, 314624919/10000000, 157312461/5000000, 314624919/10000000, 327900919/10000000⟩⟩,
⟨44041370, 55987555, 88003199/5000000, 178406401/10000000, ⟨40913942391797, 40913942391797, 313424919/10000000, 156712461/5000000, 313424919/10000000, 326700919/10000000⟩⟩,
⟨55987555, 71174132, 89203199/5000000, 180806401/10000000, ⟨36287411583168, 36287411583168, 312224919/10000000, 156112461/5000000, 312224919/10000000, 325500919/10000000⟩⟩,
⟨71174132, 90480055, 90403199/5000000, 183206401/10000000, ⟨32184046898419, 32184046898419, 311024919/10000000, 155512461/5000000, 311024919/10000000, 324300919/10000000⟩⟩,
⟨90480055, 134980381, 91603199/5000000, 187206401/10000000, ⟨26350068924269, 26350068924269, 309024919/10000000, 154512461/5000000, 309024919/10000000, 322300919/10000000⟩⟩,
⟨134980381, 236306441, 93603199/5000000, 192806401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨236306441, 617160698, 96403199/5000000, 202406401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨617160698, 3311410273, 101203199/5000000, 219206401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3311410273, 88003286736, 109603199/5000000, 252006401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨88003286736, 90938084430412, 126003199/5000000, 321412001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨201314061/5000000,[]⟩,⟨198016001/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2753 bins0 (restrictWindow PackedActualS8Row224.row (224) (449/2)) (449/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨334613639079086976, 97702059051406, 50439691/1250000, 403517531/10000000, 80532359/2500000, 403942781/10000000⟩, ⟨415835372, 2802, 99228999/5000000, 198458001/10000000, 39690443/5000000, 132833471/10000000⟩, 0, 1/20, 102877462385336168893705389223693700148980712658657658932011356657/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2802, 3859, 39690443/5000000, 16516327/2000000, ⟨5386494860965186, 97702059051407, 362226711/10000000, 181113357/5000000, 80532359/2500000, 371365113/10000000⟩⟩,
⟨3859, 5315, 645169/78125, 21445721/2500000, ⟨4589781432165998, 97702059051407, 180313043/5000000, 360626089/10000000, 80532359/2500000, 370014367/10000000⟩⟩,
⟨5315, 7319, 85782881/10000000, 88982291/10000000, ⟨3911269717680363, 97702059051407, 359026383/10000000, 179513193/5000000, 80532359/2500000, 368657591/10000000⟩⟩,
⟨7319, 9305, 5561393/625000, 91383073/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9305, 11829, 9138307/1000000, 11722887/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨11829, 15037, 93783093/10000000, 96182693/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨15037, 19116, 9618269/1000000, 98582811/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨19116, 24302, 12322851/1250000, 100983141/10000000, ⟨2146459165684604, 97702059051407, 176512979/5000000, 353025961/10000000, 80532359/2500000, 181753623/5000000⟩⟩,
⟨24302, 30894, 50491569/5000000, 51691587/5000000, ⟨1903735322520770, 97702059051407, 175912971/5000000, 70365189/2000000, 80532359/2500000, 362465561/10000000⟩⟩,
⟨30894, 39274, 103383171/10000000, 52891591/5000000, ⟨1688461145636732, 97702059051407, 175312969/5000000, 350625941/10000000, 80532359/2500000, 180709983/5000000⟩⟩,
⟨39274, 49927, 105783179/10000000, 54091587/5000000, ⟨1497531283504368, 97702059051407, 174712971/5000000, 69885189/2000000, 80532359/2500000, 72074089/2000000⟩⟩,
⟨49927, 59874, 108183171/10000000, 54999989/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨59874, 74482, 4399999/400000, 112183129/10000000, ⟨1226077645442932, 97702059051407, 86856491/2500000, 347425967/10000000, 80532359/2500000, 560332/15625⟩⟩,
⟨74482, 89997, 56091563/5000000, 57037659/5000000, ⟨1115397387041520, 97702059051407, 34647987/1000000, 346479873/10000000, 80532359/2500000, 357777033/10000000⟩⟩,
⟨89997, 111114, 22815063/2000000, 116183121/10000000, ⟨1003827867559677, 97702059051407, 21589123/625000, 345425971/10000000, 80532359/2500000, 89210869/2500000⟩⟩,
⟨111114, 141254, 58091559/5000000, 118583151/10000000, ⟨890314121043495, 97702059051407, 344225953/10000000, 86056489/2500000, 80532359/2500000, 355776741/10000000⟩⟩,
⟨141254, 179569, 29645787/2500000, 2419663/200000, ⟨789637849470601, 97702059051407, 171512977/5000000, 343025957/10000000, 80532359/2500000, 177353009/5000000⟩⟩,
⟨179569, 228278, 120983147/10000000, 30845799/2500000, ⟨700344318250456, 97702059051407, 341825931/10000000, 170912967/5000000, 80532359/2500000, 44203907/1250000⟩⟩,
⟨228278, 290198, 123383193/10000000, 125783189/10000000, ⟨621149917126046, 97702059051407, 170312967/5000000, 340625937/10000000, 80532359/2500000, 352552487/10000000⟩⟩,
⟨290198, 368914, 62891593/5000000, 12818319/1000000, ⟨550910526588290, 97702059051407, 169712967/5000000, 339425937/10000000, 80532359/2500000, 43933709/1250000⟩⟩,
⟨368914, 468982, 128183187/10000000, 65291599/5000000, ⟨488613601171708, 97702059051407, 33822593/1000000, 338225933/10000000, 80532359/2500000, 87595699/2500000⟩⟩,
⟨468982, 596193, 26116639/2000000, 132983199/10000000, ⟨433361377276327, 97702059051407, 337025929/10000000, 84256483/2500000, 80532359/2500000, 349291851/10000000⟩⟩,
⟨596193, 757910, 33245799/2500000, 135383201/10000000, ⟨384357022606122, 97702059051407, 41978241/1250000, 335825931/10000000, 80532359/2500000, 348196821/10000000⟩⟩,
⟨757910, 963492, 67691599/5000000, 34445799/2500000, ⟨340894176806270, 97702059051407, 334625931/10000000, 167312967/5000000, 80532359/2500000, 10846803/312500⟩⟩,
⟨963492, 1224839, 137783193/10000000, 140183201/10000000, ⟨302345936427917, 97702059051407, 41678241/1250000, 333425931/10000000, 80532359/2500000, 86498613/2500000⟩⟩,
⟨1224839, 1557075, 70091599/5000000, 71291599/5000000, ⟨268156836305649, 97702059051407, 33222593/1000000, 332225933/10000000, 80532359/2500000, 68977417/2000000⟩⟩,
⟨1557075, 1979431, 28516639/2000000, 144983201/10000000, ⟨237833734553453, 97702059051407, 41378241/1250000, 331025931/10000000, 80532359/2500000, 171887787/5000000⟩⟩,
⟨1979431, 2516350, 72491599/5000000, 147383201/10000000, ⟨210939598746749, 97702059051407, 41228241/1250000, 329825931/10000000, 80532359/2500000, 342659909/10000000⟩⟩,
⟨2516350, 3198907, 73691599/5000000, 149783199/10000000, ⟨187086664418011, 97702059051407, 328625929/10000000, 82156483/2500000, 80532359/2500000, 13661603/400000⟩⟩,
⟨3198907, 4066608, 37445799/2500000, 152183199/10000000, ⟨165930982145685, 97702059051407, 327425929/10000000, 81856483/2500000, 80532359/2500000, 68083211/2000000⟩⟩,
⟨4066608, 5169673, 38045799/2500000, 154583201/10000000, ⟨147167564413226, 97702059051407, 40778241/1250000, 326225931/10000000, 80532359/2500000, 67857567/2000000⟩⟩,
⟨5169673, 6571942, 77291599/5000000, 156983201/10000000, ⟨130525924558487, 97702059051407, 40628241/1250000, 325025931/10000000, 80532359/2500000, 338155403/10000000⟩⟩,
⟨6571942, 8354576, 78491599/5000000, 159383201/10000000, ⟨115766107819250, 97702059051407, 40478241/1250000, 323825931/10000000, 80532359/2500000, 337018741/10000000⟩⟩,
⟨8354576, 10620747, 79691599/5000000, 161783201/10000000, ⟨102675330003935, 97702059051407, 40328241/1250000, 322625931/10000000, 80532359/2500000, 83969459/2500000⟩⟩,
⟨10620747, 13501616, 80891599/5000000, 164183201/10000000, ⟨91064847176630, 91064847176630, 40178241/1250000, 321425931/10000000, 40178241/1250000, 41837741/1250000⟩⟩,
⟨13501616, 17163918, 82091599/5000000, 166583201/10000000, ⟨80767273716826, 80767273716826, 40028241/1250000, 320225931/10000000, 40028241/1250000, 41687741/1250000⟩⟩,
⟨17163918, 21819617, 83291599/5000000, 168983201/10000000, ⟨71634144320980, 71634144320980, 39878241/1250000, 319025931/10000000, 39878241/1250000, 41537741/1250000⟩⟩,
⟨21819617, 27738169, 84491599/5000000, 171383201/10000000, ⟨63533787219631, 63533787219631, 39728241/1250000, 317825931/10000000, 39728241/1250000, 41387741/1250000⟩⟩,
⟨27738169, 35262125, 85691599/5000000, 173783201/10000000, ⟨56349413326525, 56349413326525, 39578241/1250000, 316625931/10000000, 39578241/1250000, 41237741/1250000⟩⟩,
⟨35262125, 44826946, 86891599/5000000, 176183201/10000000, ⟨49977446524257, 49977446524257, 39428241/1250000, 315425931/10000000, 39428241/1250000, 41087741/1250000⟩⟩,
⟨44826946, 56986217, 88091599/5000000, 178583201/10000000, ⟨44326018702749, 44326018702749, 39278241/1250000, 314225931/10000000, 39278241/1250000, 40937741/1250000⟩⟩,
⟨56986217, 72443680, 89291599/5000000, 180983201/10000000, ⟨39313651849842, 39313651849842, 39128241/1250000, 313025931/10000000, 39128241/1250000, 40787741/1250000⟩⟩,
⟨72443680, 92093967, 90491599/5000000, 183383201/10000000, ⟨34868081200623, 34868081200623, 38978241/1250000, 311825931/10000000, 38978241/1250000, 40637741/1250000⟩⟩,
⟨92093967, 137388055, 91691599/5000000, 187383201/10000000, ⟨28547570325159, 28547570325159, 38728241/1250000, 309825931/10000000, 38728241/1250000, 40387741/1250000⟩⟩,
⟨137388055, 240521490, 93691599/5000000, 192983201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨240521490, 628169127, 96491599/5000000, 202583201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨628169127, 3651193728, 101291599/5000000, 220183201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3651193728, 97033294614, 110091599/5000000, 252983201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨97033294614, 97702059051406, 126491599/5000000, 322129439/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨403517531/10000000,[]⟩,⟨198458001/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2802 bins1 (restrictWindow PackedActualS8Row224.row (449/2) (225)) (225) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨365738094498274112, 104969138097350, 404406937/10000000, 20220347/500000, 322846873/10000000, 404813469/10000000⟩, ⟨434627543, 2852, 99449999/5000000, 198900001/10000000, 19889439/2500000, 133140033/10000000⟩, 0, 1/20, 672755343746419358470429069571424087458659811545610511801825851/78125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2852, 3928, 19889439/2500000, 41379429/5000000, ⟨5835585793191058, 104969138097351, 363027509/10000000, 45378439/1250000, 322846873/10000000, 186080763/5000000⟩⟩,
⟨3928, 5409, 16551771/2000000, 85958197/10000000, ⟨4972922684248739, 104969138097351, 564731/15625, 361427843/10000000, 322846873/10000000, 14832457/400000⟩⟩,
⟨5409, 7450, 42979097/5000000, 17831939/2000000, ⟨4237327791708893, 104969138097351, 359827091/10000000, 179913547/5000000, 322846873/10000000, 73890723/2000000⟩⟩,
⟨7450, 10259, 22289923/2500000, 23089777/2500000, ⟨3610918472136697, 104969138097351, 44778423/1250000, 358227387/10000000, 322846873/10000000, 368089867/10000000⟩⟩,
⟨10259, 13042, 18471821/2000000, 94759303/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨13042, 16580, 947593/100000, 48579763/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨16580, 21078, 97159523/10000000, 99559853/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨21078, 26795, 1991197/200000, 101959707/10000000, ⟨2234309423347818, 104969138097351, 88356771/2500000, 353427087/10000000, 322846873/10000000, 363956391/10000000⟩⟩,
⟨26795, 34064, 12744963/1250000, 20871993/2000000, ⟨1981629121179788, 104969138097351, 70445391/2000000, 176113479/5000000, 322846873/10000000, 181456623/5000000⟩⟩,
⟨34064, 43303, 52179981/5000000, 106759773/10000000, ⟨1757564230614975, 104969138097351, 351027051/10000000, 175513527/5000000, 322846873/10000000, 18093319/500000⟩⟩,
⟨43303, 55050, 10675977/1000000, 109159973/10000000, ⟨1558804088558512, 104969138097351, 43728369/1250000, 69965391/2000000, 322846873/10000000, 180407707/5000000⟩⟩,
⟨55050, 69982, 10915997/1000000, 22311987/2000000, ⟨1382537827756359, 104969138097351, 348626971/10000000, 174313487/5000000, 322846873/10000000, 35976061/1000000⟩⟩,
⟨69982, 88965, 27889983/2500000, 22791997/2000000, ⟨1226198008194115, 104969138097351, 173713473/5000000, 347426949/10000000, 322846873/10000000, 358701811/10000000⟩⟩,
⟨88965, 113096, 56979991/5000000, 29089981/2500000, ⟨1087543345556526, 104969138097351, 10819593/312500, 346226979/10000000, 322846873/10000000, 357639093/10000000⟩⟩,
⟨113096, 143774, 116359921/10000000, 118759981/10000000, ⟨964561714982543, 104969138097351, 86256737/2500000, 345026951/10000000, 322846873/10000000, 178286171/5000000⟩⟩,
⟨143774, 182772, 59379989/5000000, 121159949/10000000, ⟨855490843966973, 104969138097351, 85956741/2500000, 343826967/10000000, 322846873/10000000, 88875409/2500000⟩⟩,
⟨182772, 232349, 60579973/5000000, 3088999/250000, ⟨758751904256467, 104969138097351, 171313479/5000000, 342626961/10000000, 322846873/10000000, 177213451/5000000⟩⟩,
⟨232349, 295374, 123559957/10000000, 62979989/5000000, ⟨672951965196511, 104969138097351, 341426949/10000000, 42678369/1250000, 322846873/10000000, 22084259/625000⟩⟩,
⟨295374, 375494, 5038399/400000, 128359979/10000000, ⟨596854808363611, 104969138097351, 85056737/2500000, 340226951/10000000, 322846873/10000000, 176132679/5000000⟩⟩,
⟨375494, 477347, 16044997/1250000, 130759991/10000000, ⟨529362410375492, 104969138097351, 169513471/5000000, 67805389/2000000, 322846873/10000000, 8779463/250000⟩⟩,
⟨477347, 606827, 32689997/2500000, 16644999/1250000, ⟨469502327873976, 104969138097351, 168913471/5000000, 67565389/2000000, 322846873/10000000, 2800701/80000⟩⟩,
⟨606827, 771429, 133159989/10000000, 135560001/10000000, ⟨416411022947978, 104969138097351, 168313469/5000000, 336626941/10000000, 322846873/10000000, 6979853/200000⟩⟩,
⟨771429, 980678, 67779999/5000000, 34489999/2500000, ⟨369323533092371, 104969138097351, 16771347/500000, 335426943/10000000, 322846873/10000000, 43486699/1250000⟩⟩,
⟨980678, 1246686, 137959993/10000000, 28071999/2000000, ⟨327560599013160, 104969138097351, 16711347/500000, 334226943/10000000, 322846873/10000000, 86697607/2500000⟩⟩,
⟨1246686, 1584849, 17544999/1250000, 71379999/5000000, ⟨290520145370084, 104969138097351, 333026939/10000000, 166513471/5000000, 322846873/10000000, 69136629/2000000⟩⟩,
⟨1584849, 2014738, 28551999/2000000, 145159999/10000000, ⟨257668250666580, 104969138097351, 331826939/10000000, 165913471/5000000, 322846873/10000000, 344571731/10000000⟩⟩,
⟨2014738, 2561234, 36289999/2500000, 147559999/10000000, ⟨228531236098615, 104969138097351, 330626939/10000000, 165313471/5000000, 322846873/10000000, 85864043/2500000⟩⟩,
⟨2561234, 3255967, 36889999/2500000, 3749/250, ⟨202689009601529, 104969138097351, 164713469/5000000, 329426941/10000000, 322846873/10000000, 342336451/10000000⟩⟩,
⟨3255967, 4139145, 149959997/10000000, 3809/250, ⟨179769031042265, 104969138097351, 164113469/5000000, 328226941/10000000, 322846873/10000000, 85303139/2500000⟩⟩,
⟨4139145, 5261885, 152359997/10000000, 3869/250, ⟨159440820919241, 104969138097351, 163513469/5000000, 327026941/10000000, 322846873/10000000, 340084471/10000000⟩⟩,
⟨5261885, 6689167, 154759997/10000000, 157160001/10000000, ⟨141411320779739, 104969138097351, 162913469/5000000, 325826941/10000000, 322846873/10000000, 338952183/10000000⟩⟩,
⟨6689167, 8503598, 78579999/5000000, 159560001/10000000, ⟨125420589387947, 104969138097351, 162313469/5000000, 324626941/10000000, 322846873/10000000, 84453919/2500000⟩⟩,
⟨8503598, 10810192, 79779999/5000000, 161960001/10000000, ⟨111238082535305, 104969138097351, 161713469/5000000, 323426941/10000000, 322846873/10000000, 67334987/2000000⟩⟩,
⟨10810192, 13742448, 80979999/5000000, 164360001/10000000, ⟨98659326569417, 98659326569417, 322226937/10000000, 16111347/500000, 322226937/10000000, 335502937/10000000⟩⟩,
⟨13742448, 17470075, 82179999/5000000, 166760001/10000000, ⟨87502973867007, 87502973867007, 321026937/10000000, 16051347/500000, 321026937/10000000, 334302937/10000000⟩⟩,
⟨17470075, 22208818, 83379999/5000000, 169160001/10000000, ⟨77608175795829, 77608175795829, 319826937/10000000, 15991347/500000, 319826937/10000000, 333102937/10000000⟩⟩,
⟨22208818, 28232941, 84579999/5000000, 171560001/10000000, ⟨68832277184460, 68832277184460, 318626937/10000000, 15931347/500000, 318626937/10000000, 331902937/10000000⟩⟩,
⟨28232941, 35891103, 85779999/5000000, 173960001/10000000, ⟨61048752709053, 61048752709053, 317426937/10000000, 15871347/500000, 317426937/10000000, 330702937/10000000⟩⟩,
⟨35891103, 45626534, 86979999/5000000, 176360001/10000000, ⟨54145386528179, 54145386528179, 316226937/10000000, 15811347/500000, 316226937/10000000, 329502937/10000000⟩⟩,
⟨45626534, 58002693, 88179999/5000000, 178760001/10000000, ⟨48022649691763, 48022649691763, 315026937/10000000, 15751347/500000, 315026937/10000000, 328302937/10000000⟩⟩,
⟨58002693, 73735874, 89379999/5000000, 181160001/10000000, ⟨42592269492560, 42592269492560, 313826937/10000000, 15691347/500000, 313826937/10000000, 327102937/10000000⟩⟩,
⟨73735874, 93736667, 90579999/5000000, 183560001/10000000, ⟨37775954293514, 37775954293514, 312626937/10000000, 15631347/500000, 312626937/10000000, 325902937/10000000⟩⟩,
⟨93736667, 139838675, 91779999/5000000, 187560001/10000000, ⟨30928335496482, 30928335496482, 310626937/10000000, 15531347/500000, 310626937/10000000, 323902937/10000000⟩⟩,
⟨139838675, 244811724, 93779999/5000000, 193160001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨244811724, 639373916, 96579999/5000000, 202760001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨639373916, 3716320861, 101379999/5000000, 220360001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3716320861, 98764098484, 110179999/5000000, 253160001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨98764098484, 104969138097350, 126579999/5000000, 80711719/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨20220347/500000,[]⟩,⟨198900001/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2852 bins2 (restrictWindow PackedActualS8Row224.row (225) (451/2)) (451/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨399757625347760704, 112776742474824, 405296347/10000000, 8105927/200000, 323564311/10000000, 101421039/2500000⟩, ⟨454268958, 2903, 99670999/5000000, 199342001/10000000, 39867499/5000000, 133447233/10000000⟩, 0, 1/20, 4504992015300456018196959962629286937140573207376109720963390957/625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2903, 3998, 39867499/5000000, 82935497/10000000, ⟨6322303814170093, 112776742474825, 363828599/10000000, 181914301/5000000, 323564311/10000000, 74591637/2000000⟩⟩,
⟨3998, 5506, 41467747/5000000, 43067969/5000000, ⟨5387392943585476, 112776742474825, 181114189/5000000, 362228381/10000000, 323564311/10000000, 185803727/5000000⟩⟩,
⟨5506, 7583, 17227187/2000000, 89336643/10000000, ⟨4590671627641381, 112776742474825, 180314013/5000000, 360628029/10000000, 323564311/10000000, 46281229/1250000⟩⟩,
⟨7583, 10442, 279177/31250, 23133979/2500000, ⟨3912054641889636, 112776742474825, 35902839/1000000, 359028393/10000000, 323564311/10000000, 368886011/10000000⟩⟩,
⟨10442, 13275, 92535913/10000000, 4746819/500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨13275, 16876, 94936377/10000000, 97336479/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨16876, 21454, 24334119/2500000, 19947333/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨21454, 27273, 49868331/5000000, 51068263/5000000, ⟨2420640528701954, 112776742474825, 88557021/2500000, 354228087/10000000, 323564311/10000000, 182376109/5000000⟩⟩,
⟨27273, 34671, 102136523/10000000, 10453659/1000000, ⟨2146908683816517, 112776742474825, 88257013/2500000, 70605611/2000000, 323564311/10000000, 3637091/100000⟩⟩,
⟨34671, 44076, 104536587/10000000, 26734177/2500000, ⟨1904125939771420, 112776742474825, 351827993/10000000, 87956999/2500000, 323564311/10000000, 362662051/10000000⟩⟩,
⟨44076, 56032, 21387341/2000000, 6833549/625000, ⟨1688801843712446, 112776742474825, 87656989/2500000, 350627959/10000000, 323564311/10000000, 361611099/10000000⟩⟩,
⟨56032, 71230, 109336781/10000000, 22347339/2000000, ⟨1497839517733800, 112776742474825, 87357/2500, 349428003/10000000, 323564311/10000000, 72111257/2000000⟩⟩,
⟨71230, 89997, 27934173/2500000, 57037659/5000000, ⟨1332547627137901, 112776742474825, 348258689/10000000, 87064673/2500000, 323564311/10000000, 359524613/10000000⟩⟩,
⟨89997, 115114, 22815063/2000000, 7283549/625000, ⟨1178237074272510, 112776742474825, 86756989/2500000, 347027959/10000000, 323564311/10000000, 358434689/10000000⟩⟩,
⟨115114, 146338, 116536781/10000000, 14867093/1250000, ⟨1045004592404762, 112776742474825, 13833119/400000, 172913989/5000000, 323564311/10000000, 178683987/5000000⟩⟩,
⟨146338, 186033, 118936741/10000000, 24267359/2000000, ⟨926833583290573, 112776742474825, 6892559/200000, 344627953/10000000, 323564311/10000000, 71259447/2000000⟩⟩,
⟨186033, 236494, 15167099/1250000, 123736783/10000000, ⟨822028155990105, 112776742474825, 85856989/2500000, 343427959/10000000, 323564311/10000000, 88805631/2500000⟩⟩,
⟨236494, 300643, 6186839/500000, 126136789/10000000, ⟨729073324423949, 112776742474825, 342227953/10000000, 85556989/2500000, 323564311/10000000, 354143793/10000000⟩⟩,
⟨300643, 382192, 63068393/5000000, 25707357/2000000, ⟨646630165210730, 112776742474825, 68205591/2000000, 170513979/5000000, 323564311/10000000, 353061041/10000000⟩⟩,
⟨382192, 485862, 64268391/5000000, 130936801/10000000, ⟨573509068978788, 112776742474825, 339827947/10000000, 6796559/200000, 323564311/10000000, 351974241/10000000⟩⟩,
⟨485862, 617651, 65468399/5000000, 13333679/1000000, ⟨508657183492939, 112776742474825, 21164247/625000, 67725591/2000000, 323564311/10000000, 350883399/10000000⟩⟩,
⟨617651, 785189, 133336787/10000000, 135736799/10000000, ⟨451138252796483, 112776742474825, 84356987/2500000, 337427951/10000000, 323564311/10000000, 174894241/5000000⟩⟩,
⟨785189, 998171, 33934199/2500000, 172671/12500, ⟨400123705943760, 112776742474825, 336227947/10000000, 6724559/200000, 323564311/10000000, 21793093/625000⟩⟩,
⟨998171, 1268924, 138136797/10000000, 175671/12500, ⟨354877896998183, 112776742474825, 335027947/10000000, 6700559/200000, 323564311/10000000, 347586401/10000000⟩⟩,
⟨1268924, 1613118, 140536797/10000000, 142936797/10000000, ⟨314748513709949, 112776742474825, 333827949/10000000, 20864247/625000, 323564311/10000000, 346479207/10000000⟩⟩,
⟨1613118, 2050675, 71468397/5000000, 145336797/10000000, ⟨279156881535426, 112776742474825, 332627949/10000000, 20789247/625000, 323564311/10000000, 21585493/625000⟩⟩,
⟨2050675, 2606919, 72668397/5000000, 73868399/5000000, ⟨247589936224350, 112776742474825, 331427949/10000000, 20714247/625000, 323564311/10000000, 172126217/5000000⟩⟩,
⟨2606919, 3314044, 29547359/2000000, 150136799/10000000, ⟨219592559908213, 112776742474825, 82556987/2500000, 330227951/10000000, 323564311/10000000, 343132827/10000000⟩⟩,
⟨3314044, 4212976, 37534199/2500000, 190671/12500, ⟨194761120329983, 112776742474825, 329027947/10000000, 6580559/200000, 323564311/10000000, 68401811/2000000⟩⟩,
⟨4212976, 5355742, 152536797/10000000, 193671/12500, ⟨172737620484047, 112776742474825, 81956987/2500000, 327827951/10000000, 323564311/10000000, 170440553/5000000⟩⟩,
⟨5355742, 6808483, 154936797/10000000, 196671/12500, ⟨153204519798616, 112776742474825, 326627947/10000000, 6532559/200000, 323564311/10000000, 2123431/62500⟩⟩,
⟨6808483, 8655279, 157336797/10000000, 159736801/10000000, ⟨135880213552685, 112776742474825, 325427947/10000000, 6508559/200000, 323564311/10000000, 338612607/10000000⟩⟩,
⟨8655279, 11003016, 79868399/5000000, 162136801/10000000, ⟨120514938753608, 112776742474825, 324227947/10000000, 6484559/200000, 323564311/10000000, 337472029/10000000⟩⟩,
⟨11003016, 13987575, 81068399/5000000, 164536801/10000000, ⟨106887161120603, 106887161120603, 323027947/10000000, 6460559/200000, 323027947/10000000, 336303947/10000000⟩⟩,
⟨13987575, 17781692, 82268399/5000000, 166936801/10000000, ⟨94800409843200, 94800409843200, 321827947/10000000, 6436559/200000, 321827947/10000000, 335103947/10000000⟩⟩,
⟨17781692, 22604962, 83468399/5000000, 169336801/10000000, ⟨84080418753428, 84080418753428, 320627947/10000000, 6412559/200000, 320627947/10000000, 333903947/10000000⟩⟩,
⟨22604962, 28736538, 84668399/5000000, 171736801/10000000, ⟨74572642674542, 74572642674542, 319427947/10000000, 6388559/200000, 319427947/10000000, 332703947/10000000⟩⟩,
⟨28736538, 36531300, 85868399/5000000, 174136801/10000000, ⟨66140000369625, 66140000369625, 318227947/10000000, 6364559/200000, 318227947/10000000, 331503947/10000000⟩⟩,
⟨36531300, 46440384, 87068399/5000000, 176536801/10000000, ⟨58660918066070, 58660918066070, 317027947/10000000, 6340559/200000, 317027947/10000000, 330303947/10000000⟩⟩,
⟨46440384, 59037299, 88268399/5000000, 178936801/10000000, ⟨52027566937462, 52027566937462, 315827947/10000000, 6316559/200000, 315827947/10000000, 329103947/10000000⟩⟩,
⟨59037299, 75051117, 89468399/5000000, 181336801/10000000, ⟨46144312140810, 46144312140810, 314627947/10000000, 6292559/200000, 314627947/10000000, 327903947/10000000⟩⟩,
⟨75051117, 95408668, 90668399/5000000, 183736801/10000000, ⟨40926333629704, 40926333629704, 313427947/10000000, 6268559/200000, 313427947/10000000, 326703947/10000000⟩⟩,
⟨95408668, 142333008, 91868399/5000000, 187736801/10000000, ⟨33507647869967, 33507647869967, 311427947/10000000, 6228559/200000, 311427947/10000000, 324703947/10000000⟩⟩,
⟨142333008, 269931829, 93868399/5000000, 194136801/10000000, ⟨24331546197791, 24331546197791, 308227947/10000000, 6164559/200000, 308227947/10000000, 321503947/10000000⟩⟩,
⟨269931829, 704980005, 97068399/5000000, 203736801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨704980005, 4097652148, 101868399/5000000, 221336801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4097652148, 108898272109, 110668399/5000000, 254136801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨108898272109, 112776742474824, 127068399/5000000, 161782157/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨8105927/200000,[]⟩,⟨199342001/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2903 bins3 (restrictWindow PackedActualS8Row224.row (451/2) (226)) (226) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2753 bins0) (.leaf rules1 v1 2802 bins1)) (.split (.leaf rules2 v2 2852 bins2) (.leaf rules3 v3 2903 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job7 entry :=
  priceJob pe _ _ _ 226 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 33).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row224.row 224 226) 226 entry=true
    exact (windowNode PackedActualS8Row224.row (224) (225) (226) entry (.split (.leaf rules0 v0 2753 bins0) (.leaf rules1 v1 2802 bins1)) (.split (.leaf rules2 v2 2852 bins2) (.leaf rules3 v3 2903 bins3)) (by decide +kernel) (windowNode PackedActualS8Row224.row (224) (449/2) (225) entry (.leaf rules0 v0 2753 bins0) (.leaf rules1 v1 2802 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row224.row (225) (451/2) (226) entry (.leaf rules2 v2 2852 bins2) (.leaf rules3 v3 2903 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon224J7K30End34MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon224J8K0End5MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨8899107166666666666666682017/32083029333333333333333388800, 893/3200, 1969291861127/1000000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨277520614567940672, 107543788017367, 80329343/2000000, 200823359/5000000, 323089191/10000000, 100709313/2500000⟩, ⟨397855725, 2753, 99007999/5000000, 198016001/10000000, 4950279/625000, 33131923/2500000⟩, 0, 1/20, 29912107985837475942594528586655809302259784366849497671259255421/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2753, 3791, 4950279/625000, 82403853/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3791, 5222, 1648077/200000, 85606359/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5222, 7191, 21401589/2500000, 88805857/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7191, 9903, 44402927/5000000, 23001483/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9903, 13638, 92005929/10000000, 47603077/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨13638, 18781, 95206151/10000000, 98406011/10000000, ⟨2025050659774342, 107543788017368, 35244371/1000000, 352443713/10000000, 323089191/10000000, 363135177/10000000⟩⟩,
⟨18781, 25864, 12300751/1250000, 4064243/400000, ⟨1725628889138017, 107543788017368, 175421839/5000000, 350843681/10000000, 323089191/10000000, 45217261/1250000⟩⟩,
⟨25864, 35619, 12700759/1250000, 52403173/5000000, ⟨1470463968750080, 107543788017368, 174621771/5000000, 69848709/2000000, 323089191/10000000, 180166959/5000000⟩⟩,
⟨35619, 45280, 104806343/10000000, 107206209/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨45280, 57563, 53603103/5000000, 54803177/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨57563, 73177, 109606351/10000000, 56003183/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨73177, 93026, 112006363/10000000, 22881269/2000000, ⟨909898763719993, 107543788017368, 344443543/10000000, 172221773/5000000, 323089191/10000000, 14243181/400000⟩⟩,
⟨93026, 118259, 57203171/5000000, 58403163/5000000, ⟨807008571332515, 107543788017368, 343243553/10000000, 85810889/2500000, 323089191/10000000, 177502983/5000000⟩⟩,
⟨118259, 150337, 116806323/10000000, 119206349/10000000, ⟨715751569126767, 107543788017368, 342043541/10000000, 42755443/1250000, 323089191/10000000, 353928373/10000000⟩⟩,
⟨150337, 191116, 59603173/5000000, 3040159/250000, ⟨634814334725168, 107543788017368, 68168707/2000000, 170421769/5000000, 323089191/10000000, 352846757/10000000⟩⟩,
⟨191116, 242957, 121606357/10000000, 124006399/10000000, ⟨563028709247718, 107543788017368, 84910879/2500000, 339643519/10000000, 323089191/10000000, 5496267/156250⟩⟩,
⟨242957, 308858, 31001599/2500000, 126406371/10000000, ⟨499362379932008, 107543788017368, 33844353/1000000, 338443533/10000000, 323089191/10000000, 175335697/5000000⟩⟩,
⟨308858, 392636, 3950199/312500, 8050399/625000, ⟨442894401207904, 107543788017368, 337243523/10000000, 168621763/5000000, 323089191/10000000, 87394403/2500000⟩⟩,
⟨392636, 499139, 128806381/10000000, 41002/3125, ⟨392811773622444, 107543788017368, 67208703/2000000, 168021759/5000000, 323089191/10000000, 348479747/10000000⟩⟩,
⟨499139, 634530, 131206397/10000000, 41752/3125, ⟨348392797946499, 107543788017368, 66968703/2000000, 167421759/5000000, 323089191/10000000, 347377793/10000000⟩⟩,
⟨634530, 806645, 133606397/10000000, 136006391/10000000, ⟨308996831049136, 107543788017368, 521318/15625, 333643523/10000000, 323089191/10000000, 346271733/10000000⟩⟩,
⟨806645, 1025447, 34001597/2500000, 138406393/10000000, ⟨274055573719072, 107543788017368, 332443519/10000000, 166221761/5000000, 323089191/10000000, 172580771/5000000⟩⟩,
⟨1025447, 1303599, 13840639/1000000, 35201599/2500000, ⟨243065454395329, 107543788017368, 331243517/10000000, 517568/15625, 323089191/10000000, 86011803/2500000⟩⟩,
⟨1303599, 1657200, 140806393/10000000, 143206401/10000000, ⟨215579661797181, 107543788017368, 66008703/2000000, 165021759/5000000, 323089191/10000000, 342928729/10000000⟩⟩,
⟨1657200, 2106714, 71603199/5000000, 145606401/10000000, ⟨191202011959414, 107543788017368, 65768703/2000000, 164421759/5000000, 323089191/10000000, 341806081/10000000⟩⟩,
⟨2106714, 2678158, 72803199/5000000, 46252/3125, ⟨169580984057250, 107543788017368, 81910879/2500000, 327643519/10000000, 323089191/10000000, 340679251/10000000⟩⟩,
⟨2678158, 3404606, 148006397/10000000, 150406399/10000000, ⟨150404842248609, 107543788017368, 81610879/2500000, 326443519/10000000, 323089191/10000000, 5305441/156250⟩⟩,
⟨3404606, 4328103, 37601599/2500000, 47752/3125, ⟨133397120430119, 107543788017368, 65048703/2000000, 162621759/5000000, 323089191/10000000, 67682597/2000000⟩⟩,
⟨4328103, 5502097, 152806397/10000000, 48502/3125, ⟨118312635117584, 107543788017368, 64808703/2000000, 162021759/5000000, 323089191/10000000, 337273521/10000000⟩⟩,
⟨5502097, 6994537, 155206397/10000000, 157606401/10000000, ⟨104933887528437, 104933887528437, 64568703/2000000, 161421759/5000000, 64568703/2000000, 67223903/2000000⟩⟩,
⟨6994537, 8891799, 78803199/5000000, 160006401/10000000, ⟨93068010494765, 93068010494765, 64328703/2000000, 160821759/5000000, 64328703/2000000, 66983903/2000000⟩⟩,
⟨8891799, 11303692, 80003199/5000000, 162406401/10000000, ⟨82543920233385, 82543920233385, 64088703/2000000, 160221759/5000000, 64088703/2000000, 66743903/2000000⟩⟩,
⟨11303692, 14369809, 81203199/5000000, 164806401/10000000, ⟨73209889400898, 73209889400898, 63848703/2000000, 159621759/5000000, 63848703/2000000, 66503903/2000000⟩⟩,
⟨14369809, 18267608, 82403199/5000000, 167206401/10000000, ⟨64931346158022, 64931346158022, 63608703/2000000, 159021759/5000000, 63608703/2000000, 66263903/2000000⟩⟩,
⟨18267608, 23222681, 83603199/5000000, 169606401/10000000, ⟨57588938075117, 57588938075117, 63368703/2000000, 158421759/5000000, 63368703/2000000, 66023903/2000000⟩⟩,
⟨23222681, 29521813, 84803199/5000000, 172006401/10000000, ⟨51076806531055, 51076806531055, 63128703/2000000, 157821759/5000000, 63128703/2000000, 65783903/2000000⟩⟩,
⟨29521813, 37529580, 86003199/5000000, 174406401/10000000, ⟨45301063368870, 45301063368870, 62888703/2000000, 157221759/5000000, 62888703/2000000, 65543903/2000000⟩⟩,
⟨37529580, 47709447, 87203199/5000000, 176806401/10000000, ⟨40178438775040, 40178438775040, 62648703/2000000, 156621759/5000000, 62648703/2000000, 65303903/2000000⟩⟩,
⟨47709447, 60650594, 88403199/5000000, 179206401/10000000, ⟨35635078453530, 35635078453530, 62408703/2000000, 156021759/5000000, 62408703/2000000, 65063903/2000000⟩⟩,
⟨60650594, 77102017, 89603199/5000000, 181606401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨77102017, 115022693, 90803199/5000000, 185606401/10000000, ⟨25876377774538, 25876377774538, 61768703/2000000, 154421759/5000000, 61768703/2000000, 64423903/2000000⟩⟩,
⟨115022693, 201367066, 92803199/5000000, 191206401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨201367066, 569711129, 95603199/5000000, 201606401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨569711129, 3311410273, 100803199/5000000, 219206401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3311410273, 95332822434, 109603199/5000000, 252806401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨95332822434, 107543788017367, 126403199/5000000, 161544597/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨200823359/5000000,[]⟩,⟨198016001/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2753 bins0 (restrictWindow PackedActualS8Row224.row (224) (449/2)) (449/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨303268057357047360, 115586159118836, 402533933/10000000, 25158371/625000, 80952593/2500000, 403707093/10000000⟩, ⟨415835372, 2802, 99228999/5000000, 198458001/10000000, 39690443/5000000, 132833471/10000000⟩, 0, 1/20, 125243207908609484757770155209237902622549764277738010941220529063/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2802, 4181, 39690443/5000000, 83383059/10000000, ⟨4690148412811769, 115586159118837, 72168481/2000000, 45105301/1250000, 80952593/2500000, 370471607/10000000⟩⟩,
⟨4181, 6002, 5211441/625000, 43499241/5000000, ⟨3914521419390631, 115586159118837, 359034693/10000000, 44879337/1250000, 80952593/2500000, 368929541/10000000⟩⟩,
⟨6002, 8589, 86998479/10000000, 90582377/10000000, ⟨3272316995376813, 115586159118837, 71448549/2000000, 89310687/2500000, 80952593/2500000, 367392309/10000000⟩⟩,
⟨8589, 11829, 45291187/5000000, 11722887/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨11829, 16290, 93783093/10000000, 96983069/10000000, ⟨2376107729949844, 115586159118837, 442553/12500, 354042403/10000000, 80952593/2500000, 72925083/2000000⟩⟩,
⟨16290, 22433, 48491533/5000000, 20036577/2000000, ⟨2024804004862224, 115586159118837, 88110623/2500000, 70488499/2000000, 80952593/2500000, 363231819/10000000⟩⟩,
⟨22433, 30894, 50091441/5000000, 51691587/5000000, ⟨1725399223330551, 115586159118837, 350842347/10000000, 7016847/200000, 80952593/2500000, 361831057/10000000⟩⟩,
⟨30894, 39274, 103383171/10000000, 52891591/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨39274, 49927, 105783179/10000000, 54091587/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨49927, 63469, 108183171/10000000, 11058307/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨63469, 80685, 110583067/10000000, 112983081/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨80685, 102571, 56491539/5000000, 115383107/10000000, ⟨946922365857086, 115586159118837, 344842381/10000000, 21552649/625000, 80952593/2500000, 356516209/10000000⟩⟩,
⟨102571, 130394, 1802861/156250, 117783161/10000000, ⟨839842533014701, 115586159118837, 171821177/5000000, 343642357/10000000, 80952593/2500000, 44430159/1250000⟩⟩,
⟨130394, 165763, 58891579/5000000, 24036629/2000000, ⟨744874094158817, 115586159118837, 171221181/5000000, 68488473/2000000, 80952593/2500000, 88590589/2500000⟩⟩,
⟨165763, 210727, 60091571/5000000, 122583189/10000000, ⟨660642603634397, 115586159118837, 17062117/500000, 341242343/10000000, 80952593/2500000, 35327939/1000000⟩⟩,
⟨210727, 267886, 61291593/5000000, 124983169/10000000, ⟨585937994889432, 115586159118837, 340042349/10000000, 21252647/625000, 80952593/2500000, 70438483/2000000⟩⟩,
⟨267886, 340550, 62491583/5000000, 63691587/5000000, ⟨519680267776990, 115586159118837, 338842347/10000000, 6776847/200000, 80952593/2500000, 17555069/500000⟩⟩,
⟨340550, 432925, 127383171/10000000, 129783199/10000000, ⟨460914463501257, 115586159118837, 168821167/5000000, 337642337/10000000, 80952593/2500000, 35000627/1000000⟩⟩,
⟨432925, 550355, 32445799/2500000, 13218319/1000000, ⟨408794657216056, 115586159118837, 336442339/10000000, 168221171/5000000, 80952593/2500000, 348907099/10000000⟩⟩,
⟨550355, 699639, 132183187/10000000, 134583199/10000000, ⟨362568161297267, 115586159118837, 67048467/2000000, 167621169/5000000, 80952593/2500000, 86950957/2500000⟩⟩,
⟨699639, 889415, 33645799/2500000, 68491597/5000000, ⟨321569199503828, 115586159118837, 334042337/10000000, 16702117/500000, 80952593/2500000, 346696457/10000000⟩⟩,
⟨889415, 1130668, 136983191/10000000, 139383193/10000000, ⟨285206302808642, 115586159118837, 166421169/5000000, 332842341/10000000, 80952593/2500000, 69116993/2000000⟩⟩,
⟨1130668, 1437361, 13938319/1000000, 28356639/2000000, ⟨252955275261409, 115586159118837, 331642337/10000000, 16582117/500000, 80952593/2500000, 344469337/10000000⟩⟩,
⟨1437361, 1827245, 17722899/1250000, 144183201/10000000, ⟨224351138741901, 115586159118837, 165221167/5000000, 330442337/10000000, 80952593/2500000, 343349559/10000000⟩⟩,
⟨1827245, 2322883, 72091599/5000000, 73291599/5000000, ⟨198981637948515, 115586159118837, 65848467/2000000, 164621169/5000000, 80952593/2500000, 171112811/5000000⟩⟩,
⟨2322883, 2952964, 29316639/2000000, 148983201/10000000, ⟨176480852542655, 115586159118837, 164021167/5000000, 328042337/10000000, 80952593/2500000, 170548753/5000000⟩⟩,
⟨2952964, 3753953, 74491599/5000000, 151383201/10000000, ⟨156524474307531, 115586159118837, 326842333/10000000, 10213823/312500, 80952593/2500000, 169982599/5000000⟩⟩,
⟨3753953, 4772209, 75691599/5000000, 192229/12500, ⟨138824763278250, 115586159118837, 162821167/5000000, 325642337/10000000, 80952593/2500000, 169414343/5000000⟩⟩,
⟨4772209, 6066667, 153783197/10000000, 156183201/10000000, ⟨123126515984228, 115586159118837, 162221167/5000000, 324442337/10000000, 80952593/2500000, 21105497/625000⟩⟩,
⟨6066667, 7712245, 78091599/5000000, 198229/12500, ⟨109203425232912, 109203425232912, 161621167/5000000, 323242337/10000000, 161621167/5000000, 168259167/5000000⟩⟩,
⟨7712245, 9804186, 158583197/10000000, 160983201/10000000, ⟨96854744181580, 96854744181580, 322042333/10000000, 10063823/312500, 322042333/10000000, 335318333/10000000⟩⟩,
⟨9804186, 12463563, 80491599/5000000, 163383201/10000000, ⟨85902452428406, 85902452428406, 320842333/10000000, 10026323/312500, 320842333/10000000, 334118333/10000000⟩⟩,
⟨12463563, 15844294, 81691599/5000000, 165783201/10000000, ⟨76188640319280, 76188640319280, 319642333/10000000, 9988823/312500, 319642333/10000000, 332918333/10000000⟩⟩,
⟨15844294, 20142045, 82891599/5000000, 168183201/10000000, ⟨67573262622830, 67573262622830, 318442333/10000000, 9951323/312500, 318442333/10000000, 331718333/10000000⟩⟩,
⟨20142045, 25605558, 84091599/5000000, 170583201/10000000, ⟨59932107118346, 59932107118346, 317242333/10000000, 9913823/312500, 317242333/10000000, 330518333/10000000⟩⟩,
⟨25605558, 32551044, 85291599/5000000, 172983201/10000000, ⟨53155010497131, 53155010497131, 316042333/10000000, 9876323/312500, 316042333/10000000, 329318333/10000000⟩⟩,
⟨32551044, 38199004, 86491599/5000000, 174583201/10000000, ⟨49068259079771, 49068259079771, 315242333/10000000, 9851323/312500, 315242333/10000000, 328518333/10000000⟩⟩,
⟨38199004, 48560451, 87291599/5000000, 176983201/10000000, ⟨43519641941417, 43519641941417, 314042333/10000000, 9813823/312500, 314042333/10000000, 327318333/10000000⟩⟩,
⟨48560451, 61732432, 88491599/5000000, 179383201/10000000, ⟨38598459859270, 38598459859270, 312842333/10000000, 9776323/312500, 312842333/10000000, 326118333/10000000⟩⟩,
⟨61732432, 78477302, 89691599/5000000, 181783201/10000000, ⟨34233762815508, 34233762815508, 311642333/10000000, 9738823/312500, 311642333/10000000, 324918333/10000000⟩⟩,
⟨78477302, 117074377, 90891599/5000000, 185783201/10000000, ⟨28028234449879, 28028234449879, 309642333/10000000, 9676323/312500, 309642333/10000000, 322918333/10000000⟩⟩,
⟨117074377, 204958894, 92891599/5000000, 191383201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨204958894, 579873190, 95691599/5000000, 201783201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨579873190, 3370476614, 100891599/5000000, 219383201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3370476614, 97033294614, 109691599/5000000, 252983201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨97033294614, 115586159118836, 126491599/5000000, 2590483/80000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨25158371/625000,[]⟩,⟨198458001/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2802 bins1 (restrictWindow PackedActualS8Row224.row (449/2) (225)) (225) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨331404262549299328, 124229957175095, 12606911/312500, 80684231/2000000, 324531553/10000000, 101144233/2500000⟩, ⟨434627543, 2852, 99449999/5000000, 198900001/10000000, 19889439/2500000, 133140033/10000000⟩, 0, 1/20, 104879677050283368102003087174448924595464140373361049374507635023/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2852, 4255, 19889439/2500000, 41779251/5000000, ⟨5080521666910557, 124229957175096, 180820951/5000000, 72328381/2000000, 324531553/10000000, 185633597/5000000⟩⟩,
⟨4255, 5860, 83558499/10000000, 1735181/200000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5860, 8070, 86759047/10000000, 89959089/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨8070, 11114, 44979543/5000000, 9315961/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨11114, 15305, 93159607/10000000, 1927187/200000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨15305, 21078, 96359347/10000000, 99559853/10000000, ⟨2282671360382652, 124229957175096, 353641227/10000000, 35364123/1000000, 324531553/10000000, 182187587/5000000⟩⟩,
⟨21078, 29027, 1991197/200000, 102759819/10000000, ⟨1945167539662723, 124229957175096, 88010311/2500000, 352041247/10000000, 324531553/10000000, 362976211/10000000⟩⟩,
⟨29027, 39974, 12844977/1250000, 105959847/10000000, ⟨1657560107349527, 124229957175096, 35044123/1000000, 350441233/10000000, 324531553/10000000, 180785127/5000000⟩⟩,
⟨39974, 50817, 26489961/2500000, 13544983/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨50817, 64601, 108359861/10000000, 110759853/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨64601, 82125, 2215197/200000, 113159979/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨82125, 104401, 14144997/1250000, 115559947/10000000, ⟨1025665531277199, 124229957175096, 345641179/10000000, 172820591/5000000, 324531553/10000000, 357310271/10000000⟩⟩,
⟨104401, 132720, 14444993/1250000, 117959971/10000000, ⟨909682632974384, 124229957175096, 344441167/10000000, 34444117/1000000, 324531553/10000000, 356235339/10000000⟩⟩,
⟨132720, 168720, 3686249/312500, 3008999/250000, ⟨806816565778408, 124229957175096, 343241173/10000000, 42905147/1250000, 324531553/10000000, 355156423/10000000⟩⟩,
⟨168720, 214486, 120359957/10000000, 122759999/10000000, ⟨715580694036999, 124229957175096, 342041153/10000000, 85510289/2500000, 324531553/10000000, 88518367/2500000⟩⟩,
⟨214486, 272665, 30689999/2500000, 62579997/5000000, ⟨634663310712534, 124229957175096, 85210289/2500000, 340841159/10000000, 324531553/10000000, 176493253/5000000⟩⟩,
⟨272665, 346625, 125159991/10000000, 127559989/10000000, ⟨562895982153289, 124229957175096, 169820579/5000000, 339641161/10000000, 324531553/10000000, 175947751/5000000⟩⟩,
⟨346625, 440647, 63779993/5000000, 25991999/2000000, ⟨499243801178060, 124229957175096, 67688231/2000000, 169220579/5000000, 324531553/10000000, 350800439/10000000⟩⟩,
⟨440647, 560172, 16244999/1250000, 132359993/10000000, ⟨442789579312288, 124229957175096, 84310289/2500000, 337241159/10000000, 324531553/10000000, 34970131/1000000⟩⟩,
⟨560172, 712118, 13235999/1000000, 134759991/10000000, ⟨392719176424287, 124229957175096, 168020579/5000000, 336041161/10000000, 324531553/10000000, 3485981/100000⟩⟩,
⟨712118, 905280, 33689997/2500000, 137159997/10000000, ⟨348310548502230, 124229957175096, 167420577/5000000, 334841157/10000000, 324531553/10000000, 86872697/2500000⟩⟩,
⟨905280, 1150836, 68579997/5000000, 139559993/10000000, ⟨308923801611909, 124229957175096, 83410289/2500000, 333641159/10000000, 324531553/10000000, 34637937/1000000⟩⟩,
⟨1150836, 1463000, 13955999/1000000, 70979999/5000000, ⟨273990766287499, 124229957175096, 166220577/5000000, 332441157/10000000, 324531553/10000000, 13810553/400000⟩⟩,
⟨1463000, 1859838, 28391999/2000000, 144360001/10000000, ⟨243007977879063, 124229957175096, 5175643/156250, 66248231/2000000, 324531553/10000000, 344144141/10000000⟩⟩,
⟨1859838, 2364317, 72179999/5000000, 146759999/10000000, ⟨215528763618402, 124229957175096, 330041153/10000000, 82510289/2500000, 324531553/10000000, 171510153/5000000⟩⟩,
⟨2364317, 3005636, 36689999/2500000, 149159999/10000000, ⟨191156864432975, 124229957175096, 328841153/10000000, 82210289/2500000, 324531553/10000000, 341892303/10000000⟩⟩,
⟨3005636, 3820913, 37289999/2500000, 151560001/10000000, ⟨169540912183577, 124229957175096, 5119393/156250, 65528231/2000000, 324531553/10000000, 340760117/10000000⟩⟩,
⟨3820913, 4857332, 75779999/5000000, 3849/250, ⟨150369306139500, 124229957175096, 326441153/10000000, 81610289/2500000, 324531553/10000000, 339623737/10000000⟩⟩,
⟨4857332, 6174879, 153959997/10000000, 3909/250, ⟨133365612590485, 124229957175096, 325241153/10000000, 81310289/2500000, 324531553/10000000, 42310393/1250000⟩⟩,
⟨6174879, 7849810, 156359997/10000000, 3969/250, ⟨118284684966575, 118284684966575, 324041153/10000000, 81010289/2500000, 324041153/10000000, 337317153/10000000⟩⟩,
⟨7849810, 9979065, 158759997/10000000, 161160001/10000000, ⟨104909100729530, 104909100729530, 5044393/156250, 64568231/2000000, 5044393/156250, 10503661/312500⟩⟩,
⟨9979065, 12685878, 80579999/5000000, 163560001/10000000, ⟨93046025076168, 93046025076168, 5025643/156250, 64328231/2000000, 5025643/156250, 10466161/312500⟩⟩,
⟨12685878, 16126912, 81779999/5000000, 165960001/10000000, ⟨82524420245040, 82524420245040, 5006893/156250, 64088231/2000000, 5006893/156250, 10428661/312500⟩⟩,
⟨16126912, 20501323, 82979999/5000000, 168360001/10000000, ⟨73192595160068, 73192595160068, 4988143/156250, 63848231/2000000, 4988143/156250, 10391161/312500⟩⟩,
⟨20501323, 26062290, 84179999/5000000, 170760001/10000000, ⟨64916007771654, 64916007771654, 4969393/156250, 63608231/2000000, 4969393/156250, 10353661/312500⟩⟩,
⟨26062290, 33131664, 85379999/5000000, 173160001/10000000, ⟨57575333978349, 57575333978349, 4950643/156250, 63368231/2000000, 4950643/156250, 10316161/312500⟩⟩,
⟨33131664, 38880367, 86579999/5000000, 174760001/10000000, ⟨53148732544221, 53148732544221, 4938143/156250, 63208231/2000000, 4938143/156250, 10291161/312500⟩⟩,
⟨38880367, 49426634, 87379999/5000000, 177160001/10000000, ⟨47138696846824, 47138696846824, 4919393/156250, 62968231/2000000, 4919393/156250, 10253661/312500⟩⟩,
⟨49426634, 62833567, 88579999/5000000, 179560001/10000000, ⟨41808273419249, 41808273419249, 4900643/156250, 62728231/2000000, 4900643/156250, 10216161/312500⟩⟩,
⟨62833567, 79877119, 89779999/5000000, 181960001/10000000, ⟨37080612040569, 37080612040569, 4881893/156250, 62488231/2000000, 4881893/156250, 10178661/312500⟩⟩,
⟨79877119, 119162658, 90979999/5000000, 185960001/10000000, ⟨30359037535294, 30359037535294, 4850643/156250, 62088231/2000000, 4850643/156250, 10116161/312500⟩⟩,
⟨119162658, 225989704, 92979999/5000000, 192360001/10000000, ⟨22045185795876, 22045185795876, 4800643/156250, 61448231/2000000, 4800643/156250, 10016161/312500⟩⟩,
⟨225989704, 590216513, 96179999/5000000, 201960001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨590216513, 3430596535, 100979999/5000000, 219560001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3430596535, 98764098484, 109779999/5000000, 253160001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨98764098484, 124229957175095, 126579999/5000000, 81132889/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨80684231/2000000,[]⟩,⟨198900001/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2852 bins2 (restrictWindow PackedActualS8Row224.row (225) (451/2)) (451/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨362150851603009088, 133520158273093, 404308371/10000000, 202154187/5000000, 162626367/5000000, 40544677/1000000⟩, ⟨454268958, 2903, 99670999/5000000, 199342001/10000000, 39867499/5000000, 133447233/10000000⟩, 0, 1/20, 87827091319779834821600398692291540676006279041750700423183197169/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2903, 4331, 39867499/5000000, 83735539/10000000, ⟨5502948126069884, 133520158273094, 181220301/5000000, 72488121/2000000, 162626367/5000000, 372062103/10000000⟩⟩,
⟨4331, 6461, 5233471/625000, 17547079/2000000, ⟨4505465207250994, 133520158273094, 180220337/5000000, 360440677/10000000, 162626367/5000000, 370355163/10000000⟩⟩,
⟨6461, 8898, 2741731/312500, 4546791/500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨8898, 12254, 90935817/10000000, 47068039/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨12254, 16876, 3765443/400000, 97336479/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨16876, 23241, 24334119/2500000, 50268367/5000000, ⟨2375538675506598, 133520158273094, 70808001/2000000, 44255001/1250000, 162626367/5000000, 364820383/10000000⟩⟩,
⟨23241, 32006, 100536731/10000000, 25934197/2500000, ⟨2024295036969446, 133520158273094, 176219989/5000000, 352439981/10000000, 162626367/5000000, 9085489/250000⟩⟩,
⟨32006, 44076, 20747357/2000000, 26734177/2500000, ⟨1724997315680266, 133520158273094, 350840017/10000000, 17542001/500000, 162626367/5000000, 90502959/2500000⟩⟩,
⟨44076, 59868, 21387341/2000000, 859367/78125, ⟨1480103671056676, 133520158273094, 87327221/2500000, 349308887/10000000, 162626367/5000000, 360658127/10000000⟩⟩,
⟨59868, 77163, 109998973/10000000, 22507351/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨77163, 98093, 7033547/625000, 57468357/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨98093, 124701, 114936711/10000000, 117336743/10000000, ⟨1025544577594801, 133520158273094, 8641/250, 345640003/10000000, 162626367/5000000, 357388181/10000000⟩⟩,
⟨124701, 158526, 5866837/500000, 5986837/500000, ⟨909576560231617, 133520158273094, 344440001/10000000, 86110001/2500000, 162626367/5000000, 356310593/10000000⟩⟩,
⟨158526, 201527, 119736737/10000000, 30534197/2500000, ⟨806720124175488, 133520158273094, 171619989/5000000, 343239981/10000000, 162626367/5000000, 177614491/5000000⟩⟩,
⟨201527, 256191, 24427357/2000000, 124536787/10000000, ⟨715496603267070, 133520158273094, 171019989/5000000, 342039981/10000000, 162626367/5000000, 354143377/10000000⟩⟩,
⟨256191, 325683, 7783549/625000, 126936799/10000000, ⟨634588161442077, 133520158273094, 85209993/2500000, 13633599/400000, 162626367/5000000, 353053739/10000000⟩⟩,
⟨325683, 414024, 31734199/2500000, 64668397/5000000, ⟨562829370388447, 133520158273094, 13585599/400000, 169819989/5000000, 162626367/5000000, 87990017/2500000⟩⟩,
⟨414024, 526328, 129336791/10000000, 164671/12500, ⟨499184708901587, 133520158273094, 84609993/2500000, 13537599/400000, 162626367/5000000, 2741112/78125⟩⟩,
⟨526328, 669094, 131736797/10000000, 167671/12500, ⟨442737127561676, 133520158273094, 84309993/2500000, 13489599/400000, 162626367/5000000, 174880269/5000000⟩⟩,
⟨669094, 850585, 134136797/10000000, 68268399/5000000, ⟨392672647842149, 133520158273094, 336039973/10000000, 42004997/1250000, 162626367/5000000, 348654659/10000000⟩⟩,
⟨850585, 1081305, 27307359/2000000, 69468397/5000000, ⟨348269470152652, 133520158273094, 13393599/400000, 167419989/5000000, 162626367/5000000, 86886171/2500000⟩⟩,
⟨1081305, 1374609, 138936791/10000000, 176671/12500, ⟨308887205229263, 133520158273094, 333639971/10000000, 166819987/5000000, 162626367/5000000, 346430593/10000000⟩⟩,
⟨1374609, 1747470, 141336797/10000000, 143736797/10000000, ⟨273958415976246, 133520158273094, 332439973/10000000, 41554997/1250000, 162626367/5000000, 345312383/10000000⟩⟩,
⟨1747470, 2221470, 71868397/5000000, 73068399/5000000, ⟨242979304416101, 133520158273094, 82809993/2500000, 13249599/400000, 162626367/5000000, 344190031/10000000⟩⟩,
⟨2221470, 2824042, 29227359/2000000, 148536799/10000000, ⟨215503305061337, 133520158273094, 82509993/2500000, 13201599/400000, 162626367/5000000, 343063527/10000000⟩⟩,
⟨2824042, 3590061, 37134199/2500000, 150936799/10000000, ⟨191134285251906, 133520158273094, 82209993/2500000, 13153599/400000, 162626367/5000000, 42741607/1250000⟩⟩,
⟨3590061, 4563863, 37734199/2500000, 153336801/10000000, ⟨169520885098120, 133520158273094, 327639971/10000000, 163819987/5000000, 162626367/5000000, 170399001/5000000⟩⟩,
⟨4563863, 5801807, 76668399/5000000, 155736801/10000000, ⟨150351536937703, 133520158273094, 326439971/10000000, 163219987/5000000, 162626367/5000000, 42457369/1250000⟩⟩,
⟨5801807, 7375542, 77868399/5000000, 158136801/10000000, ⟨133349852782357, 133349852782357, 325239971/10000000, 162619987/5000000, 325239971/10000000, 338515971/10000000⟩⟩,
⟨7375542, 9376151, 79068399/5000000, 200671/12500, ⟨118270712823557, 118270712823557, 324039971/10000000, 162019987/5000000, 324039971/10000000, 337315971/10000000⟩⟩,
⟨9376151, 11919425, 160536797/10000000, 162936801/10000000, ⟨104896707833029, 104896707833029, 322839971/10000000, 161419987/5000000, 322839971/10000000, 336115971/10000000⟩⟩,
⟨11919425, 15152559, 81468399/5000000, 165336801/10000000, ⟨93035033625427, 93035033625427, 321639971/10000000, 160819987/5000000, 321639971/10000000, 334915971/10000000⟩⟩,
⟨15152559, 19262678, 82668399/5000000, 167736801/10000000, ⟨82514672126051, 82514672126051, 320439971/10000000, 160219987/5000000, 320439971/10000000, 333715971/10000000⟩⟩,
⟨19262678, 24487663, 83868399/5000000, 170136801/10000000, ⟨73183949098002, 73183949098002, 319239971/10000000, 159619987/5000000, 319239971/10000000, 332515971/10000000⟩⟩,
⟨24487663, 31129920, 85068399/5000000, 172536801/10000000, ⟨64908340910064, 64908340910064, 318039971/10000000, 159019987/5000000, 318039971/10000000, 331315971/10000000⟩⟩,
⟨31129920, 39573885, 86268399/5000000, 174936801/10000000, ⟨57568533593448, 57568533593448, 316839971/10000000, 158419987/5000000, 316839971/10000000, 330115971/10000000⟩⟩,
⟨39573885, 50308268, 87468399/5000000, 177336801/10000000, ⟨51058708794073, 51058708794073, 315639971/10000000, 157819987/5000000, 315639971/10000000, 328915971/10000000⟩⟩,
⟨50308268, 63954343, 88668399/5000000, 179736801/10000000, ⟨45285012283847, 45285012283847, 314439971/10000000, 157219987/5000000, 314439971/10000000, 327715971/10000000⟩⟩,
⟨63954343, 81301904, 89868399/5000000, 182136801/10000000, ⟨40164202920467, 40164202920467, 313239971/10000000, 156619987/5000000, 313239971/10000000, 326515971/10000000⟩⟩,
⟨81301904, 121288189, 91068399/5000000, 186136801/10000000, ⟨32883668016070, 32883668016070, 311239971/10000000, 155619987/5000000, 311239971/10000000, 324515971/10000000⟩⟩,
⟨121288189, 230020731, 93068399/5000000, 192536801/10000000, ⟨23878443882139, 23878443882139, 308039971/10000000, 154019987/5000000, 308039971/10000000, 321315971/10000000⟩⟩,
⟨230020731, 650778567, 96268399/5000000, 202936801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨650778567, 3782609680, 101468399/5000000, 220536801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3782609680, 108898272109, 110268399/5000000, 254136801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨108898272109, 133520158273093, 127068399/5000000, 325252737/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨202154187/5000000,[]⟩,⟨199342001/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2903 bins3 (restrictWindow PackedActualS8Row224.row (451/2) (226)) (226) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2753 bins0) (.leaf rules1 v1 2802 bins1)) (.split (.leaf rules2 v2 2852 bins2) (.leaf rules3 v3 2903 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job8 entry :=
  priceJob pe _ _ _ 226 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 33).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row224.row 224 226) 226 entry=true
    exact (windowNode PackedActualS8Row224.row (224) (225) (226) entry (.split (.leaf rules0 v0 2753 bins0) (.leaf rules1 v1 2802 bins1)) (.split (.leaf rules2 v2 2852 bins2) (.leaf rules3 v3 2903 bins3)) (by decide +kernel) (windowNode PackedActualS8Row224.row (224) (449/2) (225) entry (.leaf rules0 v0 2753 bins0) (.leaf rules1 v1 2802 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row224.row (225) (451/2) (226) entry (.leaf rules2 v2 2852 bins2) (.leaf rules3 v3 2903 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon224J8K0End5MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon224J8K12End17MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨899/3200, 181/640, 3826726119/1953125000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨223072140056847744, 162809187145088, 79892543/2000000, 199731359/5000000, 163617999/5000000, 40234033/1000000⟩, ⟨397855725, 2753, 99007999/5000000, 198016001/10000000, 4950279/625000, 33131923/2500000⟩, 0, 1/20, 231481801734912912018470938016962216397935643912407669540327677657/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2753, 4449, 4950279/625000, 21001087/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4449, 7191, 16800869/2000000, 88805857/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7191, 11621, 44402927/5000000, 23401423/2500000, ⟨2069300597430758, 162809187145089, 352659869/10000000, 11020621/312500, 163617999/5000000, 181931601/5000000⟩⟩,
⟨11621, 18781, 93605689/10000000, 98406011/10000000, ⟨1627743528539946, 162809187145089, 35025971/1000000, 350259713/10000000, 163617999/5000000, 361735651/10000000⟩⟩,
⟨18781, 28019, 12300751/1250000, 102406383/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨28019, 41799, 5120319/500000, 53203139/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨41799, 62357, 4256251/400000, 55203157/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨62357, 89997, 110406311/10000000, 57037659/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨89997, 128109, 22815063/2000000, 117606369/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨128109, 176423, 58803183/5000000, 120806399/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨176423, 242957, 30201599/2500000, 124006399/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨242957, 334582, 31001599/2500000, 63603187/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨334582, 460763, 127206371/10000000, 16300799/1250000, ⟨328629491706807, 162809187145089, 334259519/10000000, 167129761/5000000, 163617999/5000000, 347145139/10000000⟩⟩,
⟨460763, 634530, 130406389/10000000, 41752/3125, ⟨280039474326303, 162809187145089, 66531903/2000000, 166329759/5000000, 163617999/5000000, 172823191/5000000⟩⟩,
⟨634530, 873829, 133606397/10000000, 136806401/10000000, ⟨238633882368648, 162809187145089, 66211903/2000000, 165529759/5000000, 163617999/5000000, 13765611/400000⟩⟩,
⟨873829, 1110854, 68403199/5000000, 69603199/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1110854, 1412172, 27841279/2000000, 141606397/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1412172, 1795223, 70803197/5000000, 45002/3125, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1795223, 2282176, 144006397/10000000, 146406401/10000000, ⟨147662686938873, 147662686938873, 65251903/2000000, 163129759/5000000, 65251903/2000000, 67907103/2000000⟩⟩,
⟨2282176, 2901214, 73203199/5000000, 46502/3125, ⟨130965061577824, 130965061577824, 65011903/2000000, 162529759/5000000, 65011903/2000000, 67667103/2000000⟩⟩,
⟨2901214, 3688166, 148806397/10000000, 47252/3125, ⟨116155586970094, 116155586970094, 64771903/2000000, 161929759/5000000, 64771903/2000000, 67427103/2000000⟩⟩,
⟨3688166, 4688578, 151206397/10000000, 48002/3125, ⟨103020762755290, 103020762755290, 64531903/2000000, 161329759/5000000, 64531903/2000000, 67187103/2000000⟩⟩,
⟨4688578, 5960351, 153606397/10000000, 156006401/10000000, ⟨91371218351028, 91371218351028, 64291903/2000000, 160729759/5000000, 64291903/2000000, 66947103/2000000⟩⟩,
⟨5960351, 7577091, 78003199/5000000, 158406401/10000000, ⟨81039001655296, 81039001655296, 64051903/2000000, 160129759/5000000, 64051903/2000000, 66707103/2000000⟩⟩,
⟨7577091, 9632371, 79203199/5000000, 160806401/10000000, ⟨71875144857579, 71875144857579, 63811903/2000000, 159529759/5000000, 63811903/2000000, 66467103/2000000⟩⟩,
⟨9632371, 12245143, 80403199/5000000, 163206401/10000000, ⟨63747536035788, 63747536035788, 63571903/2000000, 158929759/5000000, 63571903/2000000, 66227103/2000000⟩⟩,
⟨12245143, 15566628, 81603199/5000000, 165606401/10000000, ⟨56538991836406, 56538991836406, 63331903/2000000, 158329759/5000000, 63331903/2000000, 65987103/2000000⟩⟩,
⟨15566628, 19789063, 82803199/5000000, 168006401/10000000, ⟨50145586847567, 50145586847567, 63091903/2000000, 157729759/5000000, 63091903/2000000, 65747103/2000000⟩⟩,
⟨19789063, 25156830, 84003199/5000000, 170406401/10000000, ⟨44475145365877, 44475145365877, 62851903/2000000, 157129759/5000000, 62851903/2000000, 65507103/2000000⟩⟩,
⟨25156830, 29521813, 85203199/5000000, 172006401/10000000, ⟨41055734032192, 41055734032192, 62691903/2000000, 156729759/5000000, 62691903/2000000, 65347103/2000000⟩⟩,
⟨29521813, 34644169, 86003199/5000000, 173606401/10000000, ⟨37899218917357, 37899218917357, 62531903/2000000, 156329759/5000000, 62531903/2000000, 65187103/2000000⟩⟩,
⟨34644169, 44041370, 86803199/5000000, 176006401/10000000, ⟨33613591947915, 33613591947915, 62291903/2000000, 155729759/5000000, 62291903/2000000, 64947103/2000000⟩⟩,
⟨44041370, 55987555, 88003199/5000000, 178406401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨55987555, 83523617, 89203199/5000000, 182406401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨83523617, 158400944, 91203199/5000000, 188806401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨158400944, 448150647, 94403199/5000000, 199206401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨448150647, 2821797697, 99603199/5000000, 217606401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2821797697, 95332822434, 108803199/5000000, 252806401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨95332822434, 162809187145088, 126403199/5000000, 327236001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨199731359/5000000,[]⟩,⟨198016001/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2753 bins0 (restrictWindow PackedActualS8Row224.row (224) (449/2)) (449/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨243649225893303648, 175146476792973, 200172529/5000000, 400345061/10000000, 81991609/2500000, 403208289/10000000⟩, ⟨415835372, 2802, 99228999/5000000, 198458001/10000000, 39690443/5000000, 132833471/10000000⟩, 0, 1/20, 194033827073200825155979660740595295184926205513589081096312277867/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2802, 4529, 39690443/5000000, 42091283/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4529, 7319, 84182563/10000000, 88982291/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7319, 11829, 5561393/625000, 11722887/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨11829, 19116, 93783093/10000000, 98582811/10000000, ⟨1762245965575895, 175146476792974, 175526827/5000000, 351053657/10000000, 81991609/2500000, 72505301/2000000⟩⟩,
⟨19116, 28518, 12322851/1250000, 102582909/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨28518, 42545, 51291453/5000000, 53291589/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨42545, 63469, 4263327/400000, 11058307/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨63469, 89997, 110583067/10000000, 57037659/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨89997, 130394, 22815063/2000000, 117783161/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨130394, 179569, 58891579/5000000, 2419663/200000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨179569, 247290, 120983147/10000000, 31045793/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨247290, 340550, 124183169/10000000, 63691587/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨340550, 468982, 127383171/10000000, 65291599/5000000, ⟨355784438476786, 175146476792974, 16752673/500000, 335053463/10000000, 81991609/2500000, 173967893/5000000⟩⟩,
⟨468982, 645848, 26116639/2000000, 33445799/2500000, ⟨303179530716616, 175146476792974, 333453461/10000000, 41681683/1250000, 81991609/2500000, 173218551/5000000⟩⟩,
⟨645848, 889415, 133783193/10000000, 68491597/5000000, ⟨258352584881676, 175146476792974, 165926731/5000000, 66370693/2000000, 81991609/2500000, 344931081/10000000⟩⟩,
⟨889415, 1130668, 136983191/10000000, 139383193/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1130668, 1437361, 13938319/1000000, 28356639/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1437361, 1827245, 17722899/1250000, 144183201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1827245, 2322883, 72091599/5000000, 73291599/5000000, ⟨159864254994909, 159864254994909, 16352673/500000, 327053463/10000000, 16352673/500000, 17016473/500000⟩⟩,
⟨2322883, 2952964, 29316639/2000000, 148983201/10000000, ⟨141786851809401, 141786851809401, 325853459/10000000, 162926731/5000000, 325853459/10000000, 339129459/10000000⟩⟩,
⟨2952964, 3753953, 74491599/5000000, 151383201/10000000, ⟨125753656124379, 125753656124379, 162326729/5000000, 324653461/10000000, 162326729/5000000, 168964729/5000000⟩⟩,
⟨3753953, 4772209, 75691599/5000000, 192229/12500, ⟨111533494171278, 111533494171278, 323453459/10000000, 161726731/5000000, 323453459/10000000, 336729459/10000000⟩⟩,
⟨4772209, 6066667, 153783197/10000000, 156183201/10000000, ⟨98921332394651, 98921332394651, 322253459/10000000, 161126731/5000000, 322253459/10000000, 335529459/10000000⟩⟩,
⟨6066667, 7712245, 78091599/5000000, 198229/12500, ⟨87735352858381, 87735352858381, 321053459/10000000, 160526731/5000000, 321053459/10000000, 334329459/10000000⟩⟩,
⟨7712245, 9804186, 158583197/10000000, 160983201/10000000, ⟨77814273120603, 77814273120603, 159926729/5000000, 319853461/10000000, 159926729/5000000, 166564729/5000000⟩⟩,
⟨9804186, 12463563, 80491599/5000000, 163383201/10000000, ⟨69015069436989, 69015069436989, 159326729/5000000, 318653461/10000000, 159326729/5000000, 165964729/5000000⟩⟩,
⟨12463563, 15844294, 81691599/5000000, 165783201/10000000, ⟨61210875281206, 61210875281206, 158726729/5000000, 317453461/10000000, 158726729/5000000, 165364729/5000000⟩⟩,
⟨15844294, 20142045, 82891599/5000000, 168183201/10000000, ⟨54289176620252, 54289176620252, 158126729/5000000, 316253461/10000000, 158126729/5000000, 164764729/5000000⟩⟩,
⟨20142045, 25605558, 84091599/5000000, 170583201/10000000, ⟨48150179853421, 48150179853421, 157526729/5000000, 315053461/10000000, 157526729/5000000, 164164729/5000000⟩⟩,
⟨25605558, 30048400, 85291599/5000000, 172183201/10000000, ⟨44448218600289, 44448218600289, 314253459/10000000, 157126731/5000000, 314253459/10000000, 327529459/10000000⟩⟩,
⟨30048400, 35262125, 86091599/5000000, 173783201/10000000, ⟨41030876608423, 41030876608423, 156726729/5000000, 313453461/10000000, 156726729/5000000, 163364729/5000000⟩⟩,
⟨35262125, 44826946, 86891599/5000000, 176183201/10000000, ⟨36391123180969, 36391123180969, 156126729/5000000, 312253461/10000000, 156126729/5000000, 162764729/5000000⟩⟩,
⟨44826946, 56986217, 88091599/5000000, 178583201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨56986217, 85013446, 89291599/5000000, 182583201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨85013446, 161226376, 91291599/5000000, 188983201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨161226376, 494135337, 94491599/5000000, 200183201/10000000, ⟨10960795615668, 10960795615668, 150126729/5000000, 300253461/10000000, 150126729/5000000, 156764729/5000000⟩⟩,
⟨494135337, 3111342058, 100091599/5000000, 218583201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3111342058, 105114913189, 109291599/5000000, 253783201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨105114913189, 175146476792973, 126891599/5000000, 327966439/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨400345061/10000000,[]⟩,⟨198458001/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2802 bins1 (restrictWindow PackedActualS8Row224.row (449/2) (225)) (225) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨266124426220493216, 188418656655132, 200613701/5000000, 80245481/2000000, 328696873/10000000, 202038123/5000000⟩, ⟨434627543, 2852, 99449999/5000000, 198900001/10000000, 19889439/2500000, 133140033/10000000⟩, 0, 1/20, 5082624984785470997090187985842937531859077750976533389561631449/312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2852, 4610, 19889439/2500000, 84359833/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4610, 7450, 8435983/1000000, 17831939/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7450, 12040, 22289923/2500000, 93959899/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨12040, 19457, 11744987/1250000, 98759623/10000000, ⟨1907861299922632, 188418656655133, 351847591/10000000, 175923797/5000000, 328696873/10000000, 363317353/10000000⟩⟩,
⟨19457, 29027, 4937981/500000, 102759819/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨29027, 43303, 12844977/1250000, 106759773/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨43303, 64601, 10675977/1000000, 110759853/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨64601, 96374, 2215197/200000, 114759919/10000000, ⟨857244674315958, 188418656655133, 343847443/10000000, 171923723/5000000, 328696873/10000000, 178055457/5000000⟩⟩,
⟨96374, 143774, 28689979/2500000, 118759981/10000000, ⟨701850413767045, 188418656655133, 341847413/10000000, 42730927/1250000, 328696873/10000000, 11071301/312500⟩⟩,
⟨143774, 197995, 59379989/5000000, 30489993/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨197995, 272665, 121959969/10000000, 62579997/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨272665, 375494, 125159991/10000000, 128359979/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨375494, 517104, 16044997/1250000, 65779997/5000000, ⟨370080148312004, 188418656655133, 167723703/5000000, 335447409/10000000, 328696873/10000000, 34835247/1000000⟩⟩,
⟨517104, 712118, 131559991/10000000, 134759991/10000000, ⟨315361560795106, 188418656655133, 20865463/625000, 333847411/10000000, 328696873/10000000, 86713007/2500000⟩⟩,
⟨712118, 980678, 33689997/2500000, 34489999/2500000, ⟨268733322594580, 188418656655133, 66449481/2000000, 20765463/625000, 328696873/10000000, 345344253/10000000⟩⟩,
⟨980678, 1246686, 137959993/10000000, 28071999/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1246686, 1584849, 17544999/1250000, 71379999/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1584849, 2014738, 28551999/2000000, 145159999/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2014738, 2561234, 36289999/2500000, 147559999/10000000, ⟨166287693284001, 166287693284001, 327447403/10000000, 163723703/5000000, 327447403/10000000, 340723403/10000000⟩⟩,
⟨2561234, 3255967, 36889999/2500000, 3749/250, ⟨147483943272038, 147483943272038, 326247403/10000000, 163123703/5000000, 326247403/10000000, 339523403/10000000⟩⟩,
⟨3255967, 4139145, 149959997/10000000, 3809/250, ⟨130806527835077, 130806527835077, 325047403/10000000, 162523703/5000000, 325047403/10000000, 338323403/10000000⟩⟩,
⟨4139145, 5261885, 152359997/10000000, 3869/250, ⟨116014977989824, 116014977989824, 323847403/10000000, 161923703/5000000, 323847403/10000000, 337123403/10000000⟩⟩,
⟨5261885, 6689167, 154759997/10000000, 157160001/10000000, ⟨102896053678017, 102896053678017, 322647403/10000000, 161323703/5000000, 322647403/10000000, 335923403/10000000⟩⟩,
⟨6689167, 8503598, 78579999/5000000, 159560001/10000000, ⟨91260612140749, 91260612140749, 160723701/5000000, 64289481/2000000, 160723701/5000000, 167361701/5000000⟩⟩,
⟨8503598, 10810192, 79779999/5000000, 161960001/10000000, ⟨80940900972282, 80940900972282, 160123701/5000000, 64049481/2000000, 160123701/5000000, 166761701/5000000⟩⟩,
⟨10810192, 13742448, 80979999/5000000, 164360001/10000000, ⟨71788137657917, 71788137657917, 159523701/5000000, 63809481/2000000, 159523701/5000000, 166161701/5000000⟩⟩,
⟨13742448, 17470075, 82179999/5000000, 166760001/10000000, ⟨63670367028322, 63670367028322, 158923701/5000000, 63569481/2000000, 158923701/5000000, 165561701/5000000⟩⟩,
⟨17470075, 22208818, 83379999/5000000, 169160001/10000000, ⟨56470549730448, 56470549730448, 158323701/5000000, 63329481/2000000, 158323701/5000000, 164961701/5000000⟩⟩,
⟨22208818, 28232941, 84579999/5000000, 171560001/10000000, ⟨50084884639357, 50084884639357, 157723701/5000000, 63089481/2000000, 157723701/5000000, 164361701/5000000⟩⟩,
⟨28232941, 35891103, 85779999/5000000, 173960001/10000000, ⟨44421307297674, 44421307297674, 157123701/5000000, 62849481/2000000, 157123701/5000000, 163761701/5000000⟩⟩,
⟨35891103, 45626534, 86979999/5000000, 176360001/10000000, ⟨39398165351261, 39398165351261, 156523701/5000000, 62609481/2000000, 156523701/5000000, 163161701/5000000⟩⟩,
⟨45626534, 62833567, 88179999/5000000, 179560001/10000000, ⟨33572901837109, 33572901837109, 155723701/5000000, 62289481/2000000, 155723701/5000000, 162361701/5000000⟩⟩,
⟨62833567, 93736667, 89779999/5000000, 183560001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨93736667, 177769797, 91779999/5000000, 189960001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨177769797, 502949336, 94979999/5000000, 200360001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨502949336, 3166839739, 100179999/5000000, 218760001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3166839739, 106989870638, 109379999/5000000, 253960001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨106989870638, 188418656655132, 126979999/5000000, 82174219/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨80245481/2000000,[]⟩,⟨198900001/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2852 bins2 (restrictWindow PackedActualS8Row224.row (225) (451/2)) (451/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨290672830876140224, 202696570469346, 201054873/5000000, 402109749/10000000, 329427311/10000000, 202472101/5000000⟩, ⟨454268958, 2903, 99670999/5000000, 199342001/10000000, 39867499/5000000, 133447233/10000000⟩, 0, 1/20, 136332262145450802733939764404330300427719729476169040874937613751/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2903, 4692, 39867499/5000000, 5283509/625000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4692, 7583, 84536141/10000000, 89336643/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7583, 12254, 279177/31250, 47068039/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨12254, 19804, 3765443/400000, 49468197/5000000, ⟨2065513231765970, 202696570469347, 7052831/200000, 352641553/10000000, 329427311/10000000, 364108223/10000000⟩⟩,
⟨19804, 29545, 98936391/10000000, 1029367/100000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨29545, 44076, 102936697/10000000, 26734177/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨44076, 65754, 21387341/2000000, 110936759/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨65754, 98093, 27734189/2500000, 57468357/5000000, ⟨928080038561265, 202696570469347, 344641389/10000000, 21540087/625000, 329427311/10000000, 89225369/2500000⟩⟩,
⟨98093, 146338, 114936711/10000000, 14867093/1250000, ⟨759846526726318, 202696570469347, 171320687/5000000, 342641377/10000000, 329427311/10000000, 177536097/5000000⟩⟩,
⟨146338, 201527, 118936741/10000000, 30534197/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨201527, 277528, 24427357/2000000, 125336773/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨277528, 382192, 12533677/1000000, 25707357/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨382192, 526328, 64268391/5000000, 164671/12500, ⟨400660199539072, 202696570469347, 336241347/10000000, 6724827/200000, 329427311/10000000, 174571569/5000000⟩⟩,
⟨526328, 724820, 131736797/10000000, 33734197/2500000, ⟨341420312950324, 202696570469347, 334641353/10000000, 83660339/2500000, 329427311/10000000, 86910693/2500000⟩⟩,
⟨724820, 998171, 26987357/2000000, 172671/12500, ⟨290939016375602, 202696570469347, 166520673/5000000, 333041349/10000000, 329427311/10000000, 173067541/5000000⟩⟩,
⟨998171, 1268924, 138136797/10000000, 175671/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1268924, 1613118, 140536797/10000000, 142936797/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1613118, 2050675, 71468397/5000000, 145336797/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2050675, 2606919, 72668397/5000000, 73868399/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2606919, 3314044, 29547359/2000000, 150136799/10000000, ⟨159670727912523, 159670727912523, 327041347/10000000, 6540827/200000, 327041347/10000000, 340317347/10000000⟩⟩,
⟨3314044, 4212976, 37534199/2500000, 190671/12500, ⟨141615225329789, 141615225329789, 325841347/10000000, 6516827/200000, 325841347/10000000, 339117347/10000000⟩⟩,
⟨4212976, 5355742, 152536797/10000000, 193671/12500, ⟨125601439375239, 125601439375239, 324641347/10000000, 6492827/200000, 324641347/10000000, 337917347/10000000⟩⟩,
⟨5355742, 6808483, 154936797/10000000, 196671/12500, ⟨111398479101289, 111398479101289, 161720673/5000000, 323441349/10000000, 161720673/5000000, 168358673/5000000⟩⟩,
⟨6808483, 8655279, 157336797/10000000, 159736801/10000000, ⟨98801583332035, 98801583332035, 161120673/5000000, 322241349/10000000, 161120673/5000000, 167758673/5000000⟩⟩,
⟨8655279, 11003016, 79868399/5000000, 162136801/10000000, ⟨87629143734036, 87629143734036, 160520673/5000000, 321041349/10000000, 160520673/5000000, 167158673/5000000⟩⟩,
⟨11003016, 13987575, 81068399/5000000, 164536801/10000000, ⟨77720077710117, 77720077710117, 159920673/5000000, 319841349/10000000, 159920673/5000000, 166558673/5000000⟩⟩,
⟨13987575, 17781692, 82268399/5000000, 166936801/10000000, ⟨68931526880493, 68931526880493, 159320673/5000000, 318641349/10000000, 159320673/5000000, 165958673/5000000⟩⟩,
⟨17781692, 22604962, 83468399/5000000, 169336801/10000000, ⟨61136778364263, 61136778364263, 158720673/5000000, 317441349/10000000, 158720673/5000000, 165358673/5000000⟩⟩,
⟨22604962, 28736538, 84668399/5000000, 171736801/10000000, ⟨54223458860270, 54223458860270, 158120673/5000000, 316241349/10000000, 158120673/5000000, 164758673/5000000⟩⟩,
⟨28736538, 36531300, 85868399/5000000, 174136801/10000000, ⟨48091893493872, 48091893493872, 157520673/5000000, 315041349/10000000, 157520673/5000000, 164158673/5000000⟩⟩,
⟨36531300, 46440384, 87068399/5000000, 176536801/10000000, ⟨42653683219237, 42653683219237, 156920673/5000000, 313841349/10000000, 156920673/5000000, 163558673/5000000⟩⟩,
⟨46440384, 63954343, 88268399/5000000, 179736801/10000000, ⟨36347071002434, 36347071002434, 156120673/5000000, 312241349/10000000, 156120673/5000000, 162758673/5000000⟩⟩,
⟨63954343, 95408668, 89868399/5000000, 183736801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨95408668, 180940716, 91868399/5000000, 190136801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨180940716, 511920552, 95068399/5000000, 200536801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨511920552, 3491788827, 100268399/5000000, 219736801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3491788827, 117968089868, 109868399/5000000, 254936801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨117968089868, 202696570469346, 127468399/5000000, 164713657/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨402109749/10000000,[]⟩,⟨199342001/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2903 bins3 (restrictWindow PackedActualS8Row224.row (451/2) (226)) (226) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2753 bins0) (.leaf rules1 v1 2802 bins1)) (.split (.leaf rules2 v2 2852 bins2) (.leaf rules3 v3 2903 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job8 entry :=
  priceJob pe _ _ _ 226 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 33).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row224.row 224 226) 226 entry=true
    exact (windowNode PackedActualS8Row224.row (224) (225) (226) entry (.split (.leaf rules0 v0 2753 bins0) (.leaf rules1 v1 2802 bins1)) (.split (.leaf rules2 v2 2852 bins2) (.leaf rules3 v3 2903 bins3)) (by decide +kernel) (windowNode PackedActualS8Row224.row (224) (449/2) (225) entry (.leaf rules0 v0 2753 bins0) (.leaf rules1 v1 2802 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row224.row (225) (451/2) (226) entry (.leaf rules2 v2 2852 bins2) (.leaf rules3 v3 2903 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon224J8K12End17MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon224J8K18End23MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨181/640, 911/3200, 19546450293/10000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨199995570171189376, 202548402782603, 79674143/2000000, 199185359/5000000, 164709999/5000000, 100517453/2500000⟩, ⟨397855725, 2753, 99007999/5000000, 198016001/10000000, 4950279/625000, 33131923/2500000⟩, 0, 1/20, 287982945169203210492602293069157737711014873933375867726594537233/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2753, 4820, 4950279/625000, 42402647/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4820, 8439, 84805291/10000000, 5650387/625000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨8439, 13638, 90406189/10000000, 47603077/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨13638, 22040, 95206151/10000000, 781298/78125, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨22040, 35619, 100006141/10000000, 52403173/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨35619, 57563, 104806343/10000000, 54803177/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨57563, 89997, 109606351/10000000, 57037659/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨89997, 138779, 22815063/2000000, 59203191/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨138779, 207034, 118406379/10000000, 24481277/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨207034, 308858, 61203191/5000000, 126406371/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨308858, 460763, 3950199/312500, 16300799/1250000, ⟨294633128781666, 202548402782604, 333167519/10000000, 166583761/5000000, 164709999/5000000, 346253829/10000000⟩⟩,
⟨460763, 634530, 130406389/10000000, 41752/3125, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨634530, 873829, 133606397/10000000, 136806401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨873829, 1203374, 68403199/5000000, 43752/3125, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1203374, 1657200, 140006397/10000000, 143206401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1657200, 2282176, 71603199/5000000, 146406401/10000000, ⟨132387142831120, 132387142831120, 65033503/2000000, 162583759/5000000, 65033503/2000000, 67688703/2000000⟩⟩,
⟨2282176, 3142848, 73203199/5000000, 149606401/10000000, ⟨112812880294672, 112812880294672, 64713503/2000000, 161783759/5000000, 64713503/2000000, 67368703/2000000⟩⟩,
⟨3142848, 3995343, 74803199/5000000, 152006401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3995343, 5079076, 76003199/5000000, 154406401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5079076, 6456771, 77203199/5000000, 156806401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6456771, 8208165, 78403199/5000000, 159206401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨8208165, 10434623, 79603199/5000000, 161606401/10000000, ⟨61913020903811, 61913020903811, 63513503/2000000, 158783759/5000000, 63513503/2000000, 66168703/2000000⟩⟩,
⟨10434623, 13265006, 80803199/5000000, 164006401/10000000, ⟨54911922757496, 54911922757496, 63273503/2000000, 158183759/5000000, 63273503/2000000, 65928703/2000000⟩⟩,
⟨13265006, 16863127, 82003199/5000000, 166406401/10000000, ⟨48702507388887, 48702507388887, 63033503/2000000, 157583759/5000000, 63033503/2000000, 65688703/2000000⟩⟩,
⟨16863127, 21437236, 83203199/5000000, 168806401/10000000, ⟨43195248992116, 43195248992116, 62793503/2000000, 156983759/5000000, 62793503/2000000, 65448703/2000000⟩⟩,
⟨21437236, 27252068, 84403199/5000000, 171206401/10000000, ⟨38310749135507, 38310749135507, 62553503/2000000, 156383759/5000000, 62553503/2000000, 65208703/2000000⟩⟩,
⟨27252068, 34644169, 85603199/5000000, 173606401/10000000, ⟨33978586005801, 33978586005801, 62313503/2000000, 155783759/5000000, 62313503/2000000, 64968703/2000000⟩⟩,
⟨34644169, 47709447, 86803199/5000000, 176806401/10000000, ⟨28954641023379, 28954641023379, 61993503/2000000, 154983759/5000000, 61993503/2000000, 64648703/2000000⟩⟩,
⟨47709447, 71174132, 88403199/5000000, 180806401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨71174132, 134980381, 90403199/5000000, 187206401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨134980381, 413695188, 93603199/5000000, 198406401/10000000, ⟨9832866473380, 9832866473380, 59833503/2000000, 149583759/5000000, 59833503/2000000, 62488703/2000000⟩⟩,
⟨413695188, 2821797697, 99203199/5000000, 217606401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2821797697, 103272813667, 108803199/5000000, 253606401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨103272813667, 202548402782603, 126803199/5000000, 329420001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨199185359/5000000,[]⟩,⟨198016001/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2753 bins0 (restrictWindow PackedActualS8Row224.row (224) (449/2)) (449/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨218390739662413216, 218003285564292, 399250621/10000000, 6238291/156250, 330155311/10000000, 402936769/10000000⟩, ⟨415835372, 2802, 99228999/5000000, 198458001/10000000, 39690443/5000000, 132833471/10000000⟩, 0, 1/20, 120756102512328774165600855048787221698813768426276601088589900659/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2802, 4906, 39690443/5000000, 663923/78125, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4906, 8589, 84982141/10000000, 90582377/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨8589, 13881, 45291187/5000000, 23845691/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨13881, 22433, 95382761/10000000, 20036577/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨22433, 36254, 50091441/5000000, 104983051/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨36254, 58590, 13122881/1250000, 21956639/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨58590, 89997, 13722899/1250000, 57037659/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨89997, 141254, 22815063/2000000, 118583151/10000000, ⟨581077208812238, 218003285564293, 169979523/5000000, 339959049/10000000, 330155311/10000000, 352656463/10000000⟩⟩,
⟨141254, 210727, 29645787/2500000, 122583189/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨210727, 314368, 61291593/5000000, 126583197/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨314368, 468982, 63291597/5000000, 65291599/5000000, ⟨318901184251442, 218003285564293, 333959023/10000000, 166979513/5000000, 330155311/10000000, 2776341/80000⟩⟩,
⟨468982, 645848, 26116639/2000000, 33445799/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨645848, 889415, 133783193/10000000, 68491597/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨889415, 1224839, 136983191/10000000, 140183201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1224839, 1686759, 70091599/5000000, 35845799/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1686759, 2322883, 143383193/10000000, 73291599/5000000, ⟨143291540393432, 143291540393432, 325959023/10000000, 162979513/5000000, 325959023/10000000, 339235023/10000000⟩⟩,
⟨2322883, 3198907, 29316639/2000000, 149783199/10000000, ⟨122104989909172, 122104989909172, 162179511/5000000, 12974361/400000, 162179511/5000000, 168817511/5000000⟩⟩,
⟨3198907, 4405304, 37445799/2500000, 191229/12500, ⟨104051004563124, 104051004563124, 161379511/5000000, 12910361/400000, 161379511/5000000, 168017511/5000000⟩⟩,
⟨4405304, 5600239, 152983197/10000000, 194229/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5600239, 7119300, 155383197/10000000, 157783201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7119300, 9050404, 78891599/5000000, 160183201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9050404, 11505318, 80091599/5000000, 162583201/10000000, ⟨64385030505743, 64385030505743, 317959021/10000000, 19872439/625000, 317959021/10000000, 331235021/10000000⟩⟩,
⟨11505318, 14626126, 81291599/5000000, 164983201/10000000, ⟨57104398850399, 57104398850399, 316759021/10000000, 19797439/625000, 316759021/10000000, 330035021/10000000⟩⟩,
⟨14626126, 18593451, 82491599/5000000, 167383201/10000000, ⟨50647057345388, 50647057345388, 315559021/10000000, 19722439/625000, 315559021/10000000, 328835021/10000000⟩⟩,
⟨18593451, 23636909, 83691599/5000000, 169783201/10000000, ⟨44919910015194, 44919910015194, 314359021/10000000, 19647439/625000, 314359021/10000000, 327635021/10000000⟩⟩,
⟨23636909, 30048400, 84891599/5000000, 172183201/10000000, ⟨39840386527822, 39840386527822, 313159021/10000000, 19572439/625000, 313159021/10000000, 326435021/10000000⟩⟩,
⟨30048400, 38199004, 86091599/5000000, 174583201/10000000, ⟨35335252541160, 35335252541160, 311959021/10000000, 19497439/625000, 311959021/10000000, 325235021/10000000⟩⟩,
⟨38199004, 48560451, 87291599/5000000, 176983201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨48560451, 72443680, 88491599/5000000, 180983201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨72443680, 137388055, 90491599/5000000, 187383201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨137388055, 421074358, 93691599/5000000, 198583201/10000000, ⟨10642773550154, 10642773550154, 299959021/10000000, 18747439/625000, 299959021/10000000, 313235021/10000000⟩⟩,
⟨421074358, 2872130713, 99291599/5000000, 217783201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2872130713, 105114913189, 108891599/5000000, 253783201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨105114913189, 218003285564292, 126891599/5000000, 165077657/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨6238291/156250,[]⟩,⟨198458001/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2802 bins1 (restrictWindow PackedActualS8Row224.row (449/2) (225)) (225) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨238477857931910240, 234637409448422, 400130527/10000000, 40013053/1000000, 330890623/10000000, 403803723/10000000⟩, ⟨434627543, 2852, 99449999/5000000, 198900001/10000000, 19889439/2500000, 133140033/10000000⟩, 0, 1/20, 101270137961819863310552551851165227335207162828387465398137585789/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2852, 4994, 19889439/2500000, 42579963/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4994, 8742, 85159923/10000000, 2836217/312500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨8742, 14129, 90758941/10000000, 95559849/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨14129, 22833, 47779923/5000000, 100359623/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨22833, 36901, 5017981/500000, 105159941/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨36901, 59874, 52579969/5000000, 54999989/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨59874, 96374, 4399999/400000, 114759919/10000000, ⟨768189063130294, 234637409448423, 42843821/1250000, 342750571/10000000, 330890623/10000000, 177646931/5000000⟩⟩,
⟨96374, 143774, 28689979/2500000, 118759981/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨143774, 214486, 59379989/5000000, 122759999/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨214486, 319975, 30689999/2500000, 126759983/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨319975, 477347, 6337999/500000, 130759991/10000000, ⟨345168347500689, 234637409448423, 83687633/2500000, 66950107/2000000, 330890623/10000000, 347831429/10000000⟩⟩,
⟨477347, 657368, 32689997/2500000, 66979997/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨657368, 905280, 133959991/10000000, 137159997/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨905280, 1246686, 68579997/5000000, 28071999/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1246686, 1716846, 17544999/1250000, 35889999/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1716846, 2364317, 143559993/10000000, 146759999/10000000, ⟨155094075963443, 155094075963443, 5105477/156250, 326750531/10000000, 5105477/156250, 10625829/312500⟩⟩,
⟨2364317, 3255967, 36689999/2500000, 3749/250, ⟨132162445102750, 132162445102750, 5080477/156250, 325150531/10000000, 5080477/156250, 10575829/312500⟩⟩,
⟨3255967, 4483883, 149959997/10000000, 153160001/10000000, ⟨112621401146176, 112621401146176, 323550527/10000000, 32355053/1000000, 323550527/10000000, 336826527/10000000⟩⟩,
⟨4483883, 5700132, 76579999/5000000, 3889/250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5700132, 7246288, 155559997/10000000, 3949/250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7246288, 9211838, 157959997/10000000, 160360001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9211838, 11710541, 80179999/5000000, 162760001/10000000, ⟨69688253835946, 69688253835946, 318750527/10000000, 31875053/1000000, 318750527/10000000, 332026527/10000000⟩⟩,
⟨11710541, 14887016, 81379999/5000000, 165160001/10000000, ⟨61807935064911, 61807935064911, 317550527/10000000, 31755053/1000000, 317550527/10000000, 330826527/10000000⟩⟩,
⟨14887016, 18925106, 82579999/5000000, 167560001/10000000, ⟨54818721398801, 54818721398801, 316350527/10000000, 31635053/1000000, 316350527/10000000, 329626527/10000000⟩⟩,
⟨18925106, 24058525, 83779999/5000000, 169960001/10000000, ⟨48619844244730, 48619844244730, 315150527/10000000, 31515053/1000000, 315150527/10000000, 328426527/10000000⟩⟩,
⟨24058525, 30584380, 84979999/5000000, 172360001/10000000, ⟨43121933112961, 43121933112961, 313950527/10000000, 31395053/1000000, 313950527/10000000, 327226527/10000000⟩⟩,
⟨30584380, 38880367, 86179999/5000000, 174760001/10000000, ⟨38245723791970, 38245723791970, 312750527/10000000, 31275053/1000000, 312750527/10000000, 326026527/10000000⟩⟩,
⟨38880367, 53543234, 87379999/5000000, 177960001/10000000, ⟨32590855643977, 32590855643977, 311150527/10000000, 31115053/1000000, 311150527/10000000, 324426527/10000000⟩⟩,
⟨53543234, 79877119, 88979999/5000000, 181960001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨79877119, 151485428, 90979999/5000000, 188360001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨151485428, 464280753, 94179999/5000000, 199560001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨464280753, 3166839739, 99779999/5000000, 218760001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3166839739, 115900743235, 109379999/5000000, 254760001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨115900743235, 234637409448422, 127379999/5000000, 165445313/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨40013053/1000000,[]⟩,⟨198900001/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2852 bins2 (restrictWindow PackedActualS8Row224.row (225) (451/2)) (451/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨260412546849304160, 252540753090761, 401010433/10000000, 100252609/2500000, 20726621/625000, 101167669/2500000⟩, ⟨454268958, 2903, 99670999/5000000, 199342001/10000000, 39867499/5000000, 133447233/10000000⟩, 0, 1/20, 33971420506086521191336705329629458278284145939078568016876371733/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2903, 5083, 39867499/5000000, 85336571/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5083, 8898, 10667071/1250000, 4546791/500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨8898, 15579, 90935817/10000000, 96536793/10000000, ⟨2086373780693402, 252540753090762, 176371019/5000000, 352742041/10000000, 20726621/625000, 182222013/5000000⟩⟩,
⟨15579, 25176, 9653679/1000000, 50668233/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨25176, 40687, 101336463/10000000, 106136641/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨40687, 65754, 53068319/5000000, 110936759/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨65754, 98093, 27734189/2500000, 57468357/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨98093, 146338, 114936711/10000000, 14867093/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨146338, 218311, 118936741/10000000, 122936761/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨218311, 325683, 61468379/5000000, 126936799/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨325683, 485862, 31734199/2500000, 130936801/10000000, ⟨373598770414987, 252540753090762, 167771017/5000000, 335542037/10000000, 20726621/625000, 348620229/10000000⟩⟩,
⟨485862, 669094, 65468399/5000000, 167671/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨669094, 921428, 134136797/10000000, 137336801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨921428, 1268924, 68668399/5000000, 175671/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1268924, 1747470, 140536797/10000000, 143736797/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1747470, 2406490, 71868397/5000000, 183671/12500, ⟨167868756869213, 167868756869213, 163771017/5000000, 327542037/10000000, 163771017/5000000, 170409017/5000000⟩⟩,
⟨2406490, 3314044, 146936797/10000000, 150136799/10000000, ⟨143048322705812, 143048322705812, 65188407/2000000, 162971019/5000000, 65188407/2000000, 67843607/2000000⟩⟩,
⟨3314044, 4563863, 37534199/2500000, 153336801/10000000, ⟨121897726422969, 121897726422969, 162171017/5000000, 324342037/10000000, 162171017/5000000, 168809017/5000000⟩⟩,
⟨4563863, 5801807, 76668399/5000000, 155736801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5801807, 7375542, 77868399/5000000, 158136801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7375542, 9376151, 79068399/5000000, 200671/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9376151, 11919425, 160536797/10000000, 162936801/10000000, ⟨75428288300287, 75428288300287, 319542033/10000000, 79885509/2500000, 319542033/10000000, 332818033/10000000⟩⟩,
⟨11919425, 15152559, 81468399/5000000, 165336801/10000000, ⟨66898890187247, 66898890187247, 318342033/10000000, 79585509/2500000, 318342033/10000000, 331618033/10000000⟩⟩,
⟨15152559, 19262678, 82668399/5000000, 167736801/10000000, ⟨59333992521810, 59333992521810, 317142033/10000000, 79285509/2500000, 317142033/10000000, 330418033/10000000⟩⟩,
⟨19262678, 24487663, 83868399/5000000, 170136801/10000000, ⟨52624530603042, 52624530603042, 315942033/10000000, 78985509/2500000, 315942033/10000000, 329218033/10000000⟩⟩,
⟨24487663, 31129920, 85068399/5000000, 172536801/10000000, ⟨46673772250801, 46673772250801, 157371017/5000000, 314742037/10000000, 157371017/5000000, 164009017/5000000⟩⟩,
⟨31129920, 39573885, 86268399/5000000, 174936801/10000000, ⟨41395922127731, 41395922127731, 313542033/10000000, 78385509/2500000, 313542033/10000000, 326818033/10000000⟩⟩,
⟨39573885, 54498296, 87468399/5000000, 178136801/10000000, ⟨35275277857225, 35275277857225, 311942033/10000000, 77985509/2500000, 311942033/10000000, 325218033/10000000⟩⟩,
⟨54498296, 81301904, 89068399/5000000, 182136801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨81301904, 154187507, 91068399/5000000, 188536801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨154187507, 472562230, 94268399/5000000, 199736801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨472562230, 3223327345, 99868399/5000000, 218936801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3223327345, 117968089868, 109468399/5000000, 254936801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨117968089868, 252540753090761, 127468399/5000000, 331625939/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨100252609/2500000,[]⟩,⟨199342001/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2903 bins3 (restrictWindow PackedActualS8Row224.row (451/2) (226)) (226) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2753 bins0) (.leaf rules1 v1 2802 bins1)) (.split (.leaf rules2 v2 2852 bins2) (.leaf rules3 v3 2903 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job8 entry :=
  priceJob pe _ _ _ 226 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 33).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row224.row 224 226) 226 entry=true
    exact (windowNode PackedActualS8Row224.row (224) (225) (226) entry (.split (.leaf rules0 v0 2753 bins0) (.leaf rules1 v1 2802 bins1)) (.split (.leaf rules2 v2 2852 bins2) (.leaf rules3 v3 2903 bins3)) (by decide +kernel) (windowNode PackedActualS8Row224.row (224) (449/2) (225) entry (.leaf rules0 v0 2753 bins0) (.leaf rules1 v1 2802 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row224.row (225) (451/2) (226) entry (.leaf rules2 v2 2852 bins2) (.leaf rules3 v3 2903 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon224J8K18End23MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon224J8K24End29MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨911/3200, 917/3200, 24380870411/12500000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨179306246301783680, 251987349050664, 79455743/2000000, 198639359/5000000, 165801999/5000000, 401763757/10000000⟩, ⟨397855725, 2753, 99007999/5000000, 198016001/10000000, 4950279/625000, 33131923/2500000⟩, 0, 1/20, 44784393463520256770164725201763654066748375267836461364706403751/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2753, 5222, 4950279/625000, 85606359/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5222, 9903, 21401589/2500000, 23001483/2500000, ⟨1801822597709573, 251987349050665, 1405103/40000, 351275753/10000000, 165801999/5000000, 45390581/1250000⟩⟩,
⟨9903, 17337, 92005929/10000000, 3050187/312500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨17337, 30352, 97605981/10000000, 51603089/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨30352, 53137, 4128247/400000, 108806289/10000000, ⟨777851875454251, 251987349050665, 342875571/10000000, 171437787/5000000, 165801999/5000000, 355466001/10000000⟩⟩,
⟨53137, 89997, 54403143/5000000, 57037659/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨89997, 150337, 22815063/2000000, 119206349/10000000, ⟨462447545904065, 251987349050665, 337675541/10000000, 42209443/1250000, 165801999/5000000, 43828327/1250000⟩⟩,
⟨150337, 242957, 59603173/5000000, 124006399/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨242957, 362449, 31001599/2500000, 16000799/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨362449, 540710, 128006389/10000000, 26401277/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨540710, 806645, 66003191/5000000, 136006391/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨806645, 1203374, 34001597/2500000, 43752/3125, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1203374, 1795223, 140006397/10000000, 45002/3125, ⟨133824681065368, 133824681065368, 81318879/2500000, 325275519/10000000, 81318879/2500000, 84637879/2500000⟩⟩,
⟨1795223, 2472251, 144006397/10000000, 73603199/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2472251, 3404606, 29441279/2000000, 150406399/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3404606, 4688578, 37601599/2500000, 48002/3125, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4688578, 6456771, 153606397/10000000, 156806401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6456771, 8891799, 78403199/5000000, 160006401/10000000, ⟨60131301015499, 60131301015499, 63455103/2000000, 158637759/5000000, 63455103/2000000, 66110303/2000000⟩⟩,
⟨8891799, 12245143, 80003199/5000000, 163206401/10000000, ⟨51240515264039, 51240515264039, 63135103/2000000, 157837759/5000000, 63135103/2000000, 65790303/2000000⟩⟩,
⟨12245143, 15566628, 81603199/5000000, 165606401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨15566628, 19789063, 82803199/5000000, 168006401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨19789063, 25156830, 84003199/5000000, 170406401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨25156830, 31980599, 85203199/5000000, 172806401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨31980599, 44041370, 86403199/5000000, 176006401/10000000, ⟨27018734815403, 27018734815403, 61855103/2000000, 154637759/5000000, 61855103/2000000, 64510303/2000000⟩⟩,
⟨44041370, 65702004, 88003199/5000000, 180006401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨65702004, 124602596, 90003199/5000000, 186406401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨124602596, 381888790, 93203199/5000000, 197606401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨381888790, 2604847580, 98803199/5000000, 216806401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2604847580, 103272813667, 108403199/5000000, 253606401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨103272813667, 251987349050664, 126803199/5000000, 331604001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨198639359/5000000,[]⟩,⟨198016001/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2753 bins0 (restrictWindow PackedActualS8Row224.row (224) (449/2)) (449/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨195750735490463552, 271346780061136, 398156183/10000000, 199078093/5000000, 166172093/5000000, 402629633/10000000⟩, ⟨415835372, 2802, 99228999/5000000, 198458001/10000000, 39690443/5000000, 132833471/10000000⟩, 0, 1/20, 300608126199912868980939368362669263080422398923304804311982904599/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2802, 5315, 39690443/5000000, 21445721/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5315, 10080, 85782881/10000000, 92183087/10000000, ⟨1949723994636844, 271346780061137, 352064641/10000000, 88016161/2500000, 166172093/5000000, 363911793/10000000⟩⟩,
⟨10080, 17646, 23045771/2500000, 48891323/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨17646, 30894, 97782643/10000000, 51691587/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨30894, 54085, 103383171/10000000, 108983123/10000000, ⟨841714842576897, 271346780061137, 343664623/10000000, 171832313/5000000, 166172093/5000000, 356252823/10000000⟩⟩,
⟨54085, 87406, 1362289/125000, 56891597/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨87406, 141254, 113783191/10000000, 118583151/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨141254, 228278, 29645787/2500000, 30845799/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨228278, 368914, 123383193/10000000, 12818319/1000000, ⟨322285550182273, 271346780061137, 334064589/10000000, 20879037/625000, 166172093/5000000, 347258827/10000000⟩⟩,
⟨368914, 550355, 128183187/10000000, 13218319/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨550355, 821034, 132183187/10000000, 170229/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨821034, 1224839, 136183197/10000000, 140183201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1224839, 1827245, 70091599/5000000, 144183201/10000000, ⟨144812153312755, 144812153312755, 40758073/1250000, 326064587/10000000, 40758073/1250000, 42417573/1250000⟩⟩,
⟨1827245, 2516350, 72091599/5000000, 147383201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2516350, 3465335, 73691599/5000000, 188229/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3465335, 4772209, 150583197/10000000, 192229/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4772209, 6571942, 153783197/10000000, 156983201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6571942, 9050404, 78491599/5000000, 160183201/10000000, ⟨65068293877333, 65068293877333, 39758073/1250000, 318064587/10000000, 39758073/1250000, 41417573/1250000⟩⟩,
⟨9050404, 12463563, 80091599/5000000, 163383201/10000000, ⟨55447541656184, 55447541656184, 316464583/10000000, 158232293/5000000, 316464583/10000000, 329740583/10000000⟩⟩,
⟨12463563, 15844294, 81691599/5000000, 165783201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨15844294, 20142045, 82891599/5000000, 168183201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨20142045, 25605558, 84091599/5000000, 170583201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨25605558, 32551044, 85291599/5000000, 172983201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨32551044, 44826946, 86491599/5000000, 176183201/10000000, ⟨29237068584483, 29237068584483, 310064583/10000000, 155032293/5000000, 310064583/10000000, 323340583/10000000⟩⟩,
⟨44826946, 66873945, 88091599/5000000, 180183201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨66873945, 126825159, 90091599/5000000, 186583201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨126825159, 388700623, 93291599/5000000, 197783201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨388700623, 2872130713, 98891599/5000000, 217783201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2872130713, 113869626077, 108891599/5000000, 254583201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨113869626077, 271346780061136, 127291599/5000000, 332344189/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨199078093/5000000,[]⟩,⟨198458001/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2802 bins1 (restrictWindow PackedActualS8Row224.row (449/2) (225)) (225) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨213703377519627712, 292193537996792, 99758413/2500000, 79806731/2000000, 333084373/10000000, 403495507/10000000⟩, ⟨434627543, 2852, 99449999/5000000, 198900001/10000000, 19889439/2500000, 133140033/10000000⟩, 0, 1/20, 63055759041254379483315350050868057616215114821419728766379329089/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2852, 5409, 19889439/2500000, 85958197/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5409, 10259, 42979097/5000000, 23089777/2500000, ⟨2109885420883500, 292193537996793, 352854099/10000000, 176427051/5000000, 333084373/10000000, 7293989/200000⟩⟩,
⟨10259, 17961, 18471821/2000000, 48979791/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨17961, 31445, 97959579/10000000, 51779977/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨31445, 55050, 103559951/10000000, 109159973/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨55050, 88965, 10915997/1000000, 22791997/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨88965, 143774, 56979991/5000000, 118759981/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨143774, 232349, 59379989/5000000, 3088999/250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨232349, 375494, 123559957/10000000, 128359979/10000000, ⟨348746522046351, 292193537996793, 334853663/10000000, 167426833/5000000, 333084373/10000000, 87011417/2500000⟩⟩,
⟨375494, 560172, 16044997/1250000, 132359993/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨560172, 835679, 13235999/1000000, 3409/250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨835679, 1246686, 136359997/10000000, 28071999/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1246686, 1859838, 17544999/1250000, 144360001/10000000, ⟨156701743174608, 156701743174608, 81713413/2500000, 65370731/2000000, 81713413/2500000, 85032413/2500000⟩⟩,
⟨1859838, 2561234, 72179999/5000000, 147559999/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2561234, 3527147, 36889999/2500000, 3769/250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3527147, 4857332, 150759997/10000000, 3849/250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4857332, 6689167, 153959997/10000000, 157160001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6689167, 9211838, 78579999/5000000, 160360001/10000000, ⟨70410631623093, 70410631623093, 79713413/2500000, 63770731/2000000, 79713413/2500000, 83032413/2500000⟩⟩,
⟨9211838, 12685878, 80179999/5000000, 163560001/10000000, ⟨59999982108242, 59999982108242, 79313413/2500000, 63450731/2000000, 79313413/2500000, 82632413/2500000⟩⟩,
⟨12685878, 16126912, 81779999/5000000, 165960001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨16126912, 20501323, 82979999/5000000, 168360001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨20501323, 26062290, 84179999/5000000, 170760001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨26062290, 33131664, 85379999/5000000, 173160001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨33131664, 45626534, 86579999/5000000, 176360001/10000000, ⟨31637535581440, 31637535581440, 77713413/2500000, 62170731/2000000, 77713413/2500000, 81032413/2500000⟩⟩,
⟨45626534, 68066790, 88179999/5000000, 180360001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨68066790, 139838675, 90179999/5000000, 187560001/10000000, ⟨18071647050399, 18071647050399, 76313413/2500000, 61050731/2000000, 76313413/2500000, 79632413/2500000⟩⟩,
⟨139838675, 428585153, 93779999/5000000, 198760001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨428585153, 2923361530, 99379999/5000000, 217960001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2923361530, 115900743235, 108979999/5000000, 254760001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨115900743235, 292193537996792, 127379999/5000000, 41635547/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨79806731/2000000,[]⟩,⟨198900001/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2852 bins2 (restrictWindow PackedActualS8Row224.row (225) (451/2)) (451/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨233302487721796576, 314641889717089, 399911121/10000000, 99977781/2500000, 333824561/10000000, 20218069/500000⟩, ⟨454268958, 2903, 99670999/5000000, 199342001/10000000, 39867499/5000000, 133447233/10000000⟩, 0, 1/20, 211625882428714814870640072540425982243501279438282895666042521/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2903, 5506, 39867499/5000000, 43067969/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5506, 10442, 17227187/2000000, 23133979/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨10442, 18282, 92535913/10000000, 24534181/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨18282, 32006, 98136721/10000000, 25934197/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨32006, 56032, 20747357/2000000, 6833549/625000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨56032, 89997, 109336781/10000000, 57037659/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨89997, 146338, 22815063/2000000, 14867093/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨146338, 236494, 118936741/10000000, 123736783/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨236494, 382192, 6186839/500000, 25707357/2000000, ⟨377379733653315, 314641889717090, 335642729/10000000, 83910683/2500000, 333824561/10000000, 348832503/10000000⟩⟩,
⟨382192, 570164, 64268391/5000000, 26507359/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨570164, 850585, 16567099/1250000, 68268399/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨850585, 1268924, 27307359/2000000, 175671/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1268924, 1893012, 140536797/10000000, 144536799/10000000, ⟨169567526935200, 169567526935200, 163821361/5000000, 13105709/400000, 163821361/5000000, 170459361/5000000⟩⟩,
⟨1893012, 2606919, 36134199/2500000, 73868399/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2606919, 3590061, 29547359/2000000, 150936799/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3590061, 4943973, 37734199/2500000, 192671/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4943973, 6808483, 154136797/10000000, 196671/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6808483, 9376151, 157336797/10000000, 200671/12500, ⟨76191596414118, 76191596414118, 319642721/10000000, 79910681/2500000, 319642721/10000000, 332918721/10000000⟩⟩,
⟨9376151, 12912159, 160536797/10000000, 163736801/10000000, ⟨64926192801413, 64926192801413, 318042721/10000000, 79510681/2500000, 318042721/10000000, 331318721/10000000⟩⟩,
⟨12912159, 17781692, 81868399/5000000, 166936801/10000000, ⟨55326452958149, 55326452958149, 316442721/10000000, 79110681/2500000, 316442721/10000000, 329718721/10000000⟩⟩,
⟨17781692, 22604962, 83468399/5000000, 169336801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨22604962, 28736538, 84668399/5000000, 171736801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨28736538, 36531300, 85868399/5000000, 174136801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨36531300, 50308268, 87068399/5000000, 177336801/10000000, ⟨32892712329110, 32892712329110, 311242721/10000000, 77810681/2500000, 311242721/10000000, 324518721/10000000⟩⟩,
⟨50308268, 75051117, 88668399/5000000, 181336801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨75051117, 142333008, 90668399/5000000, 187736801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨142333008, 436229919, 93868399/5000000, 198936801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨436229919, 2975506162, 99468399/5000000, 218136801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2975506162, 117968089868, 109068399/5000000, 254936801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨117968089868, 314641889717089, 127468399/5000000, 83456141/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨99977781/2500000,[]⟩,⟨199342001/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2903 bins3 (restrictWindow PackedActualS8Row224.row (451/2) (226)) (226) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2753 bins0) (.leaf rules1 v1 2802 bins1)) (.split (.leaf rules2 v2 2852 bins2) (.leaf rules3 v3 2903 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job8 entry :=
  priceJob pe _ _ _ 226 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 33).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row224.row 224 226) 226 entry=true
    exact (windowNode PackedActualS8Row224.row (224) (225) (226) entry (.split (.leaf rules0 v0 2753 bins0) (.leaf rules1 v1 2802 bins1)) (.split (.leaf rules2 v2 2852 bins2) (.leaf rules3 v3 2903 bins3)) (by decide +kernel) (windowNode PackedActualS8Row224.row (224) (449/2) (225) entry (.leaf rules0 v0 2753 bins0) (.leaf rules1 v1 2802 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row224.row (225) (451/2) (226) entry (.leaf rules2 v2 2852 bins2) (.leaf rules3 v3 2903 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon224J8K24End29MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon224J8K66End71MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨953/3200, 959/3200, 7521071103/3906250000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨83487357829836464, 1162326505881545, 77926943/2000000, 194817359/5000000, 173445999/5000000, 398656901/10000000⟩, ⟨36962261, 36962261, 87127039/5000000, 174254081/10000000, 87127039/5000000, 93765039/5000000⟩, 0, 1/20, 165259368039183755037674857181986083501289499269784195831573185943/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2753, 3500, 4950279/625000, 1275081/156250, ⟨1411193913718393, 1162326505881546, 348832123/10000000, 174416063/5000000, 173445999/5000000, 362019361/10000000⟩⟩,
⟨3500, 4449, 81605181/10000000, 21001087/2500000, ⟨1251669051353733, 1162326505881546, 347632541/10000000, 10863517/312500, 173445999/5000000, 72175089/2000000⟩⟩,
⟨4449, 5656, 16800869/2000000, 21601181/2500000, ⟨1110110004281711, 1110110004281711, 173216177/5000000, 346432357/10000000, 173216177/5000000, 179854177/5000000⟩⟩,
⟨5656, 7191, 86404721/10000000, 88805857/10000000, ⟨984523467324058, 984523467324058, 345231787/10000000, 34523179/1000000, 345231787/10000000, 358507787/10000000⟩⟩,
⟨7191, 9142, 44402927/5000000, 45603173/5000000, ⟨873172618640365, 873172618640365, 172015771/5000000, 68806309/2000000, 172015771/5000000, 178653771/5000000⟩⟩,
⟨9142, 11621, 91206343/10000000, 23401423/2500000, ⟨774459954484543, 774459954484543, 342831869/10000000, 2678374/78125, 342831869/10000000, 356107869/10000000⟩⟩,
⟨11621, 14774, 93605689/10000000, 96006243/10000000, ⟨686865446966672, 686865446966672, 170815797/5000000, 341631597/10000000, 170815797/5000000, 177453797/5000000⟩⟩,
⟨14774, 18781, 600039/62500, 98406011/10000000, ⟨609202056284497, 609202056284497, 34043171/1000000, 340431713/10000000, 34043171/1000000, 35370771/1000000⟩⟩,
⟨18781, 23876, 12300751/1250000, 25201573/2500000, ⟨540306176013555, 540306176013555, 339231569/10000000, 84807893/2500000, 339231569/10000000, 352507569/10000000⟩⟩,
⟨23876, 30352, 100806289/10000000, 51603089/5000000, ⟨479211310811874, 479211310811874, 169015813/5000000, 338031629/10000000, 169015813/5000000, 175653813/5000000⟩⟩,
⟨30352, 38585, 4128247/400000, 10560619/1000000, ⟨425022052874566, 425022052874566, 16841581/500000, 336831623/10000000, 16841581/500000, 17505381/500000⟩⟩,
⟨38585, 49052, 105606187/10000000, 27001591/2500000, ⟨376957472746715, 376957472746715, 335631533/10000000, 20976971/625000, 335631533/10000000, 348907533/10000000⟩⟩,
⟨49052, 59868, 108006361/10000000, 859367/78125, ⟨341211250129051, 341211250129051, 83658807/2500000, 334635231/10000000, 83658807/2500000, 86977807/2500000⟩⟩,
⟨59868, 73177, 109998973/10000000, 56003183/5000000, ⟨308626644053636, 308626644053636, 83407883/2500000, 66726307/2000000, 83407883/2500000, 86726883/2500000⟩⟩,
⟨73177, 89997, 112006363/10000000, 57037659/5000000, ⟨278295831068590, 278295831068590, 332597057/10000000, 16629853/500000, 332597057/10000000, 345873057/10000000⟩⟩,
⟨89997, 109167, 22815063/2000000, 58003171/5000000, ⟨252682420862951, 252682420862951, 41453943/1250000, 331631547/10000000, 41453943/1250000, 43113443/1250000⟩⟩,
⟨109167, 138779, 116006339/10000000, 59203191/5000000, ⟨224108763813553, 224108763813553, 13217261/400000, 41303941/1250000, 13217261/400000, 13748301/400000⟩⟩,
⟨138779, 162858, 118406379/10000000, 120006341/10000000, ⟨206878885724037, 206878885724037, 65926309/2000000, 82407887/2500000, 65926309/2000000, 68581509/2000000⟩⟩,
⟨162858, 191116, 60003169/5000000, 3040159/250000, ⟨190973097984886, 190973097984886, 65766307/2000000, 164415769/5000000, 65766307/2000000, 68421507/2000000⟩⟩,
⟨191116, 224277, 121606357/10000000, 123206373/10000000, ⟨176290271987026, 176290271987026, 328031529/10000000, 82007883/2500000, 328031529/10000000, 341307529/10000000⟩⟩,
⟨224277, 263192, 12320637/1000000, 15600799/1250000, ⟨162736276462689, 162736276462689, 327231519/10000000, 163615761/5000000, 327231519/10000000, 340507519/10000000⟩⟩,
⟨263192, 334582, 124806389/10000000, 63603187/5000000, ⟨144334260180143, 144334260180143, 40753941/1250000, 326031531/10000000, 40753941/1250000, 42413441/1250000⟩⟩,
⟨334582, 425338, 127206371/10000000, 32401599/2500000, ⟨128012867110478, 128012867110478, 324831517/10000000, 2030197/62500, 324831517/10000000, 338107517/10000000⟩⟩,
⟨425338, 540710, 129606393/10000000, 26401277/2000000, ⟨113537287962193, 113537287962193, 323631523/10000000, 161815763/5000000, 323631523/10000000, 336907523/10000000⟩⟩,
⟨540710, 687378, 66003191/5000000, 67203199/5000000, ⟨100698477155719, 100698477155719, 80607879/2500000, 322431519/10000000, 80607879/2500000, 83926879/2500000⟩⟩,
⟨687378, 873829, 26881279/2000000, 136806401/10000000, ⟨89311521925406, 89311521925406, 64246303/2000000, 160615759/5000000, 64246303/2000000, 66901503/2000000⟩⟩,
⟨873829, 1110854, 68403199/5000000, 69603199/5000000, ⟨79212227356476, 79212227356476, 80007879/2500000, 320031519/10000000, 80007879/2500000, 83326879/2500000⟩⟩,
⟨1110854, 1412172, 27841279/2000000, 141606397/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1412172, 1795223, 70803197/5000000, 45002/3125, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1795223, 2282176, 144006397/10000000, 146406401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2282176, 2901214, 73203199/5000000, 46502/3125, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2901214, 3995343, 148806397/10000000, 152006401/10000000, ⟨41768000193099, 41768000193099, 62726303/2000000, 156815759/5000000, 62726303/2000000, 65381503/2000000⟩⟩,
⟨3995343, 5502097, 76003199/5000000, 48502/3125, ⟨35592344443423, 35592344443423, 62406303/2000000, 156015759/5000000, 62406303/2000000, 65061503/2000000⟩⟩,
⟨5502097, 7577091, 155206397/10000000, 158406401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7577091, 10434623, 79203199/5000000, 161606401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨10434623, 14369809, 80803199/5000000, 164806401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨14369809, 21437236, 82403199/5000000, 168806401/10000000, ⟨18031685432166, 18031685432166, 61046303/2000000, 152615759/5000000, 61046303/2000000, 63701503/2000000⟩⟩,
⟨21437236, 31980599, 84403199/5000000, 172806401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨31980599, 36962261, 86403199/5000000, 174254081/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨36962261, 60650594, 87127039/5000000, 179206401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨60650594, 218138338, 89603199/5000000, 192006401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨218138338, 2049045680, 96003199/5000000, 214406401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2049045680, 142219859002, 107203199/5000000, 256806401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨142219859002, 1162326505881545, 128403199/5000000, 346892001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨194817359/5000000,[]⟩,⟨174254081/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2753 bins0 (restrictWindow PackedActualS8Row224.row (224) (449/2)) (449/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨90988747239204864, 1255903024270198, 390495121/10000000, 97623781/2500000, 347666311/10000000, 399513107/10000000⟩, ⟨38428272, 38428272, 87321519/5000000, 174643041/10000000, 87321519/5000000, 93959519/5000000⟩, 0, 1/20, 695668204961941415594016801129100073661098216310207403939451583893/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2802, 3562, 39690443/5000000, 10222597/1250000, ⟨1524546685154494, 1255903024270199, 174802367/5000000, 349604737/10000000, 347666311/10000000, 181396127/5000000⟩⟩,
⟨3562, 4529, 81780773/10000000, 42091283/5000000, ⟨1352030613357678, 1255903024270199, 348403839/10000000, 174201921/5000000, 347666311/10000000, 180823477/5000000⟩⟩,
⟨4529, 5757, 84182563/10000000, 86581719/10000000, ⟨1199194342205024, 1199194342205024, 173602131/5000000, 69440853/2000000, 173602131/5000000, 180240131/5000000⟩⟩,
⟨5757, 7319, 21645429/2500000, 88982291/10000000, ⟨1063559550966961, 1063559550966961, 43250497/1250000, 346003979/10000000, 43250497/1250000, 44909997/1250000⟩⟩,
⟨7319, 9305, 5561393/625000, 91383073/10000000, ⟨943255827188332, 943255827188332, 68960717/2000000, 86200897/2500000, 68960717/2000000, 71615917/2000000⟩⟩,
⟨9305, 11829, 9138307/1000000, 11722887/1250000, ⟨836591927568200, 836591927568200, 171801787/5000000, 343603577/10000000, 171801787/5000000, 178439787/5000000⟩⟩,
⟨11829, 15037, 93783093/10000000, 96182693/10000000, ⟨742005433843322, 742005433843322, 13696151/400000, 171201889/5000000, 13696151/400000, 14227191/400000⟩⟩,
⟨15037, 19116, 9618269/1000000, 98582811/10000000, ⟨658095884143333, 658095884143333, 85300929/2500000, 341203719/10000000, 85300929/2500000, 88619929/2500000⟩⟩,
⟨19116, 24302, 12322851/1250000, 100983141/10000000, ⟨583669066877431, 583669066877431, 340003551/10000000, 170001777/5000000, 340003551/10000000, 353279551/10000000⟩⟩,
⟨24302, 30894, 50491569/5000000, 51691587/5000000, ⟨517667159497487, 517667159497487, 67760707/2000000, 169401769/5000000, 67760707/2000000, 70415907/2000000⟩⟩,
⟨30894, 39274, 103383171/10000000, 52891591/5000000, ⟨459129415125985, 459129415125985, 337603531/10000000, 168801767/5000000, 337603531/10000000, 350879531/10000000⟩⟩,
⟨39274, 49927, 105783179/10000000, 54091587/5000000, ⟨407211420946818, 407211420946818, 67280707/2000000, 168201769/5000000, 67280707/2000000, 69935907/2000000⟩⟩,
⟨49927, 59874, 108183171/10000000, 54999989/5000000, ⟨371850653502856, 371850653502856, 335495133/10000000, 10484223/312500, 335495133/10000000, 348771133/10000000⟩⟩,
⟨59874, 74482, 4399999/400000, 112183129/10000000, ⟨333397255664402, 333397255664402, 334403557/10000000, 8360089/250000, 334403557/10000000, 347679557/10000000⟩⟩,
⟨74482, 89997, 56091563/5000000, 57037659/5000000, ⟨303300879187424, 303300879187424, 333457463/10000000, 166728733/5000000, 333457463/10000000, 346733463/10000000⟩⟩,
⟨89997, 111114, 22815063/2000000, 116183121/10000000, ⟨272962693225632, 272962693225632, 332403561/10000000, 83100891/2500000, 332403561/10000000, 345679561/10000000⟩⟩,
⟨111114, 141254, 58091559/5000000, 118583151/10000000, ⟨242095829524674, 242095829524674, 165601773/5000000, 331203549/10000000, 165601773/5000000, 172239773/5000000⟩⟩,
⟨141254, 179569, 29645787/2500000, 2419663/200000, ⟨214719755278739, 214719755278739, 330003547/10000000, 6600071/200000, 330003547/10000000, 343279547/10000000⟩⟩,
⟨179569, 228278, 120983147/10000000, 30845799/2500000, ⟨190438896421203, 190438896421203, 82200881/2500000, 328803527/10000000, 82200881/2500000, 85519881/2500000⟩⟩,
⟨228278, 267886, 123383193/10000000, 124983169/10000000, ⟨175797492751018, 175797492751018, 328003537/10000000, 16400177/500000, 328003537/10000000, 341279537/10000000⟩⟩,
⟨267886, 340550, 62491583/5000000, 63691587/5000000, ⟨155918354679512, 155918354679512, 65360707/2000000, 163401769/5000000, 65360707/2000000, 68015907/2000000⟩⟩,
⟨340550, 432925, 127383171/10000000, 129783199/10000000, ⟨138286999243822, 138286999243822, 162801761/5000000, 13024141/400000, 162801761/5000000, 169439761/5000000⟩⟩,
⟨432925, 550355, 32445799/2500000, 13218319/1000000, ⟨122649625754609, 122649625754609, 324403527/10000000, 32440353/1000000, 324403527/10000000, 337679527/10000000⟩⟩,
⟨550355, 699639, 132183187/10000000, 134583199/10000000, ⟨108780407250146, 108780407250146, 161601761/5000000, 12928141/400000, 161601761/5000000, 168239761/5000000⟩⟩,
⟨699639, 889415, 33645799/2500000, 68491597/5000000, ⟨96479592570870, 96479592570870, 12880141/400000, 40250441/1250000, 12880141/400000, 13411181/400000⟩⟩,
⟨889415, 1130668, 136983191/10000000, 139383193/10000000, ⟨85569724762444, 85569724762444, 12832141/400000, 40100441/1250000, 12832141/400000, 13363181/400000⟩⟩,
⟨1130668, 1437361, 13938319/1000000, 28356639/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1437361, 1827245, 17722899/1250000, 144183201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1827245, 2322883, 72091599/5000000, 73291599/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2322883, 3198907, 29316639/2000000, 149783199/10000000, ⟨50872944890728, 50872944890728, 157801761/5000000, 12624141/400000, 157801761/5000000, 164439761/5000000⟩⟩,
⟨3198907, 4405304, 37445799/2500000, 191229/12500, ⟨43351062269463, 43351062269463, 157001761/5000000, 12560141/400000, 157001761/5000000, 163639761/5000000⟩⟩,
⟨4405304, 6066667, 152983197/10000000, 156183201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6066667, 8354576, 78091599/5000000, 159383201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨8354576, 11505318, 79691599/5000000, 162583201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨11505318, 15844294, 81291599/5000000, 165783201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨15844294, 23636909, 82891599/5000000, 169783201/10000000, ⟨18715108271982, 18715108271982, 305603521/10000000, 76400881/2500000, 305603521/10000000, 318879521/10000000⟩⟩,
⟨23636909, 35262125, 84891599/5000000, 173783201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨35262125, 66873945, 86891599/5000000, 180183201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨66873945, 240521490, 90091599/5000000, 192983201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨240521490, 2259298039, 96491599/5000000, 215383201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2259298039, 144756665398, 107691599/5000000, 256983201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨144756665398, 1255903024270198, 128491599/5000000, 173833157/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨97623781/2500000,[]⟩,⟨174643041/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2802 bins1 (restrictWindow PackedActualS8Row224.row (449/2) (225)) (225) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨99164141007240544, 1357013195853054, 391355527/10000000, 39135553/1000000, 348440623/10000000, 40036931/1000000⟩, ⟨39952427, 39952427, 87515999/5000000, 175032001/10000000, 87515999/5000000, 94153999/5000000⟩, 0, 1/20, 1171381101445872643821839122437859330402087122107522641340889616477/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2852, 3626, 19889439/2500000, 16391771/2000000, ⟨1646799605735631, 1357013195853055, 3503761/100000, 350376103/10000000, 348440623/10000000, 363563961/10000000⟩⟩,
⟨3626, 4610, 20489713/2500000, 84359833/10000000, ⟨1460508845278584, 1357013195853055, 349175611/10000000, 174587807/5000000, 348440623/10000000, 90604729/2500000⟩⟩,
⟨4610, 5860, 8435983/1000000, 1735181/200000, ⟨1295405826860081, 1295405826860081, 347976003/10000000, 173988003/5000000, 347976003/10000000, 361252003/10000000⟩⟩,
⟨5860, 7450, 86759047/10000000, 17831939/2000000, ⟨1148884890449667, 1148884890449667, 346775681/10000000, 86693921/2500000, 346775681/10000000, 360051681/10000000⟩⟩,
⟨7450, 9471, 22289923/2500000, 91559899/10000000, ⟨1018959061789085, 1018959061789085, 172787789/5000000, 345575581/10000000, 172787789/5000000, 179425789/5000000⟩⟩,
⟨9471, 12040, 11444987/1250000, 93959899/10000000, ⟨903735642451372, 903735642451372, 344375579/10000000, 172187791/5000000, 344375579/10000000, 357651579/10000000⟩⟩,
⟨12040, 15305, 11744987/1250000, 1927187/200000, ⟨801563600266930, 801563600266930, 343175853/10000000, 21448491/625000, 343175853/10000000, 356451853/10000000⟩⟩,
⟨15305, 19457, 96359347/10000000, 98759623/10000000, ⟨710913423674359, 710913423674359, 85493929/2500000, 341975719/10000000, 85493929/2500000, 88812929/2500000⟩⟩,
⟨19457, 24735, 4937981/500000, 101159747/10000000, ⟨630519753183911, 630519753183911, 68155131/2000000, 170387829/5000000, 68155131/2000000, 70810331/2000000⟩⟩,
⟨24735, 31445, 1580621/156250, 51779977/5000000, ⟨559215054835351, 559215054835351, 339575551/10000000, 169787777/5000000, 339575551/10000000, 352851551/10000000⟩⟩,
⟨31445, 39974, 103559951/10000000, 105959847/10000000, ⟨495981925364448, 495981925364448, 67675121/2000000, 42296951/1250000, 67675121/2000000, 70330321/2000000⟩⟩,
⟨39974, 50817, 26489961/2500000, 13544983/1250000, ⟨439896131606258, 439896131606258, 84293899/2500000, 337175599/10000000, 84293899/2500000, 87612899/2500000⟩⟩,
⟨50817, 59874, 108359861/10000000, 54999989/5000000, ⟨405261658792284, 405261658792284, 336355539/10000000, 168177771/5000000, 336355539/10000000, 349631539/10000000⟩⟩,
⟨59874, 75811, 4399999/400000, 28089997/2500000, ⟨360154247953855, 360154247953855, 167587767/5000000, 335175537/10000000, 167587767/5000000, 174225767/5000000⟩⟩,
⟨75811, 89997, 22471997/2000000, 57037659/5000000, ⟨330552645947437, 330552645947437, 334317869/10000000, 20894867/625000, 334317869/10000000, 347593869/10000000⟩⟩,
⟨89997, 113096, 22815063/2000000, 29089981/2500000, ⟨294870300065944, 294870300065944, 166587783/5000000, 333175569/10000000, 166587783/5000000, 173225783/5000000⟩⟩,
⟨113096, 143774, 116359921/10000000, 118759981/10000000, ⟨261525762160293, 261525762160293, 165987769/5000000, 331975541/10000000, 165987769/5000000, 172625769/5000000⟩⟩,
⟨143774, 182772, 59379989/5000000, 121159949/10000000, ⟨231952908263277, 231952908263277, 330775553/10000000, 82693889/2500000, 330775553/10000000, 344051553/10000000⟩⟩,
⟨182772, 214486, 60579973/5000000, 122759999/10000000, ⟨214118986580591, 214118986580591, 41246941/1250000, 329975531/10000000, 41246941/1250000, 42906441/1250000⟩⟩,
⟨214486, 251701, 30689999/2500000, 124359973/10000000, ⟨197656992851911, 197656992851911, 329175541/10000000, 41146943/1250000, 329175541/10000000, 342451541/10000000⟩⟩,
⟨251701, 319975, 12435997/1000000, 126759983/10000000, ⟨175305939413886, 175305939413886, 20498471/625000, 327975539/10000000, 20498471/625000, 21328221/625000⟩⟩,
⟨319975, 406768, 6337999/500000, 8072499/625000, ⟨155482410190690, 155482410190690, 20423471/625000, 326775539/10000000, 20423471/625000, 21253221/625000⟩⟩,
⟨406768, 517104, 129159981/10000000, 65779997/5000000, ⟨137900457062088, 137900457062088, 325575531/10000000, 162787767/5000000, 325575531/10000000, 338851531/10000000⟩⟩,
⟨517104, 657368, 131559991/10000000, 66979997/5000000, ⟨122306735519958, 122306735519958, 324375531/10000000, 162187767/5000000, 324375531/10000000, 337651531/10000000⟩⟩,
⟨657368, 835679, 133959991/10000000, 3409/250, ⟨108476311572290, 108476311572290, 40396941/1250000, 323175531/10000000, 40396941/1250000, 42056441/1250000⟩⟩,
⟨835679, 1062356, 136359997/10000000, 69379999/5000000, ⟨96209867535808, 96209867535808, 321975529/10000000, 80493883/2500000, 321975529/10000000, 335251529/10000000⟩⟩,
⟨1062356, 1350519, 27751999/2000000, 141159997/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1350519, 1716846, 70579997/5000000, 35889999/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1716846, 2182540, 143559993/10000000, 3649/250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2182540, 3005636, 145959997/10000000, 149159999/10000000, ⟨57198740032239, 57198740032239, 39596941/1250000, 316775531/10000000, 39596941/1250000, 41256441/1250000⟩⟩,
⟨3005636, 4139145, 37289999/2500000, 3809/250, ⟨48741549789788, 48741549789788, 39396941/1250000, 315175531/10000000, 39396941/1250000, 41056441/1250000⟩⟩,
⟨4139145, 5700132, 152359997/10000000, 3889/250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5700132, 7849810, 155559997/10000000, 3969/250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7849810, 10810192, 158759997/10000000, 161960001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨10810192, 16126912, 80979999/5000000, 165960001/10000000, ⟨24693295079457, 24693295079457, 308375527/10000000, 30837553/1000000, 308375527/10000000, 321651527/10000000⟩⟩,
⟨16126912, 24058525, 82979999/5000000, 169960001/10000000, ⟨20217160336164, 20217160336164, 306375527/10000000, 30637553/1000000, 306375527/10000000, 319651527/10000000⟩⟩,
⟨24058525, 35891103, 84979999/5000000, 173960001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨35891103, 68066790, 86979999/5000000, 180360001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨68066790, 244811724, 90179999/5000000, 193160001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨244811724, 2299597627, 96579999/5000000, 215560001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2299597627, 159610131416, 107779999/5000000, 257960001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨159610131416, 1357013195853054, 128979999/5000000, 174220313/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨39135553/1000000,[]⟩,⟨175032001/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2852 bins2 (restrictWindow PackedActualS8Row224.row (225) (451/2)) (451/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨108074098831716384, 1466263539566998, 392215933/10000000, 3064187/78125, 43651867/1250000, 401225511/10000000⟩, ⟨41537035, 41537035, 87710479/5000000, 175420961/10000000, 87710479/5000000, 94348479/5000000⟩, 0, 1/20, 986198359388591383396789305944329808329933426494932250039258667689/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2903, 3691, 39867499/5000000, 82136529/10000000, ⟨1778892074830445, 1466263539566999, 35114767/1000000, 351147673/10000000, 43651867/1250000, 18216793/500000⟩⟩,
⟨3691, 4692, 41068263/5000000, 5283509/625000, ⟨1577766102266821, 1466263539566999, 174973931/5000000, 69989573/2000000, 43651867/1250000, 181595667/5000000⟩⟩,
⟨4692, 5965, 84536141/10000000, 17387329/2000000, ⟨1399317929783786, 1399317929783786, 87186903/2500000, 69749523/2000000, 87186903/2500000, 90505903/2500000⟩⟩,
⟨5965, 7583, 43468321/5000000, 89336643/10000000, ⟨1241083766089691, 1241083766089691, 86886903/2500000, 69509523/2000000, 86886903/2500000, 90205903/2500000⟩⟩,
⟨7583, 9640, 279177/31250, 18347353/2000000, ⟨1100735836413449, 1100735836413449, 346347551/10000000, 173173777/5000000, 346347551/10000000, 359623551/10000000⟩⟩,
⟨9640, 12254, 45868381/5000000, 47068039/5000000, ⟨976298641251310, 976298641251310, 69029579/2000000, 172573949/5000000, 69029579/2000000, 71684779/2000000⟩⟩,
⟨12254, 15579, 3765443/400000, 96536793/10000000, ⟨865868288232075, 865868288232075, 171973769/5000000, 343947541/10000000, 171973769/5000000, 178611769/5000000⟩⟩,
⟨15579, 19804, 9653679/1000000, 49468197/5000000, ⟨767971607374664, 767971607374664, 342747737/10000000, 17137387/500000, 342747737/10000000, 356023737/10000000⟩⟩,
⟨19804, 23241, 98936391/10000000, 50268367/5000000, ⟨708915084581100, 708915084581100, 341947567/10000000, 34194757/1000000, 341947567/10000000, 355223567/10000000⟩⟩,
⟨23241, 29545, 100536731/10000000, 1029367/100000, ⟨628752356456843, 628752356456843, 5324181/156250, 340747587/10000000, 5324181/156250, 11063237/312500⟩⟩,
⟨29545, 37559, 102936697/10000000, 21067337/2000000, ⟨557653731388238, 557653731388238, 42443449/1250000, 67909519/2000000, 42443449/1250000, 44102949/1250000⟩⟩,
⟨37559, 47747, 52668341/5000000, 107736717/10000000, ⟨494593697697764, 494593697697764, 42293447/1250000, 338347579/10000000, 42293447/1250000, 43952947/1250000⟩⟩,
⟨47747, 59868, 53868357/5000000, 859367/78125, ⟨441696794909970, 441696794909970, 168608223/5000000, 337216449/10000000, 168608223/5000000, 175246223/5000000⟩⟩,
⟨59868, 71230, 109998973/10000000, 22347339/2000000, ⟨404939507865027, 404939507865027, 336347587/10000000, 33634759/1000000, 336347587/10000000, 349623587/10000000⟩⟩,
⟨71230, 89997, 27934173/2500000, 57037659/5000000, ⟨360253000372387, 360253000372387, 13407131/400000, 167589139/5000000, 13407131/400000, 13938171/400000⟩⟩,
⟨89997, 106263, 22815063/2000000, 57868363/5000000, ⟨331535918443583, 331535918443583, 334347571/10000000, 167173787/5000000, 334347571/10000000, 347623571/10000000⟩⟩,
⟨106263, 135087, 115736723/10000000, 14767093/1250000, ⟨294045707808414, 294045707808414, 166573781/5000000, 66629513/2000000, 166573781/5000000, 173211781/5000000⟩⟩,
⟨135087, 171730, 118136741/10000000, 120536789/10000000, ⟨260794565923297, 260794565923297, 16597377/500000, 331947543/10000000, 16597377/500000, 17261177/500000⟩⟩,
⟨171730, 218311, 60268393/5000000, 122936761/10000000, ⟨231304356942643, 231304356942643, 165373777/5000000, 330747557/10000000, 165373777/5000000, 172011777/5000000⟩⟩,
⟨218311, 256191, 61468379/5000000, 124536787/10000000, ⟨213520554412525, 213520554412525, 329947541/10000000, 41243443/1250000, 329947541/10000000, 343223541/10000000⟩⟩,
⟨256191, 325683, 7783549/625000, 126936799/10000000, ⟨189375624476809, 189375624476809, 164373767/5000000, 328747537/10000000, 164373767/5000000, 171011767/5000000⟩⟩,
⟨325683, 414024, 31734199/2500000, 64668397/5000000, ⟨167961159642482, 167961159642482, 327547537/10000000, 16377377/500000, 327547537/10000000, 340823537/10000000⟩⟩,
⟨414024, 526328, 129336791/10000000, 164671/12500, ⟨148968136693078, 148968136693078, 163173767/5000000, 326347537/10000000, 163173767/5000000, 169811767/5000000⟩⟩,
⟨526328, 669094, 131736797/10000000, 167671/12500, ⟨132122887102920, 132122887102920, 162573767/5000000, 325147537/10000000, 162573767/5000000, 169211767/5000000⟩⟩,
⟨669094, 850585, 134136797/10000000, 68268399/5000000, ⟨117182501058770, 117182501058770, 64789507/2000000, 161973769/5000000, 64789507/2000000, 67444707/2000000⟩⟩,
⟨850585, 1081305, 27307359/2000000, 69468397/5000000, ⟨103931577050679, 103931577050679, 322747537/10000000, 16137377/500000, 322747537/10000000, 336023537/10000000⟩⟩,
⟨1081305, 1374609, 138936791/10000000, 176671/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1374609, 1747470, 141336797/10000000, 143736797/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1747470, 2221470, 71868397/5000000, 73068399/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2221470, 3059248, 29227359/2000000, 74668399/5000000, ⟨61789443028776, 61789443028776, 63509507/2000000, 158773769/5000000, 63509507/2000000, 66164707/2000000⟩⟩,
⟨3059248, 4212976, 29867359/2000000, 190671/12500, ⟨52653486093749, 52653486093749, 157973767/5000000, 315947537/10000000, 157973767/5000000, 164611767/5000000⟩⟩,
⟨4212976, 5801807, 152536797/10000000, 155736801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5801807, 7989829, 77868399/5000000, 158936801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7989829, 11003016, 79468399/5000000, 162136801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨11003016, 16414571, 81068399/5000000, 166136801/10000000, ⟨26675149033140, 26675149033140, 154573767/5000000, 309147537/10000000, 154573767/5000000, 161211767/5000000⟩⟩,
⟨16414571, 24487663, 83068399/5000000, 170136801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨24487663, 36531300, 85068399/5000000, 174136801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨36531300, 69280912, 87068399/5000000, 180536801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨69280912, 249178483, 90268399/5000000, 193336801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨249178483, 2340616047, 96668399/5000000, 215736801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2340616047, 162457131864, 107868399/5000000, 258136801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨162457131864, 1466263539566998, 129068399/5000000, 349214939/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨3064187/78125,[]⟩,⟨175420961/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2903 bins3 (restrictWindow PackedActualS8Row224.row (451/2) (226)) (226) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2753 bins0) (.leaf rules1 v1 2802 bins1)) (.split (.leaf rules2 v2 2852 bins2) (.leaf rules3 v3 2903 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job8 entry :=
  priceJob pe _ _ _ 226 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 33).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row224.row 224 226) 226 entry=true
    exact (windowNode PackedActualS8Row224.row (224) (225) (226) entry (.split (.leaf rules0 v0 2753 bins0) (.leaf rules1 v1 2802 bins1)) (.split (.leaf rules2 v2 2852 bins2) (.leaf rules3 v3 2903 bins3)) (by decide +kernel) (windowNode PackedActualS8Row224.row (224) (449/2) (225) entry (.leaf rules0 v0 2753 bins0) (.leaf rules1 v1 2802 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row224.row (225) (451/2) (226) entry (.leaf rules2 v2 2852 bins2) (.leaf rules3 v3 2903 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon224J8K66End71MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon224J8K6End11MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨893/3200, 899/3200, 392881857087/200000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨248811409307454560, 130866652388734, 80110943/2000000, 200277359/5000000, 162525999/5000000, 402574927/10000000⟩, ⟨397855725, 2753, 99007999/5000000, 198016001/10000000, 4950279/625000, 33131923/2500000⟩, 0, 1/20, 186065964784682408624116446890371309050574088517291078199601812921/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2753, 4107, 4950279/625000, 83204483/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4107, 6128, 130007/15625, 87206239/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6128, 9142, 21801559/2500000, 45603173/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9142, 13638, 91206343/10000000, 47603077/5000000, ⟨2130565783740642, 130866652388735, 176475819/5000000, 352951641/10000000, 162525999/5000000, 181920979/5000000⟩⟩,
⟨13638, 20346, 95206151/10000000, 49603199/5000000, ⟨1744338518824973, 130866652388735, 350951517/10000000, 2193447/62500, 162525999/5000000, 72417017/2000000⟩⟩,
⟨20346, 28019, 19841279/2000000, 102406383/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨28019, 38585, 5120319/500000, 10560619/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨38585, 53137, 105606187/10000000, 108806289/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨53137, 73177, 54403143/5000000, 56003183/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨73177, 100774, 112006363/10000000, 57603179/5000000, ⟨783783366337711, 130866652388735, 21434471/625000, 342951539/10000000, 162525999/5000000, 354948263/10000000⟩⟩,
⟨100774, 138779, 23041271/2000000, 59203191/5000000, ⟨667895341427060, 130866652388735, 13654061/400000, 42668941/1250000, 162525999/5000000, 5523431/156250⟩⟩,
⟨138779, 176423, 118406379/10000000, 120806399/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨176423, 224277, 30201599/2500000, 123206373/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨224277, 285112, 12320637/1000000, 1004851/80000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨285112, 362449, 31401593/2500000, 16000799/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨362449, 460763, 128006389/10000000, 16300799/1250000, ⟨366548538740542, 130866652388735, 335351519/10000000, 167675761/5000000, 162525999/5000000, 174001453/5000000⟩⟩,
⟨460763, 585745, 130406389/10000000, 41502/3125, ⟨325099271353040, 130866652388735, 83537879/2500000, 334151519/10000000, 162525999/5000000, 346891311/10000000⟩⟩,
⟨585745, 744627, 132806397/10000000, 135206389/10000000, ⟨288337349110931, 130866652388735, 332951521/10000000, 83237881/2500000, 162525999/5000000, 69155121/2000000⟩⟩,
⟨744627, 946607, 67603193/5000000, 68803197/5000000, ⟨255732212094121, 130866652388735, 165875759/5000000, 331751521/10000000, 162525999/5000000, 172327879/5000000⟩⟩,
⟨946607, 1203374, 137606391/10000000, 43752/3125, ⟨226814063452422, 130866652388735, 66110303/2000000, 165275759/5000000, 162525999/5000000, 68706353/2000000⟩⟩,
⟨1203374, 1529788, 140006397/10000000, 142406399/10000000, ⟨201166039718243, 130866652388735, 82337879/2500000, 329351519/10000000, 162525999/5000000, 171201807/5000000⟩⟩,
⟨1529788, 1944742, 35601599/2500000, 45252/3125, ⟨178418257816500, 130866652388735, 65630303/2000000, 164075759/5000000, 162525999/5000000, 68254257/2000000⟩⟩,
⟨1944742, 2472251, 144806397/10000000, 73603199/5000000, ⟨158242818826273, 130866652388735, 81737879/2500000, 326951519/10000000, 162525999/5000000, 21258423/625000⟩⟩,
⟨2472251, 3142848, 29441279/2000000, 149606401/10000000, ⟨140348767275818, 130866652388735, 65150303/2000000, 162875759/5000000, 162525999/5000000, 84748511/2500000⟩⟩,
⟨3142848, 3995343, 74803199/5000000, 152006401/10000000, ⟨124478187621900, 124478187621900, 64910303/2000000, 162275759/5000000, 64910303/2000000, 67565503/2000000⟩⟩,
⟨3995343, 5079076, 76003199/5000000, 154406401/10000000, ⟨110402252809420, 110402252809420, 64670303/2000000, 161675759/5000000, 64670303/2000000, 67325503/2000000⟩⟩,
⟨5079076, 6456771, 77203199/5000000, 156806401/10000000, ⟨97918014651004, 97918014651004, 64430303/2000000, 161075759/5000000, 64430303/2000000, 67085503/2000000⟩⟩,
⟨6456771, 8208165, 78403199/5000000, 159206401/10000000, ⟨86845486452323, 86845486452323, 64190303/2000000, 160475759/5000000, 64190303/2000000, 66845503/2000000⟩⟩,
⟨8208165, 10434623, 79603199/5000000, 161606401/10000000, ⟨77025035966413, 77025035966413, 63950303/2000000, 159875759/5000000, 63950303/2000000, 66605503/2000000⟩⟩,
⟨10434623, 13265006, 80803199/5000000, 164006401/10000000, ⟨68315077565868, 68315077565868, 63710303/2000000, 159275759/5000000, 63710303/2000000, 66365503/2000000⟩⟩,
⟨13265006, 16863127, 82003199/5000000, 166406401/10000000, ⟨60590039518693, 60590039518693, 63470303/2000000, 158675759/5000000, 63470303/2000000, 66125503/2000000⟩⟩,
⟨16863127, 21437236, 83203199/5000000, 168806401/10000000, ⟨53738544148330, 53738544148330, 63230303/2000000, 158075759/5000000, 63230303/2000000, 65885503/2000000⟩⟩,
⟨21437236, 27252068, 84403199/5000000, 171206401/10000000, ⟨47661813088513, 47661813088513, 62990303/2000000, 157475759/5000000, 62990303/2000000, 65645503/2000000⟩⟩,
⟨27252068, 31980599, 85603199/5000000, 172806401/10000000, ⟨43997398110393, 43997398110393, 62830303/2000000, 157075759/5000000, 62830303/2000000, 65485503/2000000⟩⟩,
⟨31980599, 40655309, 86403199/5000000, 175206401/10000000, ⟨39022191693112, 39022191693112, 62590303/2000000, 156475759/5000000, 62590303/2000000, 65245503/2000000⟩⟩,
⟨40655309, 51683027, 87603199/5000000, 177606401/10000000, ⟨34609579305583, 34609579305583, 62350303/2000000, 155875759/5000000, 62350303/2000000, 65005503/2000000⟩⟩,
⟨51683027, 65702004, 88803199/5000000, 180006401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨65702004, 98015873, 90003199/5000000, 184006401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨98015873, 171593694, 92003199/5000000, 189606401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨171593694, 485475800, 94803199/5000000, 200006401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨485475800, 3056816952, 100003199/5000000, 218406401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3056816952, 95332822434, 109203199/5000000, 252806401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨95332822434, 130866652388734, 126403199/5000000, 325052001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨200277359/5000000,[]⟩,⟨198016001/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2753 bins0 (restrictWindow PackedActualS8Row224.row (224) (449/2)) (449/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨271829040783375584, 140714798190254, 50179937/1250000, 401439499/10000000, 325777561/10000000, 40344381/1000000⟩, ⟨415835372, 2802, 99228999/5000000, 198458001/10000000, 39690443/5000000, 132833471/10000000⟩, 0, 1/20, 155889123884355919555324514942731320480494522620832158347963107813/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2802, 4181, 39690443/5000000, 83383059/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4181, 6237, 5211441/625000, 87382547/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6237, 9305, 5461409/625000, 91383073/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9305, 13881, 9138307/1000000, 23845691/2500000, ⟨2307201234958010, 140714798190255, 176874057/5000000, 353748117/10000000, 325777561/10000000, 182317387/5000000⟩⟩,
⟨13881, 20708, 95382761/10000000, 19876551/2000000, ⟨1888977454217389, 140714798190255, 351748119/10000000, 175874061/5000000, 325777561/10000000, 362877883/10000000⟩⟩,
⟨20708, 28518, 3105711/312500, 102582909/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨28518, 39274, 51291453/5000000, 52891591/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨39274, 54085, 105783179/10000000, 108983123/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨54085, 74482, 1362289/125000, 112183129/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨74482, 102571, 56091563/5000000, 115383107/10000000, ⟨848757368812541, 140714798190255, 343747943/10000000, 171873973/5000000, 325777561/10000000, 355740611/10000000⟩⟩,
⟨102571, 141254, 1802861/156250, 118583151/10000000, ⟨723261712180079, 140714798190255, 342147921/10000000, 85536981/2500000, 325777561/10000000, 354291913/10000000⟩⟩,
⟨141254, 194525, 29645787/2500000, 121783161/10000000, ⟨616322667271355, 140714798190255, 85136979/2500000, 340547919/10000000, 325777561/10000000, 352836071/10000000⟩⟩,
⟨194525, 247290, 60891579/5000000, 31045793/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨247290, 314368, 124183169/10000000, 126583197/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨314368, 399640, 63291597/5000000, 32245799/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨399640, 508042, 128983193/10000000, 32845799/2500000, ⟨381369576104123, 140714798190255, 335747899/10000000, 167873951/5000000, 325777561/10000000, 348425271/10000000⟩⟩,
⟨508042, 645848, 131383193/10000000, 33445799/2500000, ⟨338244460731187, 140714798190255, 334547899/10000000, 167273951/5000000, 325777561/10000000, 8682809/250000⟩⟩,
⟨645848, 821034, 133783193/10000000, 170229/12500, ⟨299995873900499, 140714798190255, 333347897/10000000, 3333479/100000, 325777561/10000000, 346195333/10000000⟩⟩,
⟨821034, 1043738, 136183197/10000000, 17322899/1250000, ⟨266072570261031, 140714798190255, 332147901/10000000, 5189811/156250, 325777561/10000000, 43134273/1250000⟩⟩,
⟨1043738, 1326852, 138583189/10000000, 140983199/10000000, ⟨235985115347862, 140714798190255, 330947897/10000000, 3309479/100000, 325777561/10000000, 68789777/2000000⟩⟩,
⟨1326852, 1686759, 35245799/2500000, 35845799/2500000, ⟨209300051194503, 140714798190255, 164873949/5000000, 329747901/10000000, 325777561/10000000, 171409717/5000000⟩⟩,
⟨1686759, 2144292, 143383193/10000000, 145783201/10000000, ⟨185632447168069, 140714798190255, 41068487/1250000, 328547899/10000000, 325777561/10000000, 34168581/1000000⟩⟩,
⟨2144292, 2725929, 72891599/5000000, 185229/12500, ⟨164641222678671, 140714798190255, 327347897/10000000, 3273479/100000, 325777561/10000000, 170274001/5000000⟩⟩,
⟨2725929, 3465335, 148183197/10000000, 188229/12500, ⟨146023663541445, 140714798190255, 326147897/10000000, 3261479/100000, 325777561/10000000, 169702997/5000000⟩⟩,
⟨3465335, 4405304, 150583197/10000000, 191229/12500, ⟨129511374001764, 129511374001764, 324947897/10000000, 3249479/100000, 324947897/10000000, 338223897/10000000⟩⟩,
⟨4405304, 5600239, 152983197/10000000, 194229/12500, ⟨114866284050104, 114866284050104, 323747897/10000000, 3237479/100000, 323747897/10000000, 337023897/10000000⟩⟩,
⟨5600239, 7119300, 155383197/10000000, 157783201/10000000, ⟨101877248162122, 101877248162122, 40318487/1250000, 322547899/10000000, 40318487/1250000, 41977987/1250000⟩⟩,
⟨7119300, 9050404, 78891599/5000000, 160183201/10000000, ⟨90357013810291, 90357013810291, 40168487/1250000, 321347899/10000000, 40168487/1250000, 41827987/1250000⟩⟩,
⟨9050404, 11505318, 80091599/5000000, 162583201/10000000, ⟨80139483524982, 80139483524982, 40018487/1250000, 320147899/10000000, 40018487/1250000, 41677987/1250000⟩⟩,
⟨11505318, 14626126, 81291599/5000000, 164983201/10000000, ⟨71077345074292, 71077345074292, 39868487/1250000, 318947899/10000000, 39868487/1250000, 41527987/1250000⟩⟩,
⟨14626126, 18593451, 82491599/5000000, 167383201/10000000, ⟨63039948662562, 63039948662562, 39718487/1250000, 317747899/10000000, 39718487/1250000, 41377987/1250000⟩⟩,
⟨18593451, 23636909, 83691599/5000000, 169783201/10000000, ⟨55911418544490, 55911418544490, 39568487/1250000, 316547899/10000000, 39568487/1250000, 41227987/1250000⟩⟩,
⟨23636909, 27738169, 84891599/5000000, 171383201/10000000, ⟨51612745029695, 51612745029695, 39468487/1250000, 315747899/10000000, 39468487/1250000, 41127987/1250000⟩⟩,
⟨27738169, 32551044, 85691599/5000000, 172983201/10000000, ⟨47644567786623, 47644567786623, 39368487/1250000, 314947899/10000000, 39368487/1250000, 41027987/1250000⟩⟩,
⟨32551044, 41380487, 86491599/5000000, 175383201/10000000, ⟨42256940882336, 42256940882336, 39218487/1250000, 313747899/10000000, 39218487/1250000, 40877987/1250000⟩⟩,
⟨41380487, 52604908, 87691599/5000000, 177783201/10000000, ⟨37478544796060, 37478544796060, 39068487/1250000, 312547899/10000000, 39068487/1250000, 40727987/1250000⟩⟩,
⟨52604908, 66873945, 88891599/5000000, 180183201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨66873945, 99764204, 90091599/5000000, 184183201/10000000, ⟨27215008966285, 27215008966285, 38668487/1250000, 309347899/10000000, 38668487/1250000, 40327987/1250000⟩⟩,
⟨99764204, 174654448, 92091599/5000000, 189783201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨174654448, 494135337, 94891599/5000000, 200183201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨494135337, 3111342058, 100091599/5000000, 218583201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3111342058, 97033294614, 109291599/5000000, 252983201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨97033294614, 140714798190254, 126491599/5000000, 81444391/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨401439499/10000000,[]⟩,⟨198458001/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2802 bins1 (restrictWindow PackedActualS8Row224.row (449/2) (225)) (225) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨296976041488127360, 151304049338002, 402324277/10000000, 10058107/250000, 326503123/10000000, 404312691/10000000⟩, ⟨434627543, 2852, 99449999/5000000, 198900001/10000000, 19889439/2500000, 133140033/10000000⟩, 0, 1/20, 26121294105081431923841273435773547414022364570752890050506842173/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2852, 4255, 19889439/2500000, 41779251/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4255, 6348, 83558499/10000000, 10944869/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6348, 9471, 87558949/10000000, 91559899/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9471, 14129, 11444987/1250000, 95559849/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨14129, 21078, 47779923/5000000, 99559853/10000000, ⟨2045534053817172, 151304049338003, 11017011/312500, 70508871/2000000, 326503123/10000000, 181835179/5000000⟩⟩,
⟨21078, 29027, 1991197/200000, 102759819/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨29027, 39974, 12844977/1250000, 105959847/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨39974, 55050, 26489961/2500000, 109159973/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨55050, 75811, 10915997/1000000, 28089997/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨75811, 104401, 22471997/2000000, 115559947/10000000, ⟨919113372370122, 151304049338003, 21534019/625000, 344544307/10000000, 326503123/10000000, 356532921/10000000⟩⟩,
⟨104401, 143774, 14444993/1250000, 118759981/10000000, ⟨783215432561037, 151304049338003, 10717009/312500, 342944291/10000000, 326503123/10000000, 355084219/10000000⟩⟩,
⟨143774, 197995, 59379989/5000000, 30489993/2500000, ⟨667412448065210, 151304049338003, 85336073/2500000, 68268859/2000000, 326503123/10000000, 44203549/1250000⟩⟩,
⟨197995, 251701, 121959969/10000000, 124359973/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨251701, 319975, 12435997/1000000, 126759983/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨319975, 406768, 6337999/500000, 8072499/625000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨406768, 517104, 129159981/10000000, 65779997/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨517104, 657368, 131559991/10000000, 66979997/5000000, ⟨366283313636532, 151304049338003, 335344281/10000000, 83836071/2500000, 326503123/10000000, 348104857/10000000⟩⟩,
⟨657368, 835679, 133959991/10000000, 3409/250, ⟨324864061532276, 151304049338003, 167072139/5000000, 334144281/10000000, 326503123/10000000, 346987891/10000000⟩⟩,
⟨835679, 1062356, 136359997/10000000, 69379999/5000000, ⟨288128604984289, 151304049338003, 332944279/10000000, 166472141/5000000, 326503123/10000000, 34586681/1000000⟩⟩,
⟨1062356, 1350519, 27751999/2000000, 141159997/10000000, ⟨255547163522365, 151304049338003, 8293607/250000, 331744283/10000000, 326503123/10000000, 86185399/2500000⟩⟩,
⟨1350519, 1716846, 70579997/5000000, 35889999/2500000, ⟨226650010536125, 151304049338003, 8263607/250000, 330544283/10000000, 326503123/10000000, 171806117/5000000⟩⟩,
⟨1716846, 2182540, 143559993/10000000, 3649/250, ⟨201020481137353, 151304049338003, 164672139/5000000, 329344281/10000000, 326503123/10000000, 342478709/10000000⟩⟩,
⟨2182540, 2774552, 145959997/10000000, 3709/250, ⟨178289176792387, 151304049338003, 164072139/5000000, 328144281/10000000, 326503123/10000000, 34134101/1000000⟩⟩,
⟨2774552, 3527147, 148359997/10000000, 3769/250, ⟨158128311685125, 151304049338003, 163472139/5000000, 326944281/10000000, 326503123/10000000, 4252489/125000⟩⟩,
⟨3527147, 4483883, 150759997/10000000, 153160001/10000000, ⟨140247225420765, 140247225420765, 325744277/10000000, 8143607/250000, 325744277/10000000, 339020277/10000000⟩⟩,
⟨4483883, 5700132, 76579999/5000000, 3889/250, ⟨124388135370949, 124388135370949, 162272139/5000000, 324544281/10000000, 162272139/5000000, 168910139/5000000⟩⟩,
⟨5700132, 7246288, 155559997/10000000, 3949/250, ⟨110322379054233, 110322379054233, 161672139/5000000, 323344281/10000000, 161672139/5000000, 168310139/5000000⟩⟩,
⟨7246288, 9211838, 157959997/10000000, 160360001/10000000, ⟨97847169758394, 97847169758394, 322144277/10000000, 8053607/250000, 322144277/10000000, 335420277/10000000⟩⟩,
⟨9211838, 11710541, 80179999/5000000, 162760001/10000000, ⟨86782655387352, 86782655387352, 320944277/10000000, 8023607/250000, 320944277/10000000, 334220277/10000000⟩⟩,
⟨11710541, 14887016, 81379999/5000000, 165160001/10000000, ⟨76969308795843, 76969308795843, 319744277/10000000, 7993607/250000, 319744277/10000000, 333020277/10000000⟩⟩,
⟨14887016, 18925106, 82579999/5000000, 167560001/10000000, ⟨68265653766081, 68265653766081, 318544277/10000000, 7963607/250000, 318544277/10000000, 331820277/10000000⟩⟩,
⟨18925106, 24058525, 83779999/5000000, 169960001/10000000, ⟨60546203353151, 60546203353151, 317344277/10000000, 7933607/250000, 317344277/10000000, 330620277/10000000⟩⟩,
⟨24058525, 28232941, 84979999/5000000, 171560001/10000000, ⟨55891189658262, 55891189658262, 316544277/10000000, 7913607/250000, 316544277/10000000, 329820277/10000000⟩⟩,
⟨28232941, 33131664, 85779999/5000000, 173160001/10000000, ⟨51594070156848, 51594070156848, 315744277/10000000, 7893607/250000, 315744277/10000000, 329020277/10000000⟩⟩,
⟨33131664, 42118599, 86579999/5000000, 175560001/10000000, ⟨45759835620530, 45759835620530, 314544277/10000000, 7863607/250000, 314544277/10000000, 327820277/10000000⟩⟩,
⟨42118599, 53543234, 87779999/5000000, 177960001/10000000, ⟨40585333086239, 40585333086239, 313344277/10000000, 7833607/250000, 313344277/10000000, 326620277/10000000⟩⟩,
⟨53543234, 68066790, 88979999/5000000, 180360001/10000000, ⟨35995961537643, 35995961537643, 312144277/10000000, 7803607/250000, 312144277/10000000, 325420277/10000000⟩⟩,
⟨68066790, 101543719, 90179999/5000000, 184360001/10000000, ⟨29471000612031, 29471000612031, 310144277/10000000, 7753607/250000, 310144277/10000000, 323420277/10000000⟩⟩,
⟨101543719, 192575722, 92179999/5000000, 190760001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨192575722, 544838511, 95379999/5000000, 201160001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨544838511, 3430596535, 100579999/5000000, 219560001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3430596535, 106989870638, 109779999/5000000, 253960001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨106989870638, 151304049338002, 126979999/5000000, 163251563/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨10058107/250000,[]⟩,⟨198900001/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2852 bins2 (restrictWindow PackedActualS8Row224.row (225) (451/2)) (451/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨324449400122192960, 162690176445578, 201604529/5000000, 403209061/10000000, 163614343/5000000, 40518157/1000000⟩, ⟨454268958, 2903, 99670999/5000000, 199342001/10000000, 39867499/5000000, 133447233/10000000⟩, 0, 1/20, 13678030992526391172026394546089069810837842167843267821987118549/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2903, 4331, 39867499/5000000, 83735539/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4331, 6461, 5233471/625000, 17547079/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6461, 9640, 2741731/312500, 18347353/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9640, 14381, 45868381/5000000, 95736633/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨14381, 21454, 9573663/1000000, 19947333/2000000, ⟨2215097451252011, 162690176445579, 176670363/5000000, 353340729/10000000, 163614343/5000000, 4555787/125000⟩⟩,
⟨21454, 32006, 49868331/5000000, 25934197/2500000, ⟨1813557271805162, 162690176445579, 70268133/2000000, 87835167/2500000, 163614343/5000000, 181347453/5000000⟩⟩,
⟨32006, 44076, 20747357/2000000, 26734177/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨44076, 60698, 21387341/2000000, 55068331/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨60698, 83590, 110136659/10000000, 113336793/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨83590, 115114, 11333679/1000000, 7283549/625000, ⟨956275222059588, 162690176445579, 344940667/10000000, 34494067/1000000, 163614343/5000000, 22310233/625000⟩⟩,
⟨115114, 158526, 116536781/10000000, 5986837/500000, ⟨814885752790823, 162690176445579, 343340689/10000000, 85835173/2500000, 163614343/5000000, 355513273/10000000⟩⟩,
⟨158526, 218311, 119736737/10000000, 122936761/10000000, ⟨694399126774548, 162690176445579, 341740679/10000000, 170870341/5000000, 163614343/5000000, 177027827/5000000⟩⟩,
⟨218311, 277528, 61468379/5000000, 125336773/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨277528, 352808, 12533677/1000000, 63868397/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨352808, 448507, 127736791/10000000, 130136797/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨448507, 570164, 65068397/5000000, 26507359/2000000, ⟨429681919247619, 162690176445579, 168470331/5000000, 67388133/2000000, 163614343/5000000, 546312/15625⟩⟩,
⟨570164, 724820, 16567099/1250000, 33734197/2500000, ⟨381093807055762, 162690176445579, 67148133/2000000, 83935167/2500000, 163614343/5000000, 348525513/10000000⟩⟩,
⟨724820, 921428, 26987357/2000000, 137336801/10000000, ⟨337999667366580, 162690176445579, 334540659/10000000, 167270331/5000000, 163614343/5000000, 347407237/10000000⟩⟩,
⟨921428, 1171364, 68668399/5000000, 34934199/2500000, ⟨299778884515871, 162690176445579, 333340661/10000000, 41667583/1250000, 163614343/5000000, 69256971/2000000⟩⟩,
⟨1171364, 1489096, 139736793/10000000, 142136799/10000000, ⟨265879973617557, 162690176445579, 332140659/10000000, 166070331/5000000, 163614343/5000000, 345158341/10000000⟩⟩,
⟨1489096, 1893012, 35534199/2500000, 144536799/10000000, ⟨235814383856609, 162690176445579, 16547033/500000, 330940663/10000000, 163614343/5000000, 344027687/10000000⟩⟩,
⟨1893012, 2406490, 36134199/2500000, 183671/12500, ⟨209148591818783, 162690176445579, 329740659/10000000, 164870331/5000000, 163614343/5000000, 2743143/80000⟩⟩,
⟨2406490, 3059248, 146936797/10000000, 74668399/5000000, ⟨185498171544204, 162690176445579, 16427033/500000, 328540663/10000000, 163614343/5000000, 341753893/10000000⟩⟩,
⟨3059248, 3889067, 29867359/2000000, 189671/12500, ⟨164522107061298, 162690176445579, 327340659/10000000, 163670331/5000000, 163614343/5000000, 13624429/400000⟩⟩,
⟨3889067, 4943973, 151736797/10000000, 192671/12500, ⟨145918020804859, 145918020804859, 326140659/10000000, 163070331/5000000, 326140659/10000000, 339416659/10000000⟩⟩,
⟨4943973, 6285022, 154136797/10000000, 156536801/10000000, ⟨129417669336651, 129417669336651, 324940659/10000000, 162470331/5000000, 324940659/10000000, 338216659/10000000⟩⟩,
⟨6285022, 7989829, 78268399/5000000, 158936801/10000000, ⟨114783174925265, 114783174925265, 323740659/10000000, 161870331/5000000, 323740659/10000000, 337016659/10000000⟩⟩,
⟨7989829, 10157064, 79468399/5000000, 161336801/10000000, ⟨101803540262104, 101803540262104, 161270329/5000000, 322540661/10000000, 161270329/5000000, 167908329/5000000⟩⟩,
⟨10157064, 12912159, 80668399/5000000, 163736801/10000000, ⟨90291640317852, 90291640317852, 160670329/5000000, 321340661/10000000, 160670329/5000000, 167308329/5000000⟩⟩,
⟨12912159, 16414571, 81868399/5000000, 166136801/10000000, ⟨80081501446973, 80081501446973, 320140659/10000000, 160070331/5000000, 320140659/10000000, 333416659/10000000⟩⟩,
⟨16414571, 20867009, 83068399/5000000, 168536801/10000000, ⟨71025920979420, 71025920979420, 318940659/10000000, 159470331/5000000, 318940659/10000000, 332216659/10000000⟩⟩,
⟨20867009, 26527168, 84268399/5000000, 170936801/10000000, ⟨62994340213320, 62994340213320, 317740659/10000000, 158870331/5000000, 317740659/10000000, 331016659/10000000⟩⟩,
⟨26527168, 33722640, 85468399/5000000, 173336801/10000000, ⟨55870967550820, 55870967550820, 158270329/5000000, 316540661/10000000, 158270329/5000000, 164908329/5000000⟩⟩,
⟨33722640, 42869878, 86668399/5000000, 175736801/10000000, ⟨49553102620144, 49553102620144, 157670329/5000000, 315340661/10000000, 157670329/5000000, 164308329/5000000⟩⟩,
⟨42869878, 54498296, 87868399/5000000, 178136801/10000000, ⟨43949659409242, 43949659409242, 157070329/5000000, 314140661/10000000, 157070329/5000000, 163708329/5000000⟩⟩,
⟨54498296, 69280912, 89068399/5000000, 180536801/10000000, ⟨38979851252963, 38979851252963, 156470329/5000000, 312940661/10000000, 156470329/5000000, 163108329/5000000⟩⟩,
⟨69280912, 103354977, 90268399/5000000, 184536801/10000000, ⟨31914002754552, 31914002754552, 155470329/5000000, 310940661/10000000, 155470329/5000000, 162108329/5000000⟩⟩,
⟨103354977, 196010737, 92268399/5000000, 190936801/10000000, ⟨23174322408490, 23174322408490, 153870329/5000000, 307740661/10000000, 153870329/5000000, 160508329/5000000⟩⟩,
⟨196010737, 554556914, 95468399/5000000, 201336801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨554556914, 3491788827, 100668399/5000000, 219736801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3491788827, 108898272109, 109868399/5000000, 254136801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨108898272109, 162690176445578, 127068399/5000000, 327228689/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨403209061/10000000,[]⟩,⟨199342001/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2903 bins3 (restrictWindow PackedActualS8Row224.row (451/2) (226)) (226) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2753 bins0) (.leaf rules1 v1 2802 bins1)) (.split (.leaf rules2 v2 2852 bins2) (.leaf rules3 v3 2903 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job8 entry :=
  priceJob pe _ _ _ 226 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 33).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row224.row 224 226) 226 entry=true
    exact (windowNode PackedActualS8Row224.row (224) (225) (226) entry (.split (.leaf rules0 v0 2753 bins0) (.leaf rules1 v1 2802 bins1)) (.split (.leaf rules2 v2 2852 bins2) (.leaf rules3 v3 2903 bins3)) (by decide +kernel) (windowNode PackedActualS8Row224.row (224) (449/2) (225) entry (.leaf rules0 v0 2753 bins0) (.leaf rules1 v1 2802 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row224.row (225) (451/2) (226) entry (.leaf rules2 v2 2852 bins2) (.leaf rules3 v3 2903 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon224J8K6End11MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon224J8K72End77MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨959/3200, 193/640, 960979762071/500000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨74850681609137936, 1446032508401320, 77708543/2000000, 194271359/5000000, 174537999/5000000, 398079447/10000000⟩, ⟨36962261, 36962261, 87127039/5000000, 174254081/10000000, 87127039/5000000, 93765039/5000000⟩, 0, 1/20, 411193270209866817140368645139350987661843853506599531195604106159/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2753, 3500, 4950279/625000, 1275081/156250, ⟨1265207440625700, 1265207440625700, 347740123/10000000, 173870063/5000000, 347740123/10000000, 361016123/10000000⟩⟩,
⟨3500, 4449, 81605181/10000000, 21001087/2500000, ⟨1122185251494551, 1122185251494551, 346540541/10000000, 2707348/78125, 346540541/10000000, 359816541/10000000⟩⟩,
⟨4449, 5656, 16800869/2000000, 21601181/2500000, ⟨995270333635038, 995270333635038, 172670177/5000000, 345340357/10000000, 172670177/5000000, 179308177/5000000⟩⟩,
⟨5656, 7191, 86404721/10000000, 88805857/10000000, ⟨882675587118193, 882675587118193, 344139787/10000000, 34413979/1000000, 344139787/10000000, 357415787/10000000⟩⟩,
⟨7191, 9142, 44402927/5000000, 45603173/5000000, ⟨782843862430993, 782843862430993, 171469771/5000000, 68587909/2000000, 171469771/5000000, 178107771/5000000⟩⟩,
⟨9142, 11621, 91206343/10000000, 23401423/2500000, ⟨694342915849629, 694342915849629, 341739869/10000000, 10679371/312500, 341739869/10000000, 355015869/10000000⟩⟩,
⟨11621, 14774, 93605689/10000000, 96006243/10000000, ⟨615809964713572, 615809964713572, 170269797/5000000, 340539597/10000000, 170269797/5000000, 176907797/5000000⟩⟩,
⟨14774, 18781, 600039/62500, 98406011/10000000, ⟨546180767194993, 546180767194993, 33933971/1000000, 339339713/10000000, 33933971/1000000, 35261571/1000000⟩⟩,
⟨18781, 23876, 12300751/1250000, 25201573/2500000, ⟨484412090686485, 484412090686485, 338139569/10000000, 84534893/2500000, 338139569/10000000, 351415569/10000000⟩⟩,
⟨23876, 30352, 100806289/10000000, 51603089/5000000, ⟨429637422736340, 429637422736340, 168469813/5000000, 336939629/10000000, 168469813/5000000, 175107813/5000000⟩⟩,
⟨30352, 38585, 4128247/400000, 10560619/1000000, ⟨381053984501678, 381053984501678, 16786981/500000, 335739623/10000000, 16786981/500000, 17450781/500000⟩⟩,
⟨38585, 49052, 105606187/10000000, 27001591/2500000, ⟨337961632828992, 337961632828992, 334539533/10000000, 20908721/625000, 334539533/10000000, 347815533/10000000⟩⟩,
⟨49052, 59868, 108006361/10000000, 859367/78125, ⟨305913318001042, 305913318001042, 83385807/2500000, 333543231/10000000, 83385807/2500000, 86704807/2500000⟩⟩,
⟨59868, 73177, 109998973/10000000, 56003183/5000000, ⟨276699553928150, 276699553928150, 83134883/2500000, 66507907/2000000, 83134883/2500000, 86453883/2500000⟩⟩,
⟨73177, 89997, 112006363/10000000, 57037659/5000000, ⟨249506430505593, 249506430505593, 331505057/10000000, 16575253/500000, 331505057/10000000, 344781057/10000000⟩⟩,
⟨89997, 109167, 22815063/2000000, 58003171/5000000, ⟨226542699683805, 226542699683805, 41317443/1250000, 330539547/10000000, 41317443/1250000, 42976943/1250000⟩⟩,
⟨109167, 138779, 116006339/10000000, 59203191/5000000, ⟨200924956329507, 200924956329507, 13173581/400000, 41167441/1250000, 13173581/400000, 13704621/400000⟩⟩,
⟨138779, 176423, 118406379/10000000, 120806399/10000000, ⟨178204291345128, 178204291345128, 82034879/2500000, 328139519/10000000, 82034879/2500000, 85353879/2500000⟩⟩,
⟨176423, 224277, 30201599/2500000, 123206373/10000000, ⟨158053235391449, 158053235391449, 326939529/10000000, 81734883/2500000, 326939529/10000000, 340215529/10000000⟩⟩,
⟨224277, 285112, 12320637/1000000, 1004851/80000, ⟨140180631205852, 140180631205852, 40717441/1250000, 325739531/10000000, 40717441/1250000, 42376941/1250000⟩⟩,
⟨285112, 362449, 31401593/2500000, 16000799/1250000, ⟨124328961639199, 124328961639199, 324539519/10000000, 162269761/5000000, 324539519/10000000, 337815519/10000000⟩⟩,
⟨362449, 460763, 128006389/10000000, 16300799/1250000, ⟨110269894953492, 110269894953492, 323339519/10000000, 161669761/5000000, 323339519/10000000, 336615519/10000000⟩⟩,
⟨460763, 585745, 130406389/10000000, 41502/3125, ⟨97800587678597, 97800587678597, 80534879/2500000, 322139519/10000000, 80534879/2500000, 83853879/2500000⟩⟩,
⟨585745, 744627, 132806397/10000000, 135206389/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨744627, 946607, 67603193/5000000, 68803197/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨946607, 1203374, 137606391/10000000, 43752/3125, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1203374, 1657200, 140006397/10000000, 143206401/10000000, ⟨58144454067703, 58144454067703, 63387903/2000000, 158469759/5000000, 63387903/2000000, 66043103/2000000⟩⟩,
⟨1657200, 2282176, 71603199/5000000, 146406401/10000000, ⟨49547436819294, 49547436819294, 63067903/2000000, 157669759/5000000, 63067903/2000000, 65723103/2000000⟩⟩,
⟨2282176, 3142848, 73203199/5000000, 149606401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3142848, 4328103, 74803199/5000000, 47752/3125, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4328103, 5960351, 152806397/10000000, 156006401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5960351, 8891799, 78003199/5000000, 160006401/10000000, ⟨25101573201633, 25101573201633, 61707903/2000000, 154269759/5000000, 61707903/2000000, 64363103/2000000⟩⟩,
⟨8891799, 13265006, 80003199/5000000, 164006401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨13265006, 19789063, 82003199/5000000, 168006401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨19789063, 29521813, 84003199/5000000, 172006401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨29521813, 55987555, 86003199/5000000, 178406401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨55987555, 218138338, 89203199/5000000, 192006401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨218138338, 2049045680, 96003199/5000000, 214406401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2049045680, 142219859002, 107203199/5000000, 256806401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨142219859002, 1446032508401320, 128403199/5000000, 349076001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨194271359/5000000,[]⟩,⟨174254081/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2753 bins0 (restrictWindow PackedActualS8Row224.row (224) (449/2)) (449/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨81556178714181152, 1563211493912363, 389400683/10000000, 194700343/5000000, 174927593/5000000, 199466989/5000000⟩, ⟨38428272, 38428272, 87321519/5000000, 174643041/10000000, 87321519/5000000, 93959519/5000000⟩, 0, 1/20, 432946060695179367066401642565382187672568819788656491187016353021/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2802, 3562, 39690443/5000000, 10222597/1250000, ⟨1366500866153267, 1366500866153267, 43563787/1250000, 348510299/10000000, 43563787/1250000, 45223287/1250000⟩⟩,
⟨3562, 4529, 81780773/10000000, 42091283/5000000, ⟨1211869090143195, 1211869090143195, 347309401/10000000, 86827351/2500000, 347309401/10000000, 360585401/10000000⟩⟩,
⟨4529, 5757, 84182563/10000000, 86581719/10000000, ⟨1074876960650897, 1074876960650897, 2703983/78125, 346109827/10000000, 2703983/78125, 11230807/312500⟩⟩,
⟨5757, 7319, 21645429/2500000, 88982291/10000000, ⟨953303078058671, 953303078058671, 172454769/5000000, 344909541/10000000, 172454769/5000000, 179092769/5000000⟩⟩,
⟨7319, 9305, 5561393/625000, 91383073/10000000, ⟨845470930741850, 845470930741850, 85927287/2500000, 343709151/10000000, 85927287/2500000, 89246287/2500000⟩⟩,
⟨9305, 11829, 9138307/1000000, 11722887/1250000, ⟨749864602226285, 749864602226285, 21406821/625000, 342509139/10000000, 21406821/625000, 22236571/625000⟩⟩,
⟨11829, 15037, 93783093/10000000, 96182693/10000000, ⟨665083646116471, 665083646116471, 170654669/5000000, 341309341/10000000, 170654669/5000000, 177292669/5000000⟩⟩,
⟨15037, 19116, 9618269/1000000, 98582811/10000000, ⟨589872782808637, 589872782808637, 340109279/10000000, 170054641/5000000, 340109279/10000000, 353385279/10000000⟩⟩,
⟨19116, 24302, 12322851/1250000, 100983141/10000000, ⟨523161601544559, 523161601544559, 169454557/5000000, 338909117/10000000, 169454557/5000000, 176092557/5000000⟩⟩,
⟨24302, 30894, 50491569/5000000, 51691587/5000000, ⟨464001941508752, 464001941508752, 337709097/10000000, 3377091/100000, 337709097/10000000, 350985097/10000000⟩⟩,
⟨30894, 39274, 103383171/10000000, 52891591/5000000, ⟨411532653972169, 411532653972169, 336509093/10000000, 42063637/1250000, 336509093/10000000, 349785093/10000000⟩⟩,
⟨39274, 49927, 105783179/10000000, 54091587/5000000, ⟨364996864215369, 364996864215369, 335309097/10000000, 3353091/100000, 335309097/10000000, 348585097/10000000⟩⟩,
⟨49927, 59874, 108183171/10000000, 54999989/5000000, ⟨333301856243135, 333301856243135, 66880139/2000000, 167200349/5000000, 66880139/2000000, 69535339/2000000⟩⟩,
⟨59874, 74482, 4399999/400000, 112183129/10000000, ⟨298834822885308, 298834822885308, 1041591/31250, 333309123/10000000, 1041591/31250, 2166157/62500⟩⟩,
⟨74482, 89997, 56091563/5000000, 57037659/5000000, ⟨271858460059331, 271858460059331, 13294521/400000, 83090757/2500000, 13294521/400000, 13825561/400000⟩⟩,
⟨89997, 111114, 22815063/2000000, 116183121/10000000, ⟨244665355513568, 244665355513568, 331309123/10000000, 165654563/5000000, 331309123/10000000, 344585123/10000000⟩⟩,
⟨111114, 141254, 58091559/5000000, 118583151/10000000, ⟨216998379884990, 216998379884990, 330109109/10000000, 41263639/1250000, 330109109/10000000, 343385109/10000000⟩⟩,
⟨141254, 179569, 29645787/2500000, 2419663/200000, ⟨192460312580641, 192460312580641, 328909109/10000000, 41113639/1250000, 328909109/10000000, 342185109/10000000⟩⟩,
⟨179569, 228278, 120983147/10000000, 30845799/2500000, ⟨170696587676142, 170696587676142, 163854543/5000000, 327709089/10000000, 163854543/5000000, 170492543/5000000⟩⟩,
⟨228278, 290198, 123383193/10000000, 125783189/10000000, ⟨151394347788250, 151394347788250, 32650909/1000000, 326509093/10000000, 32650909/1000000, 33978509/1000000⟩⟩,
⟨290198, 368914, 62891593/5000000, 12818319/1000000, ⟨134274733945735, 134274733945735, 325309089/10000000, 81327273/2500000, 325309089/10000000, 338585089/10000000⟩⟩,
⟨368914, 468982, 128183187/10000000, 65291599/5000000, ⟨119090956032194, 119090956032194, 64821817/2000000, 10128409/312500, 64821817/2000000, 67477017/2000000⟩⟩,
⟨468982, 596193, 26116639/2000000, 132983199/10000000, ⟨105624199988508, 105624199988508, 64581817/2000000, 10090909/312500, 64581817/2000000, 67237017/2000000⟩⟩,
⟨596193, 757910, 33245799/2500000, 135383201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨757910, 963492, 67691599/5000000, 34445799/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨963492, 1224839, 137783193/10000000, 140183201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1224839, 1686759, 70091599/5000000, 35845799/2500000, ⟨62795764319050, 62795764319050, 158854543/5000000, 317709089/10000000, 158854543/5000000, 165492543/5000000⟩⟩,
⟨1686759, 2322883, 143383193/10000000, 73291599/5000000, ⟨53511016513895, 53511016513895, 63221817/2000000, 9878409/312500, 63221817/2000000, 65877017/2000000⟩⟩,
⟨2322883, 3198907, 29316639/2000000, 149783199/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3198907, 4405304, 37445799/2500000, 191229/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4405304, 6066667, 152983197/10000000, 156183201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6066667, 9050404, 78091599/5000000, 160183201/10000000, ⟨27109586029347, 27109586029347, 77327271/2500000, 309309087/10000000, 77327271/2500000, 80646271/2500000⟩⟩,
⟨9050404, 13501616, 80091599/5000000, 164183201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨13501616, 20142045, 82091599/5000000, 168183201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨20142045, 30048400, 84091599/5000000, 172183201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨30048400, 38428272, 86091599/5000000, 174643041/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨38428272, 56986217, 87321519/5000000, 178583201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨56986217, 222029319, 89291599/5000000, 192183201/10000000, ⟨5473330905596, 5473330905596, 293309083/10000000, 146654543/5000000, 293309083/10000000, 306585083/10000000⟩⟩,
⟨222029319, 2085594951, 96091599/5000000, 214583201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2085594951, 156813023586, 107291599/5000000, 257783201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨156813023586, 1563211493912363, 128891599/5000000, 349855189/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨194700343/5000000,[]⟩,⟨174643041/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2802 bins1 (restrictWindow PackedActualS8Row224.row (449/2) (225)) (225) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨88862387669258544, 1689886057541910, 97564663/2500000, 78051731/2000000, 350634373/10000000, 399788507/10000000⟩, ⟨39952427, 39952427, 87515999/5000000, 175032001/10000000, 87515999/5000000, 94153999/5000000⟩, 0, 1/20, 1458718748978032148417304526485319590690196773981801119030928082161/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2852, 3626, 19889439/2500000, 16391771/2000000, ⟨1475720391383996, 1475720391383996, 13971169/400000, 87319807/2500000, 13971169/400000, 14502209/400000⟩⟩,
⟨3626, 4610, 20489713/2500000, 84359833/10000000, ⟨1308782609169692, 1308782609169692, 21754921/625000, 348078739/10000000, 21754921/625000, 22584671/625000⟩⟩,
⟨4610, 5860, 8435983/1000000, 1735181/200000, ⟨1160831461919816, 1160831461919816, 43359891/1250000, 346879131/10000000, 43359891/1250000, 45019391/1250000⟩⟩,
⟨5860, 7450, 86759047/10000000, 17831939/2000000, ⟨1029531980870366, 1029531980870366, 172839403/5000000, 345678809/10000000, 172839403/5000000, 179477403/5000000⟩⟩,
⟨7450, 9471, 22289923/2500000, 91559899/10000000, ⟨913103610318118, 913103610318118, 344478703/10000000, 172239353/5000000, 344478703/10000000, 357754703/10000000⟩⟩,
⟨9471, 12040, 11444987/1250000, 93959899/10000000, ⟨809850276464121, 809850276464121, 21454919/625000, 343278707/10000000, 21454919/625000, 22284669/625000⟩⟩,
⟨12040, 15305, 11744987/1250000, 1927187/200000, ⟨718292466056719, 718292466056719, 171039489/5000000, 342078981/10000000, 171039489/5000000, 177677489/5000000⟩⟩,
⟨15305, 19457, 96359347/10000000, 98759623/10000000, ⟨637059562178010, 637059562178010, 340878841/10000000, 85219711/2500000, 340878841/10000000, 354154841/10000000⟩⟩,
⟨19457, 24735, 4937981/500000, 101159747/10000000, ⟨565017658313233, 565017658313233, 16983939/500000, 339678783/10000000, 16983939/500000, 17647739/500000⟩⟩,
⟨24735, 31445, 1580621/156250, 51779977/5000000, ⟨501120510786621, 501120510786621, 84619669/2500000, 338478679/10000000, 84619669/2500000, 87938669/2500000⟩⟩,
⟨31445, 39974, 103559951/10000000, 105959847/10000000, ⟨444456410160029, 444456410160029, 33727873/1000000, 337278733/10000000, 33727873/1000000, 35055473/1000000⟩⟩,
⟨39974, 50817, 26489961/2500000, 13544983/1250000, ⟨394197138037514, 394197138037514, 336078721/10000000, 84019681/2500000, 336078721/10000000, 349354721/10000000⟩⟩,
⟨50817, 59874, 108359861/10000000, 54999989/5000000, ⟨363160697660432, 363160697660432, 41907333/1250000, 335258667/10000000, 41907333/1250000, 43566833/1250000⟩⟩,
⟨59874, 75811, 4399999/400000, 28089997/2500000, ⟨322739309566239, 322739309566239, 334078659/10000000, 167039331/5000000, 334078659/10000000, 347354659/10000000⟩⟩,
⟨75811, 89997, 22471997/2000000, 57037659/5000000, ⟨296212895820232, 296212895820232, 166610497/5000000, 333220997/10000000, 166610497/5000000, 173248497/5000000⟩⟩,
⟨89997, 113096, 22815063/2000000, 29089981/2500000, ⟨264237441583824, 264237441583824, 332078691/10000000, 166039347/5000000, 332078691/10000000, 345354691/10000000⟩⟩,
⟨113096, 143774, 116359921/10000000, 118759981/10000000, ⟨234356930101271, 234356930101271, 330878663/10000000, 165439333/5000000, 330878663/10000000, 344154663/10000000⟩⟩,
⟨143774, 182772, 59379989/5000000, 121159949/10000000, ⟨207856277942230, 207856277942230, 164839339/5000000, 329678681/10000000, 164839339/5000000, 171477339/5000000⟩⟩,
⟨182772, 232349, 60579973/5000000, 3088999/250000, ⟨184351881510513, 184351881510513, 328478673/10000000, 82119669/2500000, 328478673/10000000, 341754673/10000000⟩⟩,
⟨232349, 295374, 123559957/10000000, 62979989/5000000, ⟨163505304242690, 163505304242690, 40909833/1250000, 327278667/10000000, 40909833/1250000, 42569333/1250000⟩⟩,
⟨295374, 375494, 5038399/400000, 128359979/10000000, ⟨145016185518839, 145016185518839, 326078663/10000000, 163039333/5000000, 326078663/10000000, 339354663/10000000⟩⟩,
⟨375494, 477347, 16044997/1250000, 130759991/10000000, ⟨128617741591428, 128617741591428, 324878657/10000000, 16243933/500000, 324878657/10000000, 338154657/10000000⟩⟩,
⟨477347, 606827, 32689997/2500000, 16644999/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨606827, 771429, 133159989/10000000, 135560001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨771429, 980678, 67779999/5000000, 34489999/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨980678, 1350519, 137959993/10000000, 141159997/10000000, ⟨76465869094736, 76465869094736, 63935731/2000000, 159839329/5000000, 63935731/2000000, 66590931/2000000⟩⟩,
⟨1350519, 1859838, 70579997/5000000, 144360001/10000000, ⟨65159901598429, 65159901598429, 79519663/2500000, 63615731/2000000, 79519663/2500000, 82838663/2500000⟩⟩,
⟨1859838, 2561234, 72179999/5000000, 147559999/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2561234, 3527147, 36889999/2500000, 3769/250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3527147, 4857332, 150759997/10000000, 3849/250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4857332, 6689167, 153959997/10000000, 157160001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6689167, 9979065, 78579999/5000000, 161160001/10000000, ⟨28130215065275, 28130215065275, 77419663/2500000, 61935731/2000000, 77419663/2500000, 80738663/2500000⟩⟩,
⟨9979065, 14887016, 80579999/5000000, 165160001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨14887016, 22208818, 82579999/5000000, 169160001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨22208818, 33131664, 84579999/5000000, 173160001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨33131664, 62833567, 86579999/5000000, 179560001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨62833567, 225989704, 89779999/5000000, 192360001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨225989704, 2299597627, 96179999/5000000, 215560001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2299597627, 159610131416, 107779999/5000000, 257960001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨159610131416, 1689886057541910, 128979999/5000000, 43829297/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨78051731/2000000,[]⟩,⟨175032001/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2852 bins2 (restrictWindow PackedActualS8Row224.row (225) (451/2)) (451/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨96823123235769360, 1826825671763268, 391116621/10000000, 24444789/625000, 351413561/10000000, 80128607/2000000⟩, ⟨41537035, 41537035, 87710479/5000000, 175420961/10000000, 87710479/5000000, 94348479/5000000⟩, 0, 1/20, 245741973631003866739121119303943272878328714266794448343602394669/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2903, 3691, 39867499/5000000, 82136529/10000000, ⟨1593701806874518, 1593701806874518, 350048357/10000000, 8751209/250000, 350048357/10000000, 363324357/10000000⟩⟩,
⟨3691, 4692, 41068263/5000000, 5283509/625000, ⟨1413513907665065, 1413513907665065, 6976971/200000, 348848553/10000000, 6976971/200000, 7242491/200000⟩⟩,
⟨4692, 5965, 84536141/10000000, 17387329/2000000, ⟨1253642952623141, 1253642952623141, 347648299/10000000, 173824151/5000000, 347648299/10000000, 360924299/10000000⟩⟩,
⟨5965, 7583, 43468321/5000000, 89336643/10000000, ⟨1111881641660758, 1111881641660758, 3464483/100000, 346448303/10000000, 3464483/100000, 3597243/100000⟩⟩,
⟨7583, 9640, 279177/31250, 18347353/2000000, ⟨986144531309384, 986144531309384, 345248239/10000000, 172624121/5000000, 345248239/10000000, 358524239/10000000⟩⟩,
⟨9640, 12254, 45868381/5000000, 47068039/5000000, ⟨874661780006892, 874661780006892, 172024291/5000000, 68809717/2000000, 172024291/5000000, 178662291/5000000⟩⟩,
⟨12254, 15579, 3765443/400000, 96536793/10000000, ⟨775727698715130, 775727698715130, 13713929/400000, 85712057/2500000, 13713929/400000, 14244969/400000⟩⟩,
⟨15579, 19804, 9653679/1000000, 49468197/5000000, ⟨688022480744368, 688022480744368, 13665937/400000, 85412107/2500000, 13665937/400000, 14196977/400000⟩⟩,
⟨19804, 23241, 98936391/10000000, 50268367/5000000, ⟨635113994380568, 635113994380568, 68169651/2000000, 170424129/5000000, 68169651/2000000, 70824851/2000000⟩⟩,
⟨23241, 29545, 100536731/10000000, 1029367/100000, ⟨563296548868710, 563296548868710, 21228017/625000, 13585931/400000, 21228017/625000, 22057767/625000⟩⟩,
⟨29545, 37559, 102936697/10000000, 21067337/2000000, ⟨499599594544525, 499599594544525, 338448279/10000000, 169224141/5000000, 338448279/10000000, 351724279/10000000⟩⟩,
⟨37559, 47747, 52668341/5000000, 107736717/10000000, ⟨443104379879152, 443104379879152, 337248263/10000000, 168624133/5000000, 337248263/10000000, 350524263/10000000⟩⟩,
⟨47747, 59868, 53868357/5000000, 859367/78125, ⟨395714270752374, 395714270752374, 168058567/5000000, 336117137/10000000, 168058567/5000000, 174696567/5000000⟩⟩,
⟨59868, 71230, 109998973/10000000, 22347339/2000000, ⟨362783574389066, 362783574389066, 167624137/5000000, 335248277/10000000, 167624137/5000000, 174262137/5000000⟩⟩,
⟨71230, 89997, 27934173/2500000, 57037659/5000000, ⟨322749123316075, 322749123316075, 334078963/10000000, 167039483/5000000, 334078963/10000000, 347354963/10000000⟩⟩,
⟨89997, 115114, 22815063/2000000, 7283549/625000, ⟨285374402411957, 285374402411957, 33284823/1000000, 332848233/10000000, 33284823/1000000, 34612423/1000000⟩⟩,
⟨115114, 146338, 116536781/10000000, 14867093/1250000, ⟨253104886603056, 253104886603056, 331648249/10000000, 82912063/2500000, 331648249/10000000, 344924249/10000000⟩⟩,
⟨146338, 186033, 118936741/10000000, 24267359/2000000, ⟨224483328306561, 224483328306561, 10326507/312500, 330448227/10000000, 10326507/312500, 5370691/156250⟩⟩,
⟨186033, 236494, 15167099/1250000, 123736783/10000000, ⟨199098974988817, 199098974988817, 32924823/1000000, 329248233/10000000, 32924823/1000000, 34252423/1000000⟩⟩,
⟨236494, 300643, 6186839/500000, 126136789/10000000, ⟨176584890099853, 176584890099853, 328048227/10000000, 32804823/1000000, 328048227/10000000, 341324227/10000000⟩⟩,
⟨300643, 382192, 63068393/5000000, 25707357/2000000, ⟨156616780279549, 156616780279549, 326848229/10000000, 40856029/1250000, 326848229/10000000, 340124229/10000000⟩⟩,
⟨382192, 485862, 64268391/5000000, 130936801/10000000, ⟨138906516703111, 138906516703111, 325648221/10000000, 10176507/312500, 325648221/10000000, 338924221/10000000⟩⟩,
⟨485862, 617651, 65468399/5000000, 13333679/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨617651, 785189, 133336787/10000000, 135736799/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨785189, 998171, 33934199/2500000, 172671/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨998171, 1374609, 138136797/10000000, 176671/12500, ⟨82582779539202, 82582779539202, 320448221/10000000, 10014007/312500, 320448221/10000000, 333724221/10000000⟩⟩,
⟨1374609, 1893012, 141336797/10000000, 144536799/10000000, ⟨70372406730653, 70372406730653, 159424111/5000000, 12753929/400000, 159424111/5000000, 166062111/5000000⟩⟩,
⟨1893012, 2606919, 36134199/2500000, 73868399/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2606919, 3590061, 29547359/2000000, 150936799/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3590061, 4943973, 37734199/2500000, 192671/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4943973, 6808483, 154136797/10000000, 196671/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6808483, 10157064, 157336797/10000000, 161336801/10000000, ⟨30380505314305, 30380505314305, 310448221/10000000, 9701507/312500, 310448221/10000000, 323724221/10000000⟩⟩,
⟨10157064, 15152559, 80668399/5000000, 165336801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨15152559, 22604962, 82668399/5000000, 169336801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨22604962, 33722640, 84668399/5000000, 173336801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨33722640, 63954343, 86668399/5000000, 179736801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨63954343, 230020731, 89868399/5000000, 192536801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨230020731, 2340616047, 96268399/5000000, 215736801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2340616047, 175987709999, 107868399/5000000, 258936801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨175987709999, 1826825671763268, 129468399/5000000, 87853391/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨24444789/625000,[]⟩,⟨175420961/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2903 bins3 (restrictWindow PackedActualS8Row224.row (451/2) (226)) (226) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2753 bins0) (.leaf rules1 v1 2802 bins1)) (.split (.leaf rules2 v2 2852 bins2) (.leaf rules3 v3 2903 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job8 entry :=
  priceJob pe _ _ _ 226 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 33).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row224.row 224 226) 226 entry=true
    exact (windowNode PackedActualS8Row224.row (224) (225) (226) entry (.split (.leaf rules0 v0 2753 bins0) (.leaf rules1 v1 2802 bins1)) (.split (.leaf rules2 v2 2852 bins2) (.leaf rules3 v3 2903 bins3)) (by decide +kernel) (windowNode PackedActualS8Row224.row (224) (449/2) (225) entry (.leaf rules0 v0 2753 bins0) (.leaf rules1 v1 2802 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row224.row (225) (451/2) (226) entry (.leaf rules2 v2 2852 bins2) (.leaf rules3 v3 2903 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon224J8K72End77MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon224J8K78End83MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨193/640, 971/3200, 191877651863/100000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨67107460135123952, 1798986777615938, 77490143/2000000, 193725359/5000000, 175629999/5000000, 19873479/500000⟩, ⟨36962261, 36962261, 87127039/5000000, 174254081/10000000, 87127039/5000000, 93765039/5000000⟩, 0, 1/20, 1278898039730137153033074662101870028398241779696374392514854064057/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2753, 3500, 4950279/625000, 1275081/156250, ⟨1134323109144353, 1134323109144353, 346648123/10000000, 173324063/5000000, 346648123/10000000, 359924123/10000000⟩⟩,
⟨3500, 4449, 81605181/10000000, 21001087/2500000, ⟨1006096409677865, 1006096409677865, 345448541/10000000, 10795267/312500, 345448541/10000000, 358724541/10000000⟩⟩,
⟨4449, 5656, 16800869/2000000, 21601181/2500000, ⟨892310701816394, 892310701816394, 172124177/5000000, 344248357/10000000, 172124177/5000000, 178762177/5000000⟩⟩,
⟨5656, 7191, 86404721/10000000, 88805857/10000000, ⟨791363759171837, 791363759171837, 343047787/10000000, 34304779/1000000, 343047787/10000000, 356323787/10000000⟩⟩,
⟨7191, 9142, 44402927/5000000, 45603173/5000000, ⟨701859517652018, 701859517652018, 170923771/5000000, 68369509/2000000, 170923771/5000000, 177561771/5000000⟩⟩,
⟨9142, 11621, 91206343/10000000, 23401423/2500000, ⟨622513897586158, 622513897586158, 340647869/10000000, 5322623/156250, 340647869/10000000, 353923869/10000000⟩⟩,
⟨11621, 14774, 93605689/10000000, 96006243/10000000, ⟨552105094695397, 552105094695397, 169723797/5000000, 339447597/10000000, 169723797/5000000, 176361797/5000000⟩⟩,
⟨14774, 18781, 600039/62500, 98406011/10000000, ⟨489678961809682, 489678961809682, 33824771/1000000, 338247713/10000000, 33824771/1000000, 35152371/1000000⟩⟩,
⟨18781, 23876, 12300751/1250000, 25201573/2500000, ⟨434300187598381, 434300187598381, 337047569/10000000, 84261893/2500000, 337047569/10000000, 350323569/10000000⟩⟩,
⟨23876, 30352, 100806289/10000000, 51603089/5000000, ⟨385191899378996, 385191899378996, 167923813/5000000, 335847629/10000000, 167923813/5000000, 174561813/5000000⟩⟩,
⟨30352, 38585, 4128247/400000, 10560619/1000000, ⟨341634364905434, 341634364905434, 16732381/500000, 334647623/10000000, 16732381/500000, 17396181/500000⟩⟩,
⟨38585, 49052, 105606187/10000000, 27001591/2500000, ⟨302999870070711, 302999870070711, 333447533/10000000, 20840471/625000, 333447533/10000000, 346723533/10000000⟩⟩,
⟨49052, 59868, 108006361/10000000, 859367/78125, ⟨274266918499942, 274266918499942, 83112807/2500000, 332451231/10000000, 83112807/2500000, 86431807/2500000⟩⟩,
⟨59868, 73177, 109998973/10000000, 56003183/5000000, ⟨248075286496429, 248075286496429, 82861883/2500000, 66289507/2000000, 82861883/2500000, 86180883/2500000⟩⟩,
⟨73177, 89997, 112006363/10000000, 57037659/5000000, ⟨223695262069157, 223695262069157, 330413057/10000000, 16520653/500000, 330413057/10000000, 343689057/10000000⟩⟩,
⟨89997, 109167, 22815063/2000000, 58003171/5000000, ⟨203107104185386, 203107104185386, 41180943/1250000, 329447547/10000000, 41180943/1250000, 42840443/1250000⟩⟩,
⟨109167, 138779, 116006339/10000000, 59203191/5000000, ⟨180139488474449, 180139488474449, 13129901/400000, 41030941/1250000, 13129901/400000, 13660941/400000⟩⟩,
⟨138779, 176423, 118406379/10000000, 120806399/10000000, ⟨159769251531990, 159769251531990, 81761879/2500000, 327047519/10000000, 81761879/2500000, 85080879/2500000⟩⟩,
⟨176423, 224277, 30201599/2500000, 123206373/10000000, ⟨141702800365203, 141702800365203, 325847529/10000000, 81461883/2500000, 325847529/10000000, 339123529/10000000⟩⟩,
⟨224277, 285112, 12320637/1000000, 1004851/80000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨285112, 362449, 31401593/2500000, 16000799/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨362449, 460763, 128006389/10000000, 16300799/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨460763, 634530, 130406389/10000000, 41752/3125, ⟨84245113956518, 84245113956518, 64129503/2000000, 160323759/5000000, 64129503/2000000, 66784703/2000000⟩⟩,
⟨634530, 873829, 133606397/10000000, 136806401/10000000, ⟨71788945692021, 71788945692021, 63809503/2000000, 159523759/5000000, 63809503/2000000, 66464703/2000000⟩⟩,
⟨873829, 1203374, 68403199/5000000, 43752/3125, ⟨61174508691482, 61174508691482, 63489503/2000000, 158723759/5000000, 63489503/2000000, 66144703/2000000⟩⟩,
⟨1203374, 1657200, 140006397/10000000, 143206401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1657200, 2282176, 71603199/5000000, 146406401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2282176, 3404606, 73203199/5000000, 150406399/10000000, ⟨36369503472893, 36369503472893, 78061879/2500000, 312247519/10000000, 78061879/2500000, 81380879/2500000⟩⟩,
⟨3404606, 5079076, 37601599/2500000, 154406401/10000000, ⟨29776828963984, 29776828963984, 62049503/2000000, 155123759/5000000, 62049503/2000000, 64704703/2000000⟩⟩,
⟨5079076, 7577091, 77203199/5000000, 158406401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7577091, 11303692, 79203199/5000000, 162406401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨11303692, 16863127, 81203199/5000000, 166406401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨16863127, 27252068, 83203199/5000000, 171206401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨27252068, 51683027, 85603199/5000000, 177606401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨51683027, 201367066, 88803199/5000000, 191206401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨201367066, 2049045680, 95603199/5000000, 214406401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2049045680, 154064934024, 107203199/5000000, 257606401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨154064934024, 1798986777615938, 128803199/5000000, 351260001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨193725359/5000000,[]⟩,⟨174254081/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2753 bins0 (restrictWindow PackedActualS8Row224.row (224) (449/2)) (449/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨73101460216540032, 1945715654375253, 194153123/5000000, 388306249/10000000, 352044061/10000000, 199161183/5000000⟩, ⟨38428272, 38428272, 87321519/5000000, 174643041/10000000, 87321519/5000000, 93959519/5000000⟩, 0, 1/20, 1077768339185376227366997529956725375343361221898191502941699737859/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2802, 3562, 39690443/5000000, 10222597/1250000, ⟨1224839249188611, 1224839249188611, 347415859/10000000, 173707931/5000000, 347415859/10000000, 360691859/10000000⟩⟩,
⟨3562, 4529, 81780773/10000000, 42091283/5000000, ⟨1086237750192096, 1086237750192096, 86553741/2500000, 346214967/10000000, 86553741/2500000, 89872741/2500000⟩⟩,
⟨4529, 5757, 84182563/10000000, 86581719/10000000, ⟨963447241098284, 963447241098284, 345015387/10000000, 34501539/1000000, 345015387/10000000, 358291387/10000000⟩⟩,
⟨5757, 7319, 21645429/2500000, 88982291/10000000, ⟨854476609052958, 854476609052958, 343815101/10000000, 5372111/156250, 343815101/10000000, 357091101/10000000⟩⟩,
⟨7319, 9305, 5561393/625000, 91383073/10000000, ⟨757823142063413, 757823142063413, 34261471/1000000, 342614713/10000000, 34261471/1000000, 35589071/1000000⟩⟩,
⟨9305, 11829, 9138307/1000000, 11722887/1250000, ⟨672128074802804, 672128074802804, 341414699/10000000, 170707351/5000000, 341414699/10000000, 354690699/10000000⟩⟩,
⟨11829, 15037, 93783093/10000000, 96182693/10000000, ⟨596136141537984, 596136141537984, 3402149/100000, 340214903/10000000, 3402149/100000, 3534909/100000⟩⟩,
⟨15037, 19116, 9618269/1000000, 98582811/10000000, ⟨528722194261011, 528722194261011, 339014841/10000000, 84753711/2500000, 339014841/10000000, 352290841/10000000⟩⟩,
⟨19116, 24302, 12322851/1250000, 100983141/10000000, ⟨468926788933537, 468926788933537, 84453669/2500000, 337814679/10000000, 84453669/2500000, 87772669/2500000⟩⟩,
⟨24302, 30894, 50491569/5000000, 51691587/5000000, ⟨415900058123998, 415900058123998, 16830733/500000, 336614663/10000000, 16830733/500000, 17494533/500000⟩⟩,
⟨30894, 39274, 103383171/10000000, 52891591/5000000, ⟨368870126168901, 368870126168901, 2620427/78125, 335414659/10000000, 2620427/78125, 10896583/312500⟩⟩,
⟨39274, 49927, 105783179/10000000, 54091587/5000000, ⟨327158581596982, 327158581596982, 16710733/500000, 334214663/10000000, 16710733/500000, 17374533/500000⟩⟩,
⟨49927, 59874, 108183171/10000000, 54999989/5000000, ⟨298749313275754, 298749313275754, 166653129/5000000, 333306261/10000000, 166653129/5000000, 173291129/5000000⟩⟩,
⟨59874, 74482, 4399999/400000, 112183129/10000000, ⟨267855388284254, 267855388284254, 166107341/5000000, 66442937/2000000, 166107341/5000000, 172745341/5000000⟩⟩,
⟨74482, 89997, 56091563/5000000, 57037659/5000000, ⟨243675595348869, 243675595348869, 82817147/2500000, 331268591/10000000, 82817147/2500000, 86136147/2500000⟩⟩,
⟨89997, 111114, 22815063/2000000, 116183121/10000000, ⟨219301529748237, 219301529748237, 165107343/5000000, 330214689/10000000, 165107343/5000000, 171745343/5000000⟩⟩,
⟨111114, 141254, 58091559/5000000, 118583151/10000000, ⟨194502718056577, 194502718056577, 329014671/10000000, 164507337/5000000, 329014671/10000000, 342290671/10000000⟩⟩,
⟨141254, 179569, 29645787/2500000, 2419663/200000, ⟨172508448840923, 172508448840923, 20488417/625000, 13112587/400000, 20488417/625000, 21318167/625000⟩⟩,
⟨179569, 228278, 120983147/10000000, 30845799/2500000, ⟨153000913110913, 153000913110913, 326614649/10000000, 81653663/2500000, 326614649/10000000, 339890649/10000000⟩⟩,
⟨228278, 290198, 123383193/10000000, 125783189/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨290198, 368914, 62891593/5000000, 12818319/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨368914, 468982, 128183187/10000000, 65291599/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨468982, 645848, 26116639/2000000, 33445799/2500000, ⟨90962186815464, 90962186815464, 321414649/10000000, 80353663/2500000, 321414649/10000000, 334690649/10000000⟩⟩,
⟨645848, 889415, 133783193/10000000, 68491597/5000000, ⟨77512871778375, 77512871778375, 6396293/200000, 319814653/10000000, 6396293/200000, 6661813/200000⟩⟩,
⟨889415, 1224839, 136983191/10000000, 140183201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1224839, 1686759, 70091599/5000000, 35845799/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1686759, 2322883, 143383193/10000000, 73291599/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2322883, 3198907, 29316639/2000000, 149783199/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3198907, 4772209, 37445799/2500000, 192229/12500, ⟨33463111803785, 33463111803785, 311414647/10000000, 6228293/200000, 311414647/10000000, 324690647/10000000⟩⟩,
⟨4772209, 7119300, 153783197/10000000, 157783201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7119300, 10620747, 78891599/5000000, 161783201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨10620747, 17163918, 80891599/5000000, 166583201/10000000, ⟨17644844551639, 17644844551639, 152507323/5000000, 305014649/10000000, 152507323/5000000, 159145323/5000000⟩⟩,
⟨17163918, 27738169, 83291599/5000000, 171383201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨27738169, 52604908, 85691599/5000000, 177783201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨52604908, 204958894, 88891599/5000000, 191383201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨204958894, 2085594951, 95691599/5000000, 214583201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2085594951, 156813023586, 107291599/5000000, 257783201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨156813023586, 1945715654375253, 128891599/5000000, 11001377/312500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨388306249/10000000,[]⟩,⟨174643041/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2802 bins1 (restrictWindow PackedActualS8Row224.row (449/2) (225)) (225) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨79630840968057984, 2104412025027760, 389161777/10000000, 19458089/500000, 352828123/10000000, 399175151/10000000⟩, ⟨39952427, 39952427, 87515999/5000000, 175032001/10000000, 87515999/5000000, 94153999/5000000⟩, 0, 1/20, 1816539797332886041220477706324838812514791390031461333653519274331/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2852, 3626, 19889439/2500000, 16391771/2000000, ⟨1322413890531463, 1322413890531463, 6963647/200000, 348182353/10000000, 6963647/200000, 7229167/200000⟩⟩,
⟨3626, 4610, 20489713/2500000, 84359833/10000000, ⟨1172818585524066, 1172818585524066, 346981861/10000000, 43372733/1250000, 346981861/10000000, 360257861/10000000⟩⟩,
⟨4610, 5860, 8435983/1000000, 1735181/200000, ⟨1040237472336486, 1040237472336486, 345782253/10000000, 21611391/625000, 345782253/10000000, 359058253/10000000⟩⟩,
⟨5860, 7450, 86759047/10000000, 17831939/2000000, ⟨922578152472705, 922578152472705, 344581931/10000000, 172290967/5000000, 344581931/10000000, 357857931/10000000⟩⟩,
⟨7450, 9471, 22289923/2500000, 91559899/10000000, ⟨818245044812763, 818245044812763, 85845457/2500000, 343381831/10000000, 85845457/2500000, 89164457/2500000⟩⟩,
⟨9471, 12040, 11444987/1250000, 93959899/10000000, ⟨725718273664638, 725718273664638, 342181829/10000000, 42772729/1250000, 342181829/10000000, 355457829/10000000⟩⟩,
⟨12040, 15305, 11744987/1250000, 1927187/200000, ⟨643672026302122, 643672026302122, 340982103/10000000, 170491053/5000000, 340982103/10000000, 354258103/10000000⟩⟩,
⟨15305, 19457, 96359347/10000000, 98759623/10000000, ⟨570878073542098, 570878073542098, 169890983/5000000, 339781969/10000000, 169890983/5000000, 176528983/5000000⟩⟩,
⟨19457, 24735, 4937981/500000, 101159747/10000000, ⟨506320305737751, 506320305737751, 67716381/2000000, 84645477/2500000, 67716381/2000000, 70371581/2000000⟩⟩,
⟨24735, 31445, 1580621/156250, 51779977/5000000, ⟨449061169150716, 449061169150716, 337381801/10000000, 84345451/2500000, 337381801/10000000, 350657801/10000000⟩⟩,
⟨31445, 39974, 103559951/10000000, 105959847/10000000, ⟨398283668073560, 398283668073560, 67236371/2000000, 168090929/5000000, 67236371/2000000, 69891571/2000000⟩⟩,
⟨39974, 50817, 26489961/2500000, 13544983/1250000, ⟨353245624301270, 353245624301270, 167490923/5000000, 334981849/10000000, 167490923/5000000, 174128923/5000000⟩⟩,
⟨50817, 59874, 108359861/10000000, 54999989/5000000, ⟨325433431621048, 325433431621048, 334161789/10000000, 2610639/78125, 334161789/10000000, 347437789/10000000⟩⟩,
⟨59874, 75811, 4399999/400000, 28089997/2500000, ⟨289211254708394, 289211254708394, 41622723/1250000, 332981787/10000000, 41622723/1250000, 43282223/1250000⟩⟩,
⟨75811, 89997, 22471997/2000000, 57037659/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨89997, 113096, 22815063/2000000, 29089981/2500000, ⟨236786904341161, 236786904341161, 41372727/1250000, 330981819/10000000, 41372727/1250000, 43032227/1250000⟩⟩,
⟨113096, 143774, 116359921/10000000, 118759981/10000000, ⟨210010555873378, 210010555873378, 82445447/2500000, 329781791/10000000, 82445447/2500000, 85764447/2500000⟩⟩,
⟨143774, 182772, 59379989/5000000, 121159949/10000000, ⟨186262947093376, 186262947093376, 328581803/10000000, 164290903/5000000, 328581803/10000000, 341857803/10000000⟩⟩,
⟨182772, 232349, 60579973/5000000, 3088999/250000, ⟨165200325399363, 165200325399363, 163690899/5000000, 327381801/10000000, 163690899/5000000, 170328899/5000000⟩⟩,
⟨232349, 295374, 123559957/10000000, 62979989/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨295374, 375494, 5038399/400000, 128359979/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨375494, 477347, 16044997/1250000, 130759991/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨477347, 657368, 32689997/2500000, 66979997/5000000, ⟨98214819455765, 98214819455765, 322181781/10000000, 40272723/1250000, 322181781/10000000, 335457781/10000000⟩⟩,
⟨657368, 905280, 133959991/10000000, 137159997/10000000, ⟨83693135634163, 83693135634163, 320581779/10000000, 160290891/5000000, 320581779/10000000, 333857779/10000000⟩⟩,
⟨905280, 1246686, 68579997/5000000, 28071999/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1246686, 1716846, 17544999/1250000, 35889999/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1716846, 2364317, 143559993/10000000, 146759999/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2364317, 3255967, 36689999/2500000, 3749/250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3255967, 4857332, 149959997/10000000, 3849/250, ⟨36131201848650, 36131201848650, 156090889/5000000, 312181781/10000000, 156090889/5000000, 162728889/5000000⟩⟩,
⟨4857332, 7246288, 153959997/10000000, 3949/250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7246288, 10810192, 157959997/10000000, 161960001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨10810192, 17470075, 80979999/5000000, 166760001/10000000, ⟨19051708042047, 19051708042047, 305781777/10000000, 15289089/500000, 305781777/10000000, 319057777/10000000⟩⟩,
⟨17470075, 28232941, 83379999/5000000, 171560001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨28232941, 39952427, 85779999/5000000, 175032001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨39952427, 53543234, 87515999/5000000, 177960001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨53543234, 208614790, 88979999/5000000, 191560001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨208614790, 2122796160, 95779999/5000000, 214760001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2122796160, 172903591233, 107379999/5000000, 258760001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨172903591233, 2104412025027760, 129379999/5000000, 176414063/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨19458089/500000,[]⟩,⟨175032001/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2852 bins2 (restrictWindow PackedActualS8Row224.row (225) (451/2)) (451/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨86743422285912176, 2276051981759582, 97504327/2500000, 390017311/10000000, 176806093/5000000, 400027933/10000000⟩, ⟨41537035, 41537035, 87710479/5000000, 175420961/10000000, 87710479/5000000, 94348479/5000000⟩, 0, 1/20, 1530856268142145288447149443935026428892128598843899109041560494911/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2903, 3691, 39867499/5000000, 82136529/10000000, ⟨1427790637314077, 1427790637314077, 69789809/2000000, 43618631/1250000, 69789809/2000000, 72445009/2000000⟩⟩,
⟨3691, 4692, 41068263/5000000, 5283509/625000, ⟨1266361068533519, 1266361068533519, 347749237/10000000, 8693731/250000, 347749237/10000000, 361025237/10000000⟩⟩,
⟨4692, 5965, 84536141/10000000, 17387329/2000000, ⟨1123133363198236, 1123133363198236, 346548987/10000000, 34654899/1000000, 346548987/10000000, 359824987/10000000⟩⟩,
⟨5965, 7583, 43468321/5000000, 89336643/10000000, ⟨996130010593394, 996130010593394, 345348987/10000000, 34534899/1000000, 345348987/10000000, 358624987/10000000⟩⟩,
⟨7583, 9640, 279177/31250, 18347353/2000000, ⟨883482670828696, 883482670828696, 172074463/5000000, 344148929/10000000, 172074463/5000000, 178712463/5000000⟩⟩,
⟨9640, 12254, 45868381/5000000, 47068039/5000000, ⟨783605750412902, 783605750412902, 34294927/1000000, 342949273/10000000, 34294927/1000000, 35622527/1000000⟩⟩,
⟨12254, 15579, 3765443/400000, 96536793/10000000, ⟨694971129826838, 694971129826838, 341748913/10000000, 85437229/2500000, 341748913/10000000, 355024913/10000000⟩⟩,
⟨15579, 19804, 9653679/1000000, 49468197/5000000, ⟨616396399898010, 616396399898010, 42568639/1250000, 68109823/2000000, 42568639/1250000, 44228139/1250000⟩⟩,
⟨19804, 25176, 98936391/10000000, 50668233/5000000, ⟨546692590006052, 546692590006052, 84837269/2500000, 339349079/10000000, 84837269/2500000, 88156269/2500000⟩⟩,
⟨25176, 32006, 101336463/10000000, 25934197/2500000, ⟨484865018115724, 484865018115724, 67629783/2000000, 169074459/5000000, 67629783/2000000, 70284983/2000000⟩⟩,
⟨32006, 37559, 20747357/2000000, 21067337/2000000, ⟨447589141469014, 447589141469014, 337348967/10000000, 33734897/1000000, 337348967/10000000, 350624967/10000000⟩⟩,
⟨37559, 47747, 52668341/5000000, 107736717/10000000, ⟨396975320110261, 396975320110261, 336148951/10000000, 168074477/5000000, 336148951/10000000, 349424951/10000000⟩⟩,
⟨47747, 59868, 53868357/5000000, 859367/78125, ⟨354518723888408, 354518723888408, 335017821/10000000, 10469307/312500, 335017821/10000000, 348293821/10000000⟩⟩,
⟨59868, 71230, 109998973/10000000, 22347339/2000000, ⟨325016253761973, 325016253761973, 167074481/5000000, 66829793/2000000, 167074481/5000000, 173712481/5000000⟩⟩,
⟨71230, 89997, 27934173/2500000, 57037659/5000000, ⟨289149560152504, 289149560152504, 6659593/200000, 332979653/10000000, 6659593/200000, 6925113/200000⟩⟩,
⟨89997, 115114, 22815063/2000000, 7283549/625000, ⟨255665707433668, 255665707433668, 331748917/10000000, 8293723/250000, 331748917/10000000, 345024917/10000000⟩⟩,
⟨115114, 146338, 116536781/10000000, 14867093/1250000, ⟨226755586140046, 226755586140046, 330548937/10000000, 16527447/500000, 330548937/10000000, 343824937/10000000⟩⟩,
⟨146338, 186033, 118936741/10000000, 24267359/2000000, ⟨201113654390458, 201113654390458, 20584307/625000, 65869783/2000000, 20584307/625000, 21414057/625000⟩⟩,
⟨186033, 236494, 15167099/1250000, 123736783/10000000, ⟨178371920745549, 178371920745549, 164074459/5000000, 328148921/10000000, 164074459/5000000, 170712459/5000000⟩⟩,
⟨236494, 300643, 6186839/500000, 126136789/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨300643, 382192, 63068393/5000000, 25707357/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨382192, 485862, 64268391/5000000, 130936801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨485862, 669094, 65468399/5000000, 167671/12500, ⟨106045680819863, 106045680819863, 322948909/10000000, 20184307/625000, 322948909/10000000, 336224909/10000000⟩⟩,
⟨669094, 921428, 134136797/10000000, 137336801/10000000, ⟨90366164547800, 90366164547800, 321348909/10000000, 20084307/625000, 321348909/10000000, 334624909/10000000⟩⟩,
⟨921428, 1268924, 68668399/5000000, 175671/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1268924, 1747470, 140536797/10000000, 143736797/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1747470, 2406490, 71868397/5000000, 183671/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2406490, 3590061, 146936797/10000000, 150936799/10000000, ⟨45781038331222, 45781038331222, 31454891/1000000, 314548913/10000000, 31454891/1000000, 32782491/1000000⟩⟩,
⟨3590061, 5355742, 37734199/2500000, 193671/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5355742, 7989829, 154936797/10000000, 158936801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7989829, 11919425, 79468399/5000000, 162936801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨11919425, 19262678, 81468399/5000000, 167736801/10000000, ⟨19764153576697, 19764153576697, 76537227/2500000, 306148911/10000000, 76537227/2500000, 79856227/2500000⟩⟩,
⟨19262678, 31129920, 83868399/5000000, 172536801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨31129920, 59037299, 86268399/5000000, 178936801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨59037299, 230020731, 89468399/5000000, 192536801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨230020731, 2340616047, 96268399/5000000, 215736801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2340616047, 175987709999, 107868399/5000000, 258936801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨175987709999, 2276051981759582, 129468399/5000000, 353612189/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨390017311/10000000,[]⟩,⟨175420961/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2903 bins3 (restrictWindow PackedActualS8Row224.row (451/2) (226)) (226) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2753 bins0) (.leaf rules1 v1 2802 bins1)) (.split (.leaf rules2 v2 2852 bins2) (.leaf rules3 v3 2903 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job8 entry :=
  priceJob pe _ _ _ 226 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 33).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row224.row 224 226) 226 entry=true
    exact (windowNode PackedActualS8Row224.row (224) (225) (226) entry (.split (.leaf rules0 v0 2753 bins0) (.leaf rules1 v1 2802 bins1)) (.split (.leaf rules2 v2 2852 bins2) (.leaf rules3 v3 2903 bins3)) (by decide +kernel) (windowNode PackedActualS8Row224.row (224) (449/2) (225) entry (.leaf rules0 v0 2753 bins0) (.leaf rules1 v1 2802 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row224.row (225) (451/2) (226) entry (.leaf rules2 v2 2852 bins2) (.leaf rules3 v3 2903 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon224J8K78End83MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon224J8K84End87MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨971/3200, 281706833333333333333333819/925472000000000000000001600, 29903276393/15625000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨63476507503011968, 2238091749137050, 386894461/10000000, 3022613/78125, 176721999/5000000, 79458951/2000000⟩, ⟨36962261, 36962261, 87127039/5000000, 174254081/10000000, 87127039/5000000, 93765039/5000000⟩, 0, 1/20, 2858784864020010038183999957683550762523131477347573355098987796689/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2753, 3500, 4950279/625000, 1275081/156250, ⟨1072948807829417, 1072948807829417, 34609187/1000000, 346091873/10000000, 34609187/1000000, 35936787/1000000⟩⟩,
⟨3500, 4449, 81605181/10000000, 21001087/2500000, ⟨951660011704784, 951660011704784, 2694471/78125, 344892291/10000000, 2694471/78125, 11192759/312500⟩⟩,
⟨4449, 5656, 16800869/2000000, 21601181/2500000, ⟨844030855061673, 844030855061673, 3436921/100000, 343692103/10000000, 3436921/100000, 3569681/100000⟩⟩,
⟨5656, 7191, 86404721/10000000, 88805857/10000000, ⟨748545802441881, 748545802441881, 171245767/5000000, 342491537/10000000, 171245767/5000000, 177883767/5000000⟩⟩,
⟨7191, 9142, 44402927/5000000, 45603173/5000000, ⟨663884325954104, 663884325954104, 341291289/10000000, 85322823/2500000, 341291289/10000000, 354567289/10000000⟩⟩,
⟨9142, 11621, 91206343/10000000, 23401423/2500000, ⟨588831823038627, 588831823038627, 10627863/312500, 340091619/10000000, 10627863/312500, 5521369/156250⟩⟩,
⟨11621, 14774, 93605689/10000000, 96006243/10000000, ⟨522232597021514, 522232597021514, 16944567/500000, 338891343/10000000, 16944567/500000, 17608367/500000⟩⟩,
⟨14774, 18781, 600039/62500, 98406011/10000000, ⟨463184126336954, 463184126336954, 5276429/156250, 337691459/10000000, 5276429/156250, 10967733/312500⟩⟩,
⟨18781, 23876, 12300751/1250000, 25201573/2500000, ⟨410801706116414, 410801706116414, 84122829/2500000, 336491319/10000000, 84122829/2500000, 87441829/2500000⟩⟩,
⟨23876, 30352, 100806289/10000000, 51603089/5000000, ⟨364350497572070, 364350497572070, 335291373/10000000, 20955711/625000, 335291373/10000000, 348567373/10000000⟩⟩,
⟨30352, 38585, 4128247/400000, 10560619/1000000, ⟨323149710681064, 323149710681064, 334091367/10000000, 33409137/1000000, 334091367/10000000, 347367367/10000000⟩⟩,
⟨38585, 49052, 105606187/10000000, 27001591/2500000, ⟨286605594776316, 286605594776316, 4161141/125000, 332891283/10000000, 4161141/125000, 4327091/125000⟩⟩,
⟨49052, 59868, 108006361/10000000, 859367/78125, ⟨259427283865826, 259427283865826, 165947487/5000000, 331894977/10000000, 165947487/5000000, 172585487/5000000⟩⟩,
⟨59868, 73177, 109998973/10000000, 56003183/5000000, ⟨234652790507869, 234652790507869, 330891279/10000000, 165445641/5000000, 330891279/10000000, 344167279/10000000⟩⟩,
⟨73177, 93026, 112006363/10000000, 22881269/2000000, ⟨208118578117785, 208118578117785, 32969129/1000000, 329691293/10000000, 32969129/1000000, 34296729/1000000⟩⟩,
⟨93026, 118259, 57203171/5000000, 58403163/5000000, ⟨184584794585207, 184584794585207, 328491299/10000000, 164245651/5000000, 328491299/10000000, 341767299/10000000⟩⟩,
⟨118259, 150337, 116806323/10000000, 119206349/10000000, ⟨163711837834826, 163711837834826, 40911411/1250000, 327291291/10000000, 40911411/1250000, 42570911/1250000⟩⟩,
⟨150337, 191116, 59603173/5000000, 3040159/250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨191116, 242957, 121606357/10000000, 124006399/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨242957, 308858, 31001599/2500000, 126406371/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨308858, 425338, 3950199/312500, 32401599/2500000, ⟨97329822512558, 97329822512558, 2516338/78125, 322091267/10000000, 2516338/78125, 10480227/312500⟩⟩,
⟨425338, 585745, 129606393/10000000, 41502/3125, ⟨82938987382869, 82938987382869, 160245631/5000000, 64098253/2000000, 160245631/5000000, 166883631/5000000⟩⟩,
⟨585745, 806645, 132806397/10000000, 136006391/10000000, ⟨70675973729136, 70675973729136, 159445633/5000000, 318891269/10000000, 159445633/5000000, 166083633/5000000⟩⟩,
⟨806645, 1110854, 34001597/2500000, 69603199/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1110854, 1529788, 27841279/2000000, 142406399/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1529788, 2106714, 35601599/2500000, 145606401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2106714, 3142848, 72803199/5000000, 149606401/10000000, ⟨35805631276391, 35805631276391, 312091261/10000000, 2438213/78125, 312091261/10000000, 325367261/10000000⟩⟩,
⟨3142848, 4688578, 74803199/5000000, 48002/3125, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4688578, 6994537, 153606397/10000000, 157606401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6994537, 10434623, 78803199/5000000, 161606401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨10434623, 16863127, 80803199/5000000, 166406401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨16863127, 27252068, 83203199/5000000, 171206401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨27252068, 51683027, 85603199/5000000, 177606401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨51683027, 201367066, 88803199/5000000, 191206401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨201367066, 2049045680, 95603199/5000000, 214406401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2049045680, 166896550610, 107203199/5000000, 258406401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨166896550610, 2238091749137050, 129203199/5000000, 353444001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨3022613/78125,[]⟩,⟨174254081/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2753 bins0 (restrictWindow PackedActualS8Row224.row (224) (449/2)) (449/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨69137608050730712, 2421815232567068, 387748751/10000000, 193874377/5000000, 44279117/1250000, 398146827/10000000⟩, ⟨38428272, 38428272, 87321519/5000000, 174643041/10000000, 87321519/5000000, 93959519/5000000⟩, 0, 1/20, 481957581883817533259012979614269935958024190546002377762869638427/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2802, 3562, 39690443/5000000, 10222597/1250000, ⟨1158423589415429, 1158423589415429, 86714591/2500000, 346858367/10000000, 86714591/2500000, 90033591/2500000⟩⟩,
⟨3562, 4529, 81780773/10000000, 42091283/5000000, ⟨1027337615421484, 1027337615421484, 345657469/10000000, 2700449/78125, 345657469/10000000, 358933469/10000000⟩⟩,
⟨4529, 5757, 84182563/10000000, 86581719/10000000, ⟨911205296519373, 911205296519373, 86114473/2500000, 68891579/2000000, 86114473/2500000, 89433473/2500000⟩⟩,
⟨5757, 7319, 21645429/2500000, 88982291/10000000, ⟨808143485919787, 808143485919787, 171628803/5000000, 343257609/10000000, 171628803/5000000, 178266803/5000000⟩⟩,
⟨7319, 9305, 5561393/625000, 91383073/10000000, ⟨716730954656075, 716730954656075, 68411443/2000000, 171028609/5000000, 68411443/2000000, 71066643/2000000⟩⟩,
⟨9305, 11829, 9138307/1000000, 11722887/1250000, ⟨635682615066207, 635682615066207, 85214301/2500000, 340857207/10000000, 85214301/2500000, 88533301/2500000⟩⟩,
⟨11829, 15037, 93783093/10000000, 96182693/10000000, ⟨563811266921897, 563811266921897, 67931481/2000000, 5307147/156250, 67931481/2000000, 70586681/2000000⟩⟩,
⟨15037, 19116, 9618269/1000000, 98582811/10000000, ⟨500052772219032, 500052772219032, 169228673/5000000, 338457349/10000000, 169228673/5000000, 175866673/5000000⟩⟩,
⟨19116, 24302, 12322851/1250000, 100983141/10000000, ⟨443499711794257, 443499711794257, 337257181/10000000, 10539287/312500, 337257181/10000000, 350533181/10000000⟩⟩,
⟨24302, 30894, 50491569/5000000, 51691587/5000000, ⟨393348301411182, 393348301411182, 84014291/2500000, 336057167/10000000, 84014291/2500000, 87333291/2500000⟩⟩,
⟨30894, 39274, 103383171/10000000, 52891591/5000000, ⟨348868519577382, 348868519577382, 334857161/10000000, 83714291/2500000, 334857161/10000000, 348133161/10000000⟩⟩,
⟨39274, 49927, 105783179/10000000, 54091587/5000000, ⟨309418740992092, 309418740992092, 66731433/2000000, 20853573/625000, 66731433/2000000, 69386633/2000000⟩⟩,
⟨49927, 59874, 108183171/10000000, 54999989/5000000, ⟨282549936287193, 282549936287193, 332748763/10000000, 166374383/5000000, 332748763/10000000, 346024763/10000000⟩⟩,
⟨59874, 74482, 4399999/400000, 112183129/10000000, ⟨253331202887284, 253331202887284, 331657187/10000000, 33165719/1000000, 331657187/10000000, 344933187/10000000⟩⟩,
⟨74482, 94685, 56091563/5000000, 11458311/1000000, ⟨224684833733737, 224684833733737, 82614299/2500000, 330457199/10000000, 82614299/2500000, 85933299/2500000⟩⟩,
⟨94685, 120369, 114583107/10000000, 4679327/400000, ⟨199276929990744, 199276929990744, 82314291/2500000, 329257167/10000000, 82314291/2500000, 85633291/2500000⟩⟩,
⟨120369, 153019, 29245793/2500000, 4775327/400000, ⟨176742775407919, 176742775407919, 82014291/2500000, 328057167/10000000, 82014291/2500000, 85333291/2500000⟩⟩,
⟨153019, 194525, 29845793/2500000, 121783161/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨194525, 247290, 60891579/5000000, 31045793/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨247290, 314368, 124183169/10000000, 126583197/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨314368, 432925, 63291597/5000000, 129783199/10000000, ⟨105077085269634, 105077085269634, 5044643/156250, 64571431/2000000, 5044643/156250, 10504161/312500⟩⟩,
⟨432925, 596193, 32445799/2500000, 132983199/10000000, ⟨89540788381833, 89540788381833, 5019643/156250, 64251431/2000000, 5019643/156250, 10454161/312500⟩⟩,
⟨596193, 821034, 33245799/2500000, 170229/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨821034, 1130668, 136183197/10000000, 139383193/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1130668, 1557075, 13938319/1000000, 71291599/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1557075, 2144292, 28516639/2000000, 145783201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2144292, 3198907, 72891599/5000000, 149783199/10000000, ⟨38655700083384, 38655700083384, 4888393/156250, 62571431/2000000, 4888393/156250, 10191661/312500⟩⟩,
⟨3198907, 4772209, 37445799/2500000, 192229/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4772209, 7119300, 153783197/10000000, 157783201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7119300, 10620747, 78891599/5000000, 161783201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨10620747, 17163918, 80891599/5000000, 166583201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨17163918, 27738169, 83291599/5000000, 171383201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨27738169, 52604908, 85691599/5000000, 177783201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨52604908, 204958894, 88891599/5000000, 191383201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨204958894, 2085594951, 95691599/5000000, 214583201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2085594951, 169873520494, 107291599/5000000, 258583201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨169873520494, 2421815232567068, 129291599/5000000, 354232939/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨193874377/5000000,[]⟩,⟨174643041/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2802 bins1 (restrictWindow PackedActualS8Row224.row (449/2) (225)) (225) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨75303589233381360, 2620620456223631, 2428769/62500, 388603043/10000000, 355021873/10000000, 398998897/10000000⟩, ⟨39952427, 39952427, 87515999/5000000, 175032001/10000000, 87515999/5000000, 94153999/5000000⟩, 0, 1/20, 406261964058151039115450907135300138715755184172963664845551555979/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2852, 3626, 19889439/2500000, 16391771/2000000, ⟨1250552062473435, 1250552062473435, 347623613/10000000, 5431619/156250, 347623613/10000000, 360899613/10000000⟩⟩,
⟨3626, 4610, 20489713/2500000, 84359833/10000000, ⟨1109085976437271, 1109085976437271, 554277/16000, 43302891/1250000, 554277/16000, 2877593/80000⟩⟩,
⟨4610, 5860, 8435983/1000000, 1735181/200000, ⟨983709507142080, 983709507142080, 86305879/2500000, 345223519/10000000, 86305879/2500000, 89624879/2500000⟩⟩,
⟨5860, 7450, 86759047/10000000, 17831939/2000000, ⟨872443959964759, 872443959964759, 172011597/5000000, 344023197/10000000, 172011597/5000000, 178649597/5000000⟩⟩,
⟨7450, 9471, 22289923/2500000, 91559899/10000000, ⟨773780459904300, 773780459904300, 85705773/2500000, 68564619/2000000, 85705773/2500000, 89024773/2500000⟩⟩,
⟨9471, 12040, 11444987/1250000, 93959899/10000000, ⟨686281723448353, 686281723448353, 85405773/2500000, 68324619/2000000, 85405773/2500000, 88724773/2500000⟩⟩,
⟨12040, 15305, 11744987/1250000, 1927187/200000, ⟨608693984396274, 608693984396274, 170211683/5000000, 340423369/10000000, 170211683/5000000, 176849683/5000000⟩⟩,
⟨15305, 19457, 96359347/10000000, 98759623/10000000, ⟨539855757263725, 539855757263725, 33922323/1000000, 339223233/10000000, 33922323/1000000, 35249923/1000000⟩⟩,
⟨19457, 24735, 4937981/500000, 101159747/10000000, ⟨478806149229163, 478806149229163, 2640806/78125, 338023171/10000000, 2640806/78125, 10978099/312500⟩⟩,
⟨24735, 31445, 1580621/156250, 51779977/5000000, ⟨424658554541098, 424658554541098, 42102883/1250000, 336823067/10000000, 42102883/1250000, 43762383/1250000⟩⟩,
⟨31445, 36901, 103559951/10000000, 105159941/10000000, ⟨392009515396937, 392009515396937, 336023071/10000000, 168011537/5000000, 336023071/10000000, 349299071/10000000⟩⟩,
⟨36901, 46910, 52579969/5000000, 107559863/10000000, ⟨347682602834174, 347682602834174, 33482311/1000000, 334823113/10000000, 33482311/1000000, 34809911/1000000⟩⟩,
⟨46910, 59868, 5377993/500000, 859367/78125, ⟨307764342882869, 307764342882869, 333603553/10000000, 83400889/2500000, 333603553/10000000, 346879553/10000000⟩⟩,
⟨59868, 75811, 109998973/10000000, 28089997/2500000, ⟨273495108948651, 273495108948651, 332423047/10000000, 6648461/200000, 332423047/10000000, 345699047/10000000⟩⟩,
⟨75811, 96374, 22471997/2000000, 114759919/10000000, ⟨242569243808187, 242569243808187, 165611541/5000000, 66244617/2000000, 165611541/5000000, 172249541/5000000⟩⟩,
⟨96374, 122516, 28689979/2500000, 117159971/10000000, ⟨215139062656121, 215139062656121, 20626441/625000, 330023059/10000000, 20626441/625000, 21456191/625000⟩⟩,
⟨122516, 155748, 3661249/312500, 119559947/10000000, ⟨190811452480578, 190811452480578, 328823067/10000000, 32882307/1000000, 328823067/10000000, 342099067/10000000⟩⟩,
⟨155748, 197995, 14944993/1250000, 30489993/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨197995, 251701, 121959969/10000000, 124359973/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨251701, 319975, 12435997/1000000, 126759983/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨319975, 440647, 6337999/500000, 25991999/2000000, ⟨113441057885102, 113441057885102, 80905761/2500000, 323623047/10000000, 80905761/2500000, 84224761/2500000⟩⟩,
⟨440647, 606827, 16244999/1250000, 16644999/1250000, ⟨96668110252061, 96668110252061, 64404609/2000000, 40252881/1250000, 64404609/2000000, 67059809/2000000⟩⟩,
⟨606827, 835679, 133159989/10000000, 3409/250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨835679, 1150836, 136359997/10000000, 139559993/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1150836, 1584849, 13955999/1000000, 71379999/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1584849, 2364317, 28551999/2000000, 146759999/10000000, ⟨48973689591830, 48973689591830, 157611521/5000000, 63044609/2000000, 157611521/5000000, 164249521/5000000⟩⟩,
⟨2364317, 3527147, 36689999/2500000, 3769/250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3527147, 5261885, 150759997/10000000, 3869/250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5261885, 7849810, 154759997/10000000, 3969/250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7849810, 11710541, 158759997/10000000, 162760001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨11710541, 18925106, 81379999/5000000, 167560001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨18925106, 30584380, 83779999/5000000, 172360001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨30584380, 58002693, 86179999/5000000, 178760001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨58002693, 225989704, 89379999/5000000, 192360001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨225989704, 2299597627, 96179999/5000000, 215560001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2299597627, 187304224337, 107779999/5000000, 259560001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨187304224337, 2620620456223631, 129779999/5000000, 88755469/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨388603043/10000000,[]⟩,⟨175032001/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2852 bins2 (restrictWindow PackedActualS8Row224.row (225) (451/2)) (451/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨82019478418589840, 2835745470267854, 38945733/1000000, 389457333/10000000, 355810811/10000000, 199925483/5000000⟩, ⟨41537035, 41537035, 87710479/5000000, 175420961/10000000, 87710479/5000000, 94348479/5000000⟩, 0, 1/20, 428068749316231026044083619787879043162034859774120357998428830159/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2903, 3691, 39867499/5000000, 82136529/10000000, ⟨1350034853103378, 1350034853103378, 348389067/10000000, 34838907/1000000, 348389067/10000000, 361665067/10000000⟩⟩,
⟨3691, 4692, 41068263/5000000, 5283509/625000, ⟨1197396547122343, 1197396547122343, 347189259/10000000, 173594631/5000000, 347189259/10000000, 360465259/10000000⟩⟩,
⟨4692, 5965, 84536141/10000000, 17387329/2000000, ⟨1061968852697627, 1061968852697627, 21624313/625000, 345989011/10000000, 21624313/625000, 22454063/625000⟩⟩,
⟨5965, 7583, 43468321/5000000, 89336643/10000000, ⟨941881952001836, 941881952001836, 344789009/10000000, 86197253/2500000, 344789009/10000000, 358065009/10000000⟩⟩,
⟨7583, 9640, 279177/31250, 18347353/2000000, ⟨835369252718547, 835369252718547, 85897237/2500000, 343588951/10000000, 85897237/2500000, 89216237/2500000⟩⟩,
⟨9640, 12254, 45868381/5000000, 47068039/5000000, ⟨740931510896955, 740931510896955, 85597323/2500000, 68477859/2000000, 85597323/2500000, 88916323/2500000⟩⟩,
⟨12254, 15579, 3765443/400000, 96536793/10000000, ⟨657123826593966, 657123826593966, 170594467/5000000, 341188937/10000000, 170594467/5000000, 177232467/5000000⟩⟩,
⟨15579, 19804, 9653679/1000000, 49468197/5000000, ⟨582828183237844, 582828183237844, 169994567/5000000, 339989137/10000000, 169994567/5000000, 176632567/5000000⟩⟩,
⟨19804, 25176, 98936391/10000000, 50668233/5000000, ⟨516920360137628, 516920360137628, 169394549/5000000, 338789101/10000000, 169394549/5000000, 176032549/5000000⟩⟩,
⟨25176, 32006, 101336463/10000000, 25934197/2500000, ⟨458459844461665, 458459844461665, 337588937/10000000, 16879447/500000, 337588937/10000000, 350864937/10000000⟩⟩,
⟨32006, 37559, 20747357/2000000, 21067337/2000000, ⟨423213967833902, 423213967833902, 336788989/10000000, 2631164/78125, 336788989/10000000, 350064989/10000000⟩⟩,
⟨37559, 47747, 52668341/5000000, 107736717/10000000, ⟨375356515139293, 375356515139293, 83897243/2500000, 13423559/400000, 83897243/2500000, 87216243/2500000⟩⟩,
⟨47747, 60698, 53868357/5000000, 55068331/5000000, ⟨332912278030842, 332912278030842, 334389/10000, 334389003/10000000, 334389/10000, 69533/2000⟩⟩,
⟨60698, 77163, 110136659/10000000, 22507351/2000000, ⟨295265327236909, 295265327236909, 333188953/10000000, 83297239/2500000, 333188953/10000000, 346464953/10000000⟩⟩,
⟨77163, 98093, 7033547/625000, 57468357/5000000, ⟨261877384494653, 261877384494653, 165994487/5000000, 331988977/10000000, 165994487/5000000, 172632487/5000000⟩⟩,
⟨98093, 124701, 114936711/10000000, 117336743/10000000, ⟨232264071662451, 232264071662451, 330788959/10000000, 165394481/5000000, 330788959/10000000, 344064959/10000000⟩⟩,
⟨124701, 158526, 5866837/500000, 5986837/500000, ⟨205999778053132, 205999778053132, 329588961/10000000, 82397241/2500000, 329588961/10000000, 342864961/10000000⟩⟩,
⟨158526, 201527, 119736737/10000000, 30534197/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨201527, 256191, 24427357/2000000, 124536787/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨256191, 325683, 7783549/625000, 126936799/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨325683, 448507, 31734199/2500000, 130136797/10000000, ⟨122470753648974, 122470753648974, 81097233/2500000, 64877787/2000000, 81097233/2500000, 84416233/2500000⟩⟩,
⟨448507, 617651, 65068397/5000000, 13333679/1000000, ⟨104362729410519, 104362729410519, 40348617/1250000, 322788939/10000000, 40348617/1250000, 42008117/1250000⟩⟩,
⟨617651, 850585, 133336787/10000000, 68268399/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨850585, 1171364, 27307359/2000000, 34934199/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1171364, 1613118, 139736793/10000000, 142936797/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1613118, 2221470, 71468397/5000000, 73068399/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2221470, 3314044, 29227359/2000000, 150136799/10000000, ⟨45054468223355, 45054468223355, 314388931/10000000, 157194467/5000000, 314388931/10000000, 327664931/10000000⟩⟩,
⟨3314044, 4943973, 37534199/2500000, 192671/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4943973, 7375542, 154136797/10000000, 158136801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7375542, 11919425, 79068399/5000000, 162936801/10000000, ⟨23756877075422, 23756877075422, 30798893/1000000, 307988933/10000000, 30798893/1000000, 32126493/1000000⟩⟩,
⟨11919425, 19262678, 81468399/5000000, 167736801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨19262678, 31129920, 83868399/5000000, 172536801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨31129920, 59037299, 86268399/5000000, 178936801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨59037299, 230020731, 89468399/5000000, 192536801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨230020731, 2340616047, 96268399/5000000, 215736801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2340616047, 190645210312, 107868399/5000000, 259736801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨190645210312, 2835745470267854, 129868399/5000000, 177905407/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨389457333/10000000,[]⟩,⟨175420961/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2903 bins3 (restrictWindow PackedActualS8Row224.row (451/2) (226)) (226) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2753 bins0) (.leaf rules1 v1 2802 bins1)) (.split (.leaf rules2 v2 2852 bins2) (.leaf rules3 v3 2903 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job8 entry :=
  priceJob pe _ _ _ 226 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 33).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row224.row 224 226) 226 entry=true
    exact (windowNode PackedActualS8Row224.row (224) (225) (226) entry (.split (.leaf rules0 v0 2753 bins0) (.leaf rules1 v1 2802 bins1)) (.split (.leaf rules2 v2 2852 bins2) (.leaf rules3 v3 2903 bins3)) (by decide +kernel) (windowNode PackedActualS8Row224.row (224) (449/2) (225) entry (.leaf rules0 v0 2753 bins0) (.leaf rules1 v1 2802 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row224.row (225) (451/2) (226) entry (.leaf rules2 v2 2852 bins2) (.leaf rules3 v3 2903 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon224J8K84End87MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon224J9K0End5MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨281706833333333333333333819/925472000000000000000001600, 49/160, 1914456855621/1000000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨56968313921824808, 2501459310263378, 77162543/2000000, 192906359/5000000, 70911301/2000000, 4956217/125000⟩, ⟨36962261, 36962261, 87127039/5000000, 174254081/10000000, 87127039/5000000, 93765039/5000000⟩, 0, 1/20, 3549284313165956060634783221221815277758088522754221656115066840487/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2753, 3500, 4950279/625000, 1275081/156250, ⟨962940257914687, 962940257914687, 345010123/10000000, 172505063/5000000, 345010123/10000000, 358286123/10000000⟩⟩,
⟨3500, 4107, 81605181/10000000, 83204483/10000000, ⟨888937064271369, 888937064271369, 172105237/5000000, 344210477/10000000, 172105237/5000000, 178743237/5000000⟩⟩,
⟨4107, 4820, 130007/15625, 42402647/5000000, ⟨820559063429128, 820559063429128, 343410069/10000000, 42926259/1250000, 343410069/10000000, 356686069/10000000⟩⟩,
⟨4820, 6002, 84805291/10000000, 43499241/5000000, ⟨735335224609576, 735335224609576, 171156737/5000000, 342313477/10000000, 171156737/5000000, 177794737/5000000⟩⟩,
⟨6002, 7191, 86998479/10000000, 88805857/10000000, ⟨671798023171794, 671798023171794, 341409787/10000000, 34140979/1000000, 341409787/10000000, 354685787/10000000⟩⟩,
⟨7191, 9142, 44402927/5000000, 45603173/5000000, ⟨595816817535809, 595816817535809, 170104771/5000000, 68041909/2000000, 170104771/5000000, 176742771/5000000⟩⟩,
⟨9142, 11621, 91206343/10000000, 23401423/2500000, ⟨528459385394399, 528459385394399, 339009869/10000000, 21188117/625000, 339009869/10000000, 352285869/10000000⟩⟩,
⟨11621, 14774, 93605689/10000000, 96006243/10000000, ⟨468688522693530, 468688522693530, 168904797/5000000, 337809597/10000000, 168904797/5000000, 175542797/5000000⟩⟩,
⟨14774, 18781, 600039/62500, 98406011/10000000, ⟨415694242653749, 415694242653749, 33660971/1000000, 336609713/10000000, 33660971/1000000, 34988571/1000000⟩⟩,
⟨18781, 23876, 12300751/1250000, 25201573/2500000, ⟨368682548461738, 368682548461738, 335409569/10000000, 83852393/2500000, 335409569/10000000, 348685569/10000000⟩⟩,
⟨23876, 30352, 100806289/10000000, 51603089/5000000, ⟨326993943740113, 326993943740113, 167104813/5000000, 334209629/10000000, 167104813/5000000, 173742813/5000000⟩⟩,
⟨30352, 38585, 4128247/400000, 10560619/1000000, ⟨290017439301496, 290017439301496, 16650481/500000, 333009623/10000000, 16650481/500000, 17314281/500000⟩⟩,
⟨38585, 49052, 105606187/10000000, 27001591/2500000, ⟨257220161241445, 257220161241445, 331809533/10000000, 2592262/78125, 331809533/10000000, 345085533/10000000⟩⟩,
⟨49052, 62357, 108006361/10000000, 55203157/5000000, ⟨228134390885315, 228134390885315, 330609559/10000000, 165304781/5000000, 330609559/10000000, 343885559/10000000⟩⟩,
⟨62357, 79271, 110406311/10000000, 56403139/5000000, ⟨202337415108986, 202337415108986, 41176197/1250000, 329409579/10000000, 41176197/1250000, 42835697/1250000⟩⟩,
⟨79271, 100774, 4512251/400000, 57603179/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨100774, 128109, 23041271/2000000, 117606369/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨128109, 162858, 58803183/5000000, 120006341/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨162858, 224277, 60003169/5000000, 123206373/10000000, ⟨120293177517851, 120293177517851, 324209529/10000000, 81052383/2500000, 324209529/10000000, 337485529/10000000⟩⟩,
⟨224277, 308858, 12320637/1000000, 126406371/10000000, ⟨102507097950202, 102507097950202, 32260953/1000000, 322609533/10000000, 32260953/1000000, 33588553/1000000⟩⟩,
⟨308858, 425338, 3950199/312500, 32401599/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨425338, 585745, 129606393/10000000, 41502/3125, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨585745, 806645, 132806397/10000000, 136006391/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨806645, 1110854, 34001597/2500000, 69603199/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1110854, 1657200, 27841279/2000000, 143206401/10000000, ⟨44253324631551, 44253324631551, 62841903/2000000, 157104759/5000000, 62841903/2000000, 65497103/2000000⟩⟩,
⟨1657200, 2472251, 71603199/5000000, 73603199/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2472251, 3688166, 29441279/2000000, 47252/3125, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3688166, 5960351, 151206397/10000000, 156006401/10000000, ⟨23334443508340, 23334443508340, 61561903/2000000, 153904759/5000000, 61561903/2000000, 64217103/2000000⟩⟩,
⟨5960351, 9632371, 78003199/5000000, 160806401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9632371, 15566628, 80403199/5000000, 165606401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨15566628, 25156830, 82803199/5000000, 170406401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨25156830, 47709447, 85203199/5000000, 176806401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨47709447, 185885230, 88403199/5000000, 190406401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨185885230, 1891507562, 95203199/5000000, 213606401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1891507562, 166896550610, 106803199/5000000, 258406401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨166896550610, 2501459310263378, 129203199/5000000, 88639127/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨192906359/5000000,[]⟩,⟨174254081/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2753 bins0 (restrictWindow PackedActualS8Row224.row (224) (449/2)) (449/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨62034005913458288, 2707474720726276, 38666459/1000000, 386664593/10000000, 177673963/5000000, 397347401/10000000⟩, ⟨38428272, 38428272, 87321519/5000000, 174643041/10000000, 87321519/5000000, 93959519/5000000⟩, 0, 1/20, 2993283607271293884299663347003668987270817303517003873697326900357/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2802, 3562, 39690443/5000000, 10222597/1250000, ⟨1039400375890301, 1039400375890301, 172887101/5000000, 69154841/2000000, 172887101/5000000, 179525101/5000000⟩⟩,
⟨3562, 4529, 81780773/10000000, 42091283/5000000, ⟨921782941397275, 921782941397275, 344573307/10000000, 34457331/1000000, 344573307/10000000, 357849307/10000000⟩⟩,
⟨4529, 5757, 84182563/10000000, 86581719/10000000, ⟨817582736029577, 817582736029577, 343373731/10000000, 171686867/5000000, 343373731/10000000, 356649731/10000000⟩⟩,
⟨5757, 7319, 21645429/2500000, 88982291/10000000, ⟨725110098510859, 725110098510859, 68434689/2000000, 42771681/1250000, 68434689/2000000, 71089889/2000000⟩⟩,
⟨7319, 9305, 5561393/625000, 91383073/10000000, ⟨643089825249216, 643089825249216, 170486527/5000000, 340973057/10000000, 170486527/5000000, 177124527/5000000⟩⟩,
⟨9305, 11829, 9138307/1000000, 11722887/1250000, ⟨570368866003645, 570368866003645, 339773043/10000000, 169886523/5000000, 339773043/10000000, 353049043/10000000⟩⟩,
⟨11829, 13881, 93783093/10000000, 23845691/2500000, ⟨526525549442602, 526525549442602, 42371651/1250000, 338973211/10000000, 42371651/1250000, 44031151/1250000⟩⟩,
⟨13881, 17646, 95382761/10000000, 48891323/5000000, ⟨466989041777793, 466989041777793, 84443317/2500000, 337773271/10000000, 84443317/2500000, 87762317/2500000⟩⟩,
⟨17646, 22433, 97782643/10000000, 20036577/2000000, ⟨414177162955663, 414177162955663, 84143287/2500000, 336573151/10000000, 84143287/2500000, 87462287/2500000⟩⟩,
⟨22433, 28518, 50091441/5000000, 102582909/10000000, ⟨367341753508757, 367341753508757, 20960821/625000, 335373139/10000000, 20960821/625000, 21790571/625000⟩⟩,
⟨28518, 36254, 51291453/5000000, 104983051/10000000, ⟨325800586590827, 325800586590827, 66834613/2000000, 83543267/2500000, 66834613/2000000, 69489813/2000000⟩⟩,
⟨36254, 46088, 13122881/1250000, 2684577/250000, ⟨288958780650891, 288958780650891, 6659461/200000, 332973053/10000000, 6659461/200000, 6924981/200000⟩⟩,
⟨46088, 58590, 107383077/10000000, 21956639/2000000, ⟨256281984409469, 256281984409469, 331772993/10000000, 82943249/2500000, 331772993/10000000, 345048993/10000000⟩⟩,
⟨58590, 74482, 13722899/1250000, 112183129/10000000, ⟨227302473733861, 227302473733861, 165286513/5000000, 330573029/10000000, 165286513/5000000, 171924513/5000000⟩⟩,
⟨74482, 94685, 56091563/5000000, 11458311/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨94685, 120369, 114583107/10000000, 4679327/400000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨120369, 153019, 29245793/2500000, 4775327/400000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨153019, 210727, 29845793/2500000, 122583189/10000000, ⟨135135587762508, 135135587762508, 81343249/2500000, 325372999/10000000, 81343249/2500000, 84662249/2500000⟩⟩,
⟨210727, 290198, 61291593/5000000, 125783189/10000000, ⟨115154952255350, 115154952255350, 80943249/2500000, 323772999/10000000, 80943249/2500000, 84262249/2500000⟩⟩,
⟨290198, 399640, 62891593/5000000, 32245799/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨399640, 550355, 128983193/10000000, 13218319/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨550355, 757910, 132183187/10000000, 135383201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨757910, 1130668, 67691599/5000000, 139383193/10000000, ⟨58339442766163, 58339442766163, 158486497/5000000, 316972997/10000000, 158486497/5000000, 165124497/5000000⟩⟩,
⟨1130668, 1686759, 13938319/1000000, 35845799/2500000, ⟨47764288083677, 47764288083677, 4921453/156250, 62994599/2000000, 4921453/156250, 10257781/312500⟩⟩,
⟨1686759, 2516350, 143383193/10000000, 147383201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2516350, 3753953, 73691599/5000000, 151383201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3753953, 6066667, 75691599/5000000, 156183201/10000000, ⟨25185741905144, 25185741905144, 30857299/1000000, 308572993/10000000, 30857299/1000000, 32184899/1000000⟩⟩,
⟨6066667, 9804186, 78091599/5000000, 160983201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9804186, 15844294, 80491599/5000000, 165783201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨15844294, 25605558, 82891599/5000000, 170583201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨25605558, 48560451, 85291599/5000000, 176983201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨48560451, 189200905, 88491599/5000000, 190583201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨189200905, 2085594951, 95291599/5000000, 214583201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2085594951, 169873520494, 107291599/5000000, 258583201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨169873520494, 2707474720726276, 129291599/5000000, 355347929/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨386664593/10000000,[]⟩,⟨174643041/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2802 bins1 (restrictWindow PackedActualS8Row224.row (449/2) (225)) (225) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨67550145418586480, 2930457166860735, 77503293/2000000, 96879117/2500000, 356139347/10000000, 1244367/31250⟩, ⟨39952427, 39952427, 87515999/5000000, 175032001/10000000, 87515999/5000000, 94153999/5000000⟩, 0, 1/20, 2524381245064859354807872168425932092553624332762646944536029586297/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2852, 3626, 19889439/2500000, 16391771/2000000, ⟨1121792128815903, 1121792128815903, 173268519/5000000, 346537041/10000000, 173268519/5000000, 179906519/5000000⟩⟩,
⟨3626, 4610, 20489713/2500000, 84359833/10000000, ⟨994891740921717, 994891740921717, 345336549/10000000, 43167069/1250000, 345336549/10000000, 358612549/10000000⟩⟩,
⟨4610, 5860, 8435983/1000000, 1735181/200000, ⟨882424343030345, 882424343030345, 17206847/500000, 344136943/10000000, 17206847/500000, 17870647/500000⟩⟩,
⟨5860, 7450, 86759047/10000000, 17831939/2000000, ⟨782614971811492, 782614971811492, 171468309/5000000, 342936621/10000000, 171468309/5000000, 178106309/5000000⟩⟩,
⟨7450, 8742, 22289923/2500000, 2836217/312500, ⟨722471778575883, 722471778575883, 342136993/10000000, 85534249/2500000, 342136993/10000000, 355412993/10000000⟩⟩,
⟨8742, 11114, 90758941/10000000, 9315961/1000000, ⟨640753654833422, 640753654833422, 17046833/500000, 340936663/10000000, 17046833/500000, 17710633/500000⟩⟩,
⟨11114, 14129, 93159607/10000000, 95559849/10000000, ⟨568290735054892, 568290735054892, 339736541/10000000, 10616767/312500, 339736541/10000000, 353012541/10000000⟩⟩,
⟨14129, 17961, 47779923/5000000, 48979791/5000000, ⟨504035391251931, 504035391251931, 13541467/400000, 169268339/5000000, 13541467/400000, 14072507/400000⟩⟩,
⟨17961, 22833, 97959579/10000000, 100359623/10000000, ⟨447038369024184, 447038369024184, 168668327/5000000, 337336657/10000000, 168668327/5000000, 175306327/5000000⟩⟩,
⟨22833, 29027, 5017981/500000, 102759819/10000000, ⟨396483585204899, 396483585204899, 84034139/2500000, 336136559/10000000, 84034139/2500000, 87353139/2500000⟩⟩,
⟨29027, 36901, 12844977/1250000, 105159941/10000000, ⟨351647246035840, 351647246035840, 66987299/2000000, 167468249/5000000, 66987299/2000000, 69642499/2000000⟩⟩,
⟨36901, 46910, 52579969/5000000, 107559863/10000000, ⟨311884342035452, 311884342035452, 166868267/5000000, 333736537/10000000, 166868267/5000000, 173506267/5000000⟩⟩,
⟨46910, 59868, 5377993/500000, 859367/78125, ⟨276076164868616, 276076164868616, 166258489/5000000, 332516981/10000000, 166258489/5000000, 172896489/5000000⟩⟩,
⟨59868, 75811, 109998973/10000000, 28089997/2500000, ⟨245335376026989, 245335376026989, 331336471/10000000, 165668237/5000000, 331336471/10000000, 344612471/10000000⟩⟩,
⟨75811, 96374, 22471997/2000000, 114759919/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨96374, 122516, 28689979/2500000, 117159971/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨122516, 155748, 3661249/312500, 119559947/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨155748, 214486, 14944993/1250000, 122759999/10000000, ⟨145856844354082, 145856844354082, 163068233/5000000, 326136469/10000000, 163068233/5000000, 169706233/5000000⟩⟩,
⟨214486, 295374, 30689999/2500000, 62979989/5000000, ⟨124291135631107, 124291135631107, 81134119/2500000, 324536479/10000000, 81134119/2500000, 84453119/2500000⟩⟩,
⟨295374, 406768, 5038399/400000, 8072499/625000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨406768, 560172, 129159981/10000000, 132359993/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨560172, 771429, 13235999/1000000, 135560001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨771429, 1150836, 67779999/5000000, 139559993/10000000, ⟨62967952076485, 62967952076485, 317736469/10000000, 39717059/1250000, 317736469/10000000, 331012469/10000000⟩⟩,
⟨1150836, 1716846, 13955999/1000000, 35889999/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1716846, 2561234, 143559993/10000000, 147559999/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2561234, 3820913, 36889999/2500000, 151560001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3820913, 6174879, 75779999/5000000, 3909/250, ⟨27183918682959, 27183918682959, 61867293/2000000, 77334117/2500000, 61867293/2000000, 64522493/2000000⟩⟩,
⟨6174879, 9979065, 156359997/10000000, 161160001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9979065, 16126912, 80579999/5000000, 165960001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨16126912, 26062290, 82979999/5000000, 170760001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨26062290, 49426634, 85379999/5000000, 177160001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨49426634, 192575722, 88579999/5000000, 190760001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨192575722, 2122796160, 95379999/5000000, 214760001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2122796160, 187304224337, 107379999/5000000, 259560001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨187304224337, 2930457166860735, 129779999/5000000, 7122787/200000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨96879117/2500000,[]⟩,⟨175032001/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2852 bins2 (restrictWindow PackedActualS8Row224.row (225) (451/2)) (451/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨73556786779785104, 3171804021313942, 19418417/500000, 388368343/10000000, 22308173/625000, 399047477/10000000⟩, ⟨41537035, 41537035, 87710479/5000000, 175420961/10000000, 87710479/5000000, 94348479/5000000⟩, 0, 1/20, 2128933140499988567659554356203216922710767719378423072902148071691/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2903, 3691, 39867499/5000000, 82136529/10000000, ⟨1210739543211923, 1210739543211923, 86825019/2500000, 347300079/10000000, 86825019/2500000, 90144019/2500000⟩⟩,
⟨3691, 4692, 41068263/5000000, 5283509/625000, ⟨1073850312215183, 1073850312215183, 346100269/10000000, 21631267/625000, 346100269/10000000, 359376269/10000000⟩⟩,
⟨4692, 5965, 84536141/10000000, 17387329/2000000, ⟨952395918271859, 952395918271859, 172450009/5000000, 344900021/10000000, 172450009/5000000, 179088009/5000000⟩⟩,
⟨5965, 7000, 43468321/5000000, 5533541/625000, ⟨879171759698986, 879171759698986, 86025003/2500000, 68820003/2000000, 86025003/2500000, 89344003/2500000⟩⟩,
⟨7000, 8898, 88536653/10000000, 4546791/500000, ⟨779788002018705, 779788002018705, 342900431/10000000, 171450217/5000000, 342900431/10000000, 356176431/10000000⟩⟩,
⟨8898, 11312, 90935817/10000000, 18667239/2000000, ⟨691596921185811, 691596921185811, 341700243/10000000, 170850123/5000000, 341700243/10000000, 354976243/10000000⟩⟩,
⟨11312, 14381, 729189/78125, 95736633/10000000, ⟨613378015841913, 613378015841913, 42562503/1250000, 340500027/10000000, 42562503/1250000, 44222003/1250000⟩⟩,
⟨14381, 16876, 9573663/1000000, 97336479/10000000, ⟨566223631892409, 566223631892409, 339700101/10000000, 42462513/1250000, 339700101/10000000, 352976101/10000000⟩⟩,
⟨16876, 21454, 24334119/2500000, 19947333/2000000, ⟨502190636989393, 502190636989393, 42312501/1250000, 338500011/10000000, 42312501/1250000, 43972001/1250000⟩⟩,
⟨21454, 27273, 49868331/5000000, 51068263/5000000, ⟨445406236054515, 445406236054515, 337300077/10000000, 4216251/125000, 337300077/10000000, 350576077/10000000⟩⟩,
⟨27273, 34671, 102136523/10000000, 10453659/1000000, ⟨395038629103779, 395038629103779, 67220009/2000000, 21006253/625000, 67220009/2000000, 69875209/2000000⟩⟩,
⟨34671, 44076, 104536587/10000000, 26734177/2500000, ⟨350365763834478, 350365763834478, 167449993/5000000, 334899989/10000000, 167449993/5000000, 174087993/5000000⟩⟩,
⟨44076, 56032, 21387341/2000000, 6833549/625000, ⟨310745384839624, 310745384839624, 83424987/2500000, 333699951/10000000, 83424987/2500000, 86743987/2500000⟩⟩,
⟨56032, 71230, 109336781/10000000, 22347339/2000000, ⟨275607655865067, 275607655865067, 332499993/10000000, 83124999/2500000, 332499993/10000000, 345775993/10000000⟩⟩,
⟨71230, 89997, 27934173/2500000, 57037659/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨89997, 115114, 22815063/2000000, 7283549/625000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨115114, 146338, 116536781/10000000, 14867093/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨146338, 201527, 118936741/10000000, 30534197/2500000, ⟨163853653532165, 163853653532165, 163649973/5000000, 327299949/10000000, 163649973/5000000, 170287973/5000000⟩⟩,
⟨201527, 277528, 24427357/2000000, 125336773/10000000, ⟨139626980561392, 139626980561392, 162849977/5000000, 325699957/10000000, 162849977/5000000, 169487977/5000000⟩⟩,
⟨277528, 382192, 12533677/1000000, 25707357/2000000, ⟨118982188635940, 118982188635940, 81024987/2500000, 324099951/10000000, 81024987/2500000, 84343987/2500000⟩⟩,
⟨382192, 526328, 64268391/5000000, 164671/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨526328, 724820, 131736797/10000000, 33734197/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨724820, 1081305, 26987357/2000000, 69468397/5000000, ⟨70737326847458, 70737326847458, 39862493/1250000, 318899947/10000000, 39862493/1250000, 41521993/1250000⟩⟩,
⟨1081305, 1613118, 138936791/10000000, 142936797/10000000, ⟨57914815989004, 57914815989004, 158449971/5000000, 63379989/2000000, 158449971/5000000, 165087971/5000000⟩⟩,
⟨1613118, 2406490, 71468397/5000000, 183671/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2406490, 3590061, 146936797/10000000, 150936799/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3590061, 5801807, 37734199/2500000, 155736801/10000000, ⟨30538036554620, 30538036554620, 15524997/500000, 310499943/10000000, 15524997/500000, 16188797/500000⟩⟩,
⟨5801807, 9376151, 77868399/5000000, 200671/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9376151, 15152559, 160536797/10000000, 165336801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨15152559, 26527168, 82668399/5000000, 170936801/10000000, ⟨14281614481824, 14281614481824, 15144997/500000, 302899943/10000000, 15144997/500000, 15808797/500000⟩⟩,
⟨26527168, 50308268, 85468399/5000000, 177336801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨50308268, 196010737, 88668399/5000000, 190936801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨196010737, 2160660934, 95468399/5000000, 214936801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2160660934, 190645210312, 107468399/5000000, 259736801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨190645210312, 3171804021313942, 129868399/5000000, 356930771/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨388368343/10000000,[]⟩,⟨175420961/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2903 bins3 (restrictWindow PackedActualS8Row224.row (451/2) (226)) (226) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2753 bins0) (.leaf rules1 v1 2802 bins1)) (.split (.leaf rules2 v2 2852 bins2) (.leaf rules3 v3 2903 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job9 entry :=
  priceJob pe _ _ _ 226 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 33).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row224.row 224 226) 226 entry=true
    exact (windowNode PackedActualS8Row224.row (224) (225) (226) entry (.split (.leaf rules0 v0 2753 bins0) (.leaf rules1 v1 2802 bins1)) (.split (.leaf rules2 v2 2852 bins2) (.leaf rules3 v3 2903 bins3)) (by decide +kernel) (windowNode PackedActualS8Row224.row (224) (449/2) (225) entry (.leaf rules0 v0 2753 bins0) (.leaf rules1 v1 2802 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row224.row (225) (451/2) (226) entry (.leaf rules2 v2 2852 bins2) (.leaf rules3 v3 2903 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon224J9K0End5MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon224J55K10End11PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨7210, 19, 102151159/10000000, 22208061/2500000, 88832241/10000000, 0, 524288/524287, 215530784183373780454545064314992740347662106027545806317529222903723072348409994698213978656860844282373011/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7210, 88832241/10000000, 22208061/2500000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨7932, 19, 103125251/10000000, 44893303/5000000, 89786603/10000000, 0, 524288/524287, 211489557634423488290547608309405362598895662867776592650088398870098087212701337535403383560927630114992613/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7932, 89786603/10000000, 44893303/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨7932, 19, 103125251/10000000, 44893303/5000000, 89786603/10000000, 0, 524288/524287, 51881026134936778963497527853000162367483884383353475562597737852596910133354386731970184339060211073154547/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7932, 89786603/10000000, 44893303/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨7932, 19, 103125251/10000000, 44893303/5000000, 89786603/10000000, 0, 524288/524287, 203633004138516584867874556751902391857979856948814150216842288277113273509160321984650287684605119873198961/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7932, 89786603/10000000, 44893303/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨7932, 19, 103125251/10000000, 44893303/5000000, 89786603/10000000, 0, 524288/524287, 24976857788666737201061884768179907080580022908431391879268648925149823720545977921996938241603661368776271/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7932, 89786603/10000000, 44893303/5000000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨7932, 19, 103125251/10000000, 44893303/5000000, 89786603/10000000, 0, 524288/524287, 196068311070730712538884017822519925448648406144610366514853652008893559873993234817776843998191529889450687/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7932, 89786603/10000000, 44893303/5000000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨7932, 19, 103125251/10000000, 44893303/5000000, 89786603/10000000, 0, 524288/524287, 48098002022761767911917663133031670594787121136928105577782518301499416399379661423491919969617765589192781/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7932, 89786603/10000000, 44893303/5000000, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private def q7 : ResidualQuote := ⟨⟨7932, 19, 103125251/10000000, 44893303/5000000, 89786603/10000000, 0, 524288/524287, 37756927241498653131220374869181689034527302408722739072744479298645789885446044204688232574013218984983711/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7932, 89786603/10000000, 44893303/5000000, 0⟩
private def base7 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s7 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3))) (.split (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7))))
private def physicalStep : AbelStep := (priorityStep (2609/3200) (2611/3200) 1556913457645000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (897/4)) (897/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (897/4) (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (449/2) (899/4)) (899/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (899/4) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row 225 (901/4)) (901/4) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (901/4) (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (451/2) (903/4)) (903/4) physicalStep = true := by decide +kernel
private theorem leafCheck7 : S8FlexTree.check base7 q7 s7 (H25.restrictWindow row (903/4) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job55 (priorityStep (2609/3200) (2611/3200) 1556913457645000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3))) (.split (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7))) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 224 (897/4) (449/2) physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row (449/2) (899/4) 225 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7)) (by decide +kernel) (S8FlexTree.windowNode row 225 (901/4) (451/2) physicalStep (.leaf base4 q4 s4) (.leaf base5 q5 s5) (by decide +kernel) leafCheck4 leafCheck5) (S8FlexTree.windowNode row (451/2) (903/4) 226 physicalStep (.leaf base6 q6 s6) (.leaf base7 q7 s7) (by decide +kernel) leafCheck6 leafCheck7))))
end ClosedCusp.SimplifiedKeptCoupon224J55K10End11PureD3

namespace ClosedCusp.SimplifiedKeptCoupon224J55K12End13PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨7210, 19, 102151159/10000000, 22208061/2500000, 88832241/10000000, 0, 524288/524287, 1810989689208914615375290257343670328340424636045695837479708669257724125950635604960051883403195724107653/78125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7210, 88832241/10000000, 22208061/2500000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨7210, 19, 102151159/10000000, 22208061/2500000, 88832241/10000000, 0, 524288/524287, 22323164505563367637984116365372309042446939743769393979654103087831505071907640193320364522523016657772297/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7210, 88832241/10000000, 22208061/2500000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨7210, 19, 102151159/10000000, 22208061/2500000, 88832241/10000000, 0, 524288/524287, 27382978088520603119211434903535321382926218190873290706569866634172487485896348192451430750967641844213749/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7210, 88832241/10000000, 22208061/2500000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨7210, 19, 102151159/10000000, 22208061/2500000, 88832241/10000000, 0, 524288/524287, 214973819163541002548382247806550969912982922809260701542144354555284423401439840912176928360017414543544181/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7210, 88832241/10000000, 22208061/2500000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨7932, 19, 103125251/10000000, 44893303/5000000, 89786603/10000000, 0, 524288/524287, 105480087794788639357627242280660980952880644985314666256975042288931692410610358599205572374754064118838307/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7932, 89786603/10000000, 44893303/5000000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨7932, 19, 103125251/10000000, 44893303/5000000, 89786603/10000000, 0, 524288/524287, 207021468279022288324301186123326964884667286690441250581823438943128029889932592863890192887955215007351573/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7932, 89786603/10000000, 44893303/5000000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨7932, 19, 103125251/10000000, 44893303/5000000, 89786603/10000000, 0, 524288/524287, 40631259628624791360003947079069445126085290212836415458943139272848311608881401713348974989124170913990587/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7932, 89786603/10000000, 44893303/5000000, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))))
private def physicalStep : AbelStep := (priorityStep (2611/3200) (2613/3200) 1555383949159000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (449/2) (899/4)) (899/4) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (899/4) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row 225 (901/4)) (901/4) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (901/4) (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (451/2) (903/4)) (903/4) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (903/4) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job55 (priorityStep (2611/3200) (2613/3200) 1555383949159000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2)) (by decide +kernel) leafCheck0 (S8FlexTree.windowNode row (449/2) (899/4) 225 physicalStep (.leaf base1 q1 s1) (.leaf base2 q2 s2) (by decide +kernel) leafCheck1 leafCheck2)) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6)) (by decide +kernel) (S8FlexTree.windowNode row 225 (901/4) (451/2) physicalStep (.leaf base3 q3 s3) (.leaf base4 q4 s4) (by decide +kernel) leafCheck3 leafCheck4) (S8FlexTree.windowNode row (451/2) (903/4) 226 physicalStep (.leaf base5 q5 s5) (.leaf base6 q6 s6) (by decide +kernel) leafCheck5 leafCheck6))))
end ClosedCusp.SimplifiedKeptCoupon224J55K12End13PureD3

namespace ClosedCusp.SimplifiedKeptCoupon224J55K14End15PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨7210, 19, 102151159/10000000, 22208061/2500000, 88832241/10000000, 0, 524288/524287, 249311657254104665604977705870816986589835362719852295178632704745609171071385783829944932565077103362481191/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7210, 88832241/10000000, 22208061/2500000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨7210, 19, 102151159/10000000, 22208061/2500000, 88832241/10000000, 0, 524288/524287, 240128092419741167883613491862450806366212393756913756026431004856241515257451988254668138131878633066878219/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7210, 88832241/10000000, 22208061/2500000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨7210, 19, 102151159/10000000, 22208061/2500000, 88832241/10000000, 0, 524288/524287, 235663955844436102634303219860651355351248313890924577811119266481264688805377047205175085035392236494329951/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7210, 88832241/10000000, 22208061/2500000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨7210, 19, 102151159/10000000, 22208061/2500000, 88832241/10000000, 0, 524288/524287, 231282810455885404691373146811841434013493968408665526836517850151670570067988954113145376816655896911978617/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7210, 88832241/10000000, 22208061/2500000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨7210, 19, 102151159/10000000, 22208061/2500000, 88832241/10000000, 0, 524288/524287, 45396622678848175749644912212257246909376770792784013207239969680728440828778780111135858496801406754285521/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7210, 88832241/10000000, 22208061/2500000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨7210, 19, 102151159/10000000, 22208061/2500000, 88832241/10000000, 0, 524288/524287, 55690837620604243235543697687131410185586093194035511363481346722022442299736127509073245272697389471965663/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7210, 88832241/10000000, 22208061/2500000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨7210, 19, 102151159/10000000, 22208061/2500000, 88832241/10000000, 0, 524288/524287, 218622035692859666629675230655863038865697715850417292177354100665129352071389848548391249268452721518880413/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7210, 88832241/10000000, 22208061/2500000, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))))
private def physicalStep : AbelStep := (priorityStep (2613/3200) (523/640) 1554070764146000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (449/2) (899/4)) (899/4) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (899/4) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row 225 (901/4)) (901/4) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (901/4) (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (451/2) (903/4)) (903/4) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (903/4) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job55 (priorityStep (2613/3200) (523/640) 1554070764146000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2)) (by decide +kernel) leafCheck0 (S8FlexTree.windowNode row (449/2) (899/4) 225 physicalStep (.leaf base1 q1 s1) (.leaf base2 q2 s2) (by decide +kernel) leafCheck1 leafCheck2)) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6)) (by decide +kernel) (S8FlexTree.windowNode row 225 (901/4) (451/2) physicalStep (.leaf base3 q3 s3) (.leaf base4 q4 s4) (by decide +kernel) leafCheck3 leafCheck4) (S8FlexTree.windowNode row (451/2) (903/4) 226 physicalStep (.leaf base5 q5 s5) (.leaf base6 q6 s6) (by decide +kernel) leafCheck5 leafCheck6))))
end ClosedCusp.SimplifiedKeptCoupon224J55K14End15PureD3

namespace ClosedCusp.SimplifiedKeptCoupon224J55K16End17PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 134069264923977287505452159773361470899403663338306968490837222600415240923520015184384425122504419474630397/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 26317504322470073646566143474405986683572226242707542081188472559625608718297279440776579966052271788101021/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨7210, 19, 102151159/10000000, 22208061/2500000, 88832241/10000000, 0, 524288/524287, 258303435226548593778196775709825981232139173225389120135453245432660022940743325644636479585801741000329977/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7210, 88832241/10000000, 22208061/2500000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨7210, 19, 102151159/10000000, 22208061/2500000, 88832241/10000000, 0, 524288/524287, 253522005097076032525982464816124877859349288780498235011305887248713950505208281795674560853600081275254997/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7210, 88832241/10000000, 22208061/2500000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨7210, 19, 102151159/10000000, 22208061/2500000, 88832241/10000000, 0, 524288/524287, 248829083562400039865420925097458277831269399326716512699233624470837998931836061900506264888620028602777023/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7210, 88832241/10000000, 22208061/2500000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨7210, 19, 102151159/10000000, 22208061/2500000, 88832241/10000000, 0, 524288/524287, 244223032248406441021551332722724825890179954095302350634788810863702768060574304935028285188771636449985893/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7210, 88832241/10000000, 22208061/2500000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨7210, 19, 102151159/10000000, 22208061/2500000, 88832241/10000000, 0, 524288/524287, 1917617944870137922107251762067338281048972756093310856684919328581516007906851933313532562825135504041419/80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7210, 88832241/10000000, 22208061/2500000, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private def q7 : ResidualQuote := ⟨⟨7210, 19, 102151159/10000000, 22208061/2500000, 88832241/10000000, 0, 524288/524287, 235265137863545878052445725339154484080395565932096634731858455645021197084556426580990784749073221612504311/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7210, 88832241/10000000, 22208061/2500000, 0⟩
private def base7 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s7 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3))) (.split (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7))))
private def physicalStep : AbelStep := (priorityStep (523/640) (2617/3200) 1552019992327000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (897/4)) (897/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (897/4) (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (449/2) (899/4)) (899/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (899/4) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row 225 (901/4)) (901/4) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (901/4) (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (451/2) (903/4)) (903/4) physicalStep = true := by decide +kernel
private theorem leafCheck7 : S8FlexTree.check base7 q7 s7 (H25.restrictWindow row (903/4) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job55 (priorityStep (523/640) (2617/3200) 1552019992327000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3))) (.split (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7))) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 224 (897/4) (449/2) physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row (449/2) (899/4) 225 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7)) (by decide +kernel) (S8FlexTree.windowNode row 225 (901/4) (451/2) physicalStep (.leaf base4 q4 s4) (.leaf base5 q5 s5) (by decide +kernel) leafCheck4 leafCheck5) (S8FlexTree.windowNode row (451/2) (903/4) 226 physicalStep (.leaf base6 q6 s6) (.leaf base7 q7 s7) (by decide +kernel) leafCheck6 leafCheck7))))
end ClosedCusp.SimplifiedKeptCoupon224J55K16End17PureD3

namespace ClosedCusp.SimplifiedKeptCoupon224J55K18End19PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 28838712148843452704952137171322776707288710303562434106005580554757845758645849757668482118293002303128769/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 277854473325048651475196414290368832318272963144709004425676527401145909342314183306828670744119402055445171/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 272733294483392719554537032034352046211218547064752150681786559222913876577548167438005475974972086140215343/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 13385325244115716566332749751542117412212100201669751101001586260570924450102148612919179577463355358319407/500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 262772364819098100931137608154564460484995516737807377839499743719208994347361636207477072180027808458897897/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨7210, 19, 102151159/10000000, 22208061/2500000, 88832241/10000000, 0, 524288/524287, 257929166655758895682115970555587529352881593459611172061273697988084634439178970168837501385651165682409469/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7210, 88832241/10000000, 22208061/2500000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨7210, 19, 102151159/10000000, 22208061/2500000, 88832241/10000000, 0, 524288/524287, 126587617114025912733526580036339472770075504327424818438699929269819471974127701986096864923419008283571711/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7210, 88832241/10000000, 22208061/2500000, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))))
private def physicalStep : AbelStep := (priorityStep (2617/3200) (2619/3200) 1550752368106000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (449/2) (899/4)) (899/4) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (899/4) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row 225 (901/4)) (901/4) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (901/4) (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (451/2) (903/4)) (903/4) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (903/4) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job55 (priorityStep (2617/3200) (2619/3200) 1550752368106000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2)) (by decide +kernel) leafCheck0 (S8FlexTree.windowNode row (449/2) (899/4) 225 physicalStep (.leaf base1 q1 s1) (.leaf base2 q2 s2) (by decide +kernel) leafCheck1 leafCheck2)) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6)) (by decide +kernel) (S8FlexTree.windowNode row 225 (901/4) (451/2) physicalStep (.leaf base3 q3 s3) (.leaf base4 q4 s4) (by decide +kernel) leafCheck3 leafCheck4) (S8FlexTree.windowNode row (451/2) (903/4) 226 physicalStep (.leaf base5 q5 s5) (.leaf base6 q6 s6) (by decide +kernel) leafCheck5 leafCheck6))))
end ClosedCusp.SimplifiedKeptCoupon224J55K18End19PureD3

namespace ClosedCusp.SimplifiedKeptCoupon224J55K20End21PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 155082396937777346839398898081528261003143400230878319277778590025032005204501492719268003006030064648221281/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 152236417961714801353464113132221235844368992292346159470472599310850679824217108854593278214124191790308967/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 298885333363948976099758052114962673248223403649063583063816243189765762788069070944724762982727833994259453/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 73350092323625788215515092983090455282812216391706531387943894627312452563138945155333074262549113809896893/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 288016061990327501331949124701979133305771312266452278557084593088366403413728334882179160672230675240433497/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 56546112851787948366610043462168651862997829076327693433659191820908697569244481259130699417752108793409619/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 277542062806424247731318689354685204019280917853500981082903006643946806539828130680913523033065297226272587/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private def q7 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 1362243888076729581332053959286721394898685860680156114515924291937067369037067078597895766414147073957339/50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base7 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s7 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3))) (.split (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7))))
private def physicalStep : AbelStep := (priorityStep (2619/3200) (2621/3200) 1548862558124000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (897/4)) (897/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (897/4) (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (449/2) (899/4)) (899/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (899/4) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row 225 (901/4)) (901/4) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (901/4) (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (451/2) (903/4)) (903/4) physicalStep = true := by decide +kernel
private theorem leafCheck7 : S8FlexTree.check base7 q7 s7 (H25.restrictWindow row (903/4) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job55 (priorityStep (2619/3200) (2621/3200) 1548862558124000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3))) (.split (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7))) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 224 (897/4) (449/2) physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row (449/2) (899/4) 225 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7)) (by decide +kernel) (S8FlexTree.windowNode row 225 (901/4) (451/2) physicalStep (.leaf base4 q4 s4) (.leaf base5 q5 s5) (by decide +kernel) leafCheck4 leafCheck5) (S8FlexTree.windowNode row (451/2) (903/4) 226 physicalStep (.leaf base6 q6 s6) (.leaf base7 q7 s7) (by decide +kernel) leafCheck6 leafCheck7))))
end ClosedCusp.SimplifiedKeptCoupon224J55K20End21PureD3

namespace ClosedCusp.SimplifiedKeptCoupon224J55K22End23PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 66717403234473788905346982416980648323634736280826852483715180234406453711803406202392750382133731876131937/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 80377005839647907193832242482822208796613166635735625986141892274869154900076918864414613534143665794191419/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 78908386364423732589067977830235087379603145821501924799233980746161858029390381820825604317410033777628439/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 77466600971167112916741661853968831660890962102946967070136184713762684988684010419175942919366617296274367/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 76051159357272649630897021331943513929192788161917527061605748657905925972051991992836484557163643885715721/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 298646320715064714284891262670740892564303780639977971550795126429076043909414698432917170217794220049594453/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 293189563546463647512850066297131658906094450734614027374425666983288278144034115032495599185725911410643357/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))))
private def physicalStep : AbelStep := (priorityStep (2621/3200) (2623/3200) 1547099185695000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (449/2) (899/4)) (899/4) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (899/4) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row 225 (901/4)) (901/4) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (901/4) (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (451/2) (903/4)) (903/4) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (903/4) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job55 (priorityStep (2621/3200) (2623/3200) 1547099185695000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2)) (by decide +kernel) leafCheck0 (S8FlexTree.windowNode row (449/2) (899/4) 225 physicalStep (.leaf base1 q1 s1) (.leaf base2 q2 s2) (by decide +kernel) leafCheck1 leafCheck2)) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6)) (by decide +kernel) (S8FlexTree.windowNode row 225 (901/4) (451/2) physicalStep (.leaf base3 q3 s3) (.leaf base4 q4 s4) (by decide +kernel) leafCheck3 leafCheck4) (S8FlexTree.windowNode row (451/2) (903/4) 226 physicalStep (.leaf base5 q5 s5) (.leaf base6 q6 s6) (by decide +kernel) leafCheck5 leafCheck6))))
end ClosedCusp.SimplifiedKeptCoupon224J55K22End23PureD3

namespace ClosedCusp.SimplifiedKeptCoupon224J55K24End25PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 179388988621694732457238667417068553776581025281586085279935340477285054991220533222937297498296629931926237/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 345843029233152400966587323465650099792660293925704180323874977226192931230835983328627433219843371616154479/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 333374422221080993506004406525631460924182020875832070288379751500829606135022439645889217758550881321302451/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 20456857413859883469780837483098834070417623632940746183482509346399029478439243989086262323835298129483693/625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 321355343311878096653033607562734632958235355484289646489010820946941151929331338465195212437960992889715667/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 12620371568548975075022198059737766297991174575200751320616876835164684143572582070242542901802384962226809/400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5))))
private def physicalStep : AbelStep := (priorityStep (2623/3200) (105/128) 1545930380387000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (449/2) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 225 (901/4)) (901/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (901/4) (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (451/2) (903/4)) (903/4) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (903/4) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job55 (priorityStep (2623/3200) (105/128) 1545930380387000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5))) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (by decide +kernel) (S8FlexTree.windowNode row 225 (901/4) (451/2) physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3) (S8FlexTree.windowNode row (451/2) (903/4) 226 physicalStep (.leaf base4 q4 s4) (.leaf base5 q5 s5) (by decide +kernel) leafCheck4 leafCheck5))))
end ClosedCusp.SimplifiedKeptCoupon224J55K24End25PureD3

namespace ClosedCusp.SimplifiedKeptCoupon224J55K26End27PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 77174248825287538441398270424739010945841453282609836632621693575658517162883611187960186433429856223985661/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 94720577047835088676737900654699668190724508873505792101607446352719374290192353304174580173453128771470443/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 23251247282202322866131868555978890931046907981796808953969343743947102506438790644509969375956679803081391/625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 365281896392232135134183677452528415304320561777575542817326240413531560784503204500790134762175590173604807/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 358665876642132130155750301067297040653590677527370432000936444368351976751669588928819645730373365874106661/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 352169686858329476513145810205523638799906732145732996299385459412440761526456361309358917168923008076267783/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 345791156669306978035359405421599120313451965467252059900730325404367702957236673899416748905993673698667301/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private def q7 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 339528155013518626956256900669969281253491086615387533098294023652109800094505739430693778265056063936644311/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base7 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s7 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3))) (.split (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7))))
private def physicalStep : AbelStep := (priorityStep (105/128) (2627/3200) 1543656383533000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (897/4)) (897/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (897/4) (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (449/2) (899/4)) (899/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (899/4) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row 225 (901/4)) (901/4) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (901/4) (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (451/2) (903/4)) (903/4) physicalStep = true := by decide +kernel
private theorem leafCheck7 : S8FlexTree.check base7 q7 s7 (H25.restrictWindow row (903/4) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job55 (priorityStep (105/128) (2627/3200) 1543656383533000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3))) (.split (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7))) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 224 (897/4) (449/2) physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row (449/2) (899/4) 225 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7)) (by decide +kernel) (S8FlexTree.windowNode row 225 (901/4) (451/2) physicalStep (.leaf base4 q4 s4) (.leaf base5 q5 s5) (by decide +kernel) leafCheck4 leafCheck5) (S8FlexTree.windowNode row (451/2) (903/4) 226 physicalStep (.leaf base6 q6 s6) (.leaf base7 q7 s7) (by decide +kernel) leafCheck6 leafCheck7))))
end ClosedCusp.SimplifiedKeptCoupon224J55K26End27PureD3

namespace ClosedCusp.SimplifiedKeptCoupon224J55K28End29PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 20750523511463428853163516699508568439829357200674568416188868831886984810037440500665128915684386418505679/500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 200089110300234569658182989518180672695035825579658170708953722495961261062700645858781489460141232425073591/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 392962082246263495488109500359782467107307352783109314814373121433677040059254778677512405021028018479539143/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 96469016886783897299243904875754662174961748814883291104008235358410056650442470752070662063342450406534287/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 378917830072795468784217128854334131496720124143398221844522969529110930525726582846089120330258224917920687/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 372085065704515229579605295667581778652302602972238187779261971986207275184381688132281732731608473450448541/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 182687755936076872197022289059743996953074370745546947747135871778308038145830321230230787705399277782069367/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))))
private def physicalStep : AbelStep := (priorityStep (2627/3200) (2629/3200) 1542151721508000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (449/2) (899/4)) (899/4) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (899/4) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row 225 (901/4)) (901/4) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (901/4) (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (451/2) (903/4)) (903/4) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (903/4) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job55 (priorityStep (2627/3200) (2629/3200) 1542151721508000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2)) (by decide +kernel) leafCheck0 (S8FlexTree.windowNode row (449/2) (899/4) 225 physicalStep (.leaf base1 q1 s1) (.leaf base2 q2 s2) (by decide +kernel) leafCheck1 leafCheck2)) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6)) (by decide +kernel) (S8FlexTree.windowNode row 225 (901/4) (451/2) physicalStep (.leaf base3 q3 s3) (.leaf base4 q4 s4) (by decide +kernel) leafCheck3 leafCheck4) (S8FlexTree.windowNode row (451/2) (903/4) 226 physicalStep (.leaf base5 q5 s5) (.leaf base6 q6 s6) (by decide +kernel) leafCheck5 leafCheck6))))
end ClosedCusp.SimplifiedKeptCoupon224J55K28End29PureD3

namespace ClosedCusp.SimplifiedKeptCoupon224J55K30End31PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 446350157005954929759119022798933521253856220096369043796695012389380450117537857524046065012870694155514053/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 430467789263339268356666671527774799943968055543970439748690495792000418054362483245749269543681074675646999/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 422739806183843906330916718170100086509244754281334742735558077579657443819554565708922301171957264449165221/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 415150559901773431953586868212623362838110516496590173101210886013661414490605614460247585073497364526856559/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 81539511948303850553099454376311079706859960229291423353842523921871879769621871574003011379387734937888231/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 400378359741385035929742996527488413482382200032520542633827658662667763321354526203960761279982342312689223/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 393190557850859150028692716049246199608178529635058932378929629146057658949951267620261945117346574983596809/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))))
private def physicalStep : AbelStep := (priorityStep (2629/3200) (2631/3200) 1540376299462000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (449/2) (899/4)) (899/4) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (899/4) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row 225 (901/4)) (901/4) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (901/4) (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (451/2) (903/4)) (903/4) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (903/4) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job55 (priorityStep (2629/3200) (2631/3200) 1540376299462000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2)) (by decide +kernel) leafCheck0 (S8FlexTree.windowNode row (449/2) (899/4) 225 physicalStep (.leaf base1 q1 s1) (.leaf base2 q2 s2) (by decide +kernel) leafCheck1 leafCheck2)) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6)) (by decide +kernel) (S8FlexTree.windowNode row 225 (901/4) (451/2) physicalStep (.leaf base3 q3 s3) (.leaf base4 q4 s4) (by decide +kernel) leafCheck3 leafCheck4) (S8FlexTree.windowNode row (451/2) (903/4) 226 physicalStep (.leaf base5 q5 s5) (.leaf base6 q6 s6) (by decide +kernel) leafCheck5 leafCheck6))))
end ClosedCusp.SimplifiedKeptCoupon224J55K30End31PureD3

namespace ClosedCusp.SimplifiedKeptCoupon224J55K32End33PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 480056473151577985208044829521374997690884314996130928510134643323322020743674946020974720560004782495410607/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 463049981368849736289354941989092890993469766126552778719828433482781954366380647953501726530774085677929043/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 113693503652319106187427700538687992556690181489916725405133495961656031080095160147665618595257962077932559/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 446645961959543028839382153341353997454268706588878783590188929922382557114024525755821118453673144045036521/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 219331589895435873648902183522687936626202785557378230156468419535869575617475694898559204582754455533836147/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 215411535861672548200662118848569066136828738725465984365347334441968880730625065308396542561796535849955849/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 423123087781439841182213674646138079247176545582598588590484731568622451653885625444665918535337059962170399/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))))
private def physicalStep : AbelStep := (priorityStep (2631/3200) (2633/3200) 1538365470132000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (449/2) (899/4)) (899/4) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (899/4) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row 225 (901/4)) (901/4) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (901/4) (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (451/2) (903/4)) (903/4) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (903/4) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job55 (priorityStep (2631/3200) (2633/3200) 1538365470132000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2)) (by decide +kernel) leafCheck0 (S8FlexTree.windowNode row (449/2) (899/4) 225 physicalStep (.leaf base1 q1 s1) (.leaf base2 q2 s2) (by decide +kernel) leafCheck1 leafCheck2)) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6)) (by decide +kernel) (S8FlexTree.windowNode row 225 (901/4) (451/2) physicalStep (.leaf base3 q3 s3) (.leaf base4 q4 s4) (by decide +kernel) leafCheck3 leafCheck4) (S8FlexTree.windowNode row (451/2) (903/4) 226 physicalStep (.leaf base5 q5 s5) (.leaf base6 q6 s6) (by decide +kernel) leafCheck5 leafCheck6))))
end ClosedCusp.SimplifiedKeptCoupon224J55K32End33PureD3

namespace ClosedCusp.SimplifiedKeptCoupon224J55K34End35PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 258154067829371398380933082997555396948097360436341682968889084844857257231041758462703618199700508387008463/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 498098326038799730710981601350438070588106242815058085403870050967126656558888453093714925359249719726443263/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 96106152612183134187202895735827597475864063652711751570036757122873455676066056659000852132844528220815559/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 235990356952634947811573236210781488887684984961535980565841357034931306157868981767441402339275186982018633/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 463582795156631366327831678122643406907988224125574424400629378986939106805820231798879386008351063283740521/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 455334299969657456205076888114428271179691246131094184088643084988171326429147646399088638732349435357907299/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5))))
private def physicalStep : AbelStep := (priorityStep (2633/3200) (527/640) 1537174203310000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (449/2) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 225 (901/4)) (901/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (901/4) (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (451/2) (903/4)) (903/4) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (903/4) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job55 (priorityStep (2633/3200) (527/640) 1537174203310000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5))) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (by decide +kernel) (S8FlexTree.windowNode row 225 (901/4) (451/2) physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3) (S8FlexTree.windowNode row (451/2) (903/4) 226 physicalStep (.leaf base4 q4 s4) (.leaf base5 q5 s5) (by decide +kernel) leafCheck4 leafCheck5))))
end ClosedCusp.SimplifiedKeptCoupon224J55K34End35PureD3

namespace ClosedCusp.SimplifiedKeptCoupon224J55K36End37PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 138824339351859916908678482028307990321330061235443809292473524662027504457204338612385063363530884653394547/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 272730654285164187991922545328165939454071790272507569764206851597884384118886719663202122821819664970172151/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 33487467928033581480530087077971979761294940390060485223718261952248273798139203168933949394112287903754257/625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 526308806136231120237594024040888961961400936393493591611838702754767229257336336116925570437881368723694457/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 516986234992138098531589638947627141940561093466206239022263758978993476036778311215893541949113639803164667/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 101565759134254025846254326887447036456981162238367683548108567131766822428616367976308078161684887977718177/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 49883356317379399487747057634625170966882220170725365305522448394911947465502345954284613410728146670655291/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private def q7 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 244998832155375050727743699024251743209389400772887763789985085638105348249734906185318989607998932342812207/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base7 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s7 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3))) (.split (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7))))
private def physicalStep : AbelStep := (priorityStep (527/640) (2637/3200) 1534726228403000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (897/4)) (897/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (897/4) (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (449/2) (899/4)) (899/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (899/4) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row 225 (901/4)) (901/4) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (901/4) (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (451/2) (903/4)) (903/4) physicalStep = true := by decide +kernel
private theorem leafCheck7 : S8FlexTree.check base7 q7 s7 (H25.restrictWindow row (903/4) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job55 (priorityStep (527/640) (2637/3200) 1534726228403000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3))) (.split (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7))) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 224 (897/4) (449/2) physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row (449/2) (899/4) 225 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7)) (by decide +kernel) (S8FlexTree.windowNode row 225 (901/4) (451/2) physicalStep (.leaf base4 q4 s4) (.leaf base5 q5 s5) (by decide +kernel) leafCheck4 leafCheck5) (S8FlexTree.windowNode row (451/2) (903/4) 226 physicalStep (.leaf base6 q6 s6) (.leaf base7 q7 s7) (by decide +kernel) leafCheck6 leafCheck7))))
end ClosedCusp.SimplifiedKeptCoupon224J55K36End37PureD3

namespace ClosedCusp.SimplifiedKeptCoupon224J55K38End39PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 597230866312548073300619392495198837085969933632585599265810049068204568411814221187522715439637534219509699/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 57635425597634964963038694163453577907314038989374638560283937271349093018150580898673939651985368624918819/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 7077390311651297395818528565041877948079410123520570808597235664104324626963006408760490914337464011552643/125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 556207401725629996115019968704352359818736411785698895780236190976929852702429619953702012718362393198989713/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 109279925266053617188363265481777789372507099979706571939336259897066336002335659323717517864545740335654333/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 536764794441064904740522224205463469760063255579844154077401612344562712557331748766593481389861759100571983/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 2059765064422774896473947093873741245724237516603423965179845306339174384162350583886543749609416920814487/39062500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))))
private def physicalStep : AbelStep := (priorityStep (2637/3200) (2639/3200) 1533015905877000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (449/2) (899/4)) (899/4) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (899/4) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row 225 (901/4)) (901/4) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (901/4) (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (451/2) (903/4)) (903/4) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (903/4) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job55 (priorityStep (2637/3200) (2639/3200) 1533015905877000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2)) (by decide +kernel) leafCheck0 (S8FlexTree.windowNode row (449/2) (899/4) 225 physicalStep (.leaf base1 q1 s1) (.leaf base2 q2 s2) (by decide +kernel) leafCheck1 leafCheck2)) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6)) (by decide +kernel) (S8FlexTree.windowNode row 225 (901/4) (451/2) physicalStep (.leaf base3 q3 s3) (.leaf base4 q4 s4) (by decide +kernel) leafCheck3 leafCheck4) (S8FlexTree.windowNode row (451/2) (903/4) 226 physicalStep (.leaf base5 q5 s5) (.leaf base6 q6 s6) (by decide +kernel) leafCheck5 leafCheck6))))
end ClosedCusp.SimplifiedKeptCoupon224J55K38End39PureD3

namespace ClosedCusp.SimplifiedKeptCoupon224J55K40End41PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 160582750358166782869723672122205804741038681491747972781212296271686697155124341215533967384929257943551749/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 619978623600199469415562205207345540768748446235351139826519560269564568328978978472534623993544159695856657/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 598404082729751416642837699566235039347962272785153998946651829071290156668526919420344443937136034932414639/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 58790000527484589851023504599870414281681389483992066189290348196035323462783804419361302165791514925272623/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 14439507774809672289904479026584850448704072065495339590583481303679637402171602606027983738006961205183087/250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 567441763315010208870003894663571886200928291772772169585938270734243725256738230746542592438085186245228753/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5))))
private def physicalStep : AbelStep := (priorityStep (2639/3200) (2641/3200) 1531534433035000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (449/2) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 225 (901/4)) (901/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (901/4) (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (451/2) (903/4)) (903/4) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (903/4) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job55 (priorityStep (2639/3200) (2641/3200) 1531534433035000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5))) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (by decide +kernel) (S8FlexTree.windowNode row 225 (901/4) (451/2) physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3) (S8FlexTree.windowNode row (451/2) (903/4) 226 physicalStep (.leaf base4 q4 s4) (.leaf base5 q5 s5) (by decide +kernel) leafCheck4 leafCheck5))))
end ClosedCusp.SimplifiedKeptCoupon224J55K40End41PureD3

namespace ClosedCusp.SimplifiedKeptCoupon224J55K42End43PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 690836891852092114403291909065811053347018900216892223287104854374323653644156302116564792382425849358345309/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 678765443864323697977218992430736867219868746574390983900807704667679178021568854599444371811649850305719201/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 666904928237348484138990415222178877373839398402166525182844220716517775538952968567845849751133392485935703/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 81906457401388618625833677064333908367973661442286708827603974630889707797370459742785307654785655276972243/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 643802015429260448757363125004140432206694435225870308653870450074633735298779321050988617338204164258693291/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 632552438813802729003438579172244434839835753453828563071601806051100669292691952499032314417318002743941207/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 77687429182421967369857335265931364498537078304522246137866976872059803991285681255119356520818830693617943/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private def q7 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 61063956454687614304737796953542476882948357202059478446596369032436397255413664875391036925352039049864553/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base7 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s7 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3))) (.split (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7))))
private def physicalStep : AbelStep := (priorityStep (2641/3200) (2643/3200) 1529302179670000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (897/4)) (897/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (897/4) (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (449/2) (899/4)) (899/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (899/4) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row 225 (901/4)) (901/4) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (901/4) (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (451/2) (903/4)) (903/4) physicalStep = true := by decide +kernel
private theorem leafCheck7 : S8FlexTree.check base7 q7 s7 (H25.restrictWindow row (903/4) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job55 (priorityStep (2641/3200) (2643/3200) 1529302179670000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3))) (.split (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7))) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 224 (897/4) (449/2) physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row (449/2) (899/4) 225 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7)) (by decide +kernel) (S8FlexTree.windowNode row 225 (901/4) (451/2) physicalStep (.leaf base4 q4 s4) (.leaf base5 q5 s5) (by decide +kernel) leafCheck4 leafCheck5) (S8FlexTree.windowNode row (451/2) (903/4) 226 physicalStep (.leaf base6 q6 s6) (.leaf base7 q7 s7) (by decide +kernel) leafCheck6 leafCheck7))))
end ClosedCusp.SimplifiedKeptCoupon224J55K42End43PureD3

namespace ClosedCusp.SimplifiedKeptCoupon224J55K44End45PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 743005724586512827654638173117221070281533363218832142051493916787789029567755019046053585288438563328573813/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 89672886769172122927424626203478311428198050751254232552040782753195885507478050924597401424288435541517499/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 88113132262387674027929333640306908750186868184067607727903428679620538523218930085044169838702151349147529/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 692644062821282284673790413045813732398904509064467550919139387260547029735775233519604747432589494540465893/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 680596333150618984458901242251003628064948274258465639683676761372769310230265144867027557645624856673249331/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 668758159582445274526752006786903507801294196834835129818347495121664148691838373748747193406050946218212809/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 328562948567285115714758945007768740359313067312936108492892199280113557430729651461148383963500893812946283/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))))
private def physicalStep : AbelStep := (priorityStep (2643/3200) (529/640) 1527876922003000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (449/2) (899/4)) (899/4) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (899/4) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row 225 (901/4)) (901/4) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (901/4) (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (451/2) (903/4)) (903/4) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (903/4) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job55 (priorityStep (2643/3200) (529/640) 1527876922003000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2)) (by decide +kernel) leafCheck0 (S8FlexTree.windowNode row (449/2) (899/4) 225 physicalStep (.leaf base1 q1 s1) (.leaf base2 q2 s2) (by decide +kernel) leafCheck1 leafCheck2)) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6)) (by decide +kernel) (S8FlexTree.windowNode row 225 (901/4) (451/2) physicalStep (.leaf base3 q3 s3) (.leaf base4 q4 s4) (by decide +kernel) leafCheck3 leafCheck4) (S8FlexTree.windowNode row (451/2) (903/4) 226 physicalStep (.leaf base5 q5 s5) (.leaf base6 q6 s6) (by decide +kernel) leafCheck5 leafCheck6))))
end ClosedCusp.SimplifiedKeptCoupon224J55K44End45PureD3

namespace ClosedCusp.SimplifiedKeptCoupon224J55K46End47PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 799114108235152370678875713669053939650546849269609712825970003865829769375286539141190570882036508194170927/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 392639129242478131502157785470105994249512659988872381938951938107446397298298336077153529867753515008715321/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 771681962430956033794168563189137023235076435217587543246999032745952941211651787990996013724363946642868767/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 94790134055503623852944347260477191880545120332803735496272969300753295020009618762044117584325772027132061/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 745191512707041205081020795773103543513800138170663373244716715467840018607937598248447500144843160346954443/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 146457855594299161697591738731071501120704281555581965860047672902247572318311398955114983489161324859873871/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 11243913005245447881955689798029288725189109193294196291964171961443888596506440796206037264219423315545229/156250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private def q7 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 707151108044138686594512250030557090272961565532216395754507001008948624915432196954403200318691469341282207/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base7 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s7 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3))) (.split (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7))))
private def physicalStep : AbelStep := (priorityStep (529/640) (2647/3200) 1525823538773000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (897/4)) (897/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (897/4) (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (449/2) (899/4)) (899/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (899/4) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row 225 (901/4)) (901/4) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (901/4) (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (451/2) (903/4)) (903/4) physicalStep = true := by decide +kernel
private theorem leafCheck7 : S8FlexTree.check base7 q7 s7 (H25.restrictWindow row (903/4) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job55 (priorityStep (529/640) (2647/3200) 1525823538773000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3))) (.split (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7))) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 224 (897/4) (449/2) physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row (449/2) (899/4) 225 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7)) (by decide +kernel) (S8FlexTree.windowNode row 225 (901/4) (451/2) physicalStep (.leaf base4 q4 s4) (.leaf base5 q5 s5) (by decide +kernel) leafCheck4 leafCheck5) (S8FlexTree.windowNode row (451/2) (903/4) 226 physicalStep (.leaf base6 q6 s6) (.leaf base7 q7 s7) (by decide +kernel) leafCheck6 leafCheck7))))
end ClosedCusp.SimplifiedKeptCoupon224J55K46End47PureD3

namespace ClosedCusp.SimplifiedKeptCoupon224J55K48End49PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨3700, 15, 95480767/10000000, 41080441/5000000, 82160879/10000000, 0, 524288/524287, 171891907921931114090577932599688368450335368562745202511453507961124121782378723169818831570266326705150087/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3700, 82160879/10000000, 41080441/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨3700, 15, 95480767/10000000, 41080441/5000000, 82160879/10000000, 0, 524288/524287, 166018144557494874154595698074676003249598095049469384217284652575517542279432268380879332473488742024349699/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3700, 82160879/10000000, 41080441/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨3700, 15, 95480767/10000000, 41080441/5000000, 82160879/10000000, 0, 524288/524287, 815784824219287829706193782410927719993512838660287906386962230907124495299975578082052627865706096782285743/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3700, 82160879/10000000, 41080441/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 400862737744920898684847467016170268021239526443035428331702278480876377400362452676941174226736545196219957/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 393954213762521643741879648921051301648357712092683252663865824404819980679268899878028143518631695501228477/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 154865900895986231911887617224687646308913663673090018092553484155263025354454203988654349778443520517167887/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 760984602476635111014083323532213007057634041577556407324566566958834743249784336947928749057360555587864927/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))))
private def physicalStep : AbelStep := (priorityStep (2647/3200) (2649/3200) 1523862232227000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (449/2) (899/4)) (899/4) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (899/4) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row 225 (901/4)) (901/4) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (901/4) (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (451/2) (903/4)) (903/4) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (903/4) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job55 (priorityStep (2647/3200) (2649/3200) 1523862232227000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2)) (by decide +kernel) leafCheck0 (S8FlexTree.windowNode row (449/2) (899/4) 225 physicalStep (.leaf base1 q1 s1) (.leaf base2 q2 s2) (by decide +kernel) leafCheck1 leafCheck2)) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6)) (by decide +kernel) (S8FlexTree.windowNode row 225 (901/4) (451/2) physicalStep (.leaf base3 q3 s3) (.leaf base4 q4 s4) (by decide +kernel) leafCheck3 leafCheck4) (S8FlexTree.windowNode row (451/2) (903/4) 226 physicalStep (.leaf base5 q5 s5) (.leaf base6 q6 s6) (by decide +kernel) leafCheck5 leafCheck6))))
end ClosedCusp.SimplifiedKeptCoupon224J55K48End49PureD3

namespace ClosedCusp.SimplifiedKeptCoupon224J55K50End51PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨3700, 15, 95480767/10000000, 41080441/5000000, 82160879/10000000, 0, 524288/524287, 57772623819753915398198524558043798000574070426742571398730148516384866569670488284135994068432797876467439/625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3700, 82160879/10000000, 41080441/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨3700, 15, 95480767/10000000, 41080441/5000000, 82160879/10000000, 0, 524288/524287, 892920453767224649417952143673623836412723967441170805098509280782626212414489960337669294265741642680497183/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3700, 82160879/10000000, 41080441/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨3700, 15, 95480767/10000000, 41080441/5000000, 82160879/10000000, 0, 524288/524287, 215637097004251610025692657269442759492512736636677130545733454976488611803392458259717186143783546821973037/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3700, 82160879/10000000, 41080441/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨3700, 15, 95480767/10000000, 41080441/5000000, 82160879/10000000, 0, 524288/524287, 169550397319664406440390476281503295298513094491176158497332443997034874558017298310168195077460354611825439/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3700, 82160879/10000000, 41080441/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨3700, 15, 95480767/10000000, 41080441/5000000, 82160879/10000000, 0, 524288/524287, 33328376275035443234460536003982076326961348312277527635139413909832137189589221708082651049913882012811533/400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3700, 82160879/10000000, 41080441/5000000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨3700, 15, 95480767/10000000, 41080441/5000000, 82160879/10000000, 0, 524288/524287, 818916294719821770932715985836480712548075939155699286233516811555518659371620117627749415321783039640112057/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3700, 82160879/10000000, 41080441/5000000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row224.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5))))
private def physicalStep : AbelStep := (priorityStep (2649/3200) (2651/3200) 1522582546905000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 224 (449/2)) (449/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (449/2) 225) 225 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 225 (901/4)) (901/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (901/4) (451/2)) (451/2) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (451/2) (903/4)) (903/4) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (903/4) 226) 226 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row224.row PackedActualS8Row224.job55 (priorityStep (2649/3200) (2651/3200) 1522582546905000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 226 certificate rfl rfl (S8RowBasis.geometry 33).1 (S8RowBasis.geometry 33).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 224 226) 226 physicalStep=true
      exact (S8FlexTree.windowNode row 224 225 226 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5))) (by decide +kernel) (S8FlexTree.windowNode row 224 (449/2) 225 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 225 (451/2) 226 physicalStep (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (by decide +kernel) (S8FlexTree.windowNode row 225 (901/4) (451/2) physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3) (S8FlexTree.windowNode row (451/2) (903/4) 226 physicalStep (.leaf base4 q4 s4) (.leaf base5 q5 s5) (by decide +kernel) leafCheck4 leafCheck5))))
end ClosedCusp.SimplifiedKeptCoupon224J55K50End51PureD3
