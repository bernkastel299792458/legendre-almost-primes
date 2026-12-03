import CofactorWindow
import FlexWindowJoin
import PrimeAlternative.SmoothSquares.OriginalWindows.Packs.R218Basis00
import S8.S8RawGeometry
import S9High.FlexTree

namespace ClosedCusp.SimplifiedKeptCoupon218J52K102End104PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨112817, 48, 129416421/10000000, 4653409/400000, 58167611/5000000, 0, 524288/524287, 113127055359938158390299320075786941624445509085659224178874953998950954483530234391052737131782844680457/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 112817, 58167611/5000000, 4653409/400000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨115757, 48, 64836903/5000000, 58296243/5000000, 116592483/10000000, 0, 524288/524287, 429815149020195019816787681520783705764595659579707668900740421199286360394384866944984027126997968173421/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 115757, 116592483/10000000, 58296243/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨118773, 49, 64965569/5000000, 23369939/2000000, 29212423/2500000, 0, 524288/524287, 102065030851516281949325329839212468239061300925530808881177445092413957907042434776930751963524322950141/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 118773, 29212423/2500000, 23369939/2000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨121868, 49, 16273563/1250000, 117106939/10000000, 14638367/1250000, 0, 524288/524287, 775572144181005512407923381686333130529267112281206211765694123860315135398304625989035274710891639518211/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 121868, 14638367/1250000, 117106939/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2441/3200) (24500242166666666666666708767/32083029333333333333333388800) 1664978916697000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (437/2) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 219 (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (439/2) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job52 (priorityStep (2441/3200) (24500242166666666666666708767/32083029333333333333333388800) 1664978916697000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon218J52K102End104PureD2

namespace ClosedCusp.SimplifiedKeptCoupon218J52K72End77PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨180983, 56, 67072449/5000000, 24212317/2000000, 60530791/5000000, 0, 524288/524287, 351666762010778211233898139446109033013154082553331046586557549783195529439675373293726030164946439765843/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 180983, 60530791/5000000, 24212317/2000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨185900, 57, 67206533/5000000, 121329643/10000000, 3033241/250000, 0, 524288/524287, 166653715178030900662941019358249982827830851297474759572459184266897147075684057802503323787625268371211/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 185900, 3033241/250000, 121329643/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨190952, 57, 33670327/2500000, 4863911/400000, 30399443/2500000, 0, 524288/524287, 157953288640846988390562407083858280992837563971795251474986922985842295047963684933313081272757063344881/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 190952, 30399443/2500000, 4863911/400000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨196140, 58, 67474741/5000000, 121865841/10000000, 60932919/5000000, 0, 524288/524287, 37426770483043591632366377958271946279198636055582348689427007557493517652487379288965380038074894102829/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 196140, 60932919/5000000, 121865841/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2411/3200) (2417/3200) 1686061866638000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (437/2) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 219 (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (439/2) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job52 (priorityStep (2411/3200) (2417/3200) 1686061866638000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon218J52K72End77PureD2

namespace ClosedCusp.SimplifiedKeptCoupon218J52K78End83PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨162735, 54, 133081651/10000000, 23999757/2000000, 59999391/5000000, 0, 524288/524287, 86990256308510866503583560402579726785681560701845150263514877700853154079107751259816228675724239643377/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 162735, 59999391/5000000, 23999757/2000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨167117, 55, 5333899/400000, 7516531/625000, 120264493/10000000, 0, 524288/524287, 412444964864221114416450486269093773987887947856644909390277014697557013490253680903154273904696676417439/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 167117, 120264493/10000000, 7516531/625000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨171616, 55, 3340331/250000, 120530149/10000000, 60265073/5000000, 0, 524288/524287, 39110322525904652672101788778802969892221351715198998169632930934228823779272795823110355962270035454933/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 171616, 60265073/5000000, 120530149/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨176236, 56, 133878997/10000000, 60397897/5000000, 120795791/10000000, 0, 524288/524287, 185432901160987912149778535329997381762824922677987469599183131916741723476250468707407128212751812948777/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 176236, 120795791/10000000, 60397897/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2417/3200) (2423/3200) 1683480330324000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (437/2) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 219 (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (439/2) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job52 (priorityStep (2417/3200) (2423/3200) 1683480330324000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon218J52K78End83PureD2

namespace ClosedCusp.SimplifiedKeptCoupon218J52K84End89PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨146328, 52, 4125577/312500, 118936061/10000000, 59468029/5000000, 0, 524288/524287, 537959903386358615556221060246149331373932431035537725354321474908936665399814214816413353486102334171069/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 146328, 59468029/5000000, 118936061/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨150231, 53, 66140907/5000000, 23839859/2000000, 29799823/2500000, 0, 524288/524287, 510372207604626744201313443449730624739026311602306544241540720092799040933335458279901765013785969140141/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 150231, 29799823/2500000, 23839859/2000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨154238, 53, 132545157/10000000, 119462523/10000000, 2986563/250000, 0, 524288/524287, 484199265884966120516756991628228036152287124582808772969215617245604773624004717766934051168209602267349/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 154238, 2986563/250000, 119462523/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨158351, 54, 132808443/10000000, 23945139/2000000, 29931423/2500000, 0, 524288/524287, 459368526714844453583910001840048271300423198472165685720095470897717894578956787570466834241398105838193/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 158351, 29931423/2500000, 23945139/2000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2423/3200) (2429/3200) 1680857734966000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (437/2) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 219 (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (439/2) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job52 (priorityStep (2423/3200) (2429/3200) 1680857734966000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon218J52K84End89PureD2

namespace ClosedCusp.SimplifiedKeptCoupon218J52K90End95PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨131575, 50, 130955247/10000000, 4714933/400000, 58936661/5000000, 0, 524288/524287, 166340961581431542108949967031119793858294241015151988262561382253825743679835381412729837745673859309039/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 131575, 58936661/5000000, 4714933/400000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨135051, 51, 131216121/10000000, 118134079/10000000, 29533519/2500000, 0, 524288/524287, 63155041880793259044009759000670492239562607440132838716172045490673760373809700811623146662233367543439/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 135051, 29533519/2500000, 118134079/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨138619, 51, 65738503/5000000, 59197423/5000000, 118394843/10000000, 0, 524288/524287, 599455371221382480881314611589720883369057529977039152457366409429741892687159910204827099554495126317229/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 138619, 118394843/10000000, 59197423/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨142282, 52, 65868971/5000000, 7415979/625000, 118655661/10000000, 0, 524288/524287, 568991376435853786503628636161627035494925894891118240824245400457714314805327898957240722492956743004201/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 142282, 118655661/10000000, 7415979/625000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2429/3200) (487/640) 1678193110504000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (437/2) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 219 (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (439/2) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job52 (priorityStep (2429/3200) (487/640) 1678193110504000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon218J52K90End95PureD2

namespace ClosedCusp.SimplifiedKeptCoupon218J52K96End101PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨118309, 49, 64945989/5000000, 116810553/10000000, 2336211/200000, 0, 524288/524287, 12858446942635522784701680378685294571680727272754888927908083244091800897575858769888686359501051685967/156250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 118309, 2336211/200000, 116810553/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨121405, 49, 65075211/5000000, 936551/80000, 14633609/1250000, 0, 524288/524287, 390750050211841052576972132183983855849891935518552577468414986661186532105202798334976137428719424473147/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 121405, 14633609/1250000, 936551/80000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨124583, 49, 26081789/2000000, 29331819/2500000, 117327273/10000000, 0, 524288/524287, 742146400055746193394292515197506379648061866455884580696515989759957266991108865686435963911694216591017/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 124583, 117327273/10000000, 29331819/2500000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨127843, 50, 130667373/10000000, 7349099/625000, 117585581/10000000, 0, 524288/524287, 704774418860731275192433615285336103834323870707966436850690385924618662650273098578025922928336588371779/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 127843, 117585581/10000000, 7349099/625000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (487/640) (2441/3200) 1675485643376000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (437/2) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 219 (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (439/2) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job52 (priorityStep (487/640) (2441/3200) 1675485643376000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon218J52K96End101PureD2

namespace ClosedCusp.SimplifiedKeptCoupon218J53K0End5PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨102678, 46, 25694853/2000000, 115393533/10000000, 11539353/1000000, 0, 524288/524287, 546282831372504088468246354955334086627946840034630346966844782242750241149148575080977829664437453523407/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 102678, 11539353/1000000, 115393533/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨105331, 47, 128729491/10000000, 14456079/1250000, 115648629/10000000, 0, 524288/524287, 129777797326325831233533455279698391271338843846760674369058318136916606023327723189141315743492435854199/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 105331, 115648629/10000000, 14456079/1250000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨108053, 47, 64492379/5000000, 115903773/10000000, 11590377/1000000, 0, 524288/524287, 98658208307562036712060480280372178316213443006800592661168306051973821052948658135126014423837304495203/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 108053, 11590377/1000000, 115903773/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨110844, 48, 64619951/5000000, 14519849/1250000, 116158789/10000000, 0, 524288/524287, 937510331792694478389951711446906870423439473728602063305644581356426051040347115789629802230108717389219/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 110844, 116158789/10000000, 14519849/1250000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (24500242166666666666666708767/32083029333333333333333388800) (2449/3200) 1669879646373000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (437/2) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 219 (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (439/2) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job53 (priorityStep (24500242166666666666666708767/32083029333333333333333388800) (2449/3200) 1669879646373000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon218J53K0End5PureD2

namespace ClosedCusp.SimplifiedKeptCoupon218J53K12End17PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨83017, 43, 126257819/10000000, 14158501/1250000, 22653601/2000000, 0, 524288/524287, 334269019348233376415939998332752946526466380003899335991339928165428963771993035723075846325023086323239/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 83017, 22653601/2000000, 14158501/1250000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨85121, 43, 126508171/10000000, 28379573/2500000, 113518289/10000000, 0, 524288/524287, 794881540429464365609847776316545957012467716083819072783605359606981293369440200275559584643161537321219/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 85121, 113518289/10000000, 28379573/2500000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨87277, 44, 126758369/10000000, 14221053/1250000, 113768421/10000000, 0, 524288/524287, 1512163261908004851459221223675548060497769763555221819508318978649804860472529913484173369183504634090051/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 87277, 113768421/10000000, 14221053/1250000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨89489, 44, 63504361/5000000, 114018711/10000000, 28504677/2500000, 0, 524288/524287, 143835126013167705407300488249349293014017367085322469738708859733604566789200142340523392773008531595441/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 89489, 28504677/2500000, 114018711/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (491/640) (2461/3200) 1667342896212000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (437/2) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 219 (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (439/2) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job53 (priorityStep (491/640) (2461/3200) 1667342896212000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon218J53K12End17PureD2

namespace ClosedCusp.SimplifiedKeptCoupon218J53K18End23PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨74647, 42, 125194777/10000000, 56102629/5000000, 22441051/2000000, 0, 524288/524287, 206716633545582025212189390447240208665570907054069975600730419991508078662984915358423882025414137527581/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 74647, 22441051/2000000, 56102629/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨76520, 42, 15680333/1250000, 28113269/2500000, 112453073/10000000, 0, 524288/524287, 61475693900564600062036766472760590723379850813822344330568605225896686392535251882392574876859986395317/312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 76520, 112453073/10000000, 28113269/2500000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨78440, 42, 125690551/10000000, 56350447/5000000, 112700891/10000000, 0, 524288/524287, 117006888147800884670342197976241420072334833576281934346499896192409437485291950777325490248533677299473/625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 78440, 112700891/10000000, 56350447/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨80407, 43, 31484573/2500000, 112948567/10000000, 28237141/2500000, 0, 524288/524287, 1781596726169690460276580250437161380107288262452685392885840085956560456857233460639726382608587295851743/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 80407, 28237141/2500000, 112948567/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2461/3200) (2467/3200) 1664443384869000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (437/2) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 219 (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (439/2) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job53 (priorityStep (2461/3200) (2467/3200) 1664443384869000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon218J53K18End23PureD2

namespace ClosedCusp.SimplifiedKeptCoupon218J53K24End29PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨67121, 40, 6206587/500000, 27785631/2500000, 111142521/10000000, 0, 524288/524287, 2556729108054225364136487281301352720359741555002734771576667937289101427014337854415377931493885134387053/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 67121, 111142521/10000000, 27785631/2500000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨68788, 40, 62188567/5000000, 111387847/10000000, 27846961/2500000, 0, 524288/524287, 486860369287021995514336124579117060379603124856212646421062007468591008423342870544265799543138779180913/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 68788, 27846961/2500000, 111387847/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨70497, 41, 124622613/10000000, 13954157/1250000, 111633253/10000000, 0, 524288/524287, 2317736932274056838132205698404471800983184322013857815098120460902109491646967550413292679627908682775773/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 70497, 111633253/10000000, 13954157/1250000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨72248, 41, 31217007/2500000, 111878601/10000000, 55939299/5000000, 0, 524288/524287, 441350730197571030072288809675806222698588793387270572433600232546068341908546062812638586866146552251221/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 72248, 55939299/5000000, 111878601/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2467/3200) (2473/3200) 1661495837943000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (437/2) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 219 (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (439/2) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job53 (priorityStep (2467/3200) (2473/3200) 1661495837943000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon218J53K24End29PureD2

namespace ClosedCusp.SimplifiedKeptCoupon218J53K30End35PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨60354, 39, 15383591/1250000, 110079827/10000000, 6879989/625000, 0, 524288/524287, 3162234030156236515385396084675219181394226434489161891632958768080378834832651725971887897488485649711843/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 60354, 6879989/625000, 110079827/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨61838, 39, 123311709/10000000, 22064547/2000000, 27580683/2500000, 0, 524288/524287, 376535087460126339638990546590010249378107785321158072791032246987470102156911837855233678353697629826521/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 61838, 27580683/2500000, 22064547/2000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨63358, 39, 30888653/2500000, 55282783/5000000, 110565563/10000000, 0, 524288/524287, 717359541319464630011474183799653749164057396097618436259499562645682537562502521891252795305993138690821/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 63358, 110565563/10000000, 55282783/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨64916, 40, 61898807/5000000, 6925531/625000, 110808493/10000000, 0, 524288/524287, 2733369232563578337314876333122277803592088840801571726792957804735274632907291696831767401101169162598069/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 64916, 110808493/10000000, 6925531/625000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2473/3200) (2479/3200) 1658499410791000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (437/2) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 219 (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (439/2) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job53 (priorityStep (2473/3200) (2479/3200) 1658499410791000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon218J53K30End35PureD2

namespace ClosedCusp.SimplifiedKeptCoupon218J53K36End41PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨54269, 37, 30497131/2500000, 54508543/5000000, 109017083/10000000, 0, 524288/524287, 488892430467947787452184422779442245121723804961664960777829339297744422006506832032852831399132302341343/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 54269, 109017083/10000000, 54508543/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨55589, 38, 61114517/5000000, 1707147/156250, 21851481/2000000, 0, 524288/524287, 11648405253952500411809335012841356930918206816094899206050822840747888371023601855891834630742950345621/31250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 55589, 21851481/2000000, 1707147/156250, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨56942, 38, 122469699/10000000, 54748943/5000000, 109497883/10000000, 0, 524288/524287, 888115824287558631916038266944520431889643983828437560848790281729677731666599322155295032908359675258549/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 56942, 109497883/10000000, 54748943/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨58328, 38, 981683/80000, 109738377/10000000, 54869187/5000000, 0, 524288/524287, 3385655375796329053354004333396789290250616177683443809450445313261247375545420493191414193721485530943151/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 58328, 54869187/5000000, 109738377/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2479/3200) (497/640) 1655684265532000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (437/2) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 219 (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (439/2) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job53 (priorityStep (2479/3200) (497/640) 1655684265532000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon218J53K36End41PureD2

namespace ClosedCusp.SimplifiedKeptCoupon218J53K42End47PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨48797, 36, 120924829/10000000, 107954243/10000000, 337357/31250, 0, 524288/524287, 1209351648433413673946095054566233980719753209755809741936511050944501187461871502623223250688315107348909/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 48797, 337357/31250, 107954243/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨49972, 36, 121162963/10000000, 108192183/10000000, 5409609/500000, 0, 524288/524287, 4612511485203549343207147545804248636270143461092402663691124668859445451718262391324650446692839768766381/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 49972, 5409609/500000, 108192183/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨51176, 37, 121401233/10000000, 108430261/10000000, 54215129/5000000, 0, 524288/524287, 4398071939765098632640710535739877134416345117718055846942057042933309768115701119084535275134943185474943/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 51176, 54215129/5000000, 108430261/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨52409, 37, 243279/20000, 54334169/5000000, 21733667/2000000, 0, 524288/524287, 167744074779213545716028504162457318724954957304749807755716057214456267923544108203419338269839136428077/400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 52409, 21733667/2000000, 54334169/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (497/640) (2491/3200) 1652595619868000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (437/2) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 219 (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (439/2) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job53 (priorityStep (497/640) (2491/3200) 1652595619868000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon218J53K42End47PureD2

namespace ClosedCusp.SimplifiedKeptCoupon218J53K48End53PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨43877, 35, 119861157/10000000, 106891457/10000000, 53445727/5000000, 0, 524288/524287, 1495759924293305793816282156563617151505249144055953962557143118968081343867394657532013340423713409252869/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 43877, 53445727/5000000, 106891457/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨44923, 35, 120096953/10000000, 107127053/10000000, 2142541/200000, 0, 524288/524287, 2853832474449056974890548471580091468603677887363817476957707087760635115149717571830032702465930142032447/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 44923, 2142541/200000, 107127053/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨45994, 35, 120332761/10000000, 13420333/1250000, 107362661/10000000, 0, 524288/524287, 1088992913895316792900900779439037913890107435134674654061192472998326690409808339074202837399464612643929/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 45994, 107362661/10000000, 13420333/1250000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨47091, 36, 120568667/10000000, 107598373/10000000, 10759837/1000000, 0, 524288/524287, 5194355209756821756654811867429213365423596294519699899984632734998898462753224860362151107629647793952641/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 47091, 10759837/1000000, 107598373/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2491/3200) (2497/3200) 1649455492134000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (437/2) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 219 (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (439/2) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job53 (priorityStep (2491/3200) (2497/3200) 1649455492134000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon218J53K48End53PureD2

namespace ClosedCusp.SimplifiedKeptCoupon218J53K54End59PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨39453, 34, 118797433/10000000, 21165731/2000000, 26457163/2500000, 0, 524288/524287, 3699995371933544563431915212062740499328534714689206685627319716077262440945624727596751835555785925390233/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 39453, 26457163/2500000, 21165731/2000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨40384, 34, 952247/80000, 106061891/10000000, 1657217/156250, 0, 524288/524287, 7062841853811121120789657535905700608902513639339379013067564207836266272725728704474031098628265400463471/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 40384, 1657217/156250, 106061891/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨41337, 34, 119264321/10000000, 53147567/5000000, 106295131/10000000, 0, 524288/524287, 6741053709193946830988933105072910771421131968479315580712051647132630480935542756303510724896405895485177/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 41337, 106295131/10000000, 53147567/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨42312, 34, 119497651/10000000, 53264131/5000000, 106528259/10000000, 0, 524288/524287, 321696323171366186740780968211251957414295711109280133390194617192181646360045412964533199844282570736993/500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 42312, 106528259/10000000, 53264131/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2497/3200) (2503/3200) 1646263079907000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (437/2) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 219 (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (439/2) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job53 (priorityStep (2497/3200) (2503/3200) 1646263079907000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon218J53K54End59PureD2

namespace ClosedCusp.SimplifiedKeptCoupon218J53K60End65PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨35475, 32, 23546731/2000000, 104765837/10000000, 52382917/5000000, 0, 524288/524287, 286016106470045723477434893851081949104848692554222943391028353796618677908697078001441262945848930661753/312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 35475, 52382917/5000000, 104765837/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨36303, 33, 29491147/2500000, 52498279/5000000, 20999311/2000000, 0, 524288/524287, 546236239979104485278681882378859238417519998040520734286549754590963307131799991574915468378456019525321/625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 36303, 20999311/2000000, 52498279/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨37151, 33, 118195701/10000000, 105227461/10000000, 52613729/5000000, 0, 524288/524287, 8345656712804971867514080151087338399465996883654057332484485722218933622087474807614060696428545473388427/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 37151, 52613729/5000000, 105227461/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨38018, 33, 592133/50000, 13182269/1250000, 105458149/10000000, 0, 524288/524287, 62260208535837827196951970957412212131514705451615604562776273706350907992344756509516385919854137784563/78125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 38018, 105458149/10000000, 13182269/1250000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2503/3200) (2509/3200) 1643017388497000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (437/2) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 219 (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (439/2) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job53 (priorityStep (2503/3200) (2509/3200) 1643017388497000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon218J53K60End65PureD2

namespace ClosedCusp.SimplifiedKeptCoupon218J53K66End71PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨31899, 31, 2916753/250000, 103703301/10000000, 51851649/5000000, 0, 524288/524287, 566004344975410983377118803601617589860859194150461540015802506195233817635873716463205952667746397406847/500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 31899, 51851649/5000000, 103703301/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨32635, 31, 23379689/2000000, 6495713/625000, 20786281/2000000, 0, 524288/524287, 10814874979058218602284595846219183911348991534024996506906350898190491406734684428450873757994459097681523/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 32635, 20786281/2000000, 6495713/625000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨33389, 32, 3660221/312500, 104159819/10000000, 13019977/1250000, 0, 524288/524287, 2066442101566211215289078313607106867655023622844484744071648980342447436525632559422509404776329059553841/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 33389, 13019977/1250000, 104159819/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨34160, 32, 14669447/1250000, 26097027/2500000, 20877621/2000000, 0, 524288/524287, 4935543600127224267192187435522719284251370018159013095552814989333843188738966548342115907432289710361/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 34160, 20877621/2000000, 26097027/2500000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2509/3200) (503/640) 1639717515461000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (437/2) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 219 (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (439/2) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job53 (priorityStep (2509/3200) (503/640) 1639717515461000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon218J53K66End71PureD2

namespace ClosedCusp.SimplifiedKeptCoupon218J53K6End11PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨92326, 45, 63655501/5000000, 28582703/2500000, 114330809/10000000, 0, 524288/524287, 54052630105061435303500609539545584991592886455216963107117392423119270432093282273634779381644047440107/400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 92326, 114330809/10000000, 28582703/2500000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨94688, 45, 127563747/10000000, 114583427/10000000, 895183/78125, 0, 524288/524287, 642364306145016116183331041846293752423826177213073007757756869337336710182751983978922625681543751972279/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 94688, 895183/78125, 114583427/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨97111, 45, 127816551/10000000, 114836101/10000000, 57418049/5000000, 0, 524288/524287, 1221422605359673848043390043676611195512293139533501248156812566606654776177100904971536002193980958895117/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 97111, 57418049/5000000, 114836101/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨99596, 46, 16008669/1250000, 57544387/5000000, 115088771/10000000, 0, 524288/524287, 1161236051421276903570837696261829475117424607665433112090935627476283042708715800913691349171130536392387/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 99596, 115088771/10000000, 57544387/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2449/3200) (491/640) 1670324471187000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (437/2) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 219 (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (439/2) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job53 (priorityStep (2449/3200) (491/640) 1670324471187000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon218J53K6End11PureD2

namespace ClosedCusp.SimplifiedKeptCoupon218J53K72End77PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨28682, 30, 115606029/10000000, 25660063/2500000, 102640249/10000000, 0, 524288/524287, 14000999912420698375101934138256898808908302832374866307803085380134786783613707757630970311104707078736563/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 28682, 102640249/10000000, 25660063/2500000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨29338, 30, 115832393/10000000, 10286639/1000000, 102866387/10000000, 0, 524288/524287, 13382662144625915510908220542554231657255293043867625559604630697415782620674962971137540028976631146635401/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 29338, 102866387/10000000, 10286639/1000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨30008, 31, 116058419/10000000, 51546097/5000000, 103092191/10000000, 0, 524288/524287, 12791632540353243121152626712011634007695913128663888697455983473509141711711982732354519934258125995619561/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 30008, 103092191/10000000, 51546097/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨30693, 31, 58142173/5000000, 1033179/100000, 103317897/10000000, 0, 524288/524287, 3056676266633752572837135931196871578939182009118967437428269414460798298408174539716316904775336819393147/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 30693, 103317897/10000000, 1033179/100000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (503/640) (2521/3200) 1636362729281000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (437/2) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 219 (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (439/2) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job53 (priorityStep (503/640) (2521/3200) 1636362729281000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon218J53K72End77PureD2

namespace ClosedCusp.SimplifiedKeptCoupon218J53K78End83PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨25791, 29, 57271251/5000000, 10157781/1000000, 101577807/10000000, 0, 524288/524287, 8658414033735049078828961396995178385397603734033757048684869489092261552227729428829065381676606340907161/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 25791, 101577807/10000000, 10157781/1000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨26373, 29, 57382943/5000000, 50900481/5000000, 101800959/10000000, 0, 524288/524287, 16560121723459776248725091370962775168021198782197265941207458485518864836316266174054708707765069968883583/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 26373, 101800959/10000000, 50900481/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨26969, 29, 114989589/10000000, 20404887/2000000, 6376527/625000, 0, 524288/524287, 15836481740611815150621828297561516268332904302760221002845267172772819080832336532158568228534708965877097/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 26969, 6376527/625000, 20404887/2000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨27578, 30, 360041/31250, 51123869/5000000, 20449547/2000000, 0, 524288/524287, 1514446319349487108702759279702912810105170923760631645051979313419427962901069144977309935404382757582199/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 27578, 20449547/2000000, 51123869/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2521/3200) (2527/3200) 1632952073898000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (437/2) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 219 (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (439/2) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job53 (priorityStep (2521/3200) (2527/3200) 1632952073898000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon218J53K78End83PureD2

namespace ClosedCusp.SimplifiedKeptCoupon218J53K84End87PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨24399, 29, 113987083/10000000, 789242/78125, 101022973/10000000, 0, 524288/524287, 48372553910345024500144527196289521488060141893976947888847778939576485375950683702599036524328008435961/25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 24399, 101022973/10000000, 789242/78125, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨24947, 29, 114209433/10000000, 10124509/1000000, 101245087/10000000, 0, 524288/524287, 18508222736293272675646790611476047716393132463034967696719503453080801482793727867717505754247519514626433/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 24947, 101245087/10000000, 10124509/1000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨25507, 29, 5721583/500000, 25366771/2500000, 101467081/10000000, 0, 524288/524287, 17703960260768042816055368084035472084021639938787139491172485413951128332847220862768205654036108626249971/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 25507, 101467081/10000000, 25366771/2500000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨26080, 29, 2293081/200000, 50844621/5000000, 101689239/10000000, 0, 524288/524287, 4233661618684763422001668602564879818945545888340704856514215623325744622352991667124082180897006026152661/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 26080, 101689239/10000000, 50844621/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2527/3200) (38050457833333333333333398713/48124544000000000000000083200) 1622008918945000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (437/2) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 219 (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (439/2) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job53 (priorityStep (2527/3200) (38050457833333333333333398713/48124544000000000000000083200) 1622008918945000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon218J53K84End87PureD2

namespace ClosedCusp.SimplifiedKeptCoupon218J54K0End5PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨20572, 27, 112644911/10000000, 775913/78125, 99316861/10000000, 0, 524288/524287, 11909740191583944228675655337240520853499342733153474185582257918397870771837480979780875528608143939363591/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 20572, 99316861/10000000, 775913/78125, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨20572, 27, 112644911/10000000, 775913/78125, 99316861/10000000, 0, 524288/524287, 21815129642676151246273928759045284404790483061336620787789342439056903765042562089176635088717657557209243/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 20572, 99316861/10000000, 775913/78125, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨20572, 27, 112644911/10000000, 775913/78125, 99316861/10000000, 0, 524288/524287, 10438559237087133225291016092186891917084063854452559026631232301411053520000220326335051459519084934361571/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 20572, 99316861/10000000, 775913/78125, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2)))
private def physicalStep : AbelStep := (priorityStep (38050457833333333333333398713/48124544000000000000000083200) (317/400) 1626611599176000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row 219 (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (439/2) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job54 (priorityStep (38050457833333333333333398713/48124544000000000000000083200) (317/400) 1626611599176000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2)) (by decide +kernel) leafCheck0 (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.leaf base1 q1 s1) (.leaf base2 q2 s2) (by decide +kernel) leafCheck1 leafCheck2)))
end ClosedCusp.SimplifiedKeptCoupon218J54K0End5PureD2

namespace ClosedCusp.SimplifiedKeptCoupon218J54K12End17PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨18702, 26, 2233903/200000, 98363859/10000000, 6147741/625000, 0, 524288/524287, 1821884629126466731386279540173756191536201107026972975316085672293959651929886391069512789126992612823839/500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 18702, 6147741/625000, 98363859/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨18702, 26, 2233903/200000, 98363859/10000000, 6147741/625000, 0, 524288/524287, 4363119170686532057222810266626030367129317721379802702886710506380644645644051172314241976788650010777159/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 18702, 6147741/625000, 98363859/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨18702, 26, 2233903/200000, 98363859/10000000, 6147741/625000, 0, 524288/524287, 33436688305322341403543458886710309622830458132622758465120236487023154973222424316922135730193808331009177/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 18702, 6147741/625000, 98363859/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨18702, 26, 2233903/200000, 98363859/10000000, 6147741/625000, 0, 524288/524287, 32030185318412981381169867701072678855141054216523643696923225674083090923346226733490371756619715468085371/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 18702, 6147741/625000, 98363859/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (1271/1600) (637/800) 1615187602723000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (437/2) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 219 (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (439/2) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job54 (priorityStep (1271/1600) (637/800) 1615187602723000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon218J54K12End17PureD2

namespace ClosedCusp.SimplifiedKeptCoupon218J54K18End23PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨15456, 24, 27445609/2500000, 96457527/10000000, 24114381/2500000, 0, 524288/524287, 9013431348817099765020644313062072859308106314054465560735263601800467821516355197008811460778097319085871/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 15456, 24114381/2500000, 96457527/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨17002, 25, 110737871/10000000, 6088179/625000, 97410861/10000000, 0, 524288/524287, 43192473234210632199788542645430491821877631864056350416633612002119218776802981024656029812948612875867041/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 17002, 97410861/10000000, 6088179/625000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨17002, 25, 110737871/10000000, 6088179/625000, 97410861/10000000, 0, 524288/524287, 41395771973851828278659703408688199970300359008060814025621874069270459259784200277589773397554766416214029/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 17002, 97410861/10000000, 6088179/625000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨17002, 25, 110737871/10000000, 6088179/625000, 97410861/10000000, 0, 524288/524287, 1983690454606649420542745314120776059112720292044587476880265054405541974122310344649489462544398372879679/500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 17002, 97410861/10000000, 6088179/625000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (637/800) (1277/1600) 1611424189346000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (437/2) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 219 (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (439/2) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job54 (priorityStep (637/800) (1277/1600) 1611424189346000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon218J54K18End23PureD2

namespace ClosedCusp.SimplifiedKeptCoupon218J54K24End29PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨14051, 24, 54410817/5000000, 9550449/1000000, 95504487/10000000, 0, 524288/524287, 27870159621053947185839308748797277290683987782436394927127861919949038070031575053096247757212293949369587/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 14051, 95504487/10000000, 9550449/1000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨15456, 24, 27445609/2500000, 96457527/10000000, 24114381/2500000, 0, 524288/524287, 5344770768072025338788109355360034465419572833663833324533670183492536194444782537477984250393722623553677/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 15456, 24114381/2500000, 96457527/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨15456, 24, 27445609/2500000, 96457527/10000000, 24114381/2500000, 0, 524288/524287, 51249391735914544913034470818071703901899760549702936207397601122290713646224748561993908412185126822626883/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 15456, 24114381/2500000, 96457527/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨15456, 24, 27445609/2500000, 96457527/10000000, 24114381/2500000, 0, 524288/524287, 49141493008289701189289838022389488899971229389569033965228923105735182696574980159980335408576412919440747/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 15456, 24114381/2500000, 96457527/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (1277/1600) (4/5) 1607649610639000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (437/2) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 219 (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (439/2) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job54 (priorityStep (1277/1600) (4/5) 1607649610639000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon218J54K24End29PureD2

namespace ClosedCusp.SimplifiedKeptCoupon218J54K30End35PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨12774, 23, 53934029/5000000, 94551673/10000000, 9455167/1000000, 0, 524288/524287, 68941184971023438046324551236484414035523422672664501526170228734167895871410177212767302892684037107085073/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 12774, 9455167/1000000, 94551673/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨12774, 23, 53934029/5000000, 94551673/10000000, 9455167/1000000, 0, 524288/524287, 13227570650254434251564123688231946909520871743194736284651716981932860301759896210977545577563456060228417/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 12774, 9455167/1000000, 94551673/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨14051, 24, 54410817/5000000, 9550449/1000000, 95504487/10000000, 0, 524288/524287, 63448512446157296569569026629586630239610117800790750546619882739744622117005955583841247882800320630723301/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 14051, 95504487/10000000, 9550449/1000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨14051, 24, 54410817/5000000, 9550449/1000000, 95504487/10000000, 0, 524288/524287, 15217131845569625558930621411240699537609743516483058418414987433647570516069207205919075235122916589621773/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 14051, 95504487/10000000, 9550449/1000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (4/5) (1283/1600) 1603988278173000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (437/2) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 219 (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (439/2) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job54 (priorityStep (4/5) (1283/1600) 1603988278173000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon218J54K30End35PureD2

namespace ClosedCusp.SimplifiedKeptCoupon218J54K36End41PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨11613, 22, 53462059/5000000, 46799403/5000000, 93598803/10000000, 0, 524288/524287, 85268384713850447332042714494695721504347660198853561555272998167597355145061746653621410523043047610136631/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 11613, 93598803/10000000, 46799403/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨11613, 22, 53462059/5000000, 46799403/5000000, 93598803/10000000, 0, 524288/524287, 8184103346053726968146974092946126276129277723353889791108377997380423219138523637004386308323641319947211/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 11613, 93598803/10000000, 46799403/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨11613, 22, 53462059/5000000, 46799403/5000000, 93598803/10000000, 0, 524288/524287, 19637861032451364419029881077757540511897531144678723984066186150464430418753814642094747348718977395978481/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 11613, 93598803/10000000, 46799403/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨12774, 23, 53934029/5000000, 94551673/10000000, 9455167/1000000, 0, 524288/524287, 1178032490620437461974287242388610300192158138134183712346330817149804054830371277518903657320780916051791/156250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 12774, 9455167/1000000, 94551673/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (1283/1600) (643/800) 1600257207468000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (437/2) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 219 (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (439/2) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job54 (priorityStep (1283/1600) (643/800) 1600257207468000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon218J54K36End41PureD2

namespace ClosedCusp.SimplifiedKeptCoupon218J54K42End47PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨9597, 21, 105020169/10000000, 4584603/500000, 91692057/10000000, 0, 524288/524287, 105462321756800201780891956979690017581930174112906339139704904590370072926265503114552081395743611662815891/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 9597, 91692057/10000000, 4584603/500000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨10557, 21, 105972897/10000000, 46322723/5000000, 92645443/10000000, 0, 524288/524287, 5063631814931862546894636234301615551261101782129513595273158653355784028550178361105461297399564251461911/500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 10557, 92645443/10000000, 46322723/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨10557, 21, 105972897/10000000, 46322723/5000000, 92645443/10000000, 0, 524288/524287, 97249393831164579005281855742936355105179163487511933506194282930123840656427796422861116586673765735121081/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 10557, 92645443/10000000, 46322723/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨11613, 22, 53462059/5000000, 46799403/5000000, 93598803/10000000, 0, 524288/524287, 1167324776240693795768722654779523964025569126387840410917907044312332535745236323311940390640589321373357/125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 11613, 93598803/10000000, 46799403/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (643/800) (1289/1600) 1596346165914000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (437/2) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 219 (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (439/2) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job54 (priorityStep (643/800) (1289/1600) 1596346165914000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon218J54K42End47PureD2

namespace ClosedCusp.SimplifiedKeptCoupon218J54K48End53PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨9597, 21, 105020169/10000000, 4584603/500000, 91692057/10000000, 0, 524288/524287, 65219373790531204787879911459641261287750232419507307757150357570104856472970246783732586075510096613386779/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 9597, 91692057/10000000, 4584603/500000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨9597, 21, 105020169/10000000, 4584603/500000, 91692057/10000000, 0, 524288/524287, 31329476270059112606820091952794424515928997850864010262297847629604571824345132847844657683063318602753333/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 9597, 91692057/10000000, 4584603/500000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨9597, 21, 105020169/10000000, 4584603/500000, 91692057/10000000, 0, 524288/524287, 120398099682300253111083449327494269285800691492025758997037152587709930799734539805716807918485787244031163/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 9597, 91692057/10000000, 4584603/500000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨9597, 21, 105020169/10000000, 4584603/500000, 91692057/10000000, 0, 524288/524287, 23134287790444698021932078787747313072239085478293151170405899993115681514429012755464884375768438138220567/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 9597, 91692057/10000000, 4584603/500000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (1289/1600) (323/400) 1588338396082000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (437/2) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 219 (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (439/2) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job54 (priorityStep (1289/1600) (323/400) 1588338396082000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon218J54K48End53PureD2

namespace ClosedCusp.SimplifiedKeptCoupon218J54K54End59PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨8725, 20, 20813423/2000000, 90739479/10000000, 22684869/2500000, 0, 524288/524287, 161330289216954808481869043122186001927002363743495482995074087479164907744851162453137727939157363422381541/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 8725, 22684869/2500000, 90739479/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨8725, 20, 20813423/2000000, 90739479/10000000, 22684869/2500000, 0, 524288/524287, 77536133686639717199287164764337884252832178771619433954050518540233110402993461983190817446553640708119247/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 8725, 22684869/2500000, 90739479/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨8725, 20, 20813423/2000000, 90739479/10000000, 22684869/2500000, 0, 524288/524287, 149056994969811489613408308237189637701632873088358440566975569420173449284592763783492203960709726751050229/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 8725, 22684869/2500000, 90739479/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨9597, 21, 105020169/10000000, 4584603/500000, 91692057/10000000, 0, 524288/524287, 17909381965723097554712767287113001728792287236942907357732818962818778263696186565899929168836097020414349/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 9597, 91692057/10000000, 4584603/500000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (323/400) (259/320) 1583134837855000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (437/2) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 219 (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (439/2) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job54 (priorityStep (323/400) (259/320) 1583134837855000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon218J54K54End59PureD2

namespace ClosedCusp.SimplifiedKeptCoupon218J54K60End65PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨7932, 19, 103125251/10000000, 44893303/5000000, 89786603/10000000, 0, 524288/524287, 49884452859092500149950210260557926348706919928574624363548028028413771293987753852596997038131079919918133/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7932, 89786603/10000000, 44893303/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨7932, 19, 103125251/10000000, 44893303/5000000, 89786603/10000000, 0, 524288/524287, 191891239267790207059617671374648676101278248806929495417501078651766785462694521066113316453853690226046253/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7932, 89786603/10000000, 44893303/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨7932, 19, 103125251/10000000, 44893303/5000000, 89786603/10000000, 0, 524288/524287, 184537694598652266562001222541083598243521578550649641937815742730234193633198422879135341975558867726685351/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7932, 89786603/10000000, 44893303/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨7932, 19, 103125251/10000000, 44893303/5000000, 89786603/10000000, 0, 524288/524287, 177465948199239107970308483648818977067536696145297854223477549486939268531529430631236245496519296278622579/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7932, 89786603/10000000, 44893303/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (259/320) (649/800) 1578699731102000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (437/2) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 219 (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (439/2) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job54 (priorityStep (259/320) (649/800) 1578699731102000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon218J54K60End65PureD2

namespace ClosedCusp.SimplifiedKeptCoupon218J54K66End69PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨7210, 19, 102151159/10000000, 22208061/2500000, 88832241/10000000, 0, 524288/524287, 44842625819544878185041704456928692740430576039169474749404415086156112031769939629643740406729272965857607/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7210, 88832241/10000000, 22208061/2500000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨7210, 19, 102151159/10000000, 22208061/2500000, 88832241/10000000, 0, 524288/524287, 215678631908879689044127599331088152451269600112018555878424140129123323681091825793924515044138929042635279/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7210, 88832241/10000000, 22208061/2500000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨7932, 19, 103125251/10000000, 44893303/5000000, 89786603/10000000, 0, 524288/524287, 103734496836291946125255285436250383026263043236763128836034503804791371836750488617856816797312789831138841/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7932, 89786603/10000000, 44893303/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨7932, 19, 103125251/10000000, 44893303/5000000, 89786603/10000000, 0, 524288/524287, 39914369777437577926411109679706723568544866459885965571209058403066059762343169974071838496410804808369601/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7932, 89786603/10000000, 44893303/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (649/800) (13030177833333333333333355721/16041514666666666666666694400) 1566053092900000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (437/2) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 219 (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (439/2) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job54 (priorityStep (649/800) (13030177833333333333333355721/16041514666666666666666694400) 1566053092900000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon218J54K66End69PureD2

namespace ClosedCusp.SimplifiedKeptCoupon218J54K6End11PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨20572, 27, 112644911/10000000, 775913/78125, 99316861/10000000, 0, 524288/524287, 14730299586884397068132390035939589796858309663198536214424618481251087964919462731978536338892130356743483/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 20572, 99316861/10000000, 775913/78125, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨20572, 27, 112644911/10000000, 775913/78125, 99316861/10000000, 0, 524288/524287, 14103797238475686785355129527902688768040162378155828006026965303779458835318606580571459906091152999028673/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 20572, 99316861/10000000, 775913/78125, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨20572, 27, 112644911/10000000, 775913/78125, 99316861/10000000, 0, 524288/524287, 6751970500353749622474593653476770274895937477690236397742105492514085891207298303340984153781466395105667/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 20572, 99316861/10000000, 775913/78125, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨20572, 27, 112644911/10000000, 775913/78125, 99316861/10000000, 0, 524288/524287, 25859195146838211688431495206230704454246110997823767635879970974632320544399248667056481267386396614469429/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 20572, 99316861/10000000, 775913/78125, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (317/400) (1271/1600) 1619077151325000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (437/2) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 219 (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (439/2) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job54 (priorityStep (317/400) (1271/1600) 1619077151325000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon218J54K6End11PureD2

namespace ClosedCusp.SimplifiedKeptCoupon218J55K0End5PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 68616593158553923858799243696617231252870057757741410297994553764063547626169946342814316574571962330964089/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 132070757260501802434636659355269882256126099391271354737303853581384163695401215058901460594470511995587837/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨7210, 19, 102151159/10000000, 22208061/2500000, 88832241/10000000, 0, 524288/524287, 127102528123606929583493905677855412909919788776315077738946608978929090080205723585227589814039073201689469/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7210, 88832241/10000000, 22208061/2500000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨7210, 19, 102151159/10000000, 22208061/2500000, 88832241/10000000, 0, 524288/524287, 244642387013006965677211376981908544258943420042357103696931063527569861014223373937338651712742653664745451/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7210, 88832241/10000000, 22208061/2500000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (13030177833333333333333355721/16041514666666666666666694400) (521/640) 1570390152195000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (437/2) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 219 (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (439/2) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job55 (priorityStep (13030177833333333333333355721/16041514666666666666666694400) (521/640) 1570390152195000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon218J55K0End5PureD2

namespace ClosedCusp.SimplifiedKeptCoupon218J55K6End11PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 84866920486737307306956957286729045405042966531561756566450394713939687092901962798346520643420014395197319/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 163428456364468365898089917600071161773887959109574023030810420254392421740619195790712695661475905392176157/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 157357308339277518558771167019729217107338138259336909062763035737994474105853756792526685865213492973633063/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 303023390645766591225209268936321888230334428664886375826164068599376142464518281332100466807983431770717819/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (521/640) (2611/3200) 1566967037917000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (437/2) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 219 (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (439/2) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job55 (priorityStep (521/640) (2611/3200) 1566967037917000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon218J55K6End11PureD2

namespace ClosedCusp.SimplifiedKeptCoupon218J7K12End17MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨173/640, 871/3200, 1993691416121/1000000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨119212512189914064, 20319964670886, 9829921/250000, 393196843/10000000, 38303281/1250000, 391508871/10000000⟩, ⟨234086204, 2227, 96355999/5000000, 192712001/10000000, 15416821/2000000, 128848023/10000000⟩, 0, 1/20, 576904222321825012003899791409911687404985459311306768334471644893/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2227, 2613, 15416821/2000000, 4917659/625000, ⟨2501224931303612, 20319964670887, 22159723/625000, 354555571/10000000, 38303281/1250000, 362071967/10000000⟩⟩,
⟨2613, 3067, 78682541/10000000, 80284553/10000000, ⟨2308689702171191, 20319964670887, 88438641/2500000, 353754567/10000000, 38303281/1250000, 90355111/2500000⟩⟩,
⟨3067, 3899, 1605691/200000, 16536951/2000000, ⟨2262951699079373, 20319964670887, 353554463/10000000, 176777233/5000000, 38303281/1250000, 180628707/5000000⟩⟩,
⟨3899, 4956, 5167797/625000, 10635443/1250000, ⟨2007179686664683, 20319964670887, 88088767/2500000, 352355071/10000000, 38303281/1250000, 180138973/5000000⟩⟩,
⟨4956, 6002, 85083541/10000000, 43499241/5000000, ⟨1823912108129095, 20319964670887, 351397599/10000000, 175698801/5000000, 38303281/1250000, 71898647/2000000⟩⟩,
⟨6002, 7394, 86998479/10000000, 89084243/10000000, ⟨1643282305378020, 20319964670887, 350354719/10000000, 175177361/5000000, 38303281/1250000, 179317841/5000000⟩⟩,
⟨7394, 9400, 1113553/125000, 91484651/10000000, ⟨1457430907082289, 20319964670887, 69830903/2000000, 174577259/5000000, 38303281/1250000, 357645081/10000000⟩⟩,
⟨9400, 11949, 11435581/1250000, 9388403/1000000, ⟨1292665390910439, 20319964670887, 13918193/400000, 86988707/2500000, 38303281/1250000, 89162739/2500000⟩⟩,
⟨11949, 15191, 93884027/10000000, 48142293/5000000, ⟨1146459507182255, 20319964670887, 346754547/10000000, 6935091/200000, 38303281/1250000, 355652381/10000000⟩⟩,
⟨15191, 19311, 96284583/10000000, 98684303/10000000, ⟨1016832737323302, 20319964670887, 345554689/10000000, 86388673/2500000, 38303281/1250000, 354650179/10000000⟩⟩,
⟨19311, 24550, 986843/100000, 101084673/10000000, ⟨901833063788638, 20319964670887, 43044313/1250000, 344354507/10000000, 38303281/1250000, 70728743/2000000⟩⟩,
⟨24550, 31209, 10108467/1000000, 103484619/10000000, ⟨799856310188387, 20319964670887, 343154531/10000000, 171577267/5000000, 38303281/1250000, 352633427/10000000⟩⟩,
⟨31209, 39675, 12935577/1250000, 105884767/10000000, ⟨709403675484613, 20319964670887, 341954457/10000000, 17097723/500000, 38303281/1250000, 351619037/10000000⟩⟩,
⟨39675, 50436, 26471191/2500000, 54142303/5000000, ⟨629189670231560, 20319964670887, 340754537/10000000, 17037727/500000, 38303281/1250000, 350600749/10000000⟩⟩,
⟨50436, 59874, 108284603/10000000, 54999989/5000000, ⟨577474438792110, 20319964670887, 339896851/10000000, 169948427/5000000, 38303281/1250000, 69974083/2000000⟩⟩,
⟨59874, 75243, 4399999/400000, 112284783/10000000, ⟨515132381262283, 20319964670887, 338754449/10000000, 84688613/2500000, 38303281/1250000, 13955777/400000⟩⟩,
⟨75243, 89997, 5614239/500000, 57037659/5000000, ⟨471018413828240, 20319964670887, 168929591/5000000, 67571837/2000000, 38303281/1250000, 87031749/2500000⟩⟩,
⟨89997, 112249, 22815063/2000000, 465139/40000, ⟨421755409516258, 20319964670887, 67350893/2000000, 84188617/2500000, 38303281/1250000, 347176897/10000000⟩⟩,
⟨112249, 142697, 116284747/10000000, 118684789/10000000, ⟨374062765707596, 20319964670887, 167777223/5000000, 335554449/10000000, 38303281/1250000, 346140909/10000000⟩⟩,
⟨142697, 181403, 59342393/5000000, 24216953/2000000, ⟨331764313876992, 20319964670887, 167177229/5000000, 334354461/10000000, 38303281/1250000, 69020169/2000000⟩⟩,
⟨181403, 230609, 60542381/5000000, 123484791/10000000, ⟨294248173496484, 20319964670887, 66630889/2000000, 20822153/625000, 38303281/1250000, 86014161/2500000⟩⟩,
⟨230609, 293161, 30871197/2500000, 62942387/5000000, ⟨260974939003906, 20319964670887, 331954453/10000000, 41494307/1250000, 38303281/1250000, 34300833/1000000⟩⟩,
⟨293161, 372681, 125884771/10000000, 128284783/10000000, ⟨231463905065616, 20319964670887, 330754449/10000000, 82688613/2500000, 38303281/1250000, 170977931/5000000⟩⟩,
⟨372681, 473771, 6414239/500000, 26136959/2000000, ⟨205289938766440, 20319964670887, 329554443/10000000, 164777223/5000000, 38303281/1250000, 10653101/312500⟩⟩,
⟨473771, 602281, 16335599/1250000, 26616959/2000000, ⟨182075839302186, 20319964670887, 328354443/10000000, 164177223/5000000, 38303281/1250000, 67967687/2000000⟩⟩,
⟨602281, 765649, 16635599/1250000, 135484793/10000000, ⟨161486805003371, 20319964670887, 81788611/2500000, 327154447/10000000, 38303281/1250000, 338773451/10000000⟩⟩,
⟨765649, 973331, 13548479/1000000, 34471199/2500000, ⟨143225921181685, 20319964670887, 162977221/5000000, 65190889/2000000, 38303281/1250000, 337704261/10000000⟩⟩,
⟨973331, 1237346, 137884793/10000000, 28056959/2000000, ⟨127030007175542, 20319964670887, 324754443/10000000, 162377223/5000000, 38303281/1250000, 336630857/10000000⟩⟩,
⟨1237346, 1572976, 17535599/1250000, 142684801/10000000, ⟨112665475459415, 20319964670887, 8088861/250000, 323554443/10000000, 38303281/1250000, 167776609/5000000⟩⟩,
⟨1572976, 1999644, 71342399/5000000, 145084799/10000000, ⟨99925322778570, 20319964670887, 322354441/10000000, 80588611/2500000, 38303281/1250000, 66894267/2000000⟩⟩,
⟨1999644, 2542046, 36271199/2500000, 46089/3125, ⟨88625806314875, 20319964670887, 8028861/250000, 321154443/10000000, 38303281/1250000, 83346297/2500000⟩⟩,
⟨2542046, 3231574, 147484797/10000000, 46839/3125, ⟨78604036622603, 20319964670887, 7998861/250000, 319954443/10000000, 38303281/1250000, 66458953/2000000⟩⟩,
⟨3231574, 4108136, 149884797/10000000, 152284801/10000000, ⟨69715523957965, 20319964670887, 7968861/250000, 318754443/10000000, 38303281/1250000, 331200049/10000000⟩⟩,
⟨4108136, 5222464, 76142399/5000000, 48339/3125, ⟨61832125319169, 20319964670887, 7938861/250000, 317554443/10000000, 38303281/1250000, 13204041/400000⟩⟩,
⟨5222464, 6639053, 154684797/10000000, 49089/3125, ⟨54840175271490, 20319964670887, 7908861/250000, 316354443/10000000, 38303281/1250000, 328997679/10000000⟩⟩,
⟨6639053, 8439891, 157084797/10000000, 159484801/10000000, ⟨48638870718014, 20319964670887, 7878861/250000, 315154443/10000000, 38303281/1250000, 327889993/10000000⟩⟩,
⟨8439891, 10729204, 79742399/5000000, 161884801/10000000, ⟨43138808986477, 20319964670887, 7848861/250000, 313954443/10000000, 38303281/1250000, 326777953/10000000⟩⟩,
⟨10729204, 13639492, 80942399/5000000, 164284801/10000000, ⟨38260690560453, 20319964670887, 7818861/250000, 312754443/10000000, 38303281/1250000, 162830771/5000000⟩⟩,
⟨13639492, 17339193, 82142399/5000000, 166684801/10000000, ⟨33934188005037, 20319964670887, 7788861/250000, 311554443/10000000, 38303281/1250000, 64908149/2000000⟩⟩,
⟨17339193, 22042434, 83342399/5000000, 169084801/10000000, ⟨30096925096652, 20319964670887, 7758861/250000, 310354443/10000000, 38303281/1250000, 64683109/2000000⟩⟩,
⟨22042434, 28021426, 84542399/5000000, 171484801/10000000, ⟨26693577709325, 20319964670887, 7728861/250000, 309154443/10000000, 38303281/1250000, 322285927/10000000⟩⟩,
⟨28021426, 35622214, 85742399/5000000, 173884801/10000000, ⟨23675079597269, 20319964670887, 7698861/250000, 307954443/10000000, 38303281/1250000, 160575937/5000000⟩⟩,
⟨35622214, 45284709, 86942399/5000000, 176284801/10000000, ⟨20997912000655, 20319964670887, 7668861/250000, 306754443/10000000, 38303281/1250000, 320013369/10000000⟩⟩,
⟨45284709, 57568148, 88142399/5000000, 178684801/10000000, ⟨18623477255695, 18623477255695, 7638861/250000, 305554443/10000000, 7638861/250000, 7970761/250000⟩⟩,
⟨57568148, 73183460, 89342399/5000000, 181084801/10000000, ⟨16517542493984, 16517542493984, 7608861/250000, 304354443/10000000, 7608861/250000, 7940761/250000⟩⟩,
⟨73183460, 100782974, 90542399/5000000, 184284801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨100782974, 176437982, 92142399/5000000, 189884801/10000000, ⟨10637898959805, 10637898959805, 7498861/250000, 299954443/10000000, 7498861/250000, 7830761/250000⟩⟩,
⟨176437982, 425374280, 94942399/5000000, 198684801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨425374280, 1944907003, 99342399/5000000, 213884801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1944907003, 37532760429, 106942399/5000000, 243484801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨37532760429, 20319964670886, 121742399/5000000, 306426251/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨393196843/10000000,[]⟩,⟨192712001/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2227 bins0 (restrictWindow PackedActualS8Row218.row (218) (437/2)) (437/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨130389137176146112, 21799458587945, 98523249/2500000, 394092999/10000000, 307129061/10000000, 24523803/625000⟩, ⟨244664881, 2266, 96576999/5000000, 193154001/10000000, 77257713/10000000, 32287299/2500000⟩, 0, 1/20, 241120746214955449403003896913947381850571169751942815033485294717/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2266, 2881, 77257713/10000000, 79658929/10000000, ⟨2605375927087954, 21799458587946, 88740883/2500000, 70992707/2000000, 307129061/10000000, 90636877/2500000⟩⟩,
⟨2881, 3663, 39829463/5000000, 82060379/10000000, ⟨2553600849061419, 21799458587946, 354762807/10000000, 35476281/1000000, 307129061/10000000, 181192083/5000000⟩⟩,
⟨3663, 4657, 10257547/1250000, 84461269/10000000, ⟨2264740019495483, 21799458587946, 176781181/5000000, 70712473/2000000, 307129061/10000000, 361405019/10000000⟩⟩,
⟨4657, 6002, 42230633/5000000, 43499241/5000000, ⟨1994910783234035, 21799458587946, 88073439/2500000, 352293759/10000000, 307129061/10000000, 360366031/10000000⟩⟩,
⟨6002, 7526, 86998479/10000000, 89261191/10000000, ⟨1781514520207199, 21799458587946, 351162401/10000000, 87790601/2500000, 307129061/10000000, 4492947/125000⟩⟩,
⟨7526, 9567, 22315297/2500000, 91660751/10000000, ⟨1580096410244669, 21799458587946, 349962621/10000000, 2734083/78125, 307129061/10000000, 358445411/10000000⟩⟩,
⟨9567, 12163, 22915187/2500000, 4703077/500000, ⟨1401364527364373, 21799458587946, 348762227/10000000, 34876223/1000000, 307129061/10000000, 357450613/10000000⟩⟩,
⟨12163, 15462, 94061537/10000000, 3014419/312500, ⟨1242907014262586, 21799458587946, 86890573/2500000, 69512459/2000000, 307129061/10000000, 356452241/10000000⟩⟩,
⟨15462, 19656, 19292281/2000000, 98861381/10000000, ⟨1102361156276310, 21799458587946, 173181153/5000000, 346362309/10000000, 307129061/10000000, 17772493/500000⟩⟩,
⟨19656, 23067, 49430689/5000000, 20092317/2000000, ⟨1017597228778471, 21799458587946, 86390551/2500000, 345562207/10000000, 307129061/10000000, 354779303/10000000⟩⟩,
⟨23067, 29323, 50230791/5000000, 25715319/2500000, ⟨902541692792087, 21799458587946, 344362359/10000000, 172181181/5000000, 307129061/10000000, 442213/12500⟩⟩,
⟨29323, 37278, 102861273/10000000, 26315397/2500000, ⟨800470205190473, 21799458587946, 343162203/10000000, 171581103/5000000, 307129061/10000000, 352757233/10000000⟩⟩,
⟨37278, 47389, 21052317/2000000, 6728841/625000, ⟨709958071822367, 21799458587946, 341962269/10000000, 10686321/312500, 307129061/10000000, 351740239/10000000⟩⟩,
⟨47389, 59868, 107661453/10000000, 859367/78125, ⟨631646506378863, 21799458587946, 340793509/10000000, 42599189/1250000, 307129061/10000000, 350745793/10000000⟩⟩,
⟨59868, 70697, 109998973/10000000, 55830793/5000000, ⟨581260727157425, 21799458587946, 84990551/2500000, 339962207/10000000, 307129061/10000000, 17501807/500000⟩⟩,
⟨70697, 89873, 111661583/10000000, 11406153/1000000, ⟨515533455417147, 21799458587946, 42345279/1250000, 67752447/2000000, 307129061/10000000, 349008339/10000000⟩⟩,
⟨89873, 114251, 114061527/10000000, 29115383/2500000, ⟨457237107168923, 21799458587946, 337562231/10000000, 168781117/5000000, 307129061/10000000, 347976449/10000000⟩⟩,
⟨114251, 145242, 116461529/10000000, 118861567/10000000, ⟨405532218138425, 21799458587946, 336362213/10000000, 42045277/1250000, 307129061/10000000, 173470233/5000000⟩⟩,
⟨145242, 184639, 29715391/2500000, 6063079/500000, ⟨359674587109979, 21799458587946, 335162207/10000000, 33516221/1000000, 307129061/10000000, 864751/25000⟩⟩,
⟨184639, 234722, 121261577/10000000, 123661573/10000000, ⟨319002858664393, 21799458587946, 33396221/1000000, 333962213/10000000, 307129061/10000000, 68971247/2000000⟩⟩,
⟨234722, 298391, 12366157/1000000, 126061601/10000000, ⟨282929748451944, 21799458587946, 83190549/2500000, 332762199/10000000, 307129061/10000000, 171903967/5000000⟩⟩,
⟨298391, 379329, 63030799/5000000, 128461593/10000000, ⟨250936277010677, 21799458587946, 1657811/50000, 331562203/10000000, 307129061/10000000, 171377757/5000000⟩⟩,
⟨379329, 482222, 12846159/1000000, 163577/12500, ⟨222560435997733, 21799458587946, 330362197/10000000, 1651811/50000, 307129061/10000000, 341698939/10000000⟩⟩,
⟨482222, 613024, 130861597/10000000, 26652319/2000000, ⟨197393448641354, 21799458587946, 329162199/10000000, 164581101/5000000, 307129061/10000000, 85159551/2500000⟩⟩,
⟨613024, 779306, 16657699/1250000, 16957699/1250000, ⟨175072310534175, 21799458587946, 327962201/10000000, 81990551/2500000, 307129061/10000000, 84893323/2500000⟩⟩,
⟨779306, 990693, 135661589/10000000, 138061601/10000000, ⟨155275138828770, 21799458587946, 81690549/2500000, 326762199/10000000, 307129061/10000000, 16925209/500000⟩⟩,
⟨990693, 1259417, 69030799/5000000, 35115399/2500000, ⟨137716728631345, 21799458587946, 325562199/10000000, 162781101/5000000, 307129061/10000000, 337430869/10000000⟩⟩,
⟨1259417, 1601033, 140461593/10000000, 71430799/5000000, ⟨122143773134337, 21799458587946, 162181099/5000000, 324362201/10000000, 307129061/10000000, 336353331/10000000⟩⟩,
⟨1601033, 2035312, 28572319/2000000, 72630799/5000000, ⟨108331804376088, 21799458587946, 323162197/10000000, 1615811/50000, 307129061/10000000, 335271557/10000000⟩⟩,
⟨2035312, 2587389, 29052319/2000000, 184577/12500, ⟨96081684760904, 21799458587946, 321962197/10000000, 1609811/50000, 307129061/10000000, 83546383/2500000⟩⟩,
⟨2587389, 3289216, 147661597/10000000, 150061599/10000000, ⟨85216810686953, 21799458587946, 320762197/10000000, 1603811/50000, 307129061/10000000, 8327381/250000⟩⟩,
⟨3289216, 4181413, 37515399/2500000, 152461599/10000000, ⟨75580531358832, 21799458587946, 319562197/10000000, 1597811/50000, 307129061/10000000, 166000333/5000000⟩⟩,
⟨4181413, 5315618, 38115399/2500000, 193577/12500, ⟨67033916135978, 21799458587946, 318362197/10000000, 1591811/50000, 307129061/10000000, 165450897/5000000⟩⟩,
⟨5315618, 6757475, 154861597/10000000, 196577/12500, ⟨59453749584408, 21799458587946, 317162197/10000000, 1585811/50000, 307129061/10000000, 329798609/10000000⟩⟩,
⟨6757475, 8590435, 157261597/10000000, 159661601/10000000, ⟨52730743557273, 21799458587946, 78990549/2500000, 315962199/10000000, 307129061/10000000, 65738219/2000000⟩⟩,
⟨8590435, 10920583, 79830799/5000000, 162061601/10000000, ⟨46767974521018, 21799458587946, 78690549/2500000, 314762199/10000000, 307129061/10000000, 163789619/5000000⟩⟩,
⟨10920583, 13882783, 81030799/5000000, 164461601/10000000, ⟨41479470683139, 21799458587946, 78390549/2500000, 313562199/10000000, 307129061/10000000, 326463021/10000000⟩⟩,
⟨13882783, 17648476, 82230799/5000000, 166861601/10000000, ⟨36788990349858, 21799458587946, 78090549/2500000, 312362199/10000000, 307129061/10000000, 325342429/10000000⟩⟩,
⟨17648476, 22435610, 83430799/5000000, 169261601/10000000, ⟨32628907474352, 21799458587946, 77790549/2500000, 311162199/10000000, 307129061/10000000, 64843489/2000000⟩⟩,
⟨22435610, 28521250, 84630799/5000000, 171661601/10000000, ⟨28939244942572, 21799458587946, 77490549/2500000, 309962199/10000000, 307129061/10000000, 323088053/10000000⟩⟩,
⟨28521250, 36257615, 85830799/5000000, 174061601/10000000, ⟨25666807702065, 21799458587946, 77190549/2500000, 308762199/10000000, 307129061/10000000, 321954237/10000000⟩⟩,
⟨36257615, 46092462, 87030799/5000000, 176461601/10000000, ⟨22764416360810, 21799458587946, 76890549/2500000, 307562199/10000000, 307129061/10000000, 320815981/10000000⟩⟩,
⟨46092462, 58595004, 88230799/5000000, 178861601/10000000, ⟨20190225954538, 20190225954538, 76590549/2500000, 306362199/10000000, 76590549/2500000, 79909549/2500000⟩⟩,
⟨58595004, 74488849, 89430799/5000000, 181261601/10000000, ⟨17907124026796, 17907124026796, 76290549/2500000, 305162199/10000000, 76290549/2500000, 79609549/2500000⟩⟩,
⟨74488849, 102580662, 90630799/5000000, 184461601/10000000, ⟨15259444524475, 15259444524475, 75890549/2500000, 303562199/10000000, 75890549/2500000, 79209549/2500000⟩⟩,
⟨102580662, 179585145, 92230799/5000000, 190061601/10000000, ⟨11532840043955, 11532840043955, 75190549/2500000, 300762199/10000000, 75190549/2500000, 78509549/2500000⟩⟩,
⟨179585145, 432961773, 95030799/5000000, 198861601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨432961773, 2144473704, 99430799/5000000, 214861601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2144473704, 41383992979, 107430799/5000000, 244461601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨41383992979, 21799458587945, 122230799/5000000, 38391133/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨394092999/10000000,[]⟩,⟨193154001/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2266 bins1 (restrictWindow PackedActualS8Row218.row (437/2) (219)) (219) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨142613613128591040, 23386674259745, 12343411/312500, 78997831/2000000, 307831873/10000000, 49156603/1250000⟩, ⟨255721622, 2307, 96797999/5000000, 193596001/10000000, 77437031/10000000, 64730493/5000000⟩, 0, 1/20, 80622345277721471367523187165730576534662128333689893179712266693/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2307, 2933, 77437031/10000000, 19959453/2500000, ⟨2824265787728539, 23386674259746, 355770247/10000000, 1423081/40000, 307831873/10000000, 11354599/312500⟩⟩,
⟨2933, 3728, 79837809/10000000, 82236273/10000000, ⟨2768554600826022, 23386674259746, 44446377/1250000, 355571019/10000000, 307831873/10000000, 18159251/500000⟩⟩,
⟨3728, 4740, 8223627/1000000, 42318963/5000000, ⟨2455284793000728, 23386674259746, 35437019/1000000, 354370193/10000000, 307831873/10000000, 362205439/10000000⟩⟩,
⟨4740, 6002, 84637923/10000000, 43499241/5000000, ⟨2181941232434514, 23386674259746, 44148739/1250000, 70637983/2000000, 307831873/10000000, 18061941/500000⟩⟩,
⟨6002, 7071, 86998479/10000000, 88637573/10000000, ⟨2010252570931124, 23386674259746, 176185183/5000000, 352370369/10000000, 307831873/10000000, 36056541/1000000⟩⟩,
⟨7071, 8989, 8863757/1000000, 9103757/1000000, ⟨1782934360046973, 23386674259746, 5487037/156250, 351170371/10000000, 307831873/10000000, 359576091/10000000⟩⟩,
⟨8989, 11428, 91037567/10000000, 93438219/10000000, ⟨1581269626580262, 23386674259746, 349970043/10000000, 174985023/5000000, 307831873/10000000, 358582573/10000000⟩⟩,
⟨11428, 14528, 11679777/1250000, 95838333/10000000, ⟨1402452397606301, 23386674259746, 348769987/10000000, 34876999/1000000, 307831873/10000000, 357585337/10000000⟩⟩,
⟨14528, 18468, 9583833/1000000, 98237949/10000000, ⟨1243887523884065, 23386674259746, 173785089/5000000, 347570181/10000000, 307831873/10000000, 11143261/312500⟩⟩,
⟨18468, 23478, 49118973/5000000, 6289887/625000, ⟨1103215857447191, 23386674259746, 346370057/10000000, 17318503/500000, 307831873/10000000, 355579141/10000000⟩⟩,
⟨23478, 29847, 100638189/10000000, 51519199/5000000, ⟨978454651172687, 23386674259746, 172584977/5000000, 345169957/10000000, 307831873/10000000, 88642491/2500000⟩⟩,
⟨29847, 37942, 20607679/2000000, 105438141/10000000, ⟨867822558164266, 23386674259746, 171985041/5000000, 68794017/2000000, 307831873/10000000, 353556989/10000000⟩⟩,
⟨37942, 48234, 52719069/5000000, 26959549/2500000, ⟨769687450007131, 23386674259746, 68554011/2000000, 171385029/5000000, 307831873/10000000, 352539877/10000000⟩⟩,
⟨48234, 59868, 107838193/10000000, 859367/78125, ⟨690865761102843, 23386674259746, 68337933/2000000, 85422417/2500000, 307831873/10000000, 351620727/10000000⟩⟩,
⟨59868, 71958, 109998973/10000000, 5591919/500000, ⟨630160972662629, 23386674259746, 340769963/10000000, 170384983/5000000, 307831873/10000000, 35083571/1000000⟩⟩,
⟨71958, 89997, 111838377/10000000, 57037659/5000000, ⟨563478083065059, 23386674259746, 169825747/5000000, 339651497/10000000, 307831873/10000000, 349877833/10000000⟩⟩,
⟨89997, 116289, 22815063/2000000, 116638339/10000000, ⟨495703205000820, 23386674259746, 338369983/10000000, 169184993/5000000, 307831873/10000000, 348775993/10000000⟩⟩,
⟨116289, 147833, 911237/78125, 119038387/10000000, ⟨439648250935462, 23386674259746, 337169959/10000000, 168584981/5000000, 307831873/10000000, 43467501/1250000⟩⟩,
⟨147833, 187932, 7439899/625000, 30359589/2500000, ⟨389933615907465, 23386674259746, 13438799/400000, 167984989/5000000, 307831873/10000000, 173349987/5000000⟩⟩,
⟨187932, 238909, 121438353/10000000, 61919191/5000000, ⟨345839655248177, 23386674259746, 167384981/5000000, 66953993/2000000, 307831873/10000000, 345655817/10000000⟩⟩,
⟨238909, 303713, 123838379/10000000, 63119193/5000000, ⟨306732189014178, 23386674259746, 8339249/250000, 333569963/10000000, 307831873/10000000, 344607559/10000000⟩⟩,
⟨303713, 386095, 126238383/10000000, 128638389/10000000, ⟨272047009406426, 23386674259746, 166184979/5000000, 332369961/10000000, 307831873/10000000, 13742207/400000⟩⟩,
⟨386095, 490823, 64319193/5000000, 13103839/1000000, ⟨241284037813041, 23386674259746, 165584979/5000000, 331169961/10000000, 307831873/10000000, 171249327/5000000⟩⟩,
⟨490823, 623959, 131038387/10000000, 133438401/10000000, ⟨213999627872836, 23386674259746, 10311561/312500, 65993991/2000000, 307831873/10000000, 341437973/10000000⟩⟩,
⟨623959, 793207, 66719199/5000000, 135838397/10000000, ⟨189800685115492, 23386674259746, 65753991/2000000, 164384979/5000000, 307831873/10000000, 85093283/2500000⟩⟩,
⟨793207, 1008364, 67919197/5000000, 138238399/10000000, ⟨168338083558901, 23386674259746, 327569953/10000000, 81892489/2500000, 307831873/10000000, 339304103/10000000⟩⟩,
⟨1008364, 1281882, 34559599/2500000, 87899/6250, ⟨149302479493941, 23386674259746, 326369953/10000000, 81592489/2500000, 307831873/10000000, 338230879/10000000⟩⟩,
⟨1281882, 1629591, 140638397/10000000, 71519199/5000000, ⟨132419436702157, 23386674259746, 162584977/5000000, 325169957/10000000, 307831873/10000000, 84288361/2500000⟩⟩,
⟨1629591, 2071616, 28607679/2000000, 145438397/10000000, ⟨117445509565423, 23386674259746, 161984977/5000000, 323969957/10000000, 307831873/10000000, 336071781/10000000⟩⟩,
⟨2071616, 2633541, 72719197/5000000, 92399/6250, ⟨104164804435678, 23386674259746, 322769953/10000000, 80692489/2500000, 307831873/10000000, 83746469/2500000⟩⟩,
⟨2633541, 3347887, 147838397/10000000, 150238401/10000000, ⟨92385890509713, 23386674259746, 10049061/312500, 64313991/2000000, 307831873/10000000, 333895713/10000000⟩⟩,
⟨3347887, 4255998, 75119199/5000000, 95399/6250, ⟨81938939210203, 23386674259746, 320369953/10000000, 80092489/2500000, 307831873/10000000, 520002/15625⟩⟩,
⟨4255998, 5410434, 152638397/10000000, 96899/6250, ⟨72673318682415, 23386674259746, 319169953/10000000, 79792489/2500000, 307831873/10000000, 2073141/62500⟩⟩,
⟨5410434, 6878010, 155038397/10000000, 157438401/10000000, ⟨64455449788119, 23386674259746, 317969953/10000000, 79492489/2500000, 307831873/10000000, 20662471/625000⟩⟩,
⟨6878010, 8743665, 78719199/5000000, 159838401/10000000, ⟨57166853610158, 23386674259746, 9899061/312500, 63353991/2000000, 307831873/10000000, 164746097/5000000⟩⟩,
⟨8743665, 11115376, 79919199/5000000, 162238401/10000000, ⟨50702452370618, 23386674259746, 9861561/312500, 63113991/2000000, 307831873/10000000, 8209513/250000⟩⟩,
⟨11115376, 14130413, 81119199/5000000, 164638401/10000000, ⟨44969040078173, 23386674259746, 9824061/312500, 62873991/2000000, 307831873/10000000, 20454031/625000⟩⟩,
⟨14130413, 17963275, 82319199/5000000, 167038401/10000000, ⟨39883961242098, 23386674259746, 9786561/312500, 62633991/2000000, 307831873/10000000, 326144107/10000000⟩⟩,
⟨17963275, 22835799, 83519199/5000000, 169438401/10000000, ⟨35373899610859, 23386674259746, 9749061/312500, 62393991/2000000, 307831873/10000000, 325019337/10000000⟩⟩,
⟨22835799, 29029990, 84719199/5000000, 171838401/10000000, ⟨31373834532137, 23386674259746, 9711561/312500, 62153991/2000000, 307831873/10000000, 323890171/10000000⟩⟩,
⟨29029990, 36904350, 85919199/5000000, 174238401/10000000, ⟨27826095070480, 23386674259746, 9674061/312500, 61913991/2000000, 307831873/10000000, 322756591/10000000⟩⟩,
⟨36904350, 46914624, 87119199/5000000, 176638401/10000000, ⟨24679532281747, 23386674259746, 9636561/312500, 61673991/2000000, 307831873/10000000, 160809291/5000000⟩⟩,
⟨46914624, 59640176, 88319199/5000000, 179038401/10000000, ⟨21888781530519, 21888781530519, 9599061/312500, 61433991/2000000, 9599061/312500, 2503484/78125⟩⟩,
⟨59640176, 75817523, 89519199/5000000, 181438401/10000000, ⟨19413607682579, 19413607682579, 9561561/312500, 61193991/2000000, 9561561/312500, 2494109/78125⟩⟩,
⟨75817523, 104410416, 90719199/5000000, 184638401/10000000, ⟨16543185203896, 16543185203896, 9511561/312500, 60873991/2000000, 9511561/312500, 2481609/78125⟩⟩,
⟨104410416, 182788444, 92319199/5000000, 190238401/10000000, ⟨12503070410216, 12503070410216, 9424061/312500, 60313991/2000000, 9424061/312500, 2459734/78125⟩⟩,
⟨182788444, 440684606, 95119199/5000000, 199038401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨440684606, 2182725145, 99519199/5000000, 215038401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2182725145, 42122168215, 107519199/5000000, 244638401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨42122168215, 23386674259745, 122319199/5000000, 76957969/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨78997831/2000000,[]⟩,⟨193596001/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2307 bins2 (restrictWindow PackedActualS8Row218.row (219) (439/2)) (439/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨155984180048031360, 25089454892878, 98971327/2500000, 395885311/10000000, 154267343/5000000, 197062399/5000000⟩, ⟨267278033, 2348, 97018999/5000000, 194038001/10000000, 7761319/1000000, 64883407/5000000⟩, 0, 1/20, 336966160114522107920766831839435919314026166364048900729540860563/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2348, 2985, 7761319/1000000, 5000847/625000, ⟨3062026890631825, 25089454892879, 356578533/10000000, 44572317/1250000, 154267343/5000000, 72829621/2000000⟩⟩,
⟨2985, 3795, 80013549/10000000, 41207199/5000000, ⟨3001267643471340, 25089454892879, 35637811/1000000, 356378113/10000000, 154267343/5000000, 181992483/5000000⟩⟩,
⟨3795, 4824, 16482879/2000000, 84813589/10000000, ⟨2661993352946735, 25089454892879, 71035703/2000000, 177589259/5000000, 154267343/5000000, 72601253/2000000⟩⟩,
⟨4824, 6002, 42406793/5000000, 43499241/5000000, ⟨2386506495332973, 25089454892879, 88521517/2500000, 354086071/10000000, 154267343/5000000, 72422321/2000000⟩⟩,
⟨6002, 7197, 86998479/10000000, 88814197/10000000, ⟨2179389553820878, 25089454892879, 353178211/10000000, 176589107/5000000, 154267343/5000000, 180682829/5000000⟩⟩,
⟨7197, 9150, 44407097/5000000, 91215093/10000000, ⟨1932858534314530, 25089454892879, 351977763/10000000, 175988883/5000000, 154267343/5000000, 360375867/10000000⟩⟩,
⟨9150, 11632, 9121509/1000000, 93615153/10000000, ⟨1714286556924590, 25089454892879, 87694433/2500000, 70155547/2000000, 154267343/5000000, 143753/4000⟩⟩,
⟨11632, 14787, 1872303/200000, 48007519/5000000, ⟨1520444527601625, 25089454892879, 34957779/1000000, 349577793/10000000, 154267343/5000000, 14335411/400000⟩⟩,
⟨14787, 18798, 19203007/2000000, 98415059/10000000, ⟨1348511932215650, 25089454892879, 17418889/500000, 348377783/10000000, 154267343/5000000, 357384049/10000000⟩⟩,
⟨18798, 23897, 6150941/625000, 25203771/2500000, ⟨1196021328596836, 25089454892879, 347177767/10000000, 34717777/1000000, 154267343/5000000, 178189431/5000000⟩⟩,
⟨23897, 30379, 100815081/10000000, 10321507/1000000, ⟨1060776473945918, 25089454892879, 172988887/5000000, 345977777/10000000, 154267343/5000000, 355369721/10000000⟩⟩,
⟨30379, 38619, 103215067/10000000, 52807499/5000000, ⟨940827719041122, 25089454892879, 34477781/1000000, 344777813/10000000, 154267343/5000000, 17717831/500000⟩⟩,
⟨38619, 49095, 21122999/2000000, 54007563/5000000, ⟨834433985514098, 25089454892879, 171788873/5000000, 343577749/10000000, 154267343/5000000, 353339437/10000000⟩⟩,
⟨49095, 59868, 108015123/10000000, 859367/78125, ⟨755637045474179, 25089454892879, 342585821/10000000, 10705807/312500, 154267343/5000000, 352495647/10000000⟩⟩,
⟨59868, 73241, 109998973/10000000, 28003777/2500000, ⟨683177388126781, 25089454892879, 68315551/2000000, 170788879/5000000, 154267343/5000000, 351635311/10000000⟩⟩,
⟨73241, 89997, 22403021/2000000, 57037659/5000000, ⟨616306289657554, 25089454892879, 6810953/200000, 340547653/10000000, 154267343/5000000, 175376613/5000000⟩⟩,
⟨89997, 109263, 22815063/2000000, 29003783/2500000, ⟨559337653235050, 25089454892879, 339577743/10000000, 169788873/5000000, 154267343/5000000, 87479991/2500000⟩⟩,
⟨109263, 138901, 116015129/10000000, 118415169/10000000, ⟨496087095497266, 25089454892879, 13535109/400000, 2643576/78125, 154267343/5000000, 348885343/10000000⟩⟩,
⟨138901, 176578, 59207583/5000000, 120815181/10000000, ⟨439989507087918, 25089454892879, 168588859/5000000, 337177721/10000000, 154267343/5000000, 347846661/10000000⟩⟩,
⟨176578, 224475, 60407589/5000000, 61607599/5000000, ⟨390235366309392, 25089454892879, 33597771/1000000, 335977713/10000000, 154267343/5000000, 43350487/1250000⟩⟩,
⟨224475, 285363, 24643039/2000000, 5024607/400000, ⟨346108117522019, 25089454892879, 167388861/5000000, 13391109/400000, 154267343/5000000, 6915141/200000⟩⟩,
⟨285363, 362768, 31403793/2500000, 128015189/10000000, ⟨306970139046664, 25089454892879, 166788857/5000000, 333577717/10000000, 154267343/5000000, 86176519/2500000⟩⟩,
⟨362768, 461169, 64007593/5000000, 163019/12500, ⟨272257945663544, 25089454892879, 332377709/10000000, 20773607/625000, 154267343/5000000, 17182549/500000⟩⟩,
⟨461169, 586260, 130415197/10000000, 33203797/2500000, ⟨241471280104373, 25089454892879, 66235543/2000000, 165588859/5000000, 154267343/5000000, 342591753/10000000⟩⟩,
⟨586260, 745283, 26563037/2000000, 67607597/5000000, ⟨214165745224714, 25089454892879, 20623607/625000, 65995543/2000000, 154267343/5000000, 68305673/2000000⟩⟩,
⟨745283, 947441, 135215191/10000000, 137615201/10000000, ⟨189947914184131, 25089454892879, 328777709/10000000, 20548607/625000, 154267343/5000000, 42557601/1250000⟩⟩,
⟨947441, 1204433, 68807599/5000000, 35003799/2500000, ⟨168468726602060, 25089454892879, 327577711/10000000, 163788857/5000000, 154267343/5000000, 339389073/10000000⟩⟩,
⟨1204433, 1531135, 140015193/10000000, 178019/12500, ⟨149418328654906, 25089454892879, 326377709/10000000, 20398607/625000, 154267343/5000000, 338313137/10000000⟩⟩,
⟨1531135, 1946454, 142415197/10000000, 181019/12500, ⟨132522171611430, 25089454892879, 325177709/10000000, 20323607/625000, 154267343/5000000, 337232991/10000000⟩⟩,
⟨1946454, 2474428, 144815197/10000000, 184019/12500, ⟨117536622169256, 25089454892879, 323977709/10000000, 20248607/625000, 154267343/5000000, 336148619/10000000⟩⟩,
⟨2474428, 3145615, 147215197/10000000, 149615201/10000000, ⟨104245623855867, 25089454892879, 80694427/2500000, 322777711/10000000, 154267343/5000000, 335060003/10000000⟩⟩,
⟨3145615, 3998860, 74807599/5000000, 190019/12500, ⟨92457578813917, 25089454892879, 321577709/10000000, 20098607/625000, 154267343/5000000, 333967133/10000000⟩⟩,
⟨3998860, 5083547, 152015197/10000000, 193019/12500, ⟨82002519222188, 25089454892879, 320377709/10000000, 20023607/625000, 154267343/5000000, 33286999/1000000⟩⟩,
⟨5083547, 6462456, 154415197/10000000, 156815201/10000000, ⟨72729703432519, 25089454892879, 79794427/2500000, 319177711/10000000, 154267343/5000000, 331768559/10000000⟩⟩,
⟨6462456, 8215391, 78407599/5000000, 159215201/10000000, ⟨64505463074836, 25089454892879, 317977709/10000000, 19873607/625000, 154267343/5000000, 330662827/10000000⟩⟩,
⟨8215391, 10443809, 79607599/5000000, 161615201/10000000, ⟨57211213010712, 25089454892879, 316777709/10000000, 19798607/625000, 154267343/5000000, 329552777/10000000⟩⟩,
⟨10443809, 13276684, 80807599/5000000, 164015201/10000000, ⟨50741792724114, 25089454892879, 315577709/10000000, 19723607/625000, 154267343/5000000, 328438393/10000000⟩⟩,
⟨13276684, 16877973, 82007599/5000000, 166415201/10000000, ⟨45003933301434, 25089454892879, 314377709/10000000, 19648607/625000, 154267343/5000000, 16365983/500000⟩⟩,
⟨16877973, 21456109, 83207599/5000000, 168815201/10000000, ⟨39914908024592, 25089454892879, 313177709/10000000, 19573607/625000, 154267343/5000000, 163098281/5000000⟩⟩,
⟨21456109, 25178978, 84407599/5000000, 170415201/10000000, ⟨36846103447907, 25089454892879, 78094427/2500000, 312377711/10000000, 154267343/5000000, 325445397/10000000⟩⟩,
⟨25178978, 32008754, 85207599/5000000, 172815201/10000000, ⟨32679562359644, 25089454892879, 77794427/2500000, 311177711/10000000, 154267343/5000000, 324314989/10000000⟩⟩,
⟨32008754, 40691101, 86407599/5000000, 175215201/10000000, ⟨28984171835613, 25089454892879, 77494427/2500000, 309977711/10000000, 154267343/5000000, 161590087/5000000⟩⟩,
⟨40691101, 51728528, 87607599/5000000, 177615201/10000000, ⟨25706654235952, 25089454892879, 77194427/2500000, 308777711/10000000, 154267343/5000000, 161020467/5000000⟩⟩,
⟨51728528, 65759848, 88807599/5000000, 180015201/10000000, ⟨22799756874483, 22799756874483, 76894427/2500000, 307577711/10000000, 76894427/2500000, 80213427/2500000⟩⟩,
⟨65759848, 83597151, 90007599/5000000, 182415201/10000000, ⟨20221570311494, 20221570311494, 76594427/2500000, 306377711/10000000, 76594427/2500000, 79913427/2500000⟩⟩,
⟨83597151, 115123957, 91207599/5000000, 185615201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨115123957, 186048881, 92807599/5000000, 190415201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨186048881, 448545193, 95207599/5000000, 199215201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨448545193, 2221658886, 99607599/5000000, 215215201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2221658886, 46444319409, 107607599/5000000, 245615201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨46444319409, 25089454892878, 122807599/5000000, 308534689/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨395885311/10000000,[]⟩,⟨194038001/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2348 bins3 (restrictWindow PackedActualS8Row218.row (439/2) (220)) (220) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2227 bins0) (.leaf rules1 v1 2266 bins1)) (.split (.leaf rules2 v2 2307 bins2) (.leaf rules3 v3 2348 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job7 entry :=
  priceJob pe _ _ _ 220 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 30).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row218.row 218 220) 220 entry=true
    exact (windowNode PackedActualS8Row218.row (218) (219) (220) entry (.split (.leaf rules0 v0 2227 bins0) (.leaf rules1 v1 2266 bins1)) (.split (.leaf rules2 v2 2307 bins2) (.leaf rules3 v3 2348 bins3)) (by decide +kernel) (windowNode PackedActualS8Row218.row (218) (437/2) (219) entry (.leaf rules0 v0 2227 bins0) (.leaf rules1 v1 2266 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row218.row (219) (439/2) (220) entry (.leaf rules2 v2 2307 bins2) (.leaf rules3 v3 2348 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon218J7K12End17MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon218J7K18End23MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨871/3200, 877/3200, 993051824767/500000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨107193189641895056, 25132300317397, 39213409/1000000, 392134093/10000000, 77137937/2500000, 195718789/5000000⟩, ⟨234086204, 2227, 96355999/5000000, 192712001/10000000, 15416821/2000000, 128848023/10000000⟩, 0, 1/20, 44595704288243968047406157517639845633913092419706694245925252879/625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2227, 2831, 15416821/2000000, 39741927/5000000, ⟨2387961503534846, 25132300317398, 354092163/10000000, 177046083/5000000, 77137937/2500000, 45264993/1250000⟩⟩,
⟨2831, 3599, 79483851/10000000, 16376823/2000000, ⟨2117904302322585, 25132300317398, 352892033/10000000, 88223009/2500000, 77137937/2500000, 361133327/10000000⟩⟩,
⟨3599, 4575, 5117757/625000, 84283621/10000000, ⟨1878458940706434, 25132300317398, 8792307/250000, 351692283/10000000, 77137937/2500000, 360143111/10000000⟩⟩,
⟨4575, 5816, 42141809/5000000, 43341841/5000000, ⟨1666038591349813, 25132300317398, 1401969/40000, 350492253/10000000, 77137937/2500000, 44893593/1250000⟩⟩,
⟨5816, 7394, 86683679/10000000, 89084243/10000000, ⟨1477602212718560, 25132300317398, 349291969/10000000, 87322993/2500000, 77137937/2500000, 358150233/10000000⟩⟩,
⟨7394, 9400, 1113553/125000, 91484651/10000000, ⟨1310488846707211, 25132300317398, 69618353/2000000, 43511471/1250000, 77137937/2500000, 89286959/2500000⟩⟩,
⟨9400, 11949, 11435581/1250000, 9388403/1000000, ⟨1162335428101979, 25132300317398, 13875683/400000, 173446039/5000000, 77137937/2500000, 356141909/10000000⟩⟩,
⟨11949, 15191, 93884027/10000000, 48142293/5000000, ⟨1030870410434463, 25132300317398, 345691797/10000000, 1728459/50000, 77137937/2500000, 177565757/5000000⟩⟩,
⟨15191, 19311, 96284583/10000000, 98684303/10000000, ⟨914312956280481, 25132300317398, 344491939/10000000, 172245971/5000000, 77137937/2500000, 70823497/2000000⟩⟩,
⟨19311, 24550, 986843/100000, 101084673/10000000, ⟨810907855695744, 25132300317398, 171645877/5000000, 343291757/10000000, 77137937/2500000, 353099179/10000000⟩⟩,
⟨24550, 31209, 10108467/1000000, 103484619/10000000, ⟨719212669620627, 25132300317398, 342091781/10000000, 42761473/1250000, 77137937/2500000, 176038519/5000000⟩⟩,
⟨31209, 39675, 12935577/1250000, 105884767/10000000, ⟨637879710124191, 25132300317398, 340891707/10000000, 34089171/1000000, 77137937/2500000, 10970337/312500⟩⟩,
⟨39675, 50436, 26471191/2500000, 54142303/5000000, ⟨565753094225613, 25132300317398, 339691787/10000000, 33969179/1000000, 77137937/2500000, 350020621/10000000⟩⟩,
⟨50436, 59874, 108284603/10000000, 54999989/5000000, ⟨519251929966679, 25132300317398, 338834101/10000000, 42354263/1250000, 77137937/2500000, 349281791/10000000⟩⟩,
⟨59874, 75243, 4399999/400000, 112284783/10000000, ⟨463195364487926, 25132300317398, 337691699/10000000, 168845851/5000000, 77137937/2500000, 13931779/400000⟩⟩,
⟨75243, 89997, 5614239/500000, 57037659/5000000, ⟨423529084580322, 25132300317398, 21049777/625000, 67359287/2000000, 77137937/2500000, 347518163/10000000⟩⟩,
⟨89997, 112249, 22815063/2000000, 465139/40000, ⟨379232907387685, 25132300317398, 67138343/2000000, 167845859/5000000, 77137937/2500000, 346557093/10000000⟩⟩,
⟨112249, 142697, 116284747/10000000, 118684789/10000000, ⟨336348762775743, 25132300317398, 20905731/625000, 334491699/10000000, 77137937/2500000, 43188647/1250000⟩⟩,
⟨142697, 181403, 59342393/5000000, 24216953/2000000, ⟨298314953359720, 25132300317398, 83322927/2500000, 333291711/10000000, 77137937/2500000, 344457171/10000000⟩⟩,
⟨181403, 230609, 60542381/5000000, 123484791/10000000, ⟨264581290033901, 25132300317398, 66418339/2000000, 166045849/5000000, 77137937/2500000, 68680203/2000000⟩⟩,
⟨230609, 293161, 30871197/2500000, 62942387/5000000, ⟨234662751539551, 25132300317398, 330891703/10000000, 165445853/5000000, 77137937/2500000, 68468147/2000000⟩⟩,
⟨293161, 372681, 125884771/10000000, 128284783/10000000, ⟨208127098533296, 25132300317398, 329691699/10000000, 164845851/5000000, 77137937/2500000, 2666221/78125⟩⟩,
⟨372681, 473771, 6414239/500000, 26136959/2000000, ⟨184592061131195, 25132300317398, 328491693/10000000, 20530731/625000, 77137937/2500000, 170103833/5000000⟩⟩,
⟨473771, 602281, 16335599/1250000, 26616959/2000000, ⟨163718468917372, 25132300317398, 327291693/10000000, 20455731/625000, 77137937/2500000, 21195929/625000⟩⟩,
⟨602281, 765649, 16635599/1250000, 135484793/10000000, ⟨145205275817134, 25132300317398, 163045847/5000000, 326091697/10000000, 77137937/2500000, 169028931/5000000⟩⟩,
⟨765649, 973331, 13548479/1000000, 34471199/2500000, ⟨128785502870748, 25132300317398, 81222923/2500000, 64978339/2000000, 77137937/2500000, 168488321/5000000⟩⟩,
⟨973331, 1237346, 137884793/10000000, 28056959/2000000, ⟨114222503990911, 25132300317398, 323691693/10000000, 20230731/625000, 77137937/2500000, 167945597/5000000⟩⟩,
⟨1237346, 1572976, 17535599/1250000, 142684801/10000000, ⟨101306242567691, 25132300317398, 32249169/1000000, 322491693/10000000, 77137937/2500000, 334801497/10000000⟩⟩,
⟨1572976, 1999644, 71342399/5000000, 145084799/10000000, ⟨89850585965061, 25132300317398, 321291691/10000000, 160645847/5000000, 77137937/2500000, 41713443/1250000⟩⟩,
⟨1999644, 2542046, 36271199/2500000, 46089/3125, ⟨79690316804513, 25132300317398, 32009169/1000000, 320091693/10000000, 77137937/2500000, 332609313/10000000⟩⟩,
⟨2542046, 3231574, 147484797/10000000, 46839/3125, ⟨70678968587477, 25132300317398, 31889169/1000000, 318891693/10000000, 77137937/2500000, 41438349/1250000⟩⟩,
⟨3231574, 4108136, 149884797/10000000, 152284801/10000000, ⟨62686619410428, 25132300317398, 31769169/1000000, 317691693/10000000, 77137937/2500000, 165199983/5000000⟩⟩,
⟨4108136, 5222464, 76142399/5000000, 48339/3125, ⟨55598045989839, 25132300317398, 31649169/1000000, 316491693/10000000, 77137937/2500000, 329288817/10000000⟩⟩,
⟨5222464, 6639053, 154684797/10000000, 49089/3125, ⟨49311042942428, 25132300317398, 31529169/1000000, 315291693/10000000, 77137937/2500000, 82043333/2500000⟩⟩,
⟨6639053, 8439891, 157084797/10000000, 159484801/10000000, ⟨43734970407617, 25132300317398, 31409169/1000000, 314091693/10000000, 77137937/2500000, 163526747/5000000⟩⟩,
⟨8439891, 10729204, 79742399/5000000, 161884801/10000000, ⟨38789439528346, 25132300317398, 31289169/1000000, 312891693/10000000, 77137937/2500000, 325929287/10000000⟩⟩,
⟨10729204, 13639492, 80942399/5000000, 164284801/10000000, ⟨34403145976346, 25132300317398, 31169169/1000000, 311691693/10000000, 77137937/2500000, 40600087/1250000⟩⟩,
⟨13639492, 16006092, 82142399/5000000, 165884801/10000000, ⟨31758106553610, 25132300317398, 31089169/1000000, 310891693/10000000, 77137937/2500000, 162022929/5000000⟩⟩,
⟨16006092, 18783323, 82942399/5000000, 167484801/10000000, ⟨29316427261906, 25132300317398, 31009169/1000000, 310091693/10000000, 77137937/2500000, 323289059/10000000⟩⟩,
⟨18783323, 23878284, 83742399/5000000, 169884801/10000000, ⟨26001338145601, 25132300317398, 30889169/1000000, 308891693/10000000, 77137937/2500000, 12886007/400000⟩⟩,
⟨23878284, 30355248, 84942399/5000000, 172284801/10000000, ⟨23061118276821, 23061118276821, 30769169/1000000, 307691693/10000000, 30769169/1000000, 32096769/1000000⟩⟩,
⟨30355248, 38589084, 86142399/5000000, 174684801/10000000, ⟨20453376888618, 20453376888618, 30649169/1000000, 306491693/10000000, 30649169/1000000, 31976769/1000000⟩⟩,
⟨38589084, 49056340, 87342399/5000000, 177084801/10000000, ⟨18140518008004, 18140518008004, 30529169/1000000, 305291693/10000000, 30529169/1000000, 31856769/1000000⟩⟩,
⟨49056340, 62362831, 88542399/5000000, 179484801/10000000, ⟨16089196094967, 16089196094967, 30409169/1000000, 304091693/10000000, 30409169/1000000, 31736769/1000000⟩⟩,
⟨62362831, 85881586, 89742399/5000000, 182684801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨85881586, 150350531, 91342399/5000000, 188284801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨150350531, 392669951, 94142399/5000000, 197884801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨392669951, 1944907003, 98942399/5000000, 213884801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1944907003, 40658753987, 106942399/5000000, 244284801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨40658753987, 25132300317397, 122142399/5000000, 308551751/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨392134093/10000000,[]⟩,⟨192712001/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2227 bins0 (restrictWindow PackedActualS8Row218.row (218) (437/2)) (437/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨117214383082340432, 26975327017941, 12282119/312500, 393027811/10000000, 77314859/2500000, 24519313/625000⟩, ⟨244664881, 2266, 96576999/5000000, 193154001/10000000, 77257713/10000000, 32287299/2500000⟩, 0, 1/20, 298370299139217303499840247358645359717808952234871676455383588081/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2266, 2881, 77257713/10000000, 79658929/10000000, ⟨2588447369228474, 26975327017942, 70979669/2000000, 88724587/2500000, 77314859/2500000, 181459931/5000000⟩⟩,
⟨2881, 3663, 39829463/5000000, 82060379/10000000, ⟨2295580403733476, 26975327017942, 17684881/500000, 353697623/10000000, 77314859/2500000, 22620789/625000⟩⟩,
⟨3663, 4657, 10257547/1250000, 84461269/10000000, ⟨2035906594492098, 26975327017942, 14099887/400000, 176248589/5000000, 77314859/2500000, 360941711/10000000⟩⟩,
⟨4657, 5920, 42230633/5000000, 86860919/10000000, ⟨1805718779341251, 26975327017942, 7025947/200000, 351297353/10000000, 77314859/2500000, 359947397/10000000⟩⟩,
⟨5920, 7526, 21715229/2500000, 89261191/10000000, ⟨1601507073064064, 26975327017942, 175048607/5000000, 350097217/10000000, 77314859/2500000, 358948899/10000000⟩⟩,
⟨7526, 9567, 22315297/2500000, 91660751/10000000, ⟨1420440612987909, 26975327017942, 174448717/5000000, 348897437/10000000, 77314859/2500000, 178973379/5000000⟩⟩,
⟨9567, 12163, 22915187/2500000, 4703077/500000, ⟨1259768122605086, 26975327017942, 347697039/10000000, 173848521/5000000, 77314859/2500000, 356940149/10000000⟩⟩,
⟨12163, 15462, 94061537/10000000, 3014419/312500, ⟨1117321443033179, 26975327017942, 69299421/2000000, 86624277/2500000, 77314859/2500000, 177964981/5000000⟩⟩,
⟨15462, 19656, 19292281/2000000, 98861381/10000000, ⟨990976592569260, 26975327017942, 345297119/10000000, 172648561/5000000, 77314859/2500000, 44364469/1250000⟩⟩,
⟨19656, 23067, 49430689/5000000, 20092317/2000000, ⟨914777365513464, 26975327017942, 344497017/10000000, 17224851/500000, 77314859/2500000, 354237301/10000000⟩⟩,
⟨23067, 29323, 50230791/5000000, 25715319/2500000, ⟨811347248841750, 26975327017942, 343297171/10000000, 171648587/5000000, 77314859/2500000, 353216551/10000000⟩⟩,
⟨29323, 37278, 102861273/10000000, 26315397/2500000, ⟨719589248837830, 26975327017942, 68419403/2000000, 171048509/5000000, 77314859/2500000, 176095761/5000000⟩⟩,
⟨37278, 47389, 21052317/2000000, 6728841/625000, ⟨638222625022565, 26975327017942, 340897081/10000000, 85224271/2500000, 77314859/2500000, 10973833/312500⟩⟩,
⟨47389, 59868, 107661453/10000000, 859367/78125, ⟨567823801696717, 26975327017942, 339728321/10000000, 84932081/2500000, 77314859/2500000, 70031327/2000000⟩⟩,
⟨59868, 70697, 109998973/10000000, 55830793/5000000, ⟨522529092678240, 26975327017942, 42362127/1250000, 338897019/10000000, 77314859/2500000, 174719371/5000000⟩⟩,
⟨70697, 89873, 111661583/10000000, 11406153/1000000, ⟨463443023274205, 26975327017942, 84424261/2500000, 337697047/10000000, 77314859/2500000, 174199519/5000000⟩⟩,
⟨89873, 114251, 114061527/10000000, 29115383/2500000, ⟨411037043421468, 26975327017942, 336497043/10000000, 168248523/5000000, 77314859/2500000, 347355231/10000000⟩⟩,
⟨114251, 145242, 116461529/10000000, 118861567/10000000, ⟨364556509833279, 26975327017942, 13411881/400000, 83824257/2500000, 77314859/2500000, 173153659/5000000⟩⟩,
⟨145242, 184639, 29715391/2500000, 6063079/500000, ⟨323332416729915, 26975327017942, 334097019/10000000, 167048511/5000000, 77314859/2500000, 345255311/10000000⟩⟩,
⟨184639, 234722, 121261577/10000000, 123661573/10000000, ⟨286770233239113, 26975327017942, 332897023/10000000, 166448513/5000000, 77314859/2500000, 344199193/10000000⟩⟩,
⟨234722, 298391, 12366157/1000000, 126061601/10000000, ⟨254342015283337, 26975327017942, 20731063/625000, 331697011/10000000, 77314859/2500000, 13725557/400000⟩⟩,
⟨298391, 379329, 63030799/5000000, 128461593/10000000, ⟨225581222023508, 26975327017942, 82624253/2500000, 66099403/2000000, 77314859/2500000, 171037263/5000000⟩⟩,
⟨379329, 482222, 12846159/1000000, 163577/12500, ⟨200072527274791, 26975327017942, 329297009/10000000, 82324253/2500000, 77314859/2500000, 341005959/10000000⟩⟩,
⟨482222, 613024, 130861597/10000000, 26652319/2000000, ⟨177448457809297, 26975327017942, 82024253/2500000, 65619403/2000000, 77314859/2500000, 339933221/10000000⟩⟩,
⟨613024, 779306, 16657699/1250000, 16957699/1250000, ⟨157382687841096, 26975327017942, 326897013/10000000, 40862127/1250000, 77314859/2500000, 33885629/1000000⟩⟩,
⟨779306, 990693, 135661589/10000000, 138061601/10000000, ⟨139585858147458, 26975327017942, 20356063/625000, 325697011/10000000, 77314859/2500000, 84443787/2500000⟩⟩,
⟨990693, 1259417, 69030799/5000000, 35115399/2500000, ⟨123801581452557, 26975327017942, 324497011/10000000, 162248507/5000000, 77314859/2500000, 2630389/78125⟩⟩,
⟨1259417, 1601033, 140461593/10000000, 71430799/5000000, ⟨109802145526505, 26975327017942, 32329701/1000000, 323297013/10000000, 77314859/2500000, 167800099/5000000⟩⟩,
⟨1601033, 2035312, 28572319/2000000, 72630799/5000000, ⟨97385763056211, 26975327017942, 32209701/1000000, 322097013/10000000, 77314859/2500000, 66901271/2000000⟩⟩,
⟨2035312, 2587389, 29052319/2000000, 184577/12500, ⟨86373417668582, 26975327017942, 320897009/10000000, 80224253/2500000, 77314859/2500000, 66681649/2000000⟩⟩,
⟨2587389, 3289216, 147661597/10000000, 150061599/10000000, ⟨76606350108919, 26975327017942, 319697009/10000000, 79924253/2500000, 77314859/2500000, 5192279/156250⟩⟩,
⟨3289216, 4181413, 37515399/2500000, 152461599/10000000, ⟨67943737861329, 26975327017942, 318497009/10000000, 79624253/2500000, 77314859/2500000, 331199171/10000000⟩⟩,
⟨4181413, 5315618, 38115399/2500000, 193577/12500, ⟨60260688088283, 26975327017942, 317297009/10000000, 79324253/2500000, 77314859/2500000, 13203527/400000⟩⟩,
⟨5315618, 6757475, 154861597/10000000, 196577/12500, ⟨53446435265953, 26975327017942, 316097009/10000000, 79024253/2500000, 77314859/2500000, 328972853/10000000⟩⟩,
⟨6757475, 8590435, 157261597/10000000, 159661601/10000000, ⟨47402733919384, 26975327017942, 314897009/10000000, 78724253/2500000, 77314859/2500000, 81963297/2500000⟩⟩,
⟨8590435, 10920583, 79830799/5000000, 162061601/10000000, ⟨42042453844035, 26975327017942, 313697009/10000000, 78424253/2500000, 77314859/2500000, 65345833/2000000⟩⟩,
⟨10920583, 13882783, 81030799/5000000, 164461601/10000000, ⟨37288309992711, 26975327017942, 19531063/625000, 312497011/10000000, 77314859/2500000, 325600767/10000000⟩⟩,
⟨13882783, 17648476, 82230799/5000000, 166861601/10000000, ⟨33071764270173, 26975327017942, 19456063/625000, 311297011/10000000, 77314859/2500000, 16223399/500000⟩⟩,
⟨17648476, 20710678, 83430799/5000000, 168461601/10000000, ⟨30529086527735, 26975327017942, 310497009/10000000, 77624253/2500000, 77314859/2500000, 40463793/1250000⟩⟩,
⟨20710678, 26328432, 84230799/5000000, 170861601/10000000, ⟨27076870658096, 26975327017942, 19331063/625000, 309297011/10000000, 77314859/2500000, 80642551/2500000⟩⟩,
⟨26328432, 33469997, 85430799/5000000, 173261601/10000000, ⟨24015029880596, 24015029880596, 19256063/625000, 308097011/10000000, 19256063/625000, 20085813/625000⟩⟩,
⟨33469997, 42548705, 86630799/5000000, 175661601/10000000, ⟨21299420851424, 21299420851424, 19181063/625000, 306897011/10000000, 19181063/625000, 20010813/625000⟩⟩,
⟨42548705, 49931368, 87830799/5000000, 177261601/10000000, ⟨19661843529765, 19661843529765, 19131063/625000, 306097011/10000000, 19131063/625000, 19960813/625000⟩⟩,
⟨49931368, 63475210, 88630799/5000000, 179661601/10000000, ⟨17438490732553, 17438490732553, 19056063/625000, 304897011/10000000, 19056063/625000, 19885813/625000⟩⟩,
⟨63475210, 87413474, 89830799/5000000, 182861601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨87413474, 153032366, 91430799/5000000, 188461601/10000000, ⟨11231023129432, 11231023129432, 18781063/625000, 300497011/10000000, 18781063/625000, 19610813/625000⟩⟩,
⟨153032366, 399674090, 94230799/5000000, 198061601/10000000, ⟨6949570590715, 6949570590715, 18481063/625000, 295697011/10000000, 18481063/625000, 19310813/625000⟩⟩,
⟨399674090, 1979598730, 99030799/5000000, 214061601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1979598730, 41383992979, 107030799/5000000, 244461601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨41383992979, 26975327017941, 122230799/5000000, 309259439/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨393027811/10000000,[]⟩,⟨193154001/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2266 bins1 (restrictWindow PackedActualS8Row218.row (437/2) (219)) (219) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨128172430051506400, 28953508375082, 393921527/10000000, 39392153/1000000, 309967123/10000000, 393180437/10000000⟩, ⟨255721622, 2307, 96797999/5000000, 193596001/10000000, 77437031/10000000, 64730493/5000000⟩, 0, 1/20, 49906620396112411412817878291222841422634178790747716777175750373/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2307, 2933, 77437031/10000000, 19959453/2500000, ⟨2805231123836415, 28953508375083, 177851311/5000000, 2845621/80000, 309967123/10000000, 181859107/5000000⟩⟩,
⟨2933, 3728, 79837809/10000000, 82236273/10000000, ⟨2488208265210915, 28953508375083, 354503391/10000000, 177251697/5000000, 309967123/10000000, 362732071/10000000⟩⟩,
⟨3728, 4740, 8223627/1000000, 42318963/5000000, ⟨2206660440638696, 28953508375083, 70660513/2000000, 44162821/1250000, 309967123/10000000, 361740721/10000000⟩⟩,
⟨4740, 6002, 84637923/10000000, 43499241/5000000, ⟨1960995895521866, 28953508375083, 352122287/10000000, 35212229/1000000, 309967123/10000000, 360762523/10000000⟩⟩,
⟨6002, 7071, 86998479/10000000, 88637573/10000000, ⟨1806692582714428, 28953508375083, 351302741/10000000, 43912843/1250000, 309967123/10000000, 360081067/10000000⟩⟩,
⟨7071, 8989, 8863757/1000000, 9103757/1000000, ⟨1602392818864327, 28953508375083, 350102743/10000000, 175051373/5000000, 309967123/10000000, 359079957/10000000⟩⟩,
⟨8989, 11428, 91037567/10000000, 93438219/10000000, ⟨1421148838173557, 28953508375083, 174451209/5000000, 348902421/10000000, 309967123/10000000, 179037317/5000000⟩⟩,
⟨11428, 14528, 11679777/1250000, 95838333/10000000, ⟨1260438803066296, 28953508375083, 173851181/5000000, 69540473/2000000, 309967123/10000000, 22316599/625000⟩⟩,
⟨14528, 18468, 9583833/1000000, 98237949/10000000, ⟨1117930351454009, 28953508375083, 346502553/10000000, 86625639/2500000, 309967123/10000000, 44506597/1250000⟩⟩,
⟨18468, 23478, 49118973/5000000, 6289887/625000, ⟨991503224820938, 28953508375083, 10790701/312500, 69060487/2000000, 309967123/10000000, 355035727/10000000⟩⟩,
⟨23478, 29847, 100638189/10000000, 51519199/5000000, ⟨879375450805831, 28953508375083, 344102329/10000000, 86025583/2500000, 309967123/10000000, 3540147/100000⟩⟩,
⟨29847, 37942, 20607679/2000000, 105438141/10000000, ⟨779946063305574, 28953508375083, 342902457/10000000, 17145123/500000, 309967123/10000000, 176494933/5000000⟩⟩,
⟨37942, 48234, 52719069/5000000, 26959549/2500000, ⟨691748204700553, 28953508375083, 34170243/1000000, 341702433/10000000, 309967123/10000000, 351960881/10000000⟩⟩,
⟨48234, 59868, 107838193/10000000, 859367/78125, ⟨620908071097615, 28953508375083, 8515551/250000, 340622043/10000000, 309967123/10000000, 43878879/1250000⟩⟩,
⟨59868, 71958, 109998973/10000000, 5591919/500000, ⟨566350304279599, 28953508375083, 169851169/5000000, 339702341/10000000, 309967123/10000000, 350236899/10000000⟩⟩,
⟨71958, 89997, 111838377/10000000, 57037659/5000000, ⟨506419784218584, 28953508375083, 338583869/10000000, 5290373/156250, 309967123/10000000, 349267927/10000000⟩⟩,
⟨89997, 107348, 22815063/2000000, 115838313/10000000, ⟨463689969582078, 28953508375083, 337702371/10000000, 168851187/5000000, 309967123/10000000, 348501763/10000000⟩⟩,
⟨107348, 136467, 11583831/1000000, 118238383/10000000, ⟨411254684572362, 28953508375083, 336502337/10000000, 16825117/500000, 309967123/10000000, 173727601/5000000⟩⟩,
⟨136467, 173483, 5911919/500000, 2412767/200000, ⟨364750770829927, 28953508375083, 335302353/10000000, 83825589/2500000, 309967123/10000000, 346404593/10000000⟩⟩,
⟨173483, 220541, 120638347/10000000, 12303839/1000000, ⟨323504264853525, 28953508375083, 334102333/10000000, 5220349/156250, 309967123/10000000, 43168731/1250000⟩⟩,
⟨220541, 280362, 123038387/10000000, 125438371/10000000, ⟨286922829832873, 28953508375083, 332902343/10000000, 166451173/5000000, 309967123/10000000, 344291011/10000000⟩⟩,
⟨280362, 356411, 3919949/312500, 79899/6250, ⟨254477348217648, 28953508375083, 41462791/1250000, 331702331/10000000, 309967123/10000000, 343228017/10000000⟩⟩,
⟨356411, 453087, 127838397/10000000, 32559599/2500000, ⟨225701205876446, 28953508375083, 33050233/1000000, 330502333/10000000, 309967123/10000000, 85540223/2500000⟩⟩,
⟨453087, 575986, 130238393/10000000, 33159597/2500000, ⟨200179092673452, 28953508375083, 164651167/5000000, 329302337/10000000, 309967123/10000000, 170544803/5000000⟩⟩,
⟨575986, 732222, 26527677/2000000, 16879799/1250000, ⟨177542893512688, 28953508375083, 82025583/2500000, 65620467/2000000, 309967123/10000000, 170007069/5000000⟩⟩,
⟨732222, 930837, 135038389/10000000, 34359599/2500000, ⟨157466386423405, 28953508375083, 32690233/1000000, 326902333/10000000, 309967123/10000000, 4236681/125000⟩⟩,
⟨930837, 1183326, 137438393/10000000, 69919199/5000000, ⟨139660141186865, 28953508375083, 325702329/10000000, 81425583/2500000, 309967123/10000000, 337850617/10000000⟩⟩,
⟨1183326, 1504302, 27967679/2000000, 142238397/10000000, ⟨123867440497049, 28953508375083, 324502329/10000000, 81125583/2500000, 309967123/10000000, 168381267/5000000⟩⟩,
⟨1504302, 1912343, 71119197/5000000, 144638399/10000000, ⟨109860554060674, 28953508375083, 40412791/1250000, 323302331/10000000, 309967123/10000000, 67134043/2000000⟩⟩,
⟨1912343, 2431065, 36159599/2500000, 147038401/10000000, ⟨97437558839439, 28953508375083, 322102327/10000000, 32210233/1000000, 309967123/10000000, 334573647/10000000⟩⟩,
⟨2431065, 3090489, 73519199/5000000, 93399/6250, ⟨86419366651456, 28953508375083, 40112791/1250000, 320902331/10000000, 309967123/10000000, 166736407/5000000⟩⟩,
⟨3090489, 3928781, 149438397/10000000, 151838399/10000000, ⟨76647107438127, 28953508375083, 39962791/1250000, 319702331/10000000, 309967123/10000000, 332367701/10000000⟩⟩,
⟨3928781, 4994460, 37959599/2500000, 96399/6250, ⟨67979882654143, 28953508375083, 39812791/1250000, 318502331/10000000, 309967123/10000000, 82814573/2500000⟩⟩,
⟨4994460, 6349203, 154238397/10000000, 97899/6250, ⟨60292747360275, 28953508375083, 39662791/1250000, 317302331/10000000, 309967123/10000000, 330144571/10000000⟩⟩,
⟨6349203, 8071420, 156638397/10000000, 159038401/10000000, ⟨53474866238619, 28953508375083, 316102327/10000000, 31610233/1000000, 309967123/10000000, 82256631/2500000⟩⟩,
⟨8071420, 10260785, 79519199/5000000, 161438401/10000000, ⟨47427953605678, 28953508375083, 39362791/1250000, 314902331/10000000, 309967123/10000000, 65580827/2000000⟩⟩,
⟨10260785, 13044015, 80719199/5000000, 163838401/10000000, ⟨42064820055383, 28953508375083, 313702327/10000000, 31370233/1000000, 309967123/10000000, 326777387/10000000⟩⟩,
⟨13044015, 16582193, 81919199/5000000, 166238401/10000000, ⟨37308148557670, 28953508375083, 312502327/10000000, 31250233/1000000, 309967123/10000000, 325646267/10000000⟩⟩,
⟨16582193, 21080099, 83119199/5000000, 168638401/10000000, ⟨33089359224860, 28953508375083, 311302327/10000000, 31130233/1000000, 309967123/10000000, 81127689/2500000⟩⟩,
⟨21080099, 26798058, 84319199/5000000, 171038401/10000000, ⟨29347628902887, 28953508375083, 310102327/10000000, 31010233/1000000, 309967123/10000000, 8084271/250000⟩⟩,
⟨26798058, 34067009, 85519199/5000000, 173438401/10000000, ⟨26029011637923, 26029011637923, 308902327/10000000, 30890233/1000000, 308902327/10000000, 322178327/10000000⟩⟩,
⟨34067009, 43307656, 86719199/5000000, 175838401/10000000, ⟨23085662434587, 23085662434587, 307702327/10000000, 30770233/1000000, 307702327/10000000, 320978327/10000000⟩⟩,
⟨43307656, 55054821, 87919199/5000000, 178238401/10000000, ⟨20475145788382, 20475145788382, 306502327/10000000, 30650233/1000000, 306502327/10000000, 319778327/10000000⟩⟩,
⟨55054821, 69988394, 89119199/5000000, 180638401/10000000, ⟨18159825298624, 18159825298624, 305302327/10000000, 30530233/1000000, 305302327/10000000, 318578327/10000000⟩⟩,
⟨69988394, 96382961, 90319199/5000000, 183838401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨96382961, 168735000, 91919199/5000000, 189438401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨168735000, 406803164, 94719199/5000000, 198238401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨406803164, 2014909261, 99119199/5000000, 214238401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2014909261, 45630400090, 107119199/5000000, 245438401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨45630400090, 28953508375082, 122719199/5000000, 154983563/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨39392153/1000000,[]⟩,⟨193596001/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2307 bins2 (restrictWindow PackedActualS8Row218.row (219) (439/2)) (439/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨140154914382546384, 31076755683756, 197407623/5000000, 394815249/10000000, 310674811/10000000, 197025933/5000000⟩, ⟨267278033, 2348, 97018999/5000000, 194038001/10000000, 7761319/1000000, 64883407/5000000⟩, 0, 1/20, 5217239212790110060357514302076111660875625438342927760789988597/125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2348, 2985, 7761319/1000000, 5000847/625000, ⟨3040648543203482, 31076755683757, 356508471/10000000, 178254237/5000000, 310674811/10000000, 72903571/2000000⟩⟩,
⟨2985, 3795, 80013549/10000000, 41207199/5000000, ⟨2696699174751608, 31076755683757, 355308047/10000000, 7106161/200000, 310674811/10000000, 181765299/5000000⟩⟩,
⟨3795, 4824, 16482879/2000000, 84813589/10000000, ⟨2391854419815351, 31076755683757, 88527113/2500000, 70821691/2000000, 310674811/10000000, 362540141/10000000⟩⟩,
⟨4824, 6002, 42406793/5000000, 43499241/5000000, ⟨2144323952748214, 31076755683757, 176508003/5000000, 353016009/10000000, 310674811/10000000, 90408691/2500000⟩⟩,
⟨6002, 7197, 86998479/10000000, 88814197/10000000, ⟨1958225226609038, 31076755683757, 88027037/2500000, 352108151/10000000, 310674811/10000000, 360879903/10000000⟩⟩,
⟨7197, 9150, 44407097/5000000, 91215093/10000000, ⟨1736712160855097, 31076755683757, 3509077/100000, 350907703/10000000, 310674811/10000000, 359878317/10000000⟩⟩,
⟨9150, 11632, 9121509/1000000, 93615153/10000000, ⟨1540320855223475, 31076755683757, 34970767/1000000, 349707673/10000000, 310674811/10000000, 358873149/10000000⟩⟩,
⟨11632, 14787, 1872303/200000, 48007519/5000000, ⟨1366149903944098, 31076755683757, 348507727/10000000, 34850773/1000000, 310674811/10000000, 357864109/10000000⟩⟩,
⟨14787, 18798, 19203007/2000000, 98415059/10000000, ⟨1211665018499496, 31076755683757, 347307717/10000000, 8682693/250000, 310674811/10000000, 356851057/10000000⟩⟩,
⟨18798, 23897, 6150941/625000, 25203771/2500000, ⟨1074649152610040, 31076755683757, 69221541/2000000, 86526927/2500000, 310674811/10000000, 177917017/5000000⟩⟩,
⟨23897, 30379, 100815081/10000000, 10321507/1000000, ⟨953128938070063, 31076755683757, 5389183/156250, 68981543/2000000, 310674811/10000000, 88703261/2500000⟩⟩,
⟨30379, 38619, 103215067/10000000, 52807499/5000000, ⟨845352575949249, 31076755683757, 85926937/2500000, 343707751/10000000, 310674811/10000000, 353788083/10000000⟩⟩,
⟨38619, 49095, 21122999/2000000, 54007563/5000000, ⟨749755672412443, 31076755683757, 342507683/10000000, 171253843/5000000, 310674811/10000000, 176379513/5000000⟩⟩,
⟨49095, 59874, 108015123/10000000, 54999989/5000000, ⟨678921021294141, 31076755683757, 170757629/5000000, 341515261/10000000, 310674811/10000000, 351904983/10000000⟩⟩,
⟨59874, 73241, 4399999/400000, 28003777/2500000, ⟨613848585872726, 31076755683757, 340507693/10000000, 21281731/625000, 310674811/10000000, 351035087/10000000⟩⟩,
⟨73241, 89997, 22403021/2000000, 57037659/5000000, ⟨553763562649631, 31076755683757, 84869397/2500000, 339477591/10000000, 310674811/10000000, 5470981/156250⟩⟩,
⟨89997, 109263, 22815063/2000000, 29003783/2500000, ⟨502576100191400, 31076755683757, 2115673/62500, 338507683/10000000, 310674811/10000000, 87324973/2500000⟩⟩,
⟨109263, 138901, 116015129/10000000, 118415169/10000000, ⟨445744205433498, 31076755683757, 168653831/5000000, 67461533/2000000, 310674811/10000000, 69650669/2000000⟩⟩,
⟨138901, 176578, 59207583/5000000, 120815181/10000000, ⟨395339397085892, 31076755683757, 42013457/1250000, 336107659/10000000, 310674811/10000000, 43400341/1250000⟩⟩,
⟨176578, 224475, 60407589/5000000, 61607599/5000000, ⟨350634303666520, 31076755683757, 2616466/78125, 334907651/10000000, 310674811/10000000, 86537003/2500000⟩⟩,
⟨224475, 285363, 24643039/2000000, 5024607/400000, ⟨310985085561022, 31076755683757, 333707659/10000000, 166853831/5000000, 310674811/10000000, 86272301/2500000⟩⟩,
⟨285363, 362768, 31403793/2500000, 128015189/10000000, ⟨275818826901777, 31076755683757, 83126913/2500000, 66501531/2000000, 310674811/10000000, 21501641/625000⟩⟩,
⟨362768, 461169, 64007593/5000000, 163019/12500, ⟨244629224916861, 31076755683757, 331307647/10000000, 6626153/200000, 310674811/10000000, 85739793/2500000⟩⟩,
⟨461169, 586260, 130415197/10000000, 33203797/2500000, ⟨216966788416948, 31076755683757, 330107653/10000000, 41263457/1250000, 310674811/10000000, 170943973/5000000⟩⟩,
⟨586260, 745283, 26563037/2000000, 67607597/5000000, ⟨192432217654388, 31076755683757, 328907649/10000000, 82226913/2500000, 310674811/10000000, 2662598/78125⟩⟩,
⟨745283, 947441, 135215191/10000000, 137615201/10000000, ⟨170672010722001, 31076755683757, 163853823/5000000, 327707649/10000000, 310674811/10000000, 339732961/10000000⟩⟩,
⟨947441, 1204433, 68807599/5000000, 35003799/2500000, ⟨151372529866668, 31076755683757, 2550841/78125, 326507651/10000000, 310674811/10000000, 84662297/2500000⟩⟩,
⟨1204433, 1531135, 140015193/10000000, 178019/12500, ⟨134255365213080, 31076755683757, 325307647/10000000, 6506153/200000, 310674811/10000000, 337561201/10000000⟩⟩,
⟨1531135, 1946454, 142415197/10000000, 181019/12500, ⟨119073829219538, 31076755683757, 324107647/10000000, 6482153/200000, 310674811/10000000, 33646899/1000000⟩⟩,
⟨1946454, 2474428, 144815197/10000000, 184019/12500, ⟨105609012477248, 31076755683757, 322907647/10000000, 6458153/200000, 310674811/10000000, 335372539/10000000⟩⟩,
⟨2474428, 3145615, 147215197/10000000, 149615201/10000000, ⟨93666783912159, 31076755683757, 160853823/5000000, 321707649/10000000, 310674811/10000000, 41783979/1250000⟩⟩,
⟨3145615, 3998860, 74807599/5000000, 190019/12500, ⟨83074989006525, 31076755683757, 160253823/5000000, 320507649/10000000, 310674811/10000000, 66633371/2000000⟩⟩,
⟨3998860, 5083547, 152015197/10000000, 193019/12500, ⟨73680908263901, 31076755683757, 319307647/10000000, 6386153/200000, 310674811/10000000, 166028797/5000000⟩⟩,
⟨5083547, 6462456, 154415197/10000000, 156815201/10000000, ⟨65349097289955, 31076755683757, 159053823/5000000, 318107649/10000000, 310674811/10000000, 330944031/10000000⟩⟩,
⟨6462456, 8215391, 78407599/5000000, 159215201/10000000, ⟨57959452373159, 31076755683757, 158453823/5000000, 316907649/10000000, 310674811/10000000, 41228269/1250000⟩⟩,
⟨8215391, 10443809, 79607599/5000000, 161615201/10000000, ⟨51405422388147, 31076755683757, 157853823/5000000, 315707649/10000000, 310674811/10000000, 164351971/5000000⟩⟩,
⟨10443809, 13276684, 80807599/5000000, 164015201/10000000, ⟨45592518502038, 31076755683757, 157253823/5000000, 314507649/10000000, 310674811/10000000, 40947173/1250000⟩⟩,
⟨13276684, 16877973, 82007599/5000000, 166415201/10000000, ⟨40436936725237, 31076755683757, 156653823/5000000, 313307649/10000000, 310674811/10000000, 326446463/10000000⟩⟩,
⟨16877973, 21456109, 83207599/5000000, 168815201/10000000, ⟨35864345442283, 31076755683757, 156053823/5000000, 312107649/10000000, 310674811/10000000, 325311163/10000000⟩⟩,
⟨21456109, 27276061, 84407599/5000000, 171215201/10000000, ⟨31808820534754, 31076755683757, 155453823/5000000, 310907649/10000000, 310674811/10000000, 81042867/2500000⟩⟩,
⟨27276061, 34674669, 85607599/5000000, 173615201/10000000, ⟨28211893150809, 28211893150809, 154853823/5000000, 309707649/10000000, 154853823/5000000, 161491823/5000000⟩⟩,
⟨34674669, 44080144, 86807599/5000000, 176015201/10000000, ⟨25021704453137, 25021704453137, 154253823/5000000, 308507649/10000000, 154253823/5000000, 160891823/5000000⟩⟩,
⟨44080144, 56036846, 88007599/5000000, 178415201/10000000, ⟨22192260962975, 22192260962975, 153653823/5000000, 307307649/10000000, 153653823/5000000, 160291823/5000000⟩⟩,
⟨56036846, 71236793, 89207599/5000000, 180815201/10000000, ⟨19682769766261, 19682769766261, 153053823/5000000, 306107649/10000000, 153053823/5000000, 159691823/5000000⟩⟩,
⟨71236793, 98102165, 90407599/5000000, 184015201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨98102165, 171744763, 92007599/5000000, 189615201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨171744763, 414059400, 94807599/5000000, 198415201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨414059400, 2050849634, 99207599/5000000, 214415201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2050849634, 46444319409, 107207599/5000000, 245615201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨46444319409, 31076755683756, 122807599/5000000, 155337407/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨394815249/10000000,[]⟩,⟨194038001/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2348 bins3 (restrictWindow PackedActualS8Row218.row (439/2) (220)) (220) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2227 bins0) (.leaf rules1 v1 2266 bins1)) (.split (.leaf rules2 v2 2307 bins2) (.leaf rules3 v3 2348 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job7 entry :=
  priceJob pe _ _ _ 220 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 30).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row218.row 218 220) 220 entry=true
    exact (windowNode PackedActualS8Row218.row (218) (219) (220) entry (.split (.leaf rules0 v0 2227 bins0) (.leaf rules1 v1 2266 bins1)) (.split (.leaf rules2 v2 2307 bins2) (.leaf rules3 v3 2348 bins3)) (by decide +kernel) (windowNode PackedActualS8Row218.row (218) (437/2) (219) entry (.leaf rules0 v0 2227 bins0) (.leaf rules1 v1 2266 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row218.row (219) (439/2) (220) entry (.leaf rules2 v2 2307 bins2) (.leaf rules3 v3 2348 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon218J7K18End23MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon218J7K24End29MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨877/3200, 883/3200, 49472212111/25000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨96385687160909744, 31084331566227, 19553567/500000, 391071343/10000000, 2427166/78125, 39132953/1000000⟩, ⟨234086204, 2227, 96355999/5000000, 192712001/10000000, 15416821/2000000, 128848023/10000000⟩, 0, 1/20, 110314427332031902015633736211405140017827107870828749213512536039/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2227, 2831, 15416821/2000000, 39741927/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2831, 3599, 79483851/10000000, 16376823/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3599, 4575, 5117757/625000, 84283621/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4575, 5816, 42141809/5000000, 43341841/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5816, 7394, 86683679/10000000, 89084243/10000000, ⟨1328626427659703, 31084331566228, 348229219/10000000, 174114611/5000000, 2427166/78125, 89407439/2500000⟩⟩,
⟨7394, 9400, 1113553/125000, 91484651/10000000, ⟨1178361875680355, 31084331566228, 69405803/2000000, 173514509/5000000, 2427166/78125, 35661561/1000000⟩⟩,
⟨9400, 11949, 11435581/1250000, 9388403/1000000, ⟨1045145678781945, 31084331566228, 13833173/400000, 21614333/625000, 2427166/78125, 355597927/10000000⟩⟩,
⟨11949, 15191, 93884027/10000000, 48142293/5000000, ⟨926935313852639, 31084331566228, 344629047/10000000, 6892581/200000, 2427166/78125, 354575759/10000000⟩⟩,
⟨15191, 19311, 96284583/10000000, 98684303/10000000, ⟨822129492233847, 31084331566228, 343429189/10000000, 42928649/1250000, 2427166/78125, 7070999/200000⟩⟩,
⟨19311, 24550, 986843/100000, 101084673/10000000, ⟨729149968916187, 31084331566228, 85557251/2500000, 342229007/10000000, 2427166/78125, 44064981/1250000⟩⟩,
⟨24550, 31209, 10108467/1000000, 103484619/10000000, ⟨646699735382475, 31084331566228, 341029031/10000000, 170514517/5000000, 2427166/78125, 175742951/5000000⟩⟩,
⟨31209, 39675, 12935577/1250000, 105884767/10000000, ⟨573566981183406, 31084331566228, 339828957/10000000, 2123931/62500, 2427166/78125, 350447829/10000000⟩⟩,
⟨39675, 50436, 26471191/2500000, 54142303/5000000, ⟨508712362534592, 31084331566228, 338629037/10000000, 4232863/125000, 2427166/78125, 349405837/10000000⟩⟩,
⟨50436, 59874, 108284603/10000000, 54999989/5000000, ⟨466899569335197, 31084331566228, 337771351/10000000, 168885677/5000000, 2427166/78125, 69731709/2000000⟩⟩,
⟨59874, 75243, 4399999/400000, 112284783/10000000, ⟨416494775881433, 31084331566228, 336628949/10000000, 42078619/1250000, 2427166/78125, 347659947/10000000⟩⟩,
⟨75243, 89997, 5614239/500000, 57037659/5000000, ⟨380827755814357, 31084331566228, 167866841/5000000, 67146737/2000000, 2427166/78125, 173437393/5000000⟩⟩,
⟨89997, 112249, 22815063/2000000, 465139/40000, ⟨340997637020644, 31084331566228, 66925793/2000000, 41828621/1250000, 2427166/78125, 86475697/2500000⟩⟩,
⟨112249, 142697, 116284747/10000000, 118684789/10000000, ⟨302437185927262, 31084331566228, 166714473/5000000, 333428949/10000000, 2427166/78125, 86210747/2500000⟩⟩,
⟨142697, 181403, 59342393/5000000, 24216953/2000000, ⟨268238046334930, 31084331566228, 166114479/5000000, 332228961/10000000, 2427166/78125, 343779087/10000000⟩⟩,
⟨181403, 230609, 60542381/5000000, 123484791/10000000, ⟨237905500666905, 31084331566228, 66205789/2000000, 82757237/2500000, 2427166/78125, 21419439/625000⟩⟩,
⟨230609, 293161, 30871197/2500000, 62942387/5000000, ⟨211003428797770, 31084331566228, 329828953/10000000, 82457239/2500000, 2427166/78125, 341638823/10000000⟩⟩,
⟨293161, 372681, 125884771/10000000, 128284783/10000000, ⟨187143170904375, 31084331566228, 328628949/10000000, 41078619/1250000, 2427166/78125, 170281221/5000000⟩⟩,
⟨372681, 473771, 6414239/500000, 26136959/2000000, ⟨165980998569195, 31084331566228, 327428943/10000000, 163714473/5000000, 2427166/78125, 169740937/5000000⟩⟩,
⟨473771, 602281, 16335599/1250000, 26616959/2000000, ⟨147211937439779, 31084331566228, 326228943/10000000, 163114473/5000000, 2427166/78125, 338397113/10000000⟩⟩,
⟨602281, 765649, 16635599/1250000, 135484793/10000000, ⟨130565293707371, 31084331566228, 20314309/625000, 325028947/10000000, 2427166/78125, 168654069/5000000⟩⟩,
⟨765649, 973331, 13548479/1000000, 34471199/2500000, ⟨115801005941043, 31084331566228, 161914471/5000000, 64765789/2000000, 2427166/78125, 336214933/10000000⟩⟩,
⟨973331, 1237346, 137884793/10000000, 28056959/2000000, ⟨102706287341420, 31084331566228, 322628943/10000000, 161314473/5000000, 2427166/78125, 167558743/5000000⟩⟩,
⟨1237346, 1572976, 17535599/1250000, 142684801/10000000, ⟨91092277748217, 31084331566228, 16071447/500000, 321428943/10000000, 2427166/78125, 334015777/10000000⟩⟩,
⟨1572976, 1999644, 71342399/5000000, 145084799/10000000, ⟨80791610912827, 31084331566228, 320228941/10000000, 20014309/625000, 2427166/78125, 166454899/5000000⟩⟩,
⟨1999644, 2542046, 36271199/2500000, 46089/3125, ⟨71655727112272, 31084331566228, 15951447/500000, 319028943/10000000, 2427166/78125, 331799529/10000000⟩⟩,
⟨2542046, 3231574, 147484797/10000000, 46839/3125, ⟨63552926989923, 31084331566228, 15891447/500000, 317828943/10000000, 2427166/78125, 82671239/2500000⟩⟩,
⟨3231574, 4108136, 149884797/10000000, 152284801/10000000, ⟨56366387714123, 31084331566228, 15831447/500000, 316628943/10000000, 2427166/78125, 329566063/10000000⟩⟩,
⟨4108136, 5222464, 76142399/5000000, 48339/3125, ⟨49992503119247, 31084331566228, 15771447/500000, 315428943/10000000, 2427166/78125, 65688567/2000000⟩⟩,
⟨5222464, 6639053, 154684797/10000000, 49089/3125, ⟨44339372440593, 31084331566228, 15711447/500000, 314228943/10000000, 2427166/78125, 65463051/2000000⟩⟩,
⟨6639053, 8439891, 157084797/10000000, 159484801/10000000, ⟨39325494369399, 31084331566228, 15651447/500000, 313028943/10000000, 2427166/78125, 326183309/10000000⟩⟩,
⟨8439891, 10729204, 79742399/5000000, 161884801/10000000, ⟨34878585066984, 31084331566228, 15591447/500000, 311828943/10000000, 2427166/78125, 325046981/10000000⟩⟩,
⟨10729204, 13639492, 80942399/5000000, 164284801/10000000, ⟨30934529297103, 30934529297103, 15531447/500000, 310628943/10000000, 15531447/500000, 16195247/500000⟩⟩,
⟨13639492, 17339193, 82142399/5000000, 166684801/10000000, ⟨27436465929872, 27436465929872, 15471447/500000, 309428943/10000000, 15471447/500000, 16135247/500000⟩⟩,
⟨17339193, 20347731, 83342399/5000000, 168284801/10000000, ⟨25327050485504, 25327050485504, 15431447/500000, 308628943/10000000, 15431447/500000, 16095247/500000⟩⟩,
⟨20347731, 25867036, 84142399/5000000, 170684801/10000000, ⟨22463078566517, 22463078566517, 15371447/500000, 307428943/10000000, 15371447/500000, 16035247/500000⟩⟩,
⟨25867036, 32883448, 85342399/5000000, 173084801/10000000, ⟨19922963311767, 19922963311767, 15311447/500000, 306228943/10000000, 15311447/500000, 15975247/500000⟩⟩,
⟨32883448, 41803055, 86542399/5000000, 175484801/10000000, ⟨17670083390841, 17670083390841, 15251447/500000, 305028943/10000000, 15251447/500000, 15915247/500000⟩⟩,
⟨41803055, 53142099, 87742399/5000000, 177884801/10000000, ⟨15671957952437, 15671957952437, 15191447/500000, 303828943/10000000, 15191447/500000, 15855247/500000⟩⟩,
⟨53142099, 73183460, 88942399/5000000, 181084801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨73183460, 128120271, 90542399/5000000, 186684801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨128120271, 334611260, 93342399/5000000, 196284801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨334611260, 1795375447, 98142399/5000000, 213084801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1795375447, 40658753987, 106542399/5000000, 244284801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨40658753987, 31084331566227, 122142399/5000000, 310677251/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨391071343/10000000,[]⟩,⟨192712001/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2227 bins0 (restrictWindow PackedActualS8Row218.row (218) (437/2)) (437/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨105370829955052096, 33380107344833, 391962621/10000000, 3062208/78125, 311389811/10000000, 98050083/2500000⟩, ⟨244664881, 2266, 96576999/5000000, 193154001/10000000, 77257713/10000000, 32287299/2500000⟩, 0, 1/20, 738425347514997185316794247590738123684115057870632786288047434353/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2266, 2881, 77257713/10000000, 79658929/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2881, 3663, 39829463/5000000, 82060379/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3663, 4657, 10257547/1250000, 84461269/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4657, 5920, 42230633/5000000, 86860919/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5920, 7526, 21715229/2500000, 89261191/10000000, ⟨1439687903737054, 33380107344834, 174516013/5000000, 349032029/10000000, 311389811/10000000, 358426929/10000000⟩⟩,
⟨7526, 9567, 22315297/2500000, 91660751/10000000, ⟨1276916726057902, 33380107344834, 173916123/5000000, 347832249/10000000, 311389811/10000000, 357413043/10000000⟩⟩,
⟨9567, 12163, 22915187/2500000, 4703077/500000, ⟨1132478874512925, 33380107344834, 86657963/2500000, 69326371/2000000, 311389811/10000000, 356394673/10000000⟩⟩,
⟨12163, 15462, 94061537/10000000, 3014419/312500, ⟨1004425264912045, 33380107344834, 345431917/10000000, 4317899/125000, 311389811/10000000, 71074543/2000000⟩⟩,
⟨15462, 19656, 19292281/2000000, 98861381/10000000, ⟨890846526502637, 33380107344834, 344231931/10000000, 172115967/5000000, 311389811/10000000, 354346723/10000000⟩⟩,
⟨19656, 24988, 49430689/5000000, 101261511/10000000, ⟨790104825238619, 33380107344834, 171515933/5000000, 343031869/10000000, 311389811/10000000, 17665833/500000⟩⟩,
⟨24988, 31766, 25315377/2500000, 1295769/125000, ⟨700759827315606, 33380107344834, 170915931/5000000, 68366373/2000000, 311389811/10000000, 44035329/1250000⟩⟩,
⟨31766, 40382, 103661517/10000000, 26515349/2500000, ⟨621522063725392, 33380107344834, 85157981/2500000, 340631927/10000000, 311389811/10000000, 43905579/1250000⟩⟩,
⟨40382, 51336, 106061393/10000000, 108461477/10000000, ⟨551238382343710, 33380107344834, 339431883/10000000, 169715943/5000000, 311389811/10000000, 175101249/5000000⟩⟩,
⟨51336, 60244, 54230737/5000000, 6878849/625000, ⟨508854433546364, 33380107344834, 33863183/1000000, 338631833/10000000, 311389811/10000000, 349505467/10000000⟩⟩,
⟨60244, 76585, 110061581/10000000, 112461567/10000000, ⟨451313790701425, 33380107344834, 168715919/5000000, 337431841/10000000, 311389811/10000000, 174228303/5000000⟩⟩,
⟨76585, 89997, 28115391/2500000, 57037659/5000000, ⟨416328791982228, 33380107344834, 336624963/10000000, 168312483/5000000, 311389811/10000000, 173874529/5000000⟩⟩,
⟨89997, 114251, 22815063/2000000, 29115383/2500000, ⟨369505117619957, 33380107344834, 20964491/625000, 335431859/10000000, 311389811/10000000, 173349717/5000000⟩⟩,
⟨114251, 145242, 116461529/10000000, 118861567/10000000, ⟨327721061157356, 33380107344834, 167115919/5000000, 334231841/10000000, 311389811/10000000, 172819819/5000000⟩⟩,
⟨145242, 184639, 29715391/2500000, 6063079/500000, ⟨290662324932177, 33380107344834, 41628979/1250000, 66606367/2000000, 311389811/10000000, 68915147/2000000⟩⟩,
⟨184639, 234722, 121261577/10000000, 123661573/10000000, ⟨257794450546074, 33380107344834, 66366367/2000000, 165915919/5000000, 311389811/10000000, 85876927/2500000⟩⟩,
⟨234722, 298391, 12366157/1000000, 126061601/10000000, ⟨228642838345352, 33380107344834, 330631821/10000000, 20664489/625000, 311389811/10000000, 1070111/31250⟩⟩,
⟨298391, 379329, 63030799/5000000, 128461593/10000000, ⟨202788087620562, 33380107344834, 13177273/400000, 82357957/2500000, 311389811/10000000, 85339797/2500000⟩⟩,
⟨379329, 482222, 12846159/1000000, 163577/12500, ⟨179856837495275, 33380107344834, 164115911/5000000, 13129273/400000, 311389811/10000000, 170139337/5000000⟩⟩,
⟨482222, 613024, 130861597/10000000, 26652319/2000000, ⟨159518744900740, 33380107344834, 20439489/625000, 327031827/10000000, 311389811/10000000, 42399247/1250000⟩⟩,
⟨613024, 779306, 16657699/1250000, 16957699/1250000, ⟨141480456598261, 33380107344834, 162915913/5000000, 325831829/10000000, 311389811/10000000, 169052537/5000000⟩⟩,
⟨779306, 990693, 135661589/10000000, 138061601/10000000, ⟨125481850743979, 33380107344834, 324631821/10000000, 20289489/625000, 311389811/10000000, 337011947/10000000⟩⟩,
⟨990693, 1259417, 69030799/5000000, 35115399/2500000, ⟨111292445895824, 33380107344834, 20214489/625000, 323431827/10000000, 311389811/10000000, 335914593/10000000⟩⟩,
⟨1259417, 1601033, 140461593/10000000, 71430799/5000000, ⟨98707538279202, 33380107344834, 322231823/10000000, 161115913/5000000, 311389811/10000000, 334812987/10000000⟩⟩,
⟨1601033, 2035312, 28572319/2000000, 72630799/5000000, ⟨87545729535858, 33380107344834, 160515911/5000000, 12841273/400000, 311389811/10000000, 166853559/5000000⟩⟩,
⟨2035312, 2587389, 29052319/2000000, 184577/12500, ⟨77646091430600, 33380107344834, 159915911/5000000, 12793273/400000, 311389811/10000000, 332596971/10000000⟩⟩,
⟨2587389, 3289216, 147661597/10000000, 150061599/10000000, ⟨68865906030778, 33380107344834, 159315911/5000000, 12745273/400000, 311389811/10000000, 33148253/1000000⟩⟩,
⟨3289216, 4181413, 37515399/2500000, 152461599/10000000, ⟨61078579782035, 33380107344834, 158715911/5000000, 12697273/400000, 311389811/10000000, 330363779/10000000⟩⟩,
⟨4181413, 5315618, 38115399/2500000, 193577/12500, ⟨54171839244884, 33380107344834, 158115911/5000000, 12649273/400000, 311389811/10000000, 2572193/78125⟩⟩,
⟨5315618, 6757475, 154861597/10000000, 196577/12500, ⟨48046110844232, 33380107344834, 157515911/5000000, 12601273/400000, 311389811/10000000, 41014161/1250000⟩⟩,
⟨6757475, 8590435, 157261597/10000000, 159661601/10000000, ⟨42613076005486, 33380107344834, 313831821/10000000, 19614489/625000, 311389811/10000000, 65396303/2000000⟩⟩,
⟨8590435, 10920583, 79830799/5000000, 162061601/10000000, ⟨37794408317458, 33380107344834, 312631821/10000000, 19539489/625000, 311389811/10000000, 32584537/1000000⟩⟩,
⟨10920583, 13882783, 81030799/5000000, 164461601/10000000, ⟨33520631753810, 33380107344834, 311431821/10000000, 19464489/625000, 311389811/10000000, 162352419/5000000⟩⟩,
⟨13882783, 17648476, 82230799/5000000, 166861601/10000000, ⟨29730133432328, 29730133432328, 310231821/10000000, 19389489/625000, 310231821/10000000, 323507821/10000000⟩⟩,
⟨17648476, 20710678, 83430799/5000000, 168461601/10000000, ⟨27444372444782, 27444372444782, 309431821/10000000, 19339489/625000, 309431821/10000000, 322707821/10000000⟩⟩,
⟨20710678, 26328432, 84230799/5000000, 170861601/10000000, ⟨24340974706362, 24340974706362, 308231821/10000000, 19264489/625000, 308231821/10000000, 321507821/10000000⟩⟩,
⟨26328432, 33469997, 85430799/5000000, 173261601/10000000, ⟨21588507855185, 21588507855185, 307031821/10000000, 19189489/625000, 307031821/10000000, 320307821/10000000⟩⟩,
⟨33469997, 42548705, 86630799/5000000, 175661601/10000000, ⟨19147288870683, 19147288870683, 305831821/10000000, 19114489/625000, 305831821/10000000, 319107821/10000000⟩⟩,
⟨42548705, 54090006, 87830799/5000000, 178061601/10000000, ⟨16982121662482, 16982121662482, 304631821/10000000, 19039489/625000, 304631821/10000000, 317907821/10000000⟩⟩,
⟨54090006, 74488849, 89030799/5000000, 181261601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨74488849, 130405580, 90630799/5000000, 186861601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨130405580, 340579794, 93430799/5000000, 196461601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨340579794, 1827399947, 98230799/5000000, 213261601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1827399947, 41383992979, 106630799/5000000, 244461601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨41383992979, 33380107344833, 122230799/5000000, 155694907/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨3062208/78125,[]⟩,⟨193154001/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2266 bins1 (restrictWindow PackedActualS8Row218.row (437/2) (219)) (219) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨115193574196142400, 35845440780305, 196426951/5000000, 78570781/2000000, 312102373/10000000, 98267783/2500000⟩, ⟨255721622, 2307, 96797999/5000000, 193596001/10000000, 77437031/10000000, 64730493/5000000⟩, 0, 1/20, 123572230541396346633554717531069065147811349041470391736063239271/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2307, 2933, 77437031/10000000, 19959453/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2933, 3728, 79837809/10000000, 82236273/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3728, 4740, 8223627/1000000, 42318963/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4740, 6026, 84637923/10000000, 87038389/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6026, 7660, 43519193/5000000, 44718837/5000000, ⟨1560069444212118, 35845440780306, 174917533/5000000, 349835069/10000000, 312102373/10000000, 3592243/100000⟩⟩,
⟨7660, 9738, 89437671/10000000, 11479739/1250000, ⟨1383641025325541, 35845440780306, 348634947/10000000, 6972699/200000, 312102373/10000000, 358210029/10000000⟩⟩,
⟨9738, 12380, 91837909/10000000, 94238377/10000000, ⟨1227150965023277, 35845440780306, 173717357/5000000, 347434717/10000000, 312102373/10000000, 44648963/1250000⟩⟩,
⟨12380, 15738, 47119187/5000000, 754987/78125, ⟨1088387499454008, 35845440780306, 69246947/2000000, 173117369/5000000, 312102373/10000000, 356169627/10000000⟩⟩,
⟨15738, 20007, 96638333/10000000, 12379797/1250000, ⟨965311165338229, 35845440780306, 69006943/2000000, 172517359/5000000, 312102373/10000000, 177571767/5000000⟩⟩,
⟨20007, 25433, 99038373/10000000, 10143803/1000000, ⟨856169041438414, 35845440780306, 42979361/1250000, 343834891/10000000, 312102373/10000000, 88528403/2500000⟩⟩,
⟨25433, 32332, 101438027/10000000, 103838129/10000000, ⟨759350058118797, 35845440780306, 171317419/5000000, 342634841/10000000, 312102373/10000000, 353079491/10000000⟩⟩,
⟨32332, 41103, 51919063/5000000, 21247673/2000000, ⟨673475118022121, 35845440780306, 2133967/62500, 341434723/10000000, 312102373/10000000, 352041289/10000000⟩⟩,
⟨41103, 48234, 53119181/5000000, 26959549/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨48234, 59868, 107838193/10000000, 859367/78125, ⟨558034359871502, 35845440780306, 67910883/2000000, 169777209/5000000, 312102373/10000000, 7008131/200000⟩⟩,
⟨59868, 71958, 109998973/10000000, 5591919/500000, ⟨509001161722712, 35845440780306, 338634713/10000000, 84658679/2500000, 312102373/10000000, 43700417/1250000⟩⟩,
⟨71958, 89997, 111838377/10000000, 57037659/5000000, ⟨455139260169565, 35845440780306, 84379061/2500000, 337516247/10000000, 312102373/10000000, 21788957/625000⟩⟩,
⟨89997, 107348, 22815063/2000000, 115838313/10000000, ⟨416736305097718, 35845440780306, 168317373/5000000, 336634749/10000000, 312102373/10000000, 34784843/1000000⟩⟩,
⟨107348, 136467, 11583831/1000000, 118238383/10000000, ⟨369610664335228, 35845440780306, 41929339/1250000, 67086943/2000000, 312102373/10000000, 34678999/1000000⟩⟩,
⟨136467, 173483, 5911919/500000, 2412767/200000, ⟨327815778836471, 35845440780306, 41779341/1250000, 334234731/10000000, 312102373/10000000, 34572749/1000000⟩⟩,
⟨173483, 220541, 120638347/10000000, 12303839/1000000, ⟨290745931252126, 35845440780306, 83258677/2500000, 333034711/10000000, 312102373/10000000, 344660841/10000000⟩⟩,
⟨220541, 280362, 123038387/10000000, 125438371/10000000, ⟨257868765331501, 35845440780306, 165917359/5000000, 331834721/10000000, 312102373/10000000, 343590087/10000000⟩⟩,
⟨280362, 356411, 3919949/312500, 79899/6250, ⟨228708742444590, 35845440780306, 330634703/10000000, 165317353/5000000, 312102373/10000000, 68503033/2000000⟩⟩,
⟨356411, 453087, 127838397/10000000, 32559599/2500000, ⟨202846498227733, 35845440780306, 65886941/2000000, 82358677/2500000, 312102373/10000000, 341436097/10000000⟩⟩,
⟨453087, 575986, 130238393/10000000, 33159597/2500000, ⟨179908777224004, 35845440780306, 328234709/10000000, 41029339/1250000, 312102373/10000000, 340352857/10000000⟩⟩,
⟨575986, 732222, 26527677/2000000, 16879799/1250000, ⟨159564740004018, 35845440780306, 327034707/10000000, 32703471/1000000, 312102373/10000000, 169632711/5000000⟩⟩,
⟨732222, 930837, 135038389/10000000, 34359599/2500000, ⟨141521198127973, 35845440780306, 65166941/2000000, 81458677/2500000, 312102373/10000000, 338173783/10000000⟩⟩,
⟨930837, 1183326, 137438393/10000000, 69919199/5000000, ⟨125518029342097, 35845440780306, 20289669/625000, 324634707/10000000, 312102373/10000000, 168538963/5000000⟩⟩,
⟨1183326, 1504302, 27967679/2000000, 142238397/10000000, ⟨111324511766291, 35845440780306, 20214669/625000, 323434707/10000000, 312102373/10000000, 335977837/10000000⟩⟩,
⟨1504302, 1912343, 71119197/5000000, 144638399/10000000, ⟨98735975282142, 35845440780306, 322234703/10000000, 161117353/5000000, 312102373/10000000, 167436749/5000000⟩⟩,
⟨1912343, 2431065, 36159599/2500000, 147038401/10000000, ⟨87570943760304, 35845440780306, 160517351/5000000, 64206941/2000000, 312102373/10000000, 66752979/2000000⟩⟩,
⟨2431065, 3090489, 73519199/5000000, 93399/6250, ⟨77668463649692, 35845440780306, 319834703/10000000, 159917353/5000000, 312102373/10000000, 20790751/625000⟩⟩,
⟨3090489, 3928781, 149438397/10000000, 151838399/10000000, ⟨68885752217115, 35845440780306, 318634703/10000000, 159317353/5000000, 312102373/10000000, 165767421/5000000⟩⟩,
⟨3928781, 4994460, 37959599/2500000, 96399/6250, ⟨61096178431026, 35845440780306, 317434703/10000000, 158717353/5000000, 312102373/10000000, 165206679/5000000⟩⟩,
⟨4994460, 6349203, 154238397/10000000, 97899/6250, ⟨54187449389421, 35845440780306, 316234703/10000000, 158117353/5000000, 312102373/10000000, 6585751/200000⟩⟩,
⟨6349203, 8071420, 156638397/10000000, 159038401/10000000, ⟨48059953058640, 35845440780306, 157517351/5000000, 63006941/2000000, 312102373/10000000, 1640787/50000⟩⟩,
⟨8071420, 10260785, 79519199/5000000, 161438401/10000000, ⟨42625356252131, 35845440780306, 313834703/10000000, 156917353/5000000, 312102373/10000000, 65404579/2000000⟩⟩,
⟨10260785, 13044015, 80719199/5000000, 163838401/10000000, ⟨37805298441716, 35845440780306, 156317351/5000000, 62526941/2000000, 312102373/10000000, 325884017/10000000⟩⟩,
⟨13044015, 16582193, 81919199/5000000, 166238401/10000000, ⟨33530291789519, 33530291789519, 155717351/5000000, 62286941/2000000, 155717351/5000000, 162355351/5000000⟩⟩,
⟨16582193, 21080099, 83119199/5000000, 168638401/10000000, ⟨29738700869134, 29738700869134, 155117351/5000000, 62046941/2000000, 155117351/5000000, 161755351/5000000⟩⟩,
⟨21080099, 26798058, 84319199/5000000, 171038401/10000000, ⟨26375861533927, 26375861533927, 154517351/5000000, 61806941/2000000, 154517351/5000000, 161155351/5000000⟩⟩,
⟨26798058, 34067009, 85519199/5000000, 173438401/10000000, ⟨23393290446006, 23393290446006, 153917351/5000000, 61566941/2000000, 153917351/5000000, 160555351/5000000⟩⟩,
⟨34067009, 43307656, 86719199/5000000, 175838401/10000000, ⟨20747987437369, 20747987437369, 153317351/5000000, 61326941/2000000, 153317351/5000000, 159955351/5000000⟩⟩,
⟨43307656, 55054821, 87919199/5000000, 178238401/10000000, ⟨18401814060973, 18401814060973, 152717351/5000000, 61086941/2000000, 152717351/5000000, 159355351/5000000⟩⟩,
⟨55054821, 75817523, 89119199/5000000, 181438401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨75817523, 132731652, 90719199/5000000, 187038401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨132731652, 346654789, 93519199/5000000, 196638401/10000000, ⟨7333473271375, 7333473271375, 148117351/5000000, 59246941/2000000, 148117351/5000000, 154755351/5000000⟩⟩,
⟨346654789, 1859995676, 98319199/5000000, 213438401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1859995676, 45630400090, 106719199/5000000, 245438401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨45630400090, 35845440780305, 122719199/5000000, 39012797/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨78570781/2000000,[]⟩,⟨193596001/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2307 bins2 (restrictWindow PackedActualS8Row218.row (219) (439/2)) (439/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨125932001691005344, 38492854785059, 393745183/10000000, 196872593/5000000, 39101867/1250000, 39394193/1000000⟩, ⟨267278033, 2348, 97018999/5000000, 194038001/10000000, 7761319/1000000, 64883407/5000000⟩, 0, 1/20, 103396343397231757238543299613575355814445932749832397079404301163/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2348, 2985, 7761319/1000000, 5000847/625000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2985, 3795, 80013549/10000000, 41207199/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3795, 4824, 16482879/2000000, 84813589/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4824, 6133, 42406793/5000000, 17442879/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6133, 7797, 10901799/1250000, 17922989/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7797, 9912, 44807471/5000000, 11501877/1250000, ⟨1499289576880677, 38492854785060, 87359419/2500000, 349437679/10000000, 39101867/1250000, 359007039/10000000⟩⟩,
⟨9912, 12600, 92015013/10000000, 47207261/5000000, ⟨1329783365240308, 38492854785060, 348237923/10000000, 174118963/5000000, 39101867/1250000, 357989033/10000000⟩⟩,
⟨12600, 16018, 94414519/10000000, 19362937/2000000, ⟨1179402445054982, 38492854785060, 173518921/5000000, 69407569/2000000, 39101867/1250000, 356966789/10000000⟩⟩,
⟨16018, 20363, 48407341/5000000, 396859/40000, ⟨1046032764099770, 38492854785060, 345837809/10000000, 86459453/2500000, 39101867/1250000, 355940613/10000000⟩⟩,
⟨20363, 25887, 99214747/10000000, 101614963/10000000, ⟨927737916702523, 38492854785060, 172318851/5000000, 68927541/2000000, 39101867/1250000, 88727597/2500000⟩⟩,
⟨25887, 32909, 1270187/125000, 13001877/1250000, ⟨822827552392008, 38492854785060, 85859419/2500000, 343437679/10000000, 39101867/1250000, 353876233/10000000⟩⟩,
⟨32909, 41836, 104015013/10000000, 53207563/5000000, ⟨729778545072066, 38492854785060, 342237621/10000000, 42779703/1250000, 39101867/1250000, 352838041/10000000⟩⟩,
⟨41836, 49095, 106415123/10000000, 54007563/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨49095, 59874, 108015123/10000000, 54999989/5000000, ⟨610024154902702, 38492854785060, 68089039/2000000, 170222599/5000000, 39101867/1250000, 175639937/5000000⟩⟩,
⟨59874, 73241, 4399999/400000, 28003777/2500000, ⟨551555266504251, 38492854785060, 33943763/1000000, 339437633/10000000, 39101867/1250000, 10950001/312500⟩⟩,
⟨73241, 89997, 22403021/2000000, 57037659/5000000, ⟨497567667999627, 38492854785060, 13536301/400000, 42300941/1250000, 39101867/1250000, 349497549/10000000⟩⟩,
⟨89997, 109263, 22815063/2000000, 29003783/2500000, ⟨451574706302588, 38492854785060, 168718809/5000000, 337437621/10000000, 39101867/1250000, 174322533/5000000⟩⟩,
⟨109263, 138901, 116015129/10000000, 118415169/10000000, ⟨400510108972660, 38492854785060, 420297/12500, 336237603/10000000, 39101867/1250000, 347586641/10000000⟩⟩,
⟨138901, 176578, 59207583/5000000, 120815181/10000000, ⟨355220377691885, 38492854785060, 335037593/10000000, 83759399/2500000, 39101867/1250000, 346524131/10000000⟩⟩,
⟨176578, 224475, 60407589/5000000, 61607599/5000000, ⟨315051954594578, 38492854785060, 66767517/2000000, 83459397/2500000, 39101867/1250000, 43182189/1250000⟩⟩,
⟨224475, 285363, 24643039/2000000, 5024607/400000, ⟨279426336873602, 38492854785060, 332637597/10000000, 415797/12500, 39101867/1250000, 344386789/10000000⟩⟩,
⟨285363, 362768, 31403793/2500000, 128015189/10000000, ⟨247828748130800, 38492854785060, 331437589/10000000, 41429699/1250000, 39101867/1250000, 343311911/10000000⟩⟩,
⟨362768, 461169, 64007593/5000000, 163019/12500, ⟨219804265170569, 38492854785060, 20639849/625000, 330237587/10000000, 39101867/1250000, 68446577/2000000⟩⟩,
⟨461169, 586260, 130415197/10000000, 33203797/2500000, ⟨194949011143756, 38492854785060, 32903759/1000000, 329037593/10000000, 39101867/1250000, 42643713/1250000⟩⟩,
⟨586260, 745283, 26563037/2000000, 67607597/5000000, ⟨172904207218254, 38492854785060, 327837587/10000000, 32783759/1000000, 39101867/1250000, 2656737/78125⟩⟩,
⟨745283, 947441, 135215191/10000000, 137615201/10000000, ⟨153352224840193, 38492854785060, 20414849/625000, 326637587/10000000, 39101867/1250000, 338970773/10000000⟩⟩,
⟨947441, 1204433, 68807599/5000000, 35003799/2500000, ⟨136011254197698, 38492854785060, 162718793/5000000, 325437589/10000000, 39101867/1250000, 168937503/5000000⟩⟩,
⟨1204433, 1531135, 140015193/10000000, 178019/12500, ⟨120631138433671, 38492854785060, 20264849/625000, 324237587/10000000, 39101867/1250000, 84193753/2500000⟩⟩,
⟨1531135, 1946454, 142415197/10000000, 181019/12500, ⟨106990223844030, 38492854785060, 20189849/625000, 323037587/10000000, 39101867/1250000, 335670781/10000000⟩⟩,
⟨1946454, 2474428, 144815197/10000000, 184019/12500, ⟨94891815934258, 38492854785060, 20114849/625000, 321837587/10000000, 39101867/1250000, 41820287/1250000⟩⟩,
⟨2474428, 3145615, 147215197/10000000, 149615201/10000000, ⟨84161484040591, 38492854785060, 320637583/10000000, 160318793/5000000, 39101867/1250000, 166724771/5000000⟩⟩,
⟨3145615, 3998860, 74807599/5000000, 190019/12500, ⟨74644543875893, 38492854785060, 19964849/625000, 319437587/10000000, 39101867/1250000, 332332507/10000000⟩⟩,
⟨3998860, 5083547, 152015197/10000000, 193019/12500, ⟨66203773909479, 38492854785060, 19889849/625000, 318237587/10000000, 39101867/1250000, 331211171/10000000⟩⟩,
⟨5083547, 6462456, 154415197/10000000, 156815201/10000000, ⟨58717474636403, 38492854785060, 317037583/10000000, 158518793/5000000, 39101867/1250000, 4126069/125000⟩⟩,
⟨6462456, 8215391, 78407599/5000000, 159215201/10000000, ⟨52077730462910, 38492854785060, 19739849/625000, 315837587/10000000, 39101867/1250000, 16447777/500000⟩⟩,
⟨8215391, 10443809, 79607599/5000000, 161615201/10000000, ⟨46188803065740, 38492854785060, 19664849/625000, 314637587/10000000, 39101867/1250000, 163910607/5000000⟩⟩,
⟨10443809, 13276684, 80807599/5000000, 164015201/10000000, ⟨40965792333365, 38492854785060, 19589849/625000, 313437587/10000000, 39101867/1250000, 326682527/10000000⟩⟩,
⟨13276684, 16877973, 82007599/5000000, 166415201/10000000, ⟨36333398700259, 36333398700259, 19514849/625000, 312237587/10000000, 19514849/625000, 20344599/625000⟩⟩,
⟨16877973, 19806485, 83207599/5000000, 168015201/10000000, ⟨33539954087103, 33539954087103, 19464849/625000, 311437587/10000000, 19464849/625000, 20294599/625000⟩⟩,
⟨19806485, 23243126, 84007599/5000000, 169615201/10000000, ⟨30961279517627, 30961279517627, 310637583/10000000, 155318793/5000000, 310637583/10000000, 323913583/10000000⟩⟩,
⟨23243126, 29547804, 84807599/5000000, 172015201/10000000, ⟨27460191633953, 27460191633953, 309437583/10000000, 154718793/5000000, 309437583/10000000, 322713583/10000000⟩⟩,
⟨29547804, 37562621, 86007599/5000000, 174415201/10000000, ⟨24355005068422, 24355005068422, 308237583/10000000, 154118793/5000000, 308237583/10000000, 321513583/10000000⟩⟩,
⟨37562621, 47751450, 87207599/5000000, 176815201/10000000, ⟨21600951738340, 21600951738340, 307037583/10000000, 153518793/5000000, 307037583/10000000, 320313583/10000000⟩⟩,
⟨47751450, 60703990, 88407599/5000000, 179215201/10000000, ⟨19158325587008, 19158325587008, 305837583/10000000, 152918793/5000000, 305837583/10000000, 319113583/10000000⟩⟩,
⟨60703990, 83597151, 89607599/5000000, 182415201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨83597151, 146351233, 91207599/5000000, 188015201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨146351233, 382225000, 94007599/5000000, 197615201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨382225000, 2050849634, 98807599/5000000, 214415201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2050849634, 46444319409, 107207599/5000000, 245615201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨46444319409, 38492854785059, 122807599/5000000, 312814939/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨196872593/5000000,[]⟩,⟨194038001/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2348 bins3 (restrictWindow PackedActualS8Row218.row (439/2) (220)) (220) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2227 bins0) (.leaf rules1 v1 2266 bins1)) (.split (.leaf rules2 v2 2307 bins2) (.leaf rules3 v3 2348 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job7 entry :=
  priceJob pe _ _ _ 220 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 30).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row218.row 218 220) 220 entry=true
    exact (windowNode PackedActualS8Row218.row (218) (219) (220) entry (.split (.leaf rules0 v0 2227 bins0) (.leaf rules1 v1 2266 bins1)) (.split (.leaf rules2 v2 2307 bins2) (.leaf rules3 v3 2348 bins3)) (by decide +kernel) (windowNode PackedActualS8Row218.row (218) (437/2) (219) entry (.leaf rules0 v0 2227 bins0) (.leaf rules1 v1 2266 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row218.row (219) (439/2) (220) entry (.leaf rules2 v2 2307 bins2) (.leaf rules3 v3 2348 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon218J7K24End29MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon218J8K0End5MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨8899107166666666666666682017/32083029333333333333333388800, 893/3200, 393706573451/200000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨95701379879516832, 45262578805191, 39100009/1000000, 391000093/10000000, 39304377/1250000, 392399/10000⟩, ⟨234086204, 2227, 96355999/5000000, 192712001/10000000, 15416821/2000000, 128848023/10000000⟩, 0, 1/20, 1257682801279970883622567432945480758710721861214093184917019033691/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2227, 3067, 15416821/2000000, 80284553/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3067, 4223, 1605691/200000, 20870753/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4223, 5816, 83483009/10000000, 43341841/5000000, ⟨1254890989119699, 45262578805192, 1390633/40000, 347658253/10000000, 39304377/1250000, 35774817/1000000⟩⟩,
⟨5816, 8010, 86683679/10000000, 44942231/5000000, ⟨1069305847319320, 45262578805192, 346057859/10000000, 173028931/5000000, 39304377/1250000, 356373227/10000000⟩⟩,
⟨8010, 11031, 89884459/10000000, 93084649/10000000, ⟨911193802970869, 45262578805192, 172228883/5000000, 344457769/10000000, 39304377/1250000, 354991457/10000000⟩⟩,
⟨11031, 14023, 46542323/5000000, 95484543/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨14023, 17827, 4774227/500000, 12235587/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨17827, 22662, 97884693/10000000, 100284449/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨22662, 28810, 50142223/5000000, 5134239/500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨28810, 36624, 102684777/10000000, 6567787/625000, ⟨500075193964735, 45262578805192, 169228897/5000000, 338457797/10000000, 39304377/1250000, 174873269/5000000⟩⟩,
⟨36624, 46559, 105084589/10000000, 53742379/5000000, ⟨443523236520727, 45262578805192, 21078607/625000, 67451543/2000000, 39304377/1250000, 174342663/5000000⟩⟩,
⟨46559, 59188, 21496951/2000000, 54942371/5000000, ⟨393370119011613, 45262578805192, 336057719/10000000, 168028861/5000000, 39304377/1250000, 34762011/1000000⟩⟩,
⟨59188, 75243, 109884739/10000000, 112284783/10000000, ⟨348887289955859, 45262578805192, 334857699/10000000, 167428851/5000000, 39304377/1250000, 173275387/5000000⟩⟩,
⟨75243, 95652, 5614239/500000, 1433559/125000, ⟨309436237779501, 45262578805192, 33365773/1000000, 333657733/10000000, 39304377/1250000, 86369343/2500000⟩⟩,
⟨95652, 121598, 114684717/10000000, 2927119/250000, ⟨274444785675057, 45262578805192, 332457711/10000000, 166228857/5000000, 39304377/1250000, 172199901/5000000⟩⟩,
⟨121598, 154582, 117084757/10000000, 119484801/10000000, ⟨243410180699401, 45262578805192, 33125769/1000000, 331257693/10000000, 39304377/1250000, 343318091/10000000⟩⟩,
⟨154582, 181403, 59742399/5000000, 24216953/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨181403, 212879, 60542381/5000000, 61342397/5000000, ⟨207420553583959, 45262578805192, 164828847/5000000, 329657697/10000000, 39304377/1250000, 341869377/10000000⟩⟩,
⟨212879, 249816, 122684791/10000000, 124284801/10000000, ⟨191473234879255, 45262578805192, 32885769/1000000, 328857693/10000000, 39304377/1250000, 68228447/2000000⟩⟩,
⟨249816, 293161, 62142399/5000000, 62942387/5000000, ⟨176752311691912, 45262578805192, 328057703/10000000, 164028853/5000000, 39304377/1250000, 1361653/40000⟩⟩,
⟨293161, 344028, 125884771/10000000, 25496957/2000000, ⟨163162858179578, 45262578805192, 163628849/5000000, 327257701/10000000, 39304377/1250000, 67936477/2000000⟩⟩,
⟨344028, 403721, 63742391/5000000, 25816959/2000000, ⟨150618226506711, 45262578805192, 326457693/10000000, 10201803/312500, 39304377/1250000, 169474827/5000000⟩⟩,
⟨403721, 473771, 16135599/1250000, 26136959/2000000, ⟨139038144361886, 45262578805192, 325657693/10000000, 10176803/312500, 39304377/1250000, 67643011/2000000⟩⟩,
⟨473771, 555975, 16335599/1250000, 33071197/2500000, ⟨128348432179291, 45262578805192, 324857697/10000000, 3248577/100000, 39304377/1250000, 42184823/1250000⟩⟩,
⟨555975, 652443, 26456957/2000000, 16735599/1250000, ⟨118480509128667, 45262578805192, 162028847/5000000, 324057697/10000000, 39304377/1250000, 168370113/5000000⟩⟩,
⟨652443, 765649, 133884789/10000000, 135484793/10000000, ⟨109371291362423, 45262578805192, 161628847/5000000, 323257697/10000000, 39304377/1250000, 335999987/10000000⟩⟩,
⟨765649, 898498, 13548479/1000000, 137084799/10000000, ⟨100962394568621, 45262578805192, 322457691/10000000, 161228847/5000000, 39304377/1250000, 67051571/2000000⟩⟩,
⟨898498, 1054397, 34271199/2500000, 138684797/10000000, ⟨93200044334878, 45262578805192, 80414423/2500000, 64331539/2000000, 39304377/1250000, 167256917/5000000⟩⟩,
⟨1054397, 1237346, 69342397/5000000, 28056959/2000000, ⟨86034496293843, 45262578805192, 320857693/10000000, 10026803/312500, 39304377/1250000, 166883957/5000000⟩⟩,
⟨1237346, 1452039, 17535599/1250000, 28376959/2000000, ⟨79419849394602, 45262578805192, 320057693/10000000, 10001803/312500, 39304377/1250000, 333020091/10000000⟩⟩,
⟨1452039, 1703984, 17735599/1250000, 143484797/10000000, ⟨73313751557624, 45262578805192, 79814423/2500000, 63851539/2000000, 39304377/1250000, 332270359/10000000⟩⟩,
⟨1703984, 2166189, 71742397/5000000, 145884801/10000000, ⟨65023452724406, 45262578805192, 31805769/1000000, 318057693/10000000, 39304377/1250000, 10348193/312500⟩⟩,
⟨2166189, 2542046, 72942399/5000000, 46089/3125, ⟨60024216123983, 45262578805192, 31725769/1000000, 317257693/10000000, 39304377/1250000, 330387657/10000000⟩⟩,
⟨2542046, 2983119, 147484797/10000000, 149084801/10000000, ⟨55409331512754, 45262578805192, 31645769/1000000, 316457693/10000000, 39304377/1250000, 20601951/625000⟩⟩,
⟨2983119, 3500722, 74542399/5000000, 150684799/10000000, ⟨51149263869488, 45262578805192, 315657691/10000000, 157828847/5000000, 39304377/1250000, 20554553/625000⟩⟩,
⟨3500722, 4108136, 37671199/2500000, 152284801/10000000, ⟨47216717694869, 45262578805192, 31485769/1000000, 314857693/10000000, 39304377/1250000, 65622509/2000000⟩⟩,
⟨4108136, 4820942, 76142399/5000000, 153884801/10000000, ⟨43586525081913, 43586525081913, 31405769/1000000, 314057693/10000000, 31405769/1000000, 32733369/1000000⟩⟩,
⟨4820942, 5657428, 76942399/5000000, 155484801/10000000, ⟨40235433235625, 40235433235625, 31325769/1000000, 313257693/10000000, 31325769/1000000, 32653369/1000000⟩⟩,
⟨5657428, 6639053, 77742399/5000000, 49089/3125, ⟨37141986850624, 37141986850624, 31245769/1000000, 312457693/10000000, 31245769/1000000, 32573369/1000000⟩⟩,
⟨6639053, 7791001, 157084797/10000000, 158684801/10000000, ⟨34286374909938, 34286374909938, 31165769/1000000, 311657693/10000000, 31165769/1000000, 32493369/1000000⟩⟩,
⟨7791001, 9142825, 79342399/5000000, 160284801/10000000, ⟨31650312046224, 31650312046224, 31085769/1000000, 310857693/10000000, 31085769/1000000, 32413369/1000000⟩⟩,
⟨9142825, 10729204, 80142399/5000000, 161884801/10000000, ⟨29216921138476, 29216921138476, 31005769/1000000, 310057693/10000000, 31005769/1000000, 32333369/1000000⟩⟩,
⟨10729204, 12590838, 80942399/5000000, 163484801/10000000, ⟨26970616991793, 26970616991793, 30925769/1000000, 309257693/10000000, 30925769/1000000, 32253369/1000000⟩⟩,
⟨12590838, 14775485, 81742399/5000000, 165084801/10000000, ⟨24897017642963, 24897017642963, 30845769/1000000, 308457693/10000000, 30845769/1000000, 32173369/1000000⟩⟩,
⟨14775485, 17339193, 82542399/5000000, 166684801/10000000, ⟨22982843479805, 22982843479805, 30765769/1000000, 307657693/10000000, 30765769/1000000, 32093369/1000000⟩⟩,
⟨17339193, 20347731, 83342399/5000000, 168284801/10000000, ⟨21215838752749, 21215838752749, 30685769/1000000, 306857693/10000000, 30685769/1000000, 32013369/1000000⟩⟩,
⟨20347731, 25867036, 84142399/5000000, 170684801/10000000, ⟨18816760879058, 18816760879058, 30565769/1000000, 305657693/10000000, 30565769/1000000, 31893369/1000000⟩⟩,
⟨25867036, 32883448, 85342399/5000000, 173084801/10000000, ⟨16688969658796, 16688969658796, 30445769/1000000, 304457693/10000000, 30445769/1000000, 31773369/1000000⟩⟩,
⟨32883448, 41803055, 86542399/5000000, 175484801/10000000, ⟨14801788316499, 14801788316499, 30325769/1000000, 303257693/10000000, 30325769/1000000, 31653369/1000000⟩⟩,
⟨41803055, 53142099, 87742399/5000000, 177884801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨53142099, 79278696, 88942399/5000000, 181884801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨79278696, 138791032, 90942399/5000000, 187484801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨138791032, 362480051, 93742399/5000000, 197084801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨362480051, 1944907003, 98542399/5000000, 213884801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1944907003, 47713489805, 106942399/5000000, 245884801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨47713489805, 45262578805191, 122942399/5000000, 314435019/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨391000093/10000000,[]⟩,⟨192712001/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2227 bins0 (restrictWindow PackedActualS8Row218.row (218) (437/2)) (437/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨104580236706504672, 48647418250330, 97971827/2500000, 391887311/10000000, 315156197/10000000, 78653773/2000000⟩, ⟨244664881, 2266, 96576999/5000000, 193154001/10000000, 77257713/10000000, 32287299/2500000⟩, 0, 1/20, 1053193767810474464249624124203536093612839110378940987312694390401/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2266, 3121, 77257713/10000000, 80459089/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3121, 4299, 40229543/5000000, 83661379/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4299, 5920, 1307209/156250, 86860919/10000000, ⟨1359216904263419, 48647418250331, 6969137/200000, 348456853/10000000, 315156197/10000000, 358542721/10000000⟩⟩,
⟨5920, 8153, 21715229/2500000, 45030707/5000000, ⟨1158219571449291, 48647418250331, 173428301/5000000, 69371321/2000000, 315156197/10000000, 178583879/5000000⟩⟩,
⟨8153, 11227, 90061411/10000000, 9326077/1000000, ⟨987001378324581, 48647418250331, 86314231/2500000, 345256927/10000000, 315156197/10000000, 17789311/500000⟩⟩,
⟨11227, 15462, 93260767/10000000, 3014419/312500, ⟨841040260666020, 48647418250331, 68731321/2000000, 10739269/312500, 315156197/10000000, 35439703/1000000⟩⟩,
⟨15462, 19656, 19292281/2000000, 98861381/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨19656, 24988, 49430689/5000000, 101261511/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨24988, 31766, 25315377/2500000, 1295769/125000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨31766, 40382, 103661517/10000000, 26515349/2500000, ⟨520422072946419, 48647418250331, 338856611/10000000, 169428307/5000000, 315156197/10000000, 87546849/2500000⟩⟩,
⟨40382, 51336, 106061393/10000000, 108461477/10000000, ⟨461571098389352, 48647418250331, 337656571/10000000, 168828287/5000000, 315156197/10000000, 13964993/400000⟩⟩,
⟨51336, 65261, 54230737/5000000, 221723/20000, ⟨409376358339281, 48647418250331, 336456559/10000000, 168228281/5000000, 315156197/10000000, 348058201/10000000⟩⟩,
⟨65261, 82963, 110861497/10000000, 56630751/5000000, ⟨363084238386322, 48647418250331, 167628279/5000000, 335256561/10000000, 315156197/10000000, 69397499/2000000⟩⟩,
⟨82963, 105467, 113261499/10000000, 23132307/2000000, ⟨322026286646745, 48647418250331, 334056541/10000000, 10439267/312500, 315156197/10000000, 345912669/10000000⟩⟩,
⟨105467, 134075, 28915383/2500000, 29515387/2500000, ⟨285611518123170, 48647418250331, 66571307/2000000, 166428269/5000000, 315156197/10000000, 344833733/10000000⟩⟩,
⟨134075, 170443, 23612309/2000000, 30115391/2500000, ⟨253314491619530, 48647418250331, 331656527/10000000, 33165653/1000000, 315156197/10000000, 343750661/10000000⟩⟩,
⟨170443, 200017, 120461561/10000000, 61030789/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨200017, 234722, 4882463/400000, 123661573/10000000, ⟨215860272993539, 48647418250331, 330056523/10000000, 165028263/5000000, 315156197/10000000, 342300117/10000000⟩⟩,
⟨234722, 275449, 12366157/1000000, 125261579/10000000, ⟨199264080944041, 48647418250331, 8231413/250000, 329256523/10000000, 315156197/10000000, 341572067/10000000⟩⟩,
⟨275449, 323243, 15657697/1250000, 63430799/5000000, ⟨183943758484272, 48647418250331, 32845651/1000000, 328456513/10000000, 315156197/10000000, 68168431/2000000⟩⟩,
⟨323243, 379329, 25372319/2000000, 128461593/10000000, ⟨169801529322638, 48647418250331, 5119633/156250, 65531303/2000000, 315156197/10000000, 340110393/10000000⟩⟩,
⟨379329, 445147, 12846159/1000000, 162577/12500, ⟨156746515453124, 48647418250331, 326856509/10000000, 5107133/156250, 315156197/10000000, 169688381/5000000⟩⟩,
⟨445147, 522384, 130061597/10000000, 8228849/625000, ⟨144695387500742, 48647418250331, 326056517/10000000, 8151413/250000, 315156197/10000000, 338641271/10000000⟩⟩,
⟨522384, 664081, 131661581/10000000, 33515399/2500000, ⟨128333220532977, 48647418250331, 324856511/10000000, 162428257/5000000, 315156197/10000000, 42191813/1250000⟩⟩,
⟨664081, 844212, 134061593/10000000, 136461591/10000000, ⟨113821383437061, 48647418250331, 161828257/5000000, 323656517/10000000, 315156197/10000000, 168211757/5000000⟩⟩,
⟨844212, 1073204, 34115397/2500000, 138861593/10000000, ⟨100950501120373, 48647418250331, 322456513/10000000, 80614129/2500000, 315156197/10000000, 167654137/5000000⟩⟩,
⟨1073204, 1364310, 13886159/1000000, 28252319/2000000, ⟨89535051814531, 48647418250331, 5019633/156250, 64251303/2000000, 315156197/10000000, 167094387/5000000⟩⟩,
⟨1364310, 1734379, 17657699/1250000, 143661601/10000000, ⟨79410442721774, 48647418250331, 80014127/2500000, 320056511/10000000, 315156197/10000000, 66612999/2000000⟩⟩,
⟨1734379, 2204827, 71830799/5000000, 73030799/5000000, ⟨70430757796773, 48647418250331, 31885651/1000000, 318856513/10000000, 315156197/10000000, 331936931/10000000⟩⟩,
⟨2204827, 2802885, 29212319/2000000, 185577/12500, ⟨62466472338611, 48647418250331, 317656509/10000000, 4963383/156250, 315156197/10000000, 330804557/10000000⟩⟩,
⟨2802885, 3563165, 148461597/10000000, 150861599/10000000, ⟨55402792284915, 48647418250331, 31645651/1000000, 316456513/10000000, 315156197/10000000, 41208483/1250000⟩⟩,
⟨3563165, 4529671, 37715399/2500000, 191577/12500, ⟨49137865901182, 48647418250331, 315256509/10000000, 4925883/156250, 315156197/10000000, 32852683/1000000⟩⟩,
⟨4529671, 5758341, 153261597/10000000, 155661601/10000000, ⟨43581375251695, 43581375251695, 314056509/10000000, 4907133/156250, 314056509/10000000, 327332509/10000000⟩⟩,
⟨5758341, 7320286, 77830799/5000000, 158061601/10000000, ⟨38653212644252, 38653212644252, 312856509/10000000, 4888383/156250, 312856509/10000000, 326132509/10000000⟩⟩,
⟨7320286, 9305907, 79030799/5000000, 160461601/10000000, ⟨34282324897665, 34282324897665, 311656509/10000000, 4869633/156250, 311656509/10000000, 324932509/10000000⟩⟩,
⟨9305907, 10920583, 80230799/5000000, 162061601/10000000, ⟨31646574547103, 31646574547103, 310856509/10000000, 4857133/156250, 310856509/10000000, 324132509/10000000⟩⟩,
⟨10920583, 12815423, 81030799/5000000, 163661601/10000000, ⟨29213470121201, 29213470121201, 310056509/10000000, 4844633/156250, 310056509/10000000, 323332509/10000000⟩⟩,
⟨12815423, 15039039, 81830799/5000000, 165261601/10000000, ⟨26967431092443, 26967431092443, 77314127/2500000, 309256511/10000000, 77314127/2500000, 80633127/2500000⟩⟩,
⟨15039039, 17648476, 82630799/5000000, 166861601/10000000, ⟨24894076289240, 24894076289240, 77114127/2500000, 308456511/10000000, 77114127/2500000, 80433127/2500000⟩⟩,
⟨17648476, 20710678, 83430799/5000000, 168461601/10000000, ⟨22980128996253, 22980128996253, 307656509/10000000, 4807133/156250, 307656509/10000000, 320932509/10000000⟩⟩,
⟨20710678, 26328432, 84230799/5000000, 170861601/10000000, ⟨20381545971662, 20381545971662, 76614127/2500000, 306456511/10000000, 76614127/2500000, 79933127/2500000⟩⟩,
⟨26328432, 33469997, 85430799/5000000, 173261601/10000000, ⟨18076809602658, 18076809602658, 76314127/2500000, 305256511/10000000, 76314127/2500000, 79633127/2500000⟩⟩,
⟨33469997, 42548705, 86630799/5000000, 175661601/10000000, ⟨16032691913875, 16032691913875, 76014127/2500000, 304056511/10000000, 76014127/2500000, 79333127/2500000⟩⟩,
⟨42548705, 54090006, 87830799/5000000, 178061601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨54090006, 80692807, 89030799/5000000, 182061601/10000000, ⟨11642123684709, 11642123684709, 75214127/2500000, 300856511/10000000, 75214127/2500000, 78533127/2500000⟩⟩,
⟨80692807, 141266678, 91030799/5000000, 187661601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨141266678, 368945686, 93830799/5000000, 197261601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨368945686, 1979598730, 98630799/5000000, 214061601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1979598730, 52609365911, 107030799/5000000, 246861601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨52609365911, 48647418250330, 123430799/5000000, 1575781/50000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨391887311/10000000,[]⟩,⟨193154001/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2266 bins1 (restrictWindow PackedActualS8Row218.row (437/2) (219)) (219) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨114282844441298864, 52285383751735, 392774527/10000000, 39277453/1000000, 157938689/5000000, 49267341/1250000⟩, ⟨255721622, 2307, 96797999/5000000, 193596001/10000000, 77437031/10000000, 64730493/5000000⟩, 0, 1/20, 881952994368651264060397321329499523813103715343373217629500901631/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2307, 3177, 77437031/10000000, 629976/78125, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3177, 4375, 3225477/400000, 83836619/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4375, 6026, 10479577/1250000, 87038389/10000000, ⟨1472198861505446, 52285383751736, 174627667/5000000, 349255337/10000000, 157938689/5000000, 359337173/10000000⟩⟩,
⟨6026, 8298, 43519193/5000000, 902377/100000, ⟨1254568346881015, 52285383751736, 173827839/5000000, 347655681/10000000, 157938689/5000000, 22372661/625000⟩⟩,
⟨8298, 11428, 90237697/10000000, 93438219/10000000, ⟨1069044849168486, 52285383751736, 173027709/5000000, 346055421/10000000, 157938689/5000000, 356580409/10000000⟩⟩,
⟨11428, 15738, 11679777/1250000, 754987/78125, ⟨910974605621560, 52285383751736, 1076423/31250, 344455363/10000000, 157938689/5000000, 71038267/2000000⟩⟩,
⟨15738, 20007, 96638333/10000000, 12379797/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨20007, 25433, 99038373/10000000, 10143803/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨25433, 32332, 101438027/10000000, 103838129/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨32332, 41103, 51919063/5000000, 21247673/2000000, ⟨563695127281326, 52285383751736, 67931069/2000000, 84913837/2500000, 157938689/5000000, 70196289/2000000⟩⟩,
⟨41103, 52252, 53119181/5000000, 848737/78125, ⟨499953464373339, 52285383751736, 1057673/31250, 338455363/10000000, 157938689/5000000, 174959443/5000000⟩⟩,
⟨52252, 66425, 108638333/10000000, 111038289/10000000, ⟨443419981670182, 52285383751736, 337255383/10000000, 168627693/5000000, 157938689/5000000, 69770453/2000000⟩⟩,
⟨66425, 84443, 55519143/5000000, 56719161/5000000, ⟨393277602967518, 52285383751736, 336055367/10000000, 33605537/1000000, 157938689/5000000, 347781527/10000000⟩⟩,
⟨84443, 107348, 113438319/10000000, 115838313/10000000, ⟨348806092843792, 52285383751736, 334855371/10000000, 167427687/5000000, 157938689/5000000, 346706711/10000000⟩⟩,
⟨107348, 136467, 11583831/1000000, 118238383/10000000, ⟨309362179688037, 52285383751736, 333655337/10000000, 16682767/500000, 157938689/5000000, 345627751/10000000⟩⟩,
⟨136467, 173483, 5911919/500000, 2412767/200000, ⟨274380080616403, 52285383751736, 332455353/10000000, 83113839/2500000, 157938689/5000000, 344544711/10000000⟩⟩,
⟨173483, 220541, 120638347/10000000, 12303839/1000000, ⟨243352813397201, 52285383751736, 331255333/10000000, 41406917/1250000, 157938689/5000000, 137383/4000⟩⟩,
⟨220541, 280362, 123038387/10000000, 125438371/10000000, ⟨215834798651976, 52285383751736, 330055343/10000000, 165027673/5000000, 157938689/5000000, 342366163/10000000⟩⟩,
⟨280362, 356411, 3919949/312500, 79899/6250, ⟨191428013051585, 52285383751736, 10276729/312500, 328855331/10000000, 157938689/5000000, 85317659/2500000⟩⟩,
⟨356411, 453087, 127838397/10000000, 32559599/2500000, ⟨169781450832009, 52285383751736, 32765533/1000000, 327655333/10000000, 157938689/5000000, 170085471/5000000⟩⟩,
⟨453087, 575986, 130238393/10000000, 33159597/2500000, ⟨150582699141355, 52285383751736, 163227667/5000000, 326455337/10000000, 157938689/5000000, 67813411/2000000⟩⟩,
⟨575986, 732222, 26527677/2000000, 16879799/1250000, ⟨133554847119418, 52285383751736, 81313833/2500000, 65051067/2000000, 157938689/5000000, 6759179/200000⟩⟩,
⟨732222, 930837, 135038389/10000000, 34359599/2500000, ⟨118452497586011, 52285383751736, 32405533/1000000, 324055333/10000000, 157938689/5000000, 16842331/500000⟩⟩,
⟨930837, 1183326, 137438393/10000000, 69919199/5000000, ⟨105057929584521, 52285383751736, 322855329/10000000, 80713833/2500000, 157938689/5000000, 6714601/200000⟩⟩,
⟨1183326, 1504302, 27967679/2000000, 142238397/10000000, ⟨93178030116281, 52285383751736, 321655329/10000000, 80413833/2500000, 157938689/5000000, 167304613/5000000⟩⟩,
⟨1504302, 1912343, 71119197/5000000, 144638399/10000000, ⟨82641491369967, 52285383751736, 10014229/312500, 320455331/10000000, 157938689/5000000, 333484129/10000000⟩⟩,
⟨1912343, 2431065, 36159599/2500000, 147038401/10000000, ⟨73296418780967, 52285383751736, 319255327/10000000, 31925533/1000000, 157938689/5000000, 166177373/5000000⟩⟩,
⟨2431065, 3090489, 73519199/5000000, 93399/6250, ⟨65008095074599, 52285383751736, 9939229/312500, 318055331/10000000, 157938689/5000000, 41402633/1250000⟩⟩,
⟨3090489, 3928781, 149438397/10000000, 151838399/10000000, ⟨57657011855071, 52285383751736, 9901729/312500, 316855331/10000000, 157938689/5000000, 41260383/1250000⟩⟩,
⟨3928781, 4994460, 37959599/2500000, 96399/6250, ⟨51137179615816, 51137179615816, 9864229/312500, 315655331/10000000, 9864229/312500, 2569776/78125⟩⟩,
⟨4994460, 6349203, 154238397/10000000, 97899/6250, ⟨45354609789187, 45354609789187, 9826729/312500, 314455331/10000000, 9826729/312500, 2560401/78125⟩⟩,
⟨6349203, 8071420, 156638397/10000000, 159038401/10000000, ⟨40225927627566, 40225927627566, 313255327/10000000, 31325533/1000000, 313255327/10000000, 326531327/10000000⟩⟩,
⟨8071420, 10260785, 79519199/5000000, 161438401/10000000, ⟨35677198718970, 35677198718970, 9751729/312500, 312055331/10000000, 9751729/312500, 2541651/78125⟩⟩,
⟨10260785, 13044015, 80719199/5000000, 163838401/10000000, ⟨31642835713956, 31642835713956, 310855327/10000000, 31085533/1000000, 310855327/10000000, 324131327/10000000⟩⟩,
⟨13044015, 16582193, 81919199/5000000, 166238401/10000000, ⟨28064677658146, 28064677658146, 309655327/10000000, 30965533/1000000, 309655327/10000000, 322931327/10000000⟩⟩,
⟨16582193, 21080099, 83119199/5000000, 168638401/10000000, ⟨24891136024208, 24891136024208, 308455327/10000000, 30845533/1000000, 308455327/10000000, 321731327/10000000⟩⟩,
⟨21080099, 26798058, 84319199/5000000, 171038401/10000000, ⟨22076457209268, 22076457209268, 307255327/10000000, 30725533/1000000, 307255327/10000000, 320531327/10000000⟩⟩,
⟨26798058, 34067009, 85519199/5000000, 173438401/10000000, ⟨19580060914823, 19580060914823, 306055327/10000000, 30605533/1000000, 306055327/10000000, 319331327/10000000⟩⟩,
⟨34067009, 43307656, 86719199/5000000, 175838401/10000000, ⟨17365956226693, 17365956226693, 304855327/10000000, 30485533/1000000, 304855327/10000000, 318131327/10000000⟩⟩,
⟨43307656, 55054821, 87919199/5000000, 178238401/10000000, ⟨15402221465540, 15402221465540, 303655327/10000000, 30365533/1000000, 303655327/10000000, 316931327/10000000⟩⟩,
⟨55054821, 82132142, 89119199/5000000, 182238401/10000000, ⟨12610272355912, 12610272355912, 301655327/10000000, 30165533/1000000, 301655327/10000000, 314931327/10000000⟩⟩,
⟨82132142, 143786482, 91119199/5000000, 187838401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨143786482, 375526650, 93919199/5000000, 197438401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨375526650, 2014909261, 98719199/5000000, 214238401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2014909261, 53547770554, 107119199/5000000, 247038401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨53547770554, 52285383751735, 123519199/5000000, 315877381/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨39277453/1000000,[]⟩,⟨193596001/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2307 bins2 (restrictWindow PackedActualS8Row218.row (219) (439/2)) (439/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨124885627962838352, 56195404656395, 196830873/5000000, 393661749/10000000, 1978741/62500, 39500859/1000000⟩, ⟨267278033, 2348, 97018999/5000000, 194038001/10000000, 7761319/1000000, 64883407/5000000⟩, 0, 1/20, 738554583258610053602603027592367449404486115689245341036888640383/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2348, 3234, 7761319/1000000, 2525461/312500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3234, 4453, 80814749/10000000, 16802667/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4453, 6133, 21003333/2500000, 17442879/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6133, 8446, 10901799/1250000, 22603621/2500000, ⟨1358898200093705, 56195404656396, 69690901/2000000, 87113627/2500000, 1978741/62500, 358757181/10000000⟩⟩,
⟨8446, 11632, 90414481/10000000, 93615153/10000000, ⟨1157937890159947, 56195404656396, 34685417/1000000, 346854173/10000000, 1978741/62500, 44671853/1250000⟩⟩,
⟨11632, 16018, 1872303/200000, 19362937/2000000, ⟨986752686091022, 56195404656396, 86313601/2500000, 345254407/10000000, 1978741/62500, 355985893/10000000⟩⟩,
⟨16018, 20363, 48407341/5000000, 396859/40000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨20363, 25887, 99214747/10000000, 101614963/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨25887, 32909, 1270187/125000, 13001877/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨32909, 41836, 104015013/10000000, 53207563/5000000, ⟨610572703677822, 56195404656396, 340454183/10000000, 170227093/5000000, 1978741/62500, 87943897/2500000⟩⟩,
⟨41836, 53184, 106415123/10000000, 10881513/1000000, ⟨541529304386022, 56195404656396, 339254181/10000000, 42406773/1250000, 1978741/62500, 350712977/10000000⟩⟩,
⟨53184, 67610, 108815127/10000000, 111215113/10000000, ⟨480293814941779, 56195404656396, 33805419/1000000, 338054193/10000000, 1978741/62500, 349646317/10000000⟩⟩,
⟨67610, 85949, 11121511/1000000, 22723019/2000000, ⟨425982784339725, 56195404656396, 336854199/10000000, 168427101/5000000, 1978741/62500, 10892987/312500⟩⟩,
⟨85949, 109263, 28403773/2500000, 29003783/2500000, ⟨377812133833644, 56195404656396, 16782709/500000, 335654183/10000000, 1978741/62500, 173750369/5000000⟩⟩,
⟨109263, 138901, 116015129/10000000, 118415169/10000000, ⟨335088694696536, 56195404656396, 167227081/5000000, 66890833/2000000, 1978741/62500, 346421793/10000000⟩⟩,
⟨138901, 176578, 59207583/5000000, 120815181/10000000, ⟨297196824808508, 56195404656396, 83313539/2500000, 333254159/10000000, 1978741/62500, 345338743/10000000⟩⟩,
⟨176578, 224475, 60407589/5000000, 61607599/5000000, ⟨263589721861168, 56195404656396, 83013537/2500000, 332054151/10000000, 1978741/62500, 172125781/5000000⟩⟩,
⟨224475, 285363, 24643039/2000000, 5024607/400000, ⟨233783378719166, 56195404656396, 330854159/10000000, 165427081/5000000, 1978741/62500, 68632051/2000000⟩⟩,
⟨285363, 362768, 31403793/2500000, 128015189/10000000, ⟨207347105251456, 56195404656396, 41206769/1250000, 65930831/2000000, 1978741/62500, 171032387/5000000⟩⟩,
⟨362768, 461169, 64007593/5000000, 163019/12500, ⟨183900287794647, 56195404656396, 328454147/10000000, 6569083/200000, 1978741/62500, 340965123/10000000⟩⟩,
⟨461169, 586260, 130415197/10000000, 33203797/2500000, ⟨163105020854794, 56195404656396, 327254153/10000000, 81813539/2500000, 1978741/62500, 67972259/2000000⟩⟩,
⟨586260, 745283, 26563037/2000000, 67607597/5000000, ⟨144661130409218, 56195404656396, 326054149/10000000, 40756769/1250000, 1978741/62500, 42344157/1250000⟩⟩,
⟨745283, 947441, 135215191/10000000, 137615201/10000000, ⟨128302871011972, 56195404656396, 162427073/5000000, 324854149/10000000, 1978741/62500, 337641003/10000000⟩⟩,
⟨947441, 1204433, 68807599/5000000, 35003799/2500000, ⟨113794465138598, 56195404656396, 80913537/2500000, 323654151/10000000, 1978741/62500, 336524523/10000000⟩⟩,
⟨1204433, 1531135, 140015193/10000000, 178019/12500, ⟨100926617860363, 56195404656396, 322454147/10000000, 6449083/200000, 1978741/62500, 67080759/2000000⟩⟩,
⟨1531135, 1946454, 142415197/10000000, 181019/12500, ⟨89513881547578, 56195404656396, 321254147/10000000, 6425083/200000, 1978741/62500, 334278807/10000000⟩⟩,
⟨1946454, 2474428, 144815197/10000000, 184019/12500, ⟨79391690812391, 56195404656396, 320054147/10000000, 6401083/200000, 1978741/62500, 333149543/10000000⟩⟩,
⟨2474428, 3145615, 147215197/10000000, 149615201/10000000, ⟨70414107407236, 56195404656396, 159427073/5000000, 318854149/10000000, 1978741/62500, 332015987/10000000⟩⟩,
⟨3145615, 3998860, 74807599/5000000, 190019/12500, ⟨62451713984824, 56195404656396, 158827073/5000000, 317654149/10000000, 1978741/62500, 105881/3200⟩⟩,
⟨3998860, 5083547, 152015197/10000000, 193019/12500, ⟨55389703496413, 55389703496413, 316454147/10000000, 6329083/200000, 316454147/10000000, 329730147/10000000⟩⟩,
⟨5083547, 6462456, 154415197/10000000, 156815201/10000000, ⟨49126255470202, 49126255470202, 157627073/5000000, 315254149/10000000, 157627073/5000000, 164265073/5000000⟩⟩,
⟨6462456, 8215391, 78407599/5000000, 159215201/10000000, ⟨43571081809487, 43571081809487, 157027073/5000000, 314054149/10000000, 157027073/5000000, 163665073/5000000⟩⟩,
⟨8215391, 10443809, 79607599/5000000, 161615201/10000000, ⟨38644082589063, 38644082589063, 156427073/5000000, 312854149/10000000, 156427073/5000000, 163065073/5000000⟩⟩,
⟨10443809, 13276684, 80807599/5000000, 164015201/10000000, ⟨34274225725308, 34274225725308, 155827073/5000000, 311654149/10000000, 155827073/5000000, 162465073/5000000⟩⟩,
⟨13276684, 16877973, 82007599/5000000, 166415201/10000000, ⟨30398511477246, 30398511477246, 155227073/5000000, 310454149/10000000, 155227073/5000000, 161865073/5000000⟩⟩,
⟨16877973, 21456109, 83207599/5000000, 168815201/10000000, ⟨26961060971534, 26961060971534, 154627073/5000000, 309254149/10000000, 154627073/5000000, 161265073/5000000⟩⟩,
⟨21456109, 27276061, 84407599/5000000, 171215201/10000000, ⟨23912315679934, 23912315679934, 154027073/5000000, 308054149/10000000, 154027073/5000000, 160665073/5000000⟩⟩,
⟨27276061, 34674669, 85607599/5000000, 173615201/10000000, ⟨21208321579030, 21208321579030, 153427073/5000000, 306854149/10000000, 153427073/5000000, 160065073/5000000⟩⟩,
⟨34674669, 44080144, 86807599/5000000, 176015201/10000000, ⟨18810093731067, 18810093731067, 152827073/5000000, 305654149/10000000, 152827073/5000000, 159465073/5000000⟩⟩,
⟨44080144, 56036846, 88007599/5000000, 178415201/10000000, ⟨16683056488006, 16683056488006, 152227073/5000000, 304454149/10000000, 152227073/5000000, 158865073/5000000⟩⟩,
⟨56036846, 83597151, 89207599/5000000, 182415201/10000000, ⟨13658931389055, 13658931389055, 151227073/5000000, 302454149/10000000, 151227073/5000000, 157865073/5000000⟩⟩,
⟨83597151, 146351233, 91207599/5000000, 188015201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨146351233, 382225000, 94007599/5000000, 197615201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨382225000, 2221658886, 98807599/5000000, 215215201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2221658886, 59042301587, 107607599/5000000, 248015201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨59042301587, 56195404656395, 124007599/5000000, 316598563/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨393661749/10000000,[]⟩,⟨194038001/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2348 bins3 (restrictWindow PackedActualS8Row218.row (439/2) (220)) (220) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2227 bins0) (.leaf rules1 v1 2266 bins1)) (.split (.leaf rules2 v2 2307 bins2) (.leaf rules3 v3 2348 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job8 entry :=
  priceJob pe _ _ _ 220 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 30).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row218.row 218 220) 220 entry=true
    exact (windowNode PackedActualS8Row218.row (218) (219) (220) entry (.split (.leaf rules0 v0 2227 bins0) (.leaf rules1 v1 2266 bins1)) (.split (.leaf rules2 v2 2307 bins2) (.leaf rules3 v3 2348 bins3)) (by decide +kernel) (windowNode PackedActualS8Row218.row (218) (437/2) (219) entry (.leaf rules0 v0 2227 bins0) (.leaf rules1 v1 2266 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row218.row (219) (439/2) (220) entry (.leaf rules2 v2 2307 bins2) (.leaf rules3 v3 2348 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon218J8K0End5MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon218J8K12End17MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨899/3200, 181/640, 1957763745303/1000000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨77376469067606016, 67765545280270, 38887459/1000000, 388874593/10000000, 79617687/2500000, 195962333/5000000⟩, ⟨234086204, 2227, 96355999/5000000, 192712001/10000000, 15416821/2000000, 128848023/10000000⟩, 0, 1/20, 192393194738865395703716891276472766506846811232318412105981100873/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2227, 3599, 15416821/2000000, 16376823/2000000, ⟨1289786967313868, 67765545280271, 347932533/10000000, 43491567/1250000, 79617687/2500000, 358573741/10000000⟩⟩,
⟨3599, 5369, 5117757/625000, 85883971/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5369, 8010, 1341937/156250, 44942231/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨8010, 11949, 89884459/10000000, 9388403/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨11949, 17827, 93884027/10000000, 12235587/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨17827, 26595, 97884693/10000000, 101884787/10000000, ⟨474470166514347, 67765545280271, 337932197/10000000, 1689661/50000, 79617687/2500000, 174872669/5000000⟩⟩,
⟨26595, 39675, 6367799/625000, 105884767/10000000, ⟨388463697783648, 67765545280271, 335932207/10000000, 33593221/1000000, 79617687/2500000, 173973011/5000000⟩⟩,
⟨39675, 54637, 26471191/2500000, 109084667/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨54637, 75243, 13635583/1250000, 112284783/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨75243, 103619, 5614239/500000, 115484761/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨103619, 142697, 57742379/5000000, 118684789/10000000, ⟨204833735983516, 67765545280271, 82383049/2500000, 329532199/10000000, 79617687/2500000, 342111359/10000000⟩⟩,
⟨142697, 196512, 59342393/5000000, 121884789/10000000, ⟨174547796149992, 67765545280271, 81983049/2500000, 327932199/10000000, 79617687/2500000, 340634231/10000000⟩⟩,
⟨196512, 270622, 60942393/5000000, 7817799/625000, ⟨148739856429080, 67765545280271, 163166099/5000000, 326332201/10000000, 79617687/2500000, 339149651/10000000⟩⟩,
⟨270622, 344028, 125084781/10000000, 25496957/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨344028, 437346, 63742391/5000000, 129884801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨437346, 555975, 64942399/5000000, 33071197/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨555975, 706783, 26456957/2000000, 134684791/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨706783, 898498, 33671197/2500000, 137084799/10000000, ⟨81630104081732, 67765545280271, 320332191/10000000, 160166097/5000000, 79617687/2500000, 83378869/2500000⟩⟩,
⟨898498, 1142215, 34271199/2500000, 139484801/10000000, ⟨72399401827161, 67765545280271, 31913219/1000000, 319132193/10000000, 79617687/2500000, 332375839/10000000⟩⟩,
⟨1142215, 1452039, 69742399/5000000, 28376959/2000000, ⟨64212527842042, 64212527842042, 317932193/10000000, 79483049/2500000, 317932193/10000000, 331208193/10000000⟩⟩,
⟨1452039, 1845904, 17735599/1250000, 72142399/5000000, ⟨56951393131813, 56951393131813, 316732191/10000000, 158366097/5000000, 316732191/10000000, 330008191/10000000⟩⟩,
⟨1845904, 2346604, 28856959/2000000, 146684799/10000000, ⟨50511353301176, 50511353301176, 315532191/10000000, 157766097/5000000, 315532191/10000000, 328808191/10000000⟩⟩,
⟨2346604, 2983119, 36671199/2500000, 149084801/10000000, ⟨44799546581783, 44799546581783, 31433219/1000000, 314332193/10000000, 31433219/1000000, 32760819/1000000⟩⟩,
⟨2983119, 3792287, 74542399/5000000, 47339/3125, ⟨39733636007286, 39733636007286, 31313219/1000000, 313132193/10000000, 31313219/1000000, 32640819/1000000⟩⟩,
⟨3792287, 4450290, 151484797/10000000, 47839/3125, ⟨36678768983856, 36678768983856, 312332191/10000000, 156166097/5000000, 312332191/10000000, 325608191/10000000⟩⟩,
⟨4450290, 5222464, 153084797/10000000, 48339/3125, ⟨33858770222607, 33858770222607, 31153219/1000000, 311532193/10000000, 31153219/1000000, 32480819/1000000⟩⟩,
⟨5222464, 6128619, 154684797/10000000, 156284801/10000000, ⟨31255582418336, 31255582418336, 31073219/1000000, 310732193/10000000, 31073219/1000000, 32400819/1000000⟩⟩,
⟨6128619, 7192001, 78142399/5000000, 157884801/10000000, ⟨28852539087656, 28852539087656, 30993219/1000000, 309932193/10000000, 30993219/1000000, 32320819/1000000⟩⟩,
⟨7192001, 8439891, 78942399/5000000, 159484801/10000000, ⟨26634251030956, 26634251030956, 30913219/1000000, 309132193/10000000, 30913219/1000000, 32240819/1000000⟩⟩,
⟨8439891, 9904304, 79742399/5000000, 161084801/10000000, ⟨24586512299969, 24586512299969, 30833219/1000000, 308332193/10000000, 30833219/1000000, 32160819/1000000⟩⟩,
⟨9904304, 11622808, 80542399/5000000, 162684801/10000000, ⟨22696211808570, 22696211808570, 30753219/1000000, 307532193/10000000, 30753219/1000000, 32080819/1000000⟩⟩,
⟨11622808, 13639492, 81342399/5000000, 164284801/10000000, ⟨20951243767825, 20951243767825, 30673219/1000000, 306732193/10000000, 30673219/1000000, 32000819/1000000⟩⟩,
⟨13639492, 16006092, 82142399/5000000, 165884801/10000000, ⟨19340435681863, 19340435681863, 30593219/1000000, 305932193/10000000, 30593219/1000000, 31920819/1000000⟩⟩,
⟨16006092, 18783323, 82942399/5000000, 167484801/10000000, ⟨17853472307104, 17853472307104, 30513219/1000000, 305132193/10000000, 30513219/1000000, 31840819/1000000⟩⟩,
⟨18783323, 22042434, 83742399/5000000, 169084801/10000000, ⟨16480832026950, 16480832026950, 30433219/1000000, 304332193/10000000, 30433219/1000000, 31760819/1000000⟩⟩,
⟨22042434, 28021426, 84542399/5000000, 171484801/10000000, ⟨14617186606703, 14617186606703, 30313219/1000000, 303132193/10000000, 30313219/1000000, 31640819/1000000⟩⟩,
⟨28021426, 35622214, 85742399/5000000, 173884801/10000000, ⟨12964281527573, 12964281527573, 30193219/1000000, 301932193/10000000, 30193219/1000000, 31520819/1000000⟩⟩,
⟨35622214, 53142099, 86942399/5000000, 177884801/10000000, ⟨10614255941220, 10614255941220, 29993219/1000000, 299932193/10000000, 29993219/1000000, 31320819/1000000⟩⟩,
⟨53142099, 100782974, 88942399/5000000, 184284801/10000000, ⟨7707531755429, 7707531755429, 29673219/1000000, 296732193/10000000, 29673219/1000000, 31000819/1000000⟩⟩,
⟨100782974, 285136907, 92142399/5000000, 194684801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨285136907, 1795375447, 97342399/5000000, 213084801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1795375447, 51687406459, 106542399/5000000, 246684801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨51687406459, 67765545280270, 123342399/5000000, 318470751/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨388874593/10000000,[]⟩,⟨192712001/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2227 bins0 (restrictWindow PackedActualS8Row218.row (218) (437/2)) (437/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨84513990791835008, 72900655742584, 389756933/10000000, 48719617/1250000, 159600593/5000000, 392792649/10000000⟩, ⟨244664881, 2266, 96576999/5000000, 193154001/10000000, 77257713/10000000, 32287299/2500000⟩, 0, 1/20, 1612687805185287678890507129015155349122092442162436932028073418049/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2266, 3663, 77257713/10000000, 82060379/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3663, 5920, 10257547/1250000, 86860919/10000000, ⟨1098418291530612, 72900655742585, 13853059/400000, 173163239/5000000, 159600593/5000000, 71454319/2000000⟩⟩,
⟨5920, 8832, 21715229/2500000, 90861369/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨8832, 13176, 45430683/5000000, 23715381/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨13176, 19656, 94861521/10000000, 98861381/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨19656, 29323, 49430689/5000000, 25715319/2500000, ⟨493542332896342, 72900655742585, 42290787/1250000, 338326299/10000000, 159600593/5000000, 14007087/400000⟩⟩,
⟨29323, 43746, 102861273/10000000, 26715389/2500000, ⟨404072631047589, 72900655742585, 84081539/2500000, 336326159/10000000, 159600593/5000000, 21773461/625000⟩⟩,
⟨43746, 59868, 106861553/10000000, 859367/78125, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨59868, 82963, 109998973/10000000, 56630751/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨82963, 114251, 113261499/10000000, 29115383/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨114251, 157339, 116461529/10000000, 119661581/10000000, ⟨213064167250949, 72900655742585, 329926143/10000000, 164963073/5000000, 159600593/5000000, 171266641/5000000⟩⟩,
⟨157339, 216676, 59830789/5000000, 61430793/5000000, ⟨181561267103116, 72900655742585, 328326141/10000000, 2565048/78125, 159600593/5000000, 341054317/10000000⟩⟩,
⟨216676, 298391, 122861583/10000000, 126061601/10000000, ⟨154716185647631, 72900655742585, 326726133/10000000, 40840767/1250000, 159600593/5000000, 3395679/100000⟩⟩,
⟨298391, 379329, 63030799/5000000, 128461593/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨379329, 482222, 12846159/1000000, 163577/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨482222, 613024, 130861597/10000000, 26652319/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨613024, 779306, 16657699/1250000, 16957699/1250000, ⟨95735850494936, 72900655742585, 160963069/5000000, 321926141/10000000, 159600593/5000000, 335063653/10000000⟩⟩,
⟨779306, 990693, 135661589/10000000, 138061601/10000000, ⟨84910043348002, 72900655742585, 320726133/10000000, 40090767/1250000, 159600593/5000000, 66785391/2000000⟩⟩,
⟨990693, 1259417, 69030799/5000000, 35115399/2500000, ⟨75308471697633, 72900655742585, 39940767/1250000, 319526139/10000000, 159600593/5000000, 332785981/10000000⟩⟩,
⟨1259417, 1601033, 140461593/10000000, 71430799/5000000, ⟨66792618250123, 66792618250123, 63665227/2000000, 159163069/5000000, 63665227/2000000, 66320427/2000000⟩⟩,
⟨1601033, 2035312, 28572319/2000000, 72630799/5000000, ⟨59239735832305, 59239735832305, 63425227/2000000, 158563069/5000000, 63425227/2000000, 66080427/2000000⟩⟩,
⟨2035312, 2587389, 29052319/2000000, 184577/12500, ⟨52540928828239, 52540928828239, 157963067/5000000, 315926137/10000000, 157963067/5000000, 164601067/5000000⟩⟩,
⟨2587389, 3289216, 147661597/10000000, 150061599/10000000, ⟨46599624022148, 46599624022148, 157363067/5000000, 314726137/10000000, 157363067/5000000, 164001067/5000000⟩⟩,
⟨3289216, 4181413, 37515399/2500000, 152461599/10000000, ⟨41330159112080, 41330159112080, 156763067/5000000, 313526137/10000000, 156763067/5000000, 163401067/5000000⟩⟩,
⟨4181413, 4906934, 38115399/2500000, 192577/12500, ⟨38152543965197, 38152543965197, 156363067/5000000, 312726137/10000000, 156363067/5000000, 163001067/5000000⟩⟩,
⟨4906934, 5758341, 154061597/10000000, 155661601/10000000, ⟨35219235131911, 35219235131911, 155963067/5000000, 311926137/10000000, 155963067/5000000, 162601067/5000000⟩⟩,
⟨5758341, 6757475, 77830799/5000000, 196577/12500, ⟨32511453491471, 32511453491471, 155563067/5000000, 311126137/10000000, 155563067/5000000, 162201067/5000000⟩⟩,
⟨6757475, 7929971, 157261597/10000000, 158861601/10000000, ⟨30011852976206, 30011852976206, 155163067/5000000, 310326137/10000000, 155163067/5000000, 161801067/5000000⟩⟩,
⟨7929971, 9305907, 79430799/5000000, 160461601/10000000, ⟨27704432328406, 27704432328406, 154763067/5000000, 309526137/10000000, 154763067/5000000, 161401067/5000000⟩⟩,
⟨9305907, 10920583, 80230799/5000000, 162061601/10000000, ⟨25574414383599, 25574414383599, 154363067/5000000, 308726137/10000000, 154363067/5000000, 161001067/5000000⟩⟩,
⟨10920583, 12815423, 81030799/5000000, 163661601/10000000, ⟨23608159845245, 23608159845245, 153963067/5000000, 307926137/10000000, 153963067/5000000, 160601067/5000000⟩⟩,
⟨12815423, 15039039, 81830799/5000000, 165261601/10000000, ⟨21793077686584, 21793077686584, 307126133/10000000, 38390767/1250000, 307126133/10000000, 320402133/10000000⟩⟩,
⟨15039039, 17648476, 82630799/5000000, 166861601/10000000, ⟨20117546111360, 20117546111360, 306326133/10000000, 38290767/1250000, 306326133/10000000, 319602133/10000000⟩⟩,
⟨17648476, 20710678, 83430799/5000000, 168461601/10000000, ⟨18570835862946, 18570835862946, 152763067/5000000, 305526137/10000000, 152763067/5000000, 159401067/5000000⟩⟩,
⟨20710678, 24304206, 84230799/5000000, 170061601/10000000, ⟨17143042073070, 17143042073070, 304726133/10000000, 38090767/1250000, 304726133/10000000, 318002133/10000000⟩⟩,
⟨24304206, 30896701, 85030799/5000000, 172461601/10000000, ⟨15204514417897, 15204514417897, 151763067/5000000, 303526137/10000000, 151763067/5000000, 158401067/5000000⟩⟩,
⟨30896701, 39277405, 86230799/5000000, 174861601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨39277405, 58595004, 87430799/5000000, 178861601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨58595004, 102580662, 89430799/5000000, 184461601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨102580662, 290222956, 92230799/5000000, 194861601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨290222956, 1827399947, 97430799/5000000, 213261601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1827399947, 52609365911, 106630799/5000000, 246861601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨52609365911, 72900655742584, 123430799/5000000, 319201189/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨48719617/1250000,[]⟩,⟨193154001/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2266 bins1 (restrictWindow PackedActualS8Row218.row (437/2) (219)) (219) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨92309906689095856, 78424892557399, 390639277/10000000, 4882991/125000, 319931623/10000000, 39366063/1000000⟩, ⟨255721622, 2307, 96797999/5000000, 193596001/10000000, 77437031/10000000, 64730493/5000000⟩, 0, 1/20, 337948798101119572780407592575185762960273852850237527803255768301/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2307, 3728, 77437031/10000000, 82236273/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3728, 6002, 8223627/1000000, 43499241/5000000, ⟨1191517201335148, 78424892557400, 347140037/10000000, 8678501/250000, 319931623/10000000, 89519997/2500000⟩⟩,
⟨6002, 8989, 86998479/10000000, 9103757/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨8989, 13411, 91037567/10000000, 95038307/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨13411, 20007, 2969947/312500, 12379797/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨20007, 29847, 99038373/10000000, 51519199/5000000, ⟨534315741537111, 78424892557400, 339120079/10000000, 169560041/5000000, 319931623/10000000, 43870961/1250000⟩⟩,
⟨29847, 41103, 20607679/2000000, 21247673/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨41103, 59868, 53119181/5000000, 859367/78125, ⟨377268840210270, 78424892557400, 33563979/1000000, 335639793/10000000, 319931623/10000000, 347825081/10000000⟩⟩,
⟨59868, 84443, 109998973/10000000, 56719161/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨84443, 116289, 113438319/10000000, 116638339/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨116289, 160145, 911237/78125, 119838351/10000000, ⟨230670267927703, 78424892557400, 165360051/5000000, 66144021/2000000, 319931623/10000000, 68664761/2000000⟩⟩,
⟨160145, 220541, 29959587/2500000, 12303839/1000000, ⟨196563846542716, 78424892557400, 329120083/10000000, 164560043/5000000, 319931623/10000000, 21365303/625000⟩⟩,
⟨220541, 303713, 123038387/10000000, 63119193/5000000, ⟨167500697993500, 78424892557400, 65504017/2000000, 40940011/1250000, 319931623/10000000, 170179241/5000000⟩⟩,
⟨303713, 386095, 126238383/10000000, 128638389/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨386095, 490823, 64319193/5000000, 13103839/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨490823, 623959, 131038387/10000000, 133438401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨623959, 793207, 66719199/5000000, 135838397/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨793207, 1008364, 67919197/5000000, 138238399/10000000, ⟨91926271532266, 78424892557400, 160760039/5000000, 321520081/10000000, 319931623/10000000, 4183973/125000⟩⟩,
⟨1008364, 1281882, 34559599/2500000, 87899/6250, ⟨81531285020234, 78424892557400, 160160039/5000000, 320320081/10000000, 319931623/10000000, 66715391/2000000⟩⟩,
⟨1281882, 1629591, 140638397/10000000, 71519199/5000000, ⟨72311771864582, 72311771864582, 319120079/10000000, 159560041/5000000, 319120079/10000000, 332396079/10000000⟩⟩,
⟨1629591, 2071616, 28607679/2000000, 145438397/10000000, ⟨64134790977224, 64134790977224, 317920079/10000000, 158960041/5000000, 317920079/10000000, 331196079/10000000⟩⟩,
⟨2071616, 2633541, 72719197/5000000, 92399/6250, ⟨56882446884392, 56882446884392, 158360039/5000000, 316720081/10000000, 158360039/5000000, 164998039/5000000⟩⟩,
⟨2633541, 3347887, 147838397/10000000, 150238401/10000000, ⟨50450202813284, 50450202813284, 315520077/10000000, 3944001/125000, 315520077/10000000, 328796077/10000000⟩⟩,
⟨3347887, 4255998, 75119199/5000000, 95399/6250, ⟨44745318561664, 44745318561664, 157160039/5000000, 314320081/10000000, 157160039/5000000, 163798039/5000000⟩⟩,
⟨4255998, 4994460, 152638397/10000000, 96399/6250, ⟨41305134657408, 41305134657408, 156760039/5000000, 313520081/10000000, 156760039/5000000, 163398039/5000000⟩⟩,
⟨4994460, 5861053, 154238397/10000000, 97399/6250, ⟨38129445332631, 38129445332631, 156360039/5000000, 312720081/10000000, 156360039/5000000, 162998039/5000000⟩⟩,
⟨5861053, 6878010, 155838397/10000000, 157438401/10000000, ⟨35197912758011, 35197912758011, 155960039/5000000, 311920081/10000000, 155960039/5000000, 162598039/5000000⟩⟩,
⟨6878010, 8071420, 78719199/5000000, 159038401/10000000, ⟨32491767630882, 32491767630882, 311120077/10000000, 3889001/125000, 311120077/10000000, 324396077/10000000⟩⟩,
⟨8071420, 9471899, 79519199/5000000, 160638401/10000000, ⟨29993682004099, 29993682004099, 310320077/10000000, 3879001/125000, 310320077/10000000, 323596077/10000000⟩⟩,
⟨9471899, 11115376, 80319199/5000000, 162238401/10000000, ⟨27687658701083, 27687658701083, 309520077/10000000, 3869001/125000, 309520077/10000000, 322796077/10000000⟩⟩,
⟨11115376, 13044015, 81119199/5000000, 163838401/10000000, ⟨25558929920002, 25558929920002, 308720077/10000000, 3859001/125000, 308720077/10000000, 321996077/10000000⟩⟩,
⟨13044015, 15307293, 81919199/5000000, 165438401/10000000, ⟨23593866316565, 23593866316565, 307920077/10000000, 3849001/125000, 307920077/10000000, 321196077/10000000⟩⟩,
⟨15307293, 17963275, 82719199/5000000, 167038401/10000000, ⟨21779883514241, 21779883514241, 307120077/10000000, 3839001/125000, 307120077/10000000, 320396077/10000000⟩⟩,
⟨17963275, 21080099, 83519199/5000000, 168638401/10000000, ⟨20105366251716, 20105366251716, 306320077/10000000, 3829001/125000, 306320077/10000000, 319596077/10000000⟩⟩,
⟨21080099, 24737725, 84319199/5000000, 170238401/10000000, ⟨18559592363873, 18559592363873, 305520077/10000000, 3819001/125000, 305520077/10000000, 318796077/10000000⟩⟩,
⟨24737725, 31447813, 85119199/5000000, 172638401/10000000, ⟨16460881473403, 16460881473403, 304320077/10000000, 3804001/125000, 304320077/10000000, 317596077/10000000⟩⟩,
⟨31447813, 39978005, 86319199/5000000, 175038401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨39978005, 59640176, 87519199/5000000, 179038401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨59640176, 104410416, 89519199/5000000, 184638401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨104410416, 295399725, 92319199/5000000, 195038401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨295399725, 1859995676, 97519199/5000000, 213438401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1859995676, 58007607344, 106719199/5000000, 247838401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨58007607344, 78424892557399, 123919199/5000000, 159965813/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨4882991/125000,[]⟩,⟨193596001/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2307 bins2 (restrictWindow PackedActualS8Row218.row (219) (439/2)) (439/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨100824949728592832, 84367742786255, 391521621/10000000, 48940203/1250000, 320662061/10000000, 394528609/10000000⟩, ⟨267278033, 2348, 97018999/5000000, 194038001/10000000, 7761319/1000000, 64883407/5000000⟩, 0, 1/20, 1133108489028296218647685617907521326707223006466745901790708330411/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2348, 3795, 7761319/1000000, 41207199/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3795, 6002, 16482879/2000000, 43499241/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6002, 9150, 86998479/10000000, 91215093/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9150, 13650, 9121509/1000000, 1904299/200000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨13650, 20363, 95214947/10000000, 396859/40000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨20363, 30379, 99214747/10000000, 10321507/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨30379, 41836, 103215067/10000000, 53207563/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨41836, 59874, 106415123/10000000, 54999989/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨59874, 85949, 4399999/400000, 22723019/2000000, ⟨343912214054597, 84367742786256, 167357037/5000000, 334714077/10000000, 320662061/10000000, 347050077/10000000⟩⟩,
⟨85949, 118364, 28403773/2500000, 116815201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨118364, 163002, 58407599/5000000, 120015179/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨163002, 224475, 15001897/1250000, 61607599/5000000, ⟨212806076160615, 84367742786256, 329914023/10000000, 164957013/5000000, 320662061/10000000, 342635381/10000000⟩⟩,
⟨224475, 309130, 24643039/2000000, 126415173/10000000, ⟨181341597473353, 84367742786256, 65662807/2000000, 164157019/5000000, 320662061/10000000, 68229813/2000000⟩⟩,
⟨309130, 392982, 12641517/1000000, 16101899/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨392982, 499578, 128815189/10000000, 16401899/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨499578, 635088, 131215189/10000000, 13361519/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨635088, 807356, 133615187/10000000, 136015201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨807356, 1026350, 68007599/5000000, 27683039/2000000, ⟨99522269437875, 84367742786256, 40289253/1250000, 322314027/10000000, 320662061/10000000, 41938591/1250000⟩⟩,
⟨1026350, 1304747, 17301899/1250000, 140815199/10000000, ⟨88268319973305, 84367742786256, 160557011/5000000, 12844561/400000, 320662061/10000000, 83591983/2500000⟩⟩,
⟨1304747, 1658658, 35203799/2500000, 28643039/2000000, ⟨78286989055924, 78286989055924, 39989253/1250000, 319914027/10000000, 39989253/1250000, 41648753/1250000⟩⟩,
⟨1658658, 2108568, 17901899/1250000, 72807599/5000000, ⟨69434323495139, 69434323495139, 318714023/10000000, 159357013/5000000, 318714023/10000000, 331990023/10000000⟩⟩,
⟨2108568, 2680516, 29123039/2000000, 185019/12500, ⟨61582712228318, 61582712228318, 158757011/5000000, 12700561/400000, 158757011/5000000, 165395011/5000000⟩⟩,
⟨2680516, 3407604, 148015197/10000000, 150415201/10000000, ⟨54618963518687, 54618963518687, 316314021/10000000, 39539253/1250000, 316314021/10000000, 329590021/10000000⟩⟩,
⟨3407604, 4331913, 75207599/5000000, 191019/12500, ⟨48442678833021, 48442678833021, 157557011/5000000, 12604561/400000, 157557011/5000000, 164195011/5000000⟩⟩,
⟨4331913, 5083547, 152815197/10000000, 193019/12500, ⟨44718228683362, 44718228683362, 157157011/5000000, 12572561/400000, 157157011/5000000, 163795011/5000000⟩⟩,
⟨5083547, 5965598, 154415197/10000000, 195019/12500, ⟨41280126729352, 41280126729352, 156757011/5000000, 12540561/400000, 156757011/5000000, 163395011/5000000⟩⟩,
⟨5965598, 7000695, 156015197/10000000, 157615201/10000000, ⟨38106357328844, 38106357328844, 312714021/10000000, 39089253/1250000, 312714021/10000000, 325990021/10000000⟩⟩,
⟨7000695, 8215391, 78807599/5000000, 159215201/10000000, ⟨35176602822297, 35176602822297, 311914021/10000000, 38989253/1250000, 311914021/10000000, 325190021/10000000⟩⟩,
⟨8215391, 9640851, 79607599/5000000, 160815201/10000000, ⟨32472096482726, 32472096482726, 311114021/10000000, 38889253/1250000, 311114021/10000000, 324390021/10000000⟩⟩,
⟨9640851, 11313644, 80407599/5000000, 162415201/10000000, ⟨29975522341483, 29975522341483, 310314021/10000000, 38789253/1250000, 310314021/10000000, 323590021/10000000⟩⟩,
⟨11313644, 13276684, 81207599/5000000, 164015201/10000000, ⟨27670894898882, 27670894898882, 309514021/10000000, 38689253/1250000, 309514021/10000000, 322790021/10000000⟩⟩,
⟨13276684, 15580333, 82007599/5000000, 165615201/10000000, ⟨25543455404176, 25543455404176, 308714021/10000000, 38589253/1250000, 308714021/10000000, 321990021/10000000⟩⟩,
⟨15580333, 18283690, 82807599/5000000, 167215201/10000000, ⟨23579581322983, 23579581322983, 307914021/10000000, 38489253/1250000, 307914021/10000000, 321190021/10000000⟩⟩,
⟨18283690, 21456109, 83607599/5000000, 168815201/10000000, ⟨21766696948453, 21766696948453, 307114021/10000000, 38389253/1250000, 307114021/10000000, 320390021/10000000⟩⟩,
⟨21456109, 25178978, 84407599/5000000, 170415201/10000000, ⟨20093193425069, 20093193425069, 306314021/10000000, 38289253/1250000, 306314021/10000000, 319590021/10000000⟩⟩,
⟨25178978, 32008754, 85207599/5000000, 172815201/10000000, ⟨17821063995743, 17821063995743, 305114021/10000000, 38139253/1250000, 305114021/10000000, 318390021/10000000⟩⟩,
⟨32008754, 40691101, 86407599/5000000, 175215201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨40691101, 60703990, 87607599/5000000, 179215201/10000000, ⟨12940748452823, 12940748452823, 301914021/10000000, 37739253/1250000, 301914021/10000000, 315190021/10000000⟩⟩,
⟨60703990, 115123957, 89607599/5000000, 185615201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨115123957, 325710660, 92807599/5000000, 196015201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨325710660, 1893172821, 98007599/5000000, 213615201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1893172821, 59042301587, 106807599/5000000, 248015201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨59042301587, 84367742786255, 124007599/5000000, 20041379/625000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨48940203/1250000,[]⟩,⟨194038001/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2348 bins3 (restrictWindow PackedActualS8Row218.row (439/2) (220)) (220) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2227 bins0) (.leaf rules1 v1 2266 bins1)) (.split (.leaf rules2 v2 2307 bins2) (.leaf rules3 v3 2348 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job8 entry :=
  priceJob pe _ _ _ 220 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 30).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row218.row 218 220) 220 entry=true
    exact (windowNode PackedActualS8Row218.row (218) (219) (220) entry (.split (.leaf rules0 v0 2227 bins0) (.leaf rules1 v1 2266 bins1)) (.split (.leaf rules2 v2 2307 bins2) (.leaf rules3 v3 2348 bins3)) (by decide +kernel) (windowNode PackedActualS8Row218.row (218) (437/2) (219) entry (.leaf rules0 v0 2227 bins0) (.leaf rules1 v1 2266 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row218.row (219) (439/2) (220) entry (.leaf rules2 v2 2307 bins2) (.leaf rules3 v3 2348 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon218J8K12End17MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon218J8K18End23MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨181/640, 911/3200, 1953381843311/1000000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨69575167658330664, 83814320681181, 605956/15625, 387811843/10000000, 40074531/1250000, 195833089/5000000⟩, ⟨234086204, 2227, 96355999/5000000, 192712001/10000000, 15416821/2000000, 128848023/10000000⟩, 0, 1/20, 594893203250545362981983090557809254361619733815784592562099653481/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2227, 3899, 15416821/2000000, 16536951/2000000, ⟨1114237174858795, 83814320681182, 346469463/10000000, 173234733/5000000, 40074531/1250000, 357577309/10000000⟩⟩,
⟨3899, 6301, 5167797/625000, 43742319/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6301, 10183, 17496927/2000000, 92284751/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨10183, 16456, 23071187/2500000, 12135557/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨16456, 26595, 97084453/10000000, 101884787/10000000, ⟨426632822380006, 83814320681182, 336869447/10000000, 6737389/200000, 40074531/1250000, 174502289/5000000⟩⟩,
⟨26595, 39675, 6367799/625000, 105884767/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨39675, 59868, 26471191/2500000, 859367/78125, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨59868, 89997, 109998973/10000000, 57037659/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨89997, 131726, 22815063/2000000, 58942397/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨131726, 181403, 117884791/10000000, 24216953/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨181403, 249816, 60542381/5000000, 124284801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨249816, 344028, 62142399/5000000, 25496957/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨344028, 473771, 63742391/5000000, 26136959/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨473771, 652443, 16335599/1250000, 16735599/1250000, ⟨86135657576195, 83814320681182, 80217361/2500000, 320869447/10000000, 40074531/1250000, 167065903/5000000⟩⟩,
⟨652443, 898498, 133884789/10000000, 137084799/10000000, ⟨73399939876958, 73399939876958, 319269441/10000000, 79817361/2500000, 319269441/10000000, 332545441/10000000⟩⟩,
⟨898498, 1142215, 34271199/2500000, 139484801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1142215, 1452039, 69742399/5000000, 28376959/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1452039, 1845904, 17735599/1250000, 72142399/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1845904, 2346604, 28856959/2000000, 146684799/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2346604, 2983119, 36671199/2500000, 149084801/10000000, ⟨40282737142236, 40282737142236, 978967/31250, 313269443/10000000, 978967/31250, 2040909/62500⟩⟩,
⟨2983119, 3792287, 74542399/5000000, 47339/3125, ⟨35727585145642, 35727585145642, 975217/31250, 312069443/10000000, 975217/31250, 2033409/62500⟩⟩,
⟨3792287, 4820942, 151484797/10000000, 153884801/10000000, ⟨31687524192817, 31687524192817, 971467/31250, 310869443/10000000, 971467/31250, 2025909/62500⟩⟩,
⟨4820942, 6128619, 76942399/5000000, 156284801/10000000, ⟨28104311468574, 28104311468574, 967717/31250, 309669443/10000000, 967717/31250, 2018409/62500⟩⟩,
⟨6128619, 7791001, 78142399/5000000, 158684801/10000000, ⟨24926289315353, 24926289315353, 963967/31250, 308469443/10000000, 963967/31250, 2010909/62500⟩⟩,
⟨7791001, 9904304, 79342399/5000000, 161084801/10000000, ⟨22107634737240, 22107634737240, 960217/31250, 307269443/10000000, 960217/31250, 2003409/62500⟩⟩,
⟨9904304, 12590838, 80542399/5000000, 163484801/10000000, ⟨19607713090605, 19607713090605, 956467/31250, 306069443/10000000, 956467/31250, 1995909/62500⟩⟩,
⟨12590838, 14775485, 81742399/5000000, 165084801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨14775485, 17339193, 82542399/5000000, 166684801/10000000, ⟨16708590726546, 16708590726546, 951467/31250, 304469443/10000000, 951467/31250, 1985909/62500⟩⟩,
⟨17339193, 20347731, 83342399/5000000, 168284801/10000000, ⟨15423973406579, 15423973406579, 948967/31250, 303669443/10000000, 948967/31250, 1980909/62500⟩⟩,
⟨20347731, 25867036, 84142399/5000000, 170684801/10000000, ⟨13679837162174, 13679837162174, 945217/31250, 302469443/10000000, 945217/31250, 1973409/62500⟩⟩,
⟨25867036, 32883448, 85342399/5000000, 173084801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨32883448, 49056340, 86542399/5000000, 177084801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨49056340, 93034411, 88542399/5000000, 183484801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨93034411, 263214540, 91742399/5000000, 193884801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨263214540, 1657340423, 96942399/5000000, 212284801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1657340423, 51687406459, 106142399/5000000, 246684801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨51687406459, 83814320681181, 123342399/5000000, 320596251/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨387811843/10000000,[]⟩,⟨192712001/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2227 bins0 (restrictWindow PackedActualS8Row218.row (218) (437/2)) (437/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨75974544406325184, 90209535275613, 194345873/5000000, 388691749/10000000, 321331561/10000000, 392533159/10000000⟩, ⟨244664881, 2266, 96576999/5000000, 193154001/10000000, 77257713/10000000, 32287299/2500000⟩, 0, 1/20, 498897492651196669483376269204411240281699753455039416058597246811/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2266, 3968, 77257713/10000000, 5178761/625000, ⟨1206097098547967, 90209535275614, 347261659/10000000, 173630831/5000000, 321331561/10000000, 179183741/5000000⟩⟩,
⟨3968, 6413, 82860173/10000000, 43830413/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6413, 10364, 87660823/10000000, 92460937/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨10364, 16750, 46230467/5000000, 97261537/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨16750, 27069, 48630767/5000000, 51030723/5000000, ⟨461776681484693, 90209535275614, 10551907/312500, 337661027/10000000, 321331561/10000000, 43724183/1250000⟩⟩,
⟨27069, 40382, 102061443/10000000, 26515349/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨40382, 59868, 106061393/10000000, 859367/78125, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨59868, 89997, 109998973/10000000, 57037659/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨89997, 134075, 22815063/2000000, 29515387/2500000, ⟨207488581494645, 90209535275614, 329660973/10000000, 20603811/625000, 321331561/10000000, 2675389/78125⟩⟩,
⟨134075, 184639, 23612309/2000000, 6063079/500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨184639, 254272, 121261577/10000000, 155577/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨254272, 350165, 124461597/10000000, 127661599/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨350165, 482222, 31915399/2500000, 163577/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨482222, 664081, 130861597/10000000, 33515399/2500000, ⟨93230406329564, 90209535275614, 321660949/10000000, 40207619/1250000, 321331561/10000000, 2616568/78125⟩⟩,
⟨664081, 914524, 134061593/10000000, 137261591/10000000, ⟨79445728326615, 79445728326615, 320060951/10000000, 160030477/5000000, 320060951/10000000, 333336951/10000000⟩⟩,
⟨914524, 1259417, 34315397/2500000, 35115399/2500000, ⟨67699167600035, 67699167600035, 318460949/10000000, 39807619/1250000, 318460949/10000000, 331736949/10000000⟩⟩,
⟨1259417, 1601033, 140461593/10000000, 71430799/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1601033, 2035312, 28572319/2000000, 72630799/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2035312, 2587389, 29052319/2000000, 184577/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2587389, 3289216, 147661597/10000000, 150061599/10000000, ⟨41891113783859, 41891113783859, 313660947/10000000, 6273219/200000, 313660947/10000000, 326936947/10000000⟩⟩,
⟨3289216, 4181413, 37515399/2500000, 152461599/10000000, ⟨37154085132666, 37154085132666, 312460947/10000000, 6249219/200000, 312460947/10000000, 325736947/10000000⟩⟩,
⟨4181413, 5315618, 38115399/2500000, 193577/12500, ⟨32952716554315, 32952716554315, 311260947/10000000, 6225219/200000, 311260947/10000000, 324536947/10000000⟩⟩,
⟨5315618, 6757475, 154861597/10000000, 196577/12500, ⟨29226437467447, 29226437467447, 310060947/10000000, 6201219/200000, 310060947/10000000, 323336947/10000000⟩⟩,
⟨6757475, 8590435, 157261597/10000000, 159661601/10000000, ⟨25921523704752, 25921523704752, 154430473/5000000, 308860949/10000000, 154430473/5000000, 161068473/5000000⟩⟩,
⟨8590435, 10920583, 79830799/5000000, 162061601/10000000, ⟨22990329329475, 22990329329475, 153830473/5000000, 307660949/10000000, 153830473/5000000, 160468473/5000000⟩⟩,
⟨10920583, 13882783, 81030799/5000000, 164461601/10000000, ⟨20390592091798, 20390592091798, 153230473/5000000, 306460949/10000000, 153230473/5000000, 159868473/5000000⟩⟩,
⟨13882783, 17648476, 82230799/5000000, 166861601/10000000, ⟨18084832890550, 18084832890550, 152630473/5000000, 305260949/10000000, 152630473/5000000, 159268473/5000000⟩⟩,
⟨17648476, 20710678, 83430799/5000000, 168461601/10000000, ⟨16694405041257, 16694405041257, 152230473/5000000, 304460949/10000000, 152230473/5000000, 158868473/5000000⟩⟩,
⟨20710678, 26328432, 84230799/5000000, 170861601/10000000, ⟨14806608956521, 14806608956521, 151630473/5000000, 303260949/10000000, 151630473/5000000, 158268473/5000000⟩⟩,
⟨26328432, 33469997, 85430799/5000000, 173261601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨33469997, 49931368, 86630799/5000000, 177261601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨49931368, 94693886, 88630799/5000000, 183661601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨94693886, 267909554, 91830799/5000000, 194061601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨267909554, 1686902763, 97030799/5000000, 212461601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1686902763, 56991045730, 106230799/5000000, 247661601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨56991045730, 90209535275613, 123830799/5000000, 80332891/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨388691749/10000000,[]⟩,⟨193154001/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2266 bins1 (restrictWindow PackedActualS8Row218.row (437/2) (219)) (219) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨82962522290918912, 97092718624985, 97392913/2500000, 77914331/2000000, 322066873/10000000, 393400137/10000000⟩, ⟨255721622, 2307, 96797999/5000000, 193596001/10000000, 77437031/10000000, 64730493/5000000⟩, 0, 1/20, 209196126980141245086429372945045087504556075839839404209432059963/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2307, 4039, 77437031/10000000, 41518763/5000000, ⟨1305404245373796, 97092718624986, 34805289/1000000, 348052893/10000000, 322066873/10000000, 71831361/2000000⟩⟩,
⟨4039, 6527, 83037523/10000000, 21959257/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6527, 10549, 3513481/400000, 18527573/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨10549, 17048, 46318931/5000000, 97437883/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨17048, 27552, 2435947/250000, 51119153/5000000, ⟨499810507968695, 97092718624986, 135381/4000, 338452503/10000000, 322066873/10000000, 175291131/5000000⟩⟩,
⟨27552, 41103, 102238303/10000000, 21247673/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨41103, 61318, 53119181/5000000, 110238289/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨61318, 91476, 55119143/5000000, 114238321/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨91476, 136467, 57119159/5000000, 118238383/10000000, ⟨224578473294119, 97092718624986, 165226231/5000000, 66090493/2000000, 322066873/10000000, 85809607/2500000⟩⟩,
⟨136467, 203585, 5911919/500000, 12223839/1000000, ⟨183869230770044, 97092718624986, 164226229/5000000, 328452461/10000000, 322066873/10000000, 341373733/10000000⟩⟩,
⟨203585, 280362, 122238387/10000000, 125438371/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨280362, 386095, 3919949/312500, 128638389/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨386095, 531702, 64319193/5000000, 65919193/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨531702, 732222, 131838383/10000000, 16879799/1250000, ⟨96952845681893, 96952845681893, 322052457/10000000, 16102623/500000, 322052457/10000000, 335328457/10000000⟩⟩,
⟨732222, 1008364, 135038389/10000000, 138238399/10000000, ⟨82617734376040, 82617734376040, 320452453/10000000, 40056557/1250000, 320452453/10000000, 333728453/10000000⟩⟩,
⟨1008364, 1388646, 34559599/2500000, 141438399/10000000, ⟨70402190752211, 70402190752211, 318852453/10000000, 39856557/1250000, 318852453/10000000, 332128453/10000000⟩⟩,
⟨1388646, 1765315, 35359599/2500000, 143838399/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1765315, 2244155, 35959599/2500000, 73119199/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2244155, 2852881, 29247679/2000000, 148638401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2852881, 3626722, 74319199/5000000, 151038399/10000000, ⟨43563705549610, 43563705549610, 314052453/10000000, 39256557/1250000, 314052453/10000000, 327328453/10000000⟩⟩,
⟨3626722, 4610468, 37759599/2500000, 153438401/10000000, ⟨38637537654321, 38637537654321, 78213113/2500000, 62570491/2000000, 78213113/2500000, 81532113/2500000⟩⟩,
⟨4610468, 5861053, 76719199/5000000, 97399/6250, ⟨34268423312385, 34268423312385, 311652453/10000000, 38956557/1250000, 311652453/10000000, 324928453/10000000⟩⟩,
⟨5861053, 7450859, 155838397/10000000, 98899/6250, ⟨30393364248302, 30393364248302, 310452453/10000000, 38806557/1250000, 310452453/10000000, 323728453/10000000⟩⟩,
⟨7450859, 9471899, 158238397/10000000, 160638401/10000000, ⟨26956494715488, 26956494715488, 77313113/2500000, 61850491/2000000, 77313113/2500000, 80632113/2500000⟩⟩,
⟨9471899, 12041143, 80319199/5000000, 163038401/10000000, ⟨23908266617089, 23908266617089, 77013113/2500000, 61610491/2000000, 77013113/2500000, 80332113/2500000⟩⟩,
⟨12041143, 15307293, 81519199/5000000, 165438401/10000000, ⟨21204730135950, 21204730135950, 76713113/2500000, 61370491/2000000, 76713113/2500000, 80032113/2500000⟩⟩,
⟨15307293, 17963275, 82719199/5000000, 167038401/10000000, ⟨19574432868074, 19574432868074, 76513113/2500000, 61210491/2000000, 76513113/2500000, 79832113/2500000⟩⟩,
⟨17963275, 21080099, 83519199/5000000, 168638401/10000000, ⟨18069478733663, 18069478733663, 76313113/2500000, 61050491/2000000, 76313113/2500000, 79632113/2500000⟩⟩,
⟨21080099, 26798058, 84319199/5000000, 171038401/10000000, ⟨16026189952501, 16026189952501, 76013113/2500000, 60810491/2000000, 76013113/2500000, 79332113/2500000⟩⟩,
⟨26798058, 34067009, 85519199/5000000, 173438401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨34067009, 50822005, 86719199/5000000, 177438401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨50822005, 96382961, 88719199/5000000, 183838401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨96382961, 272688315, 91919199/5000000, 194238401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨272688315, 1716992412, 97119199/5000000, 212638401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1716992412, 58007607344, 106319199/5000000, 247838401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨58007607344, 97092718624985, 123919199/5000000, 80516719/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨77914331/2000000,[]⟩,⟨193596001/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2307 bins2 (restrictWindow PackedActualS8Row218.row (219) (439/2)) (439/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨90593239599580256, 104501103804476, 195225779/5000000, 390451561/10000000, 161401093/5000000, 197133557/5000000⟩, ⟨267278033, 2348, 97018999/5000000, 194038001/10000000, 7761319/1000000, 64883407/5000000⟩, 0, 1/20, 1403511388631930648079495319445849111391813093295019275487427767817/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2348, 4111, 7761319/1000000, 83214217/10000000, ⟨1412934572560050, 104501103804477, 6976889/200000, 348844453/10000000, 161401093/5000000, 22496651/625000⟩⟩,
⟨4111, 6644, 41607107/5000000, 11001837/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6644, 10737, 88014693/10000000, 92814511/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨10737, 17352, 23203627/2500000, 12201829/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨17352, 28043, 97614629/10000000, 20482989/2000000, ⟨540982920669320, 104501103804477, 339244087/10000000, 33924409/1000000, 161401093/5000000, 175685581/5000000⟩⟩,
⟨28043, 41836, 51207471/5000000, 53207563/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨41836, 62412, 106415123/10000000, 11041513/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨62412, 93108, 110415127/10000000, 22883031/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨93108, 138901, 7150947/625000, 118415169/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨138901, 207216, 59207583/5000000, 30603793/2500000, ⟨199014237603016, 104501103804477, 329243973/10000000, 41155497/1250000, 161401093/5000000, 342162419/10000000⟩⟩,
⟨207216, 285363, 122415169/10000000, 5024607/400000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨285363, 392982, 31403793/2500000, 16101899/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨392982, 541186, 128815189/10000000, 26403037/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨541186, 745283, 66007591/5000000, 67607597/5000000, ⟨104938579896544, 104501103804477, 161421981/5000000, 64568793/2000000, 161401093/5000000, 336117161/10000000⟩⟩,
⟨745283, 1026350, 135215191/10000000, 27683039/2000000, ⟨89422755230223, 89422755230223, 321243961/10000000, 80310991/2500000, 321243961/10000000, 334519961/10000000⟩⟩,
⟨1026350, 1413415, 17301899/1250000, 28323039/2000000, ⟨76201047643156, 76201047643156, 159821981/5000000, 63928793/2000000, 159821981/5000000, 166459981/5000000⟩⟩,
⟨1413415, 1796803, 17701899/1250000, 144015197/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1796803, 2284185, 72007597/5000000, 183019/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2284185, 2903768, 146415197/10000000, 148815199/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2903768, 3691413, 37203799/2500000, 189019/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3691413, 4692706, 151215197/10000000, 153615201/10000000, ⟨41820008530466, 41820008530466, 313643959/10000000, 156821981/5000000, 313643959/10000000, 326919959/10000000⟩⟩,
⟨4692706, 5965598, 76807599/5000000, 195019/12500, ⟨37091021831005, 37091021831005, 312443959/10000000, 156221981/5000000, 312443959/10000000, 325719959/10000000⟩⟩,
⟨5965598, 7583762, 156015197/10000000, 158415201/10000000, ⟨32896783954706, 32896783954706, 311243959/10000000, 155621981/5000000, 311243959/10000000, 324519959/10000000⟩⟩,
⟨7583762, 9640851, 79207599/5000000, 160815201/10000000, ⟨29176829989791, 29176829989791, 310043959/10000000, 155021981/5000000, 310043959/10000000, 323319959/10000000⟩⟩,
⟨9640851, 12255924, 80407599/5000000, 163215201/10000000, ⟨25877526418754, 25877526418754, 308843959/10000000, 154421981/5000000, 308843959/10000000, 322119959/10000000⟩⟩,
⟨12255924, 15580333, 81607599/5000000, 165615201/10000000, ⟨22951307011418, 22951307011418, 307643959/10000000, 153821981/5000000, 307643959/10000000, 320919959/10000000⟩⟩,
⟨15580333, 18283690, 82807599/5000000, 167215201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨18283690, 21456109, 83607599/5000000, 168815201/10000000, ⟨19557813787667, 19557813787667, 306043959/10000000, 153021981/5000000, 306043959/10000000, 319319959/10000000⟩⟩,
⟨21456109, 27276061, 84407599/5000000, 171215201/10000000, ⟨17346224534481, 17346224534481, 152421979/5000000, 304843961/10000000, 152421979/5000000, 159059979/5000000⟩⟩,
⟨27276061, 37562621, 85607599/5000000, 174415201/10000000, ⟨14781477480344, 14781477480344, 151621979/5000000, 303243961/10000000, 151621979/5000000, 158259979/5000000⟩⟩,
⟨37562621, 56036846, 87207599/5000000, 178415201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨56036846, 106272807, 89207599/5000000, 184815201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨106272807, 300668834, 92407599/5000000, 195215201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨300668834, 1893172821, 97607599/5000000, 213615201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1893172821, 63959761755, 106807599/5000000, 248815201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨63959761755, 104501103804476, 124407599/5000000, 322802189/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨390451561/10000000,[]⟩,⟨194038001/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2348 bins3 (restrictWindow PackedActualS8Row218.row (439/2) (220)) (220) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2227 bins0) (.leaf rules1 v1 2266 bins1)) (.split (.leaf rules2 v2 2307 bins2) (.leaf rules3 v3 2348 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job8 entry :=
  priceJob pe _ _ _ 220 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 30).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row218.row 218 220) 220 entry=true
    exact (windowNode PackedActualS8Row218.row (218) (219) (220) entry (.split (.leaf rules0 v0 2227 bins0) (.leaf rules1 v1 2266 bins1)) (.split (.leaf rules2 v2 2307 bins2) (.leaf rules3 v3 2348 bins3)) (by decide +kernel) (windowNode PackedActualS8Row218.row (218) (437/2) (219) entry (.leaf rules0 v0 2227 bins0) (.leaf rules1 v1 2266 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row218.row (219) (439/2) (220) entry (.leaf rules2 v2 2307 bins2) (.leaf rules3 v3 2348 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon218J8K18End23MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon218J8K24End29MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨911/3200, 917/3200, 974594989539/500000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨62560414206228456, 103663894715136, 38674909/1000000, 386749093/10000000, 80680437/2500000, 78274617/2000000⟩, ⟨234086204, 2227, 96355999/5000000, 192712001/10000000, 15416821/2000000, 128848023/10000000⟩, 0, 1/20, 2943122172312085204488033489143423957727335879699026480190637941127/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2227, 3899, 15416821/2000000, 16536951/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3899, 6825, 5167797/625000, 44141739/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6825, 11949, 3531339/400000, 9388403/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨11949, 20920, 93884027/10000000, 99484611/10000000, ⟨432532529842096, 103663894715137, 67401357/2000000, 84251697/2500000, 80680437/2500000, 349328433/10000000⟩⟩,
⟨20920, 33808, 1554447/156250, 104284529/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨33808, 54637, 52142263/5000000, 109084667/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨54637, 88298, 13635583/1250000, 113884729/10000000, ⟨210534940611541, 103663894715137, 164903363/5000000, 329806729/10000000, 80680437/2500000, 342682813/10000000⟩⟩,
⟨88298, 142697, 56942363/5000000, 118684789/10000000, ⟨165612149545642, 103663894715137, 40925837/1250000, 327406699/10000000, 80680437/2500000, 340434387/10000000⟩⟩,
⟨142697, 212879, 59342393/5000000, 61342397/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨212879, 317578, 122684791/10000000, 126684789/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨317578, 473771, 63342393/5000000, 26136959/2000000, ⟨90889848325026, 90889848325026, 321406693/10000000, 40175837/1250000, 321406693/10000000, 334682693/10000000⟩⟩,
⟨473771, 706783, 16335599/1250000, 134684791/10000000, ⟨74414328644530, 74414328644530, 63881339/2000000, 159703349/5000000, 63881339/2000000, 66536539/2000000⟩⟩,
⟨706783, 1054397, 33671197/2500000, 138684797/10000000, ⟨60925280126256, 60925280126256, 79351673/2500000, 63481339/2000000, 79351673/2500000, 82670673/2500000⟩⟩,
⟨1054397, 1452039, 69342397/5000000, 28376959/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1452039, 1999644, 17735599/1250000, 145084799/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1999644, 2753766, 36271199/2500000, 148284801/10000000, ⟨37699544134976, 37699544134976, 31260669/1000000, 312606693/10000000, 31260669/1000000, 32588269/1000000⟩⟩,
⟨2753766, 3792287, 74142399/5000000, 47339/3125, ⟨32125434986746, 32125434986746, 31100669/1000000, 311006693/10000000, 31100669/1000000, 32428269/1000000⟩⟩,
⟨3792287, 5222464, 151484797/10000000, 48339/3125, ⟨27375489152769, 27375489152769, 30940669/1000000, 309406693/10000000, 30940669/1000000, 32268269/1000000⟩⟩,
⟨5222464, 7192001, 154684797/10000000, 157884801/10000000, ⟨23327851709646, 23327851709646, 30780669/1000000, 307806693/10000000, 30780669/1000000, 32108269/1000000⟩⟩,
⟨7192001, 9904304, 78942399/5000000, 161084801/10000000, ⟨19878684203445, 19878684203445, 30620669/1000000, 306206693/10000000, 30620669/1000000, 31948269/1000000⟩⟩,
⟨9904304, 12590838, 80542399/5000000, 163484801/10000000, ⟨17630811306256, 17630811306256, 30500669/1000000, 305006693/10000000, 30500669/1000000, 31828269/1000000⟩⟩,
⟨12590838, 16006092, 81742399/5000000, 165884801/10000000, ⟨15637126916829, 15637126916829, 30380669/1000000, 303806693/10000000, 30380669/1000000, 31708269/1000000⟩⟩,
⟨16006092, 20347731, 82942399/5000000, 168284801/10000000, ⟨13868887384649, 13868887384649, 30260669/1000000, 302606693/10000000, 30260669/1000000, 31588269/1000000⟩⟩,
⟨20347731, 28021426, 84142399/5000000, 171484801/10000000, ⟨11818286097367, 11818286097367, 30100669/1000000, 301006693/10000000, 30100669/1000000, 31428269/1000000⟩⟩,
⟨28021426, 41803055, 85742399/5000000, 175484801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨41803055, 79278696, 87742399/5000000, 181884801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨79278696, 242977644, 90942399/5000000, 193084801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨242977644, 1657340423, 96542399/5000000, 212284801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1657340423, 55992298979, 106142399/5000000, 247484801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨55992298979, 103663894715136, 123742399/5000000, 322721751/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨386749093/10000000,[]⟩,⟨192712001/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2227 bins0 (restrictWindow PackedActualS8Row218.row (218) (437/2)) (437/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨68297939118339808, 111628080320386, 193813279/5000000, 387626561/10000000, 20216371/625000, 78447797/2000000⟩, ⟨244664881, 2266, 96576999/5000000, 193154001/10000000, 77257713/10000000, 32287299/2500000⟩, 0, 1/20, 77168906273539785427155732138564710708443807898781784548469199641/312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2266, 3968, 77257713/10000000, 5178761/625000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3968, 6947, 82860173/10000000, 88460653/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6947, 12163, 1769213/200000, 4703077/500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨12163, 21293, 94061537/10000000, 49830669/5000000, ⟨468046683282961, 111628080320387, 33779589/1000000, 337795893/10000000, 20216371/625000, 14004617/400000⟩⟩,
⟨21293, 34411, 19932267/2000000, 104461317/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨34411, 55612, 52230657/5000000, 13657693/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨55612, 89997, 109261541/10000000, 57037659/5000000, ⟨227663591485916, 111628080320387, 3305889/100000, 330588903/10000000, 20216371/625000, 68692621/2000000⟩⟩,
⟨89997, 145242, 22815063/2000000, 118861567/10000000, ⟨179209690094756, 111628080320387, 13127831/400000, 164097889/5000000, 20216371/625000, 341221121/10000000⟩⟩,
⟨145242, 216676, 29715391/2500000, 61430793/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨216676, 323243, 122861583/10000000, 63430799/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨323243, 482222, 25372319/2000000, 163577/12500, ⟨98352202312304, 98352202312304, 322195759/10000000, 161097881/5000000, 322195759/10000000, 335471759/10000000⟩⟩,
⟨482222, 719390, 130861597/10000000, 134861591/10000000, ⟨80524011246538, 80524011246538, 80048941/2500000, 320195767/10000000, 80048941/2500000, 83367941/2500000⟩⟩,
⟨719390, 1073204, 33715397/2500000, 138861593/10000000, ⟨65927477280765, 65927477280765, 318195763/10000000, 159097883/5000000, 318195763/10000000, 331471763/10000000⟩⟩,
⟨1073204, 1477940, 13886159/1000000, 142061599/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1477940, 2035312, 35515399/2500000, 72630799/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2035312, 2802885, 29052319/2000000, 185577/12500, ⟨40794814193173, 40794814193173, 313395759/10000000, 156697881/5000000, 313395759/10000000, 326671759/10000000⟩⟩,
⟨2802885, 3859931, 148461597/10000000, 189577/12500, ⟨34763046427822, 34763046427822, 311795759/10000000, 155897881/5000000, 311795759/10000000, 325071759/10000000⟩⟩,
⟨3859931, 5315618, 151661597/10000000, 193577/12500, ⟨29623114512855, 29623114512855, 310195759/10000000, 155097881/5000000, 310195759/10000000, 323471759/10000000⟩⟩,
⟨5315618, 7320286, 154861597/10000000, 158061601/10000000, ⟨25243151546062, 25243151546062, 308595759/10000000, 154297881/5000000, 308595759/10000000, 321871759/10000000⟩⟩,
⟨7320286, 10080969, 79030799/5000000, 161261601/10000000, ⟨21510794903643, 21510794903643, 306995759/10000000, 153497881/5000000, 306995759/10000000, 320271759/10000000⟩⟩,
⟨10080969, 12815423, 80630799/5000000, 163661601/10000000, ⟨19078363815265, 19078363815265, 305795759/10000000, 152897881/5000000, 305795759/10000000, 319071759/10000000⟩⟩,
⟨12815423, 16291596, 81830799/5000000, 166061601/10000000, ⟨16920990559032, 16920990559032, 304595759/10000000, 152297881/5000000, 304595759/10000000, 317871759/10000000⟩⟩,
⟨16291596, 20710678, 83030799/5000000, 168461601/10000000, ⟨15007572181370, 15007572181370, 303395759/10000000, 151697881/5000000, 303395759/10000000, 316671759/10000000⟩⟩,
⟨20710678, 28521250, 84230799/5000000, 171661601/10000000, ⟨12788609352770, 12788609352770, 150897879/5000000, 301795761/10000000, 150897879/5000000, 157535879/5000000⟩⟩,
⟨28521250, 42548705, 85830799/5000000, 175661601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨42548705, 80692807, 87830799/5000000, 182061601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨80692807, 247311689, 91030799/5000000, 193261601/10000000, ⟨4342954479786, 4342954479786, 145497879/5000000, 290995761/10000000, 145497879/5000000, 152135879/5000000⟩⟩,
⟨247311689, 1686902763, 96630799/5000000, 212461601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1686902763, 56991045730, 106230799/5000000, 247661601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨56991045730, 111628080320386, 123830799/5000000, 323461939/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨387626561/10000000,[]⟩,⟨193154001/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2266 bins1 (restrictWindow PackedActualS8Row218.row (437/2) (219)) (219) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨74561662466551376, 120204130379786, 388504027/10000000, 38850403/1000000, 324202123/10000000, 98276221/2500000⟩, ⟨255721622, 2307, 96797999/5000000, 193596001/10000000, 77437031/10000000, 64730493/5000000⟩, 0, 1/20, 16575488751674296175560249589919917326001530418676073511176256671/80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2307, 4039, 77437031/10000000, 41518763/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4039, 7071, 83037523/10000000, 88637573/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7071, 12380, 8863757/1000000, 94238377/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨12380, 21673, 47119187/5000000, 99838227/10000000, ⟨506472730702052, 120204130379787, 169292457/5000000, 338584917/10000000, 324202123/10000000, 70180469/2000000⟩⟩,
⟨21673, 35025, 6239889/625000, 4185527/400000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨35025, 56604, 26159543/2500000, 109438351/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨56604, 89997, 27359587/2500000, 57037659/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨89997, 136467, 22815063/2000000, 118238383/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨136467, 203585, 5911919/500000, 12223839/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨203585, 303713, 122238387/10000000, 63119193/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨303713, 453087, 126238383/10000000, 32559599/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨453087, 675926, 130238393/10000000, 13423839/1000000, ⟨90691379214257, 90691379214257, 321384833/10000000, 80346209/2500000, 321384833/10000000, 334660833/10000000⟩⟩,
⟨675926, 930837, 134238387/10000000, 34359599/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨930837, 1281882, 137438393/10000000, 87899/6250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1281882, 1765315, 140638397/10000000, 143838399/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1765315, 2431065, 35959599/2500000, 147038401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2431065, 3347887, 73519199/5000000, 150238401/10000000, ⟨40750241533691, 40750241533691, 313384827/10000000, 31338483/1000000, 313384827/10000000, 326660827/10000000⟩⟩,
⟨3347887, 4255998, 75119199/5000000, 95399/6250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4255998, 5410434, 152638397/10000000, 96899/6250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5410434, 6878010, 155038397/10000000, 157438401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6878010, 8743665, 78719199/5000000, 159838401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨8743665, 11115376, 79919199/5000000, 162238401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨11115376, 14130413, 81119199/5000000, 164638401/10000000, ⟨19835271756471, 19835271756471, 306184827/10000000, 30618483/1000000, 306184827/10000000, 319460827/10000000⟩⟩,
⟨14130413, 17963275, 82319199/5000000, 167038401/10000000, ⟨17592308143255, 17592308143255, 304984827/10000000, 30498483/1000000, 304984827/10000000, 318260827/10000000⟩⟩,
⟨17963275, 22835799, 83519199/5000000, 169438401/10000000, ⟨15602977307227, 15602977307227, 303784827/10000000, 30378483/1000000, 303784827/10000000, 317060827/10000000⟩⟩,
⟨22835799, 31447813, 84719199/5000000, 172638401/10000000, ⟨13295980164464, 13295980164464, 302184827/10000000, 30218483/1000000, 302184827/10000000, 315460827/10000000⟩⟩,
⟨31447813, 46914624, 86319199/5000000, 176638401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨46914624, 88972687, 88319199/5000000, 183038401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨88972687, 251723041, 91519199/5000000, 193438401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨251723041, 1716992412, 96719199/5000000, 212638401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1716992412, 62838890862, 106319199/5000000, 248638401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨62838890862, 120204130379786, 124319199/5000000, 162101063/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨38850403/1000000,[]⟩,⟨193596001/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2307 bins2 (restrictWindow PackedActualS8Row218.row (219) (439/2)) (439/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨81399842828977504, 129439052601192, 48672687/1250000, 389381499/10000000, 324942311/10000000, 19698539/500000⟩, ⟨267278033, 2348, 97018999/5000000, 194038001/10000000, 7761319/1000000, 64883407/5000000⟩, 0, 1/20, 34768854652369287475948763968097788925957230767853875213516334481/200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2348, 4111, 7761319/1000000, 83214217/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4111, 7197, 41607107/5000000, 88814197/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7197, 12600, 44407097/5000000, 47207261/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨12600, 22059, 94414519/10000000, 100014761/10000000, ⟨548063217506886, 129439052601193, 84843529/2500000, 339374119/10000000, 324942311/10000000, 35168943/1000000⟩⟩,
⟨22059, 35650, 50007379/5000000, 52407523/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨35650, 57613, 104815043/10000000, 109615037/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨57613, 93108, 54807517/5000000, 22883031/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨93108, 150470, 7150947/625000, 14901899/1250000, ⟨209844990412448, 129439052601193, 329773901/10000000, 20610869/625000, 324942311/10000000, 34279457/1000000⟩⟩,
⟨150470, 224475, 119215189/10000000, 61607599/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨224475, 334877, 24643039/2000000, 127215187/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨334877, 499578, 7950949/625000, 16401899/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨499578, 745283, 131215189/10000000, 67607597/5000000, ⟨94289418813480, 94289418813480, 321773899/10000000, 160886951/5000000, 321773899/10000000, 335049899/10000000⟩⟩,
⟨745283, 1026350, 135215191/10000000, 27683039/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1026350, 1413415, 17301899/1250000, 28323039/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1413415, 1946454, 17701899/1250000, 181019/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1946454, 2680516, 144815197/10000000, 185019/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2680516, 3691413, 148015197/10000000, 189019/12500, ⟨42366954627070, 42366954627070, 313773897/10000000, 3137739/100000, 313773897/10000000, 327049897/10000000⟩⟩,
⟨3691413, 5083547, 151215197/10000000, 193019/12500, ⟨36102738421537, 36102738421537, 312173897/10000000, 3121739/100000, 312173897/10000000, 325449897/10000000⟩⟩,
⟨5083547, 7000695, 154415197/10000000, 157615201/10000000, ⟨30764721487117, 30764721487117, 38821737/1250000, 310573899/10000000, 38821737/1250000, 40481237/1250000⟩⟩,
⟨7000695, 8899627, 78807599/5000000, 160015201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨8899627, 11313644, 80007599/5000000, 162415201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨11313644, 14382460, 81207599/5000000, 164815201/10000000, ⟨21463818087754, 21463818087754, 38371737/1250000, 306973899/10000000, 38371737/1250000, 40031237/1250000⟩⟩,
⟨14382460, 18283690, 82407599/5000000, 167215201/10000000, ⟨19036698940397, 19036698940397, 38221737/1250000, 305773899/10000000, 38221737/1250000, 39881237/1250000⟩⟩,
⟨18283690, 23243126, 83607599/5000000, 169615201/10000000, ⟨16884037111681, 16884037111681, 38071737/1250000, 304573899/10000000, 38071737/1250000, 39731237/1250000⟩⟩,
⟨23243126, 32008754, 84807599/5000000, 172815201/10000000, ⟨14387627389883, 14387627389883, 37871737/1250000, 302973899/10000000, 37871737/1250000, 39531237/1250000⟩⟩,
⟨32008754, 47751450, 86407599/5000000, 176815201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨47751450, 90559712, 88407599/5000000, 183215201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨90559712, 256213080, 91607599/5000000, 193615201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨256213080, 1747618777, 96807599/5000000, 212815201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1747618777, 63959761755, 106407599/5000000, 248815201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨63959761755, 129439052601192, 124407599/5000000, 162471157/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨389381499/10000000,[]⟩,⟨194038001/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2348 bins3 (restrictWindow PackedActualS8Row218.row (439/2) (220)) (220) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2227 bins0) (.leaf rules1 v1 2266 bins1)) (.split (.leaf rules2 v2 2307 bins2) (.leaf rules3 v3 2348 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job8 entry :=
  priceJob pe _ _ _ 220 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 30).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row218.row 218 220) 220 entry=true
    exact (windowNode PackedActualS8Row218.row (218) (219) (220) entry (.split (.leaf rules0 v0 2227 bins0) (.leaf rules1 v1 2266 bins1)) (.split (.leaf rules2 v2 2307 bins2) (.leaf rules3 v3 2348 bins3)) (by decide +kernel) (windowNode PackedActualS8Row218.row (218) (437/2) (219) entry (.leaf rules0 v0 2227 bins0) (.leaf rules1 v1 2266 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row218.row (219) (439/2) (220) entry (.leaf rules2 v2 2307 bins2) (.leaf rules3 v3 2348 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon218J8K24End29MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon218J8K30End35MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨917/3200, 923/3200, 1945283506883/1000000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨56252906854277896, 128214402743752, 19284317/500000, 385686343/10000000, 20302953/625000, 48880719/1250000⟩, ⟨234086204, 2227, 96355999/5000000, 192712001/10000000, 15416821/2000000, 128848023/10000000⟩, 0, 1/20, 3640135773036783224850473549499738041188841050736204028760216825519/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2227, 4223, 15416821/2000000, 20870753/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4223, 8010, 83483009/10000000, 44942231/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨8010, 15191, 89884459/10000000, 48142293/5000000, ⟨456406464974128, 128214402743753, 337544047/10000000, 6750881/200000, 20302953/625000, 350006037/10000000⟩⟩,
⟨15191, 26595, 96284583/10000000, 101884787/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨26595, 46559, 6367799/625000, 53742379/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨46559, 81509, 21496951/2000000, 113084689/10000000, ⟨197034459517714, 128214402743753, 82285999/2500000, 329143999/10000000, 20302953/625000, 342196113/10000000⟩⟩,
⟨81509, 131726, 56542343/5000000, 58942397/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨131726, 212879, 117884791/10000000, 61342397/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨212879, 344028, 122684791/10000000, 25496957/2000000, ⟨95906507041055, 95906507041055, 80485987/2500000, 321943951/10000000, 80485987/2500000, 83804987/2500000⟩⟩,
⟨344028, 555975, 63742391/5000000, 33071197/2500000, ⟨75442719941592, 75442719941592, 319543947/10000000, 6390879/200000, 319543947/10000000, 332819947/10000000⟩⟩,
⟨555975, 829418, 26456957/2000000, 136284797/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨829418, 1237346, 68142397/5000000, 28056959/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1237346, 1845904, 17535599/1250000, 72142399/5000000, ⟨41403820201024, 41403820201024, 313543941/10000000, 39192993/1250000, 313543941/10000000, 326819941/10000000⟩⟩,
⟨1845904, 2753766, 28856959/2000000, 148284801/10000000, ⟨33898575825964, 33898575825964, 15577197/500000, 311543943/10000000, 15577197/500000, 16240997/500000⟩⟩,
⟨2753766, 3792287, 74142399/5000000, 47339/3125, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3792287, 5222464, 151484797/10000000, 48339/3125, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5222464, 7192001, 154684797/10000000, 157884801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7192001, 9904304, 78942399/5000000, 161084801/10000000, ⟨17874462390799, 17874462390799, 15257197/500000, 305143943/10000000, 15257197/500000, 15920997/500000⟩⟩,
⟨9904304, 13639492, 80542399/5000000, 164284801/10000000, ⟨15231612121290, 15231612121290, 15177197/500000, 303543943/10000000, 15177197/500000, 15840997/500000⟩⟩,
⟨13639492, 18783323, 82142399/5000000, 167484801/10000000, ⟨12979523708163, 12979523708163, 15097197/500000, 301943943/10000000, 15097197/500000, 15760997/500000⟩⟩,
⟨18783323, 25867036, 83742399/5000000, 170684801/10000000, ⟨11060420428226, 11060420428226, 15017197/500000, 300343943/10000000, 15017197/500000, 15680997/500000⟩⟩,
⟨25867036, 38589084, 85342399/5000000, 174684801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨38589084, 73183460, 87342399/5000000, 181084801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨73183460, 224296635, 90542399/5000000, 192284801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨224296635, 1529918036, 96142399/5000000, 211484801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1529918036, 55992298979, 105742399/5000000, 247484801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨55992298979, 128214402743752, 123742399/5000000, 324847251/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨385686343/10000000,[]⟩,⟨192712001/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2227 bins0 (restrictWindow PackedActualS8Row218.row (218) (437/2)) (437/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨61396991903831280, 138132053091102, 386561371/10000000, 193280687/5000000, 325592311/10000000, 78382099/2000000⟩, ⟨244664881, 2266, 96576999/5000000, 193154001/10000000, 77257713/10000000, 32287299/2500000⟩, 0, 1/20, 122228737317159716731383842205144617073357816184796117046978001121/400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2266, 4299, 77257713/10000000, 83661379/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4299, 8153, 1307209/156250, 45030707/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨8153, 15462, 90061411/10000000, 3014419/312500, ⟨493758129653351, 138132053091103, 338330667/10000000, 33833067/1000000, 325592311/10000000, 350791083/10000000⟩⟩,
⟨15462, 27069, 19292281/2000000, 51030723/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨27069, 47389, 102061443/10000000, 6728841/625000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨47389, 82963, 107661453/10000000, 56630751/5000000, ⟨213159586807739, 138132053091103, 329930621/10000000, 2577583/78125, 325592311/10000000, 171490419/5000000⟩⟩,
⟨82963, 134075, 113261499/10000000, 29515387/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨134075, 216676, 23612309/2000000, 61430793/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨216676, 350165, 122861583/10000000, 127661599/10000000, ⟨103755404120837, 103755404120837, 80682643/2500000, 12909223/400000, 80682643/2500000, 84001643/2500000⟩⟩,
⟨350165, 565892, 31915399/2500000, 132461587/10000000, ⟨81616941595465, 81616941595465, 160165289/5000000, 320330581/10000000, 160165289/5000000, 166803289/5000000⟩⟩,
⟨565892, 844212, 8278849/625000, 136461591/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨844212, 1259417, 34115397/2500000, 35115399/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1259417, 1878830, 140461593/10000000, 180577/12500, ⟨44792298708582, 44792298708582, 78582643/2500000, 12573223/400000, 78582643/2500000, 81901643/2500000⟩⟩,
⟨1878830, 2802885, 144461597/10000000, 185577/12500, ⟨36672832431982, 36672832431982, 78082643/2500000, 12493223/400000, 78082643/2500000, 81401643/2500000⟩⟩,
⟨2802885, 3859931, 148461597/10000000, 189577/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3859931, 5315618, 151661597/10000000, 193577/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5315618, 7320286, 154861597/10000000, 158061601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7320286, 10080969, 79030799/5000000, 161261601/10000000, ⟨19337305306615, 19337305306615, 305930571/10000000, 152965287/5000000, 305930571/10000000, 319206571/10000000⟩⟩,
⟨10080969, 13882783, 80630799/5000000, 164461601/10000000, ⟨16478164197721, 16478164197721, 304330571/10000000, 152165287/5000000, 304330571/10000000, 317606571/10000000⟩⟩,
⟨13882783, 19118365, 82230799/5000000, 167661601/10000000, ⟨14041765610873, 14041765610873, 302730571/10000000, 151365287/5000000, 302730571/10000000, 316006571/10000000⟩⟩,
⟨19118365, 26328432, 83830799/5000000, 170861601/10000000, ⟨11965603181044, 11965603181044, 301130571/10000000, 150565287/5000000, 301130571/10000000, 314406571/10000000⟩⟩,
⟨26328432, 39277405, 85430799/5000000, 174861601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨39277405, 74488849, 87430799/5000000, 181261601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨74488849, 228297463, 90630799/5000000, 192461601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨228297463, 1557207515, 96230799/5000000, 211661601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1557207515, 61737662813, 105830799/5000000, 248461601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨61737662813, 138132053091102, 124230799/5000000, 162796157/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨193280687/5000000,[]⟩,⟨193154001/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2266 bins1 (restrictWindow PackedActualS8Row218.row (437/2) (219)) (219) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨67011481284055328, 148816854291300, 193718201/5000000, 77487281/2000000, 326337373/10000000, 98193809/2500000⟩, ⟨255721622, 2307, 96797999/5000000, 193596001/10000000, 77437031/10000000, 64730493/5000000⟩, 0, 1/20, 2565128259914404956786475895153247458552249457983685876567930456781/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2307, 4375, 77437031/10000000, 83836619/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4375, 8298, 10479577/1250000, 902377/100000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨8298, 15738, 90237697/10000000, 754987/78125, ⟨534163793641095, 148816854291301, 67823447/2000000, 169558619/5000000, 326337373/10000000, 351576083/10000000⟩⟩,
⟨15738, 27552, 96638333/10000000, 51119153/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨27552, 48234, 102238303/10000000, 26959549/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨48234, 84443, 107838193/10000000, 56719161/5000000, ⟨230604294630004, 148816854291301, 165358621/5000000, 66143449/2000000, 326337373/10000000, 171882781/5000000⟩⟩,
⟨84443, 136467, 113438319/10000000, 118238383/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨136467, 220541, 5911919/500000, 12303839/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨220541, 356411, 123038387/10000000, 79899/6250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨356411, 575986, 127838397/10000000, 33159597/2500000, ⟨88296452320072, 88296452320072, 321117209/10000000, 80279303/2500000, 321117209/10000000, 334393209/10000000⟩⟩,
⟨575986, 859271, 26527677/2000000, 68319199/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨859271, 1281882, 27327679/2000000, 87899/6250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1281882, 1912343, 140638397/10000000, 144638399/10000000, ⟨48458093419871, 48458093419871, 315117203/10000000, 157558603/5000000, 315117203/10000000, 328393203/10000000⟩⟩,
⟨1912343, 2852881, 36159599/2500000, 148638401/10000000, ⟨39674127965202, 39674127965202, 313117203/10000000, 156558603/5000000, 313117203/10000000, 326393203/10000000⟩⟩,
⟨2852881, 3928781, 74319199/5000000, 151838399/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3928781, 5410434, 37959599/2500000, 96899/6250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5410434, 7450859, 155038397/10000000, 98899/6250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7450859, 10260785, 158238397/10000000, 161438401/10000000, ⟨20919867246145, 20919867246145, 306717203/10000000, 153358603/5000000, 306717203/10000000, 319993203/10000000⟩⟩,
⟨10260785, 14130413, 80719199/5000000, 164638401/10000000, ⟨17826734250584, 17826734250584, 152558601/5000000, 61023441/2000000, 152558601/5000000, 159196601/5000000⟩⟩,
⟨14130413, 19459384, 82319199/5000000, 167838401/10000000, ⟨15190940894102, 15190940894102, 151758601/5000000, 60703441/2000000, 151758601/5000000, 158396601/5000000⟩⟩,
⟨19459384, 26798058, 83919199/5000000, 171038401/10000000, ⟨12944865927422, 12944865927422, 150958601/5000000, 60383441/2000000, 150958601/5000000, 157596601/5000000⟩⟩,
⟨26798058, 39978005, 85519199/5000000, 175038401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨39978005, 75817523, 87519199/5000000, 181438401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨75817523, 232369654, 90719199/5000000, 192638401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨232369654, 1584983762, 96319199/5000000, 211838401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1584983762, 62838890862, 105919199/5000000, 248638401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨62838890862, 148816854291300, 124319199/5000000, 10198043/312500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨77487281/2000000,[]⟩,⟨193596001/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2307 bins2 (restrictWindow PackedActualS8Row218.row (219) (439/2)) (439/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨73139391436586768, 160328147056150, 388311433/10000000, 97077859/2500000, 81770609/2500000, 15745599/400000⟩, ⟨267278033, 2348, 97018999/5000000, 194038001/10000000, 7761319/1000000, 64883407/5000000⟩, 0, 1/20, 430660293756483248497093183584217067950066767252613471466950015527/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2348, 4453, 7761319/1000000, 16802667/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4453, 8446, 21003333/2500000, 22603621/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨8446, 16018, 90414481/10000000, 19362937/2000000, ⟨577892685782787, 160328147056151, 84976023/2500000, 67980819/2000000, 81770609/2500000, 7047227/200000⟩⟩,
⟨16018, 28043, 48407341/5000000, 20482989/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨28043, 49095, 51207471/5000000, 54007563/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨49095, 85949, 108015123/10000000, 22723019/2000000, ⟨249477238632625, 160328147056151, 165751943/5000000, 331503889/10000000, 81770609/2500000, 43068789/1250000⟩⟩,
⟨85949, 138901, 28403773/2500000, 118415169/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨138901, 224475, 59207583/5000000, 61607599/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨224475, 362768, 24643039/2000000, 128015189/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨362768, 586260, 64007593/5000000, 33203797/2500000, ⟨95522616654667, 95522616654667, 2011899/62500, 321903843/10000000, 2011899/62500, 1047437/31250⟩⟩,
⟨586260, 874598, 26563037/2000000, 68407599/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨874598, 1304747, 27363039/2000000, 140815199/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1304747, 1946454, 35203799/2500000, 181019/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1946454, 2903768, 144815197/10000000, 148815199/10000000, ⟨42921054660968, 42921054660968, 62780767/2000000, 156951919/5000000, 62780767/2000000, 65435967/2000000⟩⟩,
⟨2903768, 3998860, 37203799/2500000, 190019/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3998860, 5506941, 152015197/10000000, 194019/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5506941, 7583762, 155215197/10000000, 158415201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7583762, 10443809, 79207599/5000000, 161615201/10000000, ⟨22631945158896, 22631945158896, 153751917/5000000, 307503837/10000000, 153751917/5000000, 160389917/5000000⟩⟩,
⟨10443809, 14382460, 80807599/5000000, 164815201/10000000, ⟨19285671056420, 19285671056420, 152951917/5000000, 305903837/10000000, 152951917/5000000, 159589917/5000000⟩⟩,
⟨14382460, 19806485, 82407599/5000000, 168015201/10000000, ⟨16434164800738, 16434164800738, 152151917/5000000, 304303837/10000000, 152151917/5000000, 158789917/5000000⟩⟩,
⟨19806485, 27276061, 84007599/5000000, 171215201/10000000, ⟨14004271309668, 14004271309668, 302703833/10000000, 75675959/2500000, 302703833/10000000, 315979833/10000000⟩⟩,
⟨27276061, 40691101, 85607599/5000000, 175215201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨40691101, 83597151, 87607599/5000000, 182415201/10000000, ⟨7999366666650, 7999366666650, 297103833/10000000, 74275959/2500000, 297103833/10000000, 310379833/10000000⟩⟩,
⟨83597151, 256213080, 91207599/5000000, 193615201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨256213080, 1747618777, 96807599/5000000, 212815201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1747618777, 69286782760, 106407599/5000000, 249615201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨69286782760, 160328147056150, 124807599/5000000, 327082439/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨97077859/2500000,[]⟩,⟨194038001/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2348 bins3 (restrictWindow PackedActualS8Row218.row (439/2) (220)) (220) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2227 bins0) (.leaf rules1 v1 2266 bins1)) (.split (.leaf rules2 v2 2307 bins2) (.leaf rules3 v3 2348 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job8 entry :=
  priceJob pe _ _ _ 220 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 30).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row218.row 218 220) 220 entry=true
    exact (windowNode PackedActualS8Row218.row (218) (219) (220) entry (.split (.leaf rules0 v0 2227 bins0) (.leaf rules1 v1 2266 bins1)) (.split (.leaf rules2 v2 2307 bins2) (.leaf rules3 v3 2348 bins3)) (by decide +kernel) (windowNode PackedActualS8Row218.row (218) (437/2) (219) entry (.leaf rules0 v0 2227 bins0) (.leaf rules1 v1 2266 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row218.row (219) (439/2) (220) entry (.leaf rules2 v2 2307 bins2) (.leaf rules3 v3 2348 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon218J8K30End35MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon218J8K36End41MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨923/3200, 929/3200, 1942395774723/1000000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨50581339169602944, 158579157344131, 38462359/1000000, 384623593/10000000, 81743187/2500000, 48835567/1250000⟩, ⟨227195, 227195, 61667819/5000000, 123335641/10000000, 61667819/5000000, 68217819/5000000⟩, 0, 1/20, 1125555419581221554180388014439374747675712447762444154592203483511/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2227, 2613, 15416821/2000000, 4917659/625000, ⟨989510981866173, 158579157344132, 172641159/5000000, 345282321/10000000, 81743187/2500000, 357246703/10000000⟩⟩,
⟨2613, 3067, 78682541/10000000, 80284553/10000000, ⟨913342013118786, 158579157344132, 172240657/5000000, 344481317/10000000, 81743187/2500000, 22282677/625000⟩⟩,
⟨3067, 3899, 1605691/200000, 16536951/2000000, ⟨810053505493272, 158579157344132, 343281213/10000000, 5363769/156250, 81743187/2500000, 177717479/5000000⟩⟩,
⟨3899, 4956, 5167797/625000, 10635443/1250000, ⟨718496529112433, 158579157344132, 171040909/5000000, 342081821/10000000, 81743187/2500000, 354343713/10000000⟩⟩,
⟨4956, 6002, 85083541/10000000, 43499241/5000000, ⟨652893474263135, 158579157344132, 341124349/10000000, 2665034/78125, 81743187/2500000, 88367423/2500000⟩⟩,
⟨6002, 7394, 86998479/10000000, 89084243/10000000, ⟨588234646160620, 158579157344132, 340081469/10000000, 5313773/156250, 81743187/2500000, 176257389/5000000⟩⟩,
⟨7394, 8677, 1113553/125000, 90684313/10000000, ⟨543007120574031, 158579157344132, 169640717/5000000, 339281437/10000000, 81743187/2500000, 351780153/10000000⟩⟩,
⟨8677, 10183, 9068431/1000000, 92284751/10000000, ⟨501247767655060, 158579157344132, 67696243/2000000, 169240609/5000000, 81743187/2500000, 175521777/5000000⟩⟩,
⟨10183, 12945, 23071187/2500000, 1893693/200000, ⟨444569122943249, 158579157344132, 67456253/2000000, 84320317/2500000, 81743187/2500000, 349935613/10000000⟩⟩,
⟨12945, 15191, 94684647/10000000, 48142293/5000000, ⟨410390351273026, 158579157344132, 336481297/10000000, 3364813/100000, 81743187/2500000, 349194717/10000000⟩⟩,
⟨15191, 19311, 96284583/10000000, 98684303/10000000, ⟨363988733698628, 158579157344132, 335281439/10000000, 167640721/5000000, 81743187/2500000, 6961601/200000⟩⟩,
⟨19311, 22662, 986843/100000, 100284449/10000000, ⟨336001491912947, 158579157344132, 167240683/5000000, 334481369/10000000, 81743187/2500000, 347334503/10000000⟩⟩,
⟨22662, 26595, 50142223/5000000, 101884787/10000000, ⟨310163240937647, 158579157344132, 333681197/10000000, 834203/25000, 81743187/2500000, 346587037/10000000⟩⟩,
⟨26595, 31209, 6367799/625000, 103484619/10000000, ⟨286319150436403, 158579157344132, 332881281/10000000, 83220321/2500000, 81743187/2500000, 13833519/400000⟩⟩,
⟨31209, 36624, 12935577/1250000, 6567787/625000, ⟨264306251676618, 158579157344132, 166040647/5000000, 332081297/10000000, 81743187/2500000, 345087009/10000000⟩⟩,
⟨36624, 42979, 105084589/10000000, 106684671/10000000, ⟨243984462380117, 158579157344132, 66256251/2000000, 165640629/5000000, 81743187/2500000, 344334153/10000000⟩⟩,
⟨42979, 50436, 26671167/2500000, 54142303/5000000, ⟨225226768294957, 158579157344132, 330481287/10000000, 33048129/1000000, 81743187/2500000, 171789759/5000000⟩⟩,
⟨50436, 64117, 108284603/10000000, 2213693/200000, ⟨199757790864707, 158579157344132, 164640633/5000000, 329281269/10000000, 81743187/2500000, 342444031/10000000⟩⟩,
⟨64117, 81509, 110684647/10000000, 113084689/10000000, ⟨177168921257391, 158579157344132, 164040623/5000000, 328081249/10000000, 81743187/2500000, 21331523/625000⟩⟩,
⟨81509, 103619, 56542343/5000000, 115484761/10000000, ⟨157134166058765, 157134166058765, 32688121/1000000, 326881213/10000000, 32688121/1000000, 34015721/1000000⟩⟩,
⟨103619, 131726, 57742379/5000000, 58942397/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨131726, 167456, 117884791/10000000, 120284761/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨167456, 227195, 60142379/5000000, 123335641/10000000, ⟨106118459955160, 106118459955160, 32295577/1000000, 322955773/10000000, 32295577/1000000, 33623177/1000000⟩⟩,
⟨227195, 372681, 61667819/5000000, 128284783/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨372681, 602281, 6414239/500000, 26616959/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨602281, 973331, 16635599/1250000, 34471199/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨973331, 1572976, 137884793/10000000, 142684801/10000000, ⟨40330097801510, 40330097801510, 31328119/1000000, 313281193/10000000, 31328119/1000000, 32655719/1000000⟩⟩,
⟨1572976, 2346604, 71342399/5000000, 146684799/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2346604, 3500722, 36671199/2500000, 150684799/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3500722, 5222464, 37671199/2500000, 48339/3125, ⟨22133627459777, 22133627459777, 30728119/1000000, 307281193/10000000, 30728119/1000000, 32055719/1000000⟩⟩,
⟨5222464, 7791001, 154684797/10000000, 158684801/10000000, ⟨18121481220010, 18121481220010, 30528119/1000000, 305281193/10000000, 30528119/1000000, 31855719/1000000⟩⟩,
⟨7791001, 10729204, 79342399/5000000, 161884801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨10729204, 14775485, 80942399/5000000, 165084801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨14775485, 20347731, 82542399/5000000, 168284801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨20347731, 32883448, 84142399/5000000, 173084801/10000000, ⟨8820671507198, 8820671507198, 29808119/1000000, 298081193/10000000, 29808119/1000000, 31135719/1000000⟩⟩,
⟨32883448, 67556848, 86542399/5000000, 180284801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨67556848, 207051890, 90142399/5000000, 191484801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨207051890, 1529918036, 95742399/5000000, 211484801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1529918036, 60655733373, 105742399/5000000, 248284801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨60655733373, 158579157344131, 124142399/5000000, 326972751/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨384623593/10000000,[]⟩,⟨123335641/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2227 bins0 (restrictWindow PackedActualS8Row218.row (218) (437/2)) (437/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨55193328869083584, 170928892052965, 385496183/10000000, 192748093/5000000, 163861343/5000000, 195774023/5000000⟩, ⟨233714, 233714, 123618533/10000000, 15452317/1250000, 123618533/10000000, 136718533/10000000⟩, 0, 1/20, 3781240881302870268763427947727860734433929423768556857322499153261/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2266, 2881, 77257713/10000000, 79658929/10000000, ⟨1028288453657704, 170928892052966, 2160417/62500, 345666723/10000000, 163861343/5000000, 89417347/2500000⟩⟩,
⟨2881, 3663, 39829463/5000000, 82060379/10000000, ⟨911943913430079, 170928892052966, 68893199/2000000, 172232999/5000000, 163861343/5000000, 7131643/200000⟩⟩,
⟨3663, 4299, 10257547/1250000, 83661379/10000000, ⟨841788262490750, 170928892052966, 68733099/2000000, 171832749/5000000, 163861343/5000000, 71171017/2000000⟩⟩,
⟨4299, 5045, 1307209/156250, 85261531/10000000, ⟨777062593273687, 170928892052966, 342865419/10000000, 171432711/5000000, 163861343/5000000, 355126623/10000000⟩⟩,
⟨5045, 6002, 10657691/1250000, 43499241/5000000, ⟨712424084318024, 170928892052966, 341996943/10000000, 170998473/5000000, 163861343/5000000, 17716693/500000⟩⟩,
⟨6002, 7526, 86998479/10000000, 89261191/10000000, ⟨636215845552919, 170928892052966, 340865589/10000000, 42608199/1250000, 163861343/5000000, 88324493/2500000⟩⟩,
⟨7526, 9567, 22315297/2500000, 91660751/10000000, ⟨564285254089327, 170928892052966, 339665809/10000000, 84916453/2500000, 163861343/5000000, 352195507/10000000⟩⟩,
⟨9567, 12163, 22915187/2500000, 4703077/500000, ⟨500456385615817, 170928892052966, 169232707/5000000, 338465417/10000000, 163861343/5000000, 351088421/10000000⟩⟩,
⟨12163, 14273, 94061537/10000000, 95661251/10000000, ⟨461986149560382, 170928892052966, 337665559/10000000, 168832781/5000000, 163861343/5000000, 1094839/31250⟩⟩,
⟨14273, 16750, 1494707/156250, 97261537/10000000, ⟨426460864271540, 170928892052966, 42108177/1250000, 336865419/10000000, 163861343/5000000, 349606461/10000000⟩⟩,
⟨16750, 19656, 48630767/5000000, 98861381/10000000, ⟨393676070102115, 170928892052966, 168032747/5000000, 336065497/10000000, 163861343/5000000, 34886283/1000000⟩⟩,
⟨19656, 23067, 49430689/5000000, 20092317/2000000, ⟨363405110649508, 170928892052966, 20954087/625000, 67053079/2000000, 163861343/5000000, 87029303/2500000⟩⟩,
⟨23067, 27069, 50230791/5000000, 51030723/5000000, ⟨335467523292404, 170928892052966, 334465461/10000000, 41808183/1250000, 163861343/5000000, 43421241/1250000⟩⟩,
⟨27069, 31766, 102061443/10000000, 1295769/125000, ⟨309674412702815, 170928892052966, 20854089/625000, 333665427/10000000, 163861343/5000000, 86655179/2500000⟩⟩,
⟨31766, 37278, 103661517/10000000, 26315397/2500000, ⟨285864539782670, 170928892052966, 33286539/1000000, 332865393/10000000, 163861343/5000000, 345869673/10000000⟩⟩,
⟨37278, 43746, 21052317/2000000, 26715389/2500000, ⟨263886646500192, 170928892052966, 166032703/5000000, 332065409/10000000, 163861343/5000000, 345116841/10000000⟩⟩,
⟨43746, 51336, 106861553/10000000, 108461477/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨51336, 65261, 54230737/5000000, 221723/20000, ⟨216052714055892, 170928892052966, 165032717/5000000, 330065437/10000000, 163861343/5000000, 343226683/10000000⟩⟩,
⟨65261, 82963, 110861497/10000000, 56630751/5000000, ⟨191621556878640, 170928892052966, 328865433/10000000, 82216359/2500000, 163861343/5000000, 17104351/500000⟩⟩,
⟨82963, 105467, 113261499/10000000, 23132307/2000000, ⟨169952787478040, 169952787478040, 40958177/1250000, 327665419/10000000, 40958177/1250000, 42617677/1250000⟩⟩,
⟨105467, 134075, 28915383/2500000, 29515387/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨134075, 170443, 23612309/2000000, 30115391/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨170443, 233714, 120461561/10000000, 15452317/1250000, ⟨114167955593813, 114167955593813, 80921729/2500000, 323686919/10000000, 80921729/2500000, 84240729/2500000⟩⟩,
⟨233714, 379329, 123618533/10000000, 128461593/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨379329, 613024, 12846159/1000000, 26652319/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨613024, 990693, 16657699/1250000, 138061601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨990693, 1601033, 69030799/5000000, 71430799/5000000, ⟨43620078883582, 43620078883582, 62813077/2000000, 78516347/2500000, 62813077/2000000, 65468277/2000000⟩⟩,
⟨1601033, 2388461, 28572319/2000000, 146861599/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2388461, 3563165, 36715399/2500000, 150861599/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3563165, 5315618, 37715399/2500000, 193577/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5315618, 7929971, 154861597/10000000, 158861601/10000000, ⟨19599761598837, 19599761598837, 38258173/1250000, 306065387/10000000, 38258173/1250000, 39917673/1250000⟩⟩,
⟨7929971, 11830127, 79430799/5000000, 162861601/10000000, ⟨16046927295472, 16046927295472, 38008173/1250000, 304065387/10000000, 38008173/1250000, 39667673/1250000⟩⟩,
⟨11830127, 16291596, 81430799/5000000, 166061601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨16291596, 22435610, 83030799/5000000, 169261601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨22435610, 33469997, 84630799/5000000, 173261601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨33469997, 68761874, 86630799/5000000, 180461601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨68761874, 210745120, 90230799/5000000, 191661601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨210745120, 1557207515, 95830799/5000000, 211661601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1557207515, 61737662813, 105830799/5000000, 248461601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨61737662813, 170928892052965, 124230799/5000000, 327722689/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨192748093/5000000,[]⟩,⟨15452317/1250000,[]⟩)
private theorem ok1 : check rules1 v1 2266 bins1 (restrictWindow PackedActualS8Row218.row (437/2) (219)) (219) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨60225838256996600, 184240392166111, 386368777/10000000, 19318439/500000, 328472623/10000000, 196205777/5000000⟩, ⟨240420, 240420, 4956057/400000, 30975357/2500000, 4956057/400000, 5480057/400000⟩, 0, 1/20, 793929287804182263933438314603611473527226722457056421665978685783/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2307, 2933, 77437031/10000000, 19959453/2500000, ⟨1112056420798983, 184240392166112, 21653117/625000, 2771599/80000, 328472623/10000000, 1792261/50000⟩⟩,
⟨2933, 3728, 79837809/10000000, 82236273/10000000, ⟨986381462155150, 184240392166112, 345250641/10000000, 86312661/2500000, 328472623/10000000, 178683089/5000000⟩⟩,
⟨3728, 4740, 8223627/1000000, 42318963/5000000, ⟨874769601222524, 184240392166112, 68809963/2000000, 172024909/5000000, 328472623/10000000, 356274717/10000000⟩⟩,
⟨4740, 6002, 84637923/10000000, 43499241/5000000, ⟨777382675618250, 184240392166112, 342869537/10000000, 17143477/500000, 328472623/10000000, 44399753/1250000⟩⟩,
⟨6002, 7071, 86998479/10000000, 88637573/10000000, ⟨716213387890045, 184240392166112, 342049991/10000000, 171024997/5000000, 328472623/10000000, 177224059/5000000⟩⟩,
⟨7071, 8989, 8863757/1000000, 9103757/1000000, ⟨635224387651622, 184240392166112, 340849993/10000000, 85212499/2500000, 328472623/10000000, 353346697/10000000⟩⟩,
⟨8989, 11428, 91037567/10000000, 93438219/10000000, ⟨563375216028752, 184240392166112, 84912417/2500000, 339649671/10000000, 328472623/10000000, 176120467/5000000⟩⟩,
⟨11428, 14528, 11679777/1250000, 95838333/10000000, ⟨499666160147668, 184240392166112, 84612403/2500000, 67689923/2000000, 328472623/10000000, 351131363/10000000⟩⟩,
⟨14528, 17048, 9583833/1000000, 97437883/10000000, ⟨461260361588752, 184240392166112, 84412459/2500000, 337649839/10000000, 328472623/10000000, 350389631/10000000⟩⟩,
⟨17048, 21673, 2435947/250000, 99838227/10000000, ⟨409094214798725, 184240392166112, 2628513/78125, 336449667/10000000, 328472623/10000000, 87318291/2500000⟩⟩,
⟨21673, 25433, 6239889/625000, 10143803/1000000, ⟨377645277214885, 184240392166112, 335649763/10000000, 167824883/5000000, 328472623/10000000, 174263389/5000000⟩⟩,
⟨25433, 29847, 101438027/10000000, 51519199/5000000, ⟨348604116093021, 184240392166112, 334849579/10000000, 167424791/5000000, 328472623/10000000, 173889153/5000000⟩⟩,
⟨29847, 35025, 20607679/2000000, 4185527/400000, ⟨321805736451434, 184240392166112, 33404969/1000000, 334049693/10000000, 328472623/10000000, 347028283/10000000⟩⟩,
⟨35025, 41103, 26159543/2500000, 21247673/2000000, ⟨297061310714405, 184240392166112, 66649919/2000000, 166624799/5000000, 328472623/10000000, 69255247/2000000⟩⟩,
⟨41103, 48234, 53119181/5000000, 26959549/2500000, ⟨274224475151758, 184240392166112, 4155621/125000, 332449683/10000000, 328472623/10000000, 345522521/10000000⟩⟩,
⟨48234, 59868, 107838193/10000000, 859367/78125, ⟨246141860227800, 184240392166112, 33136929/1000000, 331369293/10000000, 328472623/10000000, 344501613/10000000⟩⟩,
⟨59868, 71958, 109998973/10000000, 5591919/500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨71958, 91476, 111838377/10000000, 114238321/10000000, ⟨199126596395975, 184240392166112, 164624809/5000000, 329249621/10000000, 328472623/10000000, 85622213/2500000⟩⟩,
⟨91476, 116289, 57119159/5000000, 116638339/10000000, ⟨176609286303336, 176609286303336, 41006201/1250000, 328049611/10000000, 41006201/1250000, 42665701/1250000⟩⟩,
⟨116289, 147833, 911237/78125, 119038387/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨147833, 187932, 7439899/625000, 30359589/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨187932, 240420, 121438353/10000000, 30975357/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨240420, 258807, 4956057/400000, 6231919/500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨258807, 418252, 124638377/10000000, 32359599/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨418252, 675926, 129438393/10000000, 13423839/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨675926, 1092347, 134238387/10000000, 139038393/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1092347, 1765315, 13903839/1000000, 143838399/10000000, ⟨45328541750450, 45328541750450, 314449579/10000000, 157224791/5000000, 314449579/10000000, 327725579/10000000⟩⟩,
⟨1765315, 2633541, 35959599/2500000, 92399/6250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2633541, 3928781, 147838397/10000000, 151838399/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3928781, 5861053, 37959599/2500000, 97399/6250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5861053, 8743665, 155838397/10000000, 159838401/10000000, ⟨20367423721379, 20367423721379, 306449577/10000000, 15322479/500000, 306449577/10000000, 319725577/10000000⟩⟩,
⟨8743665, 12041143, 79919199/5000000, 163038401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨12041143, 16582193, 81519199/5000000, 166238401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨16582193, 22835799, 83119199/5000000, 169438401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨22835799, 34067009, 84719199/5000000, 173438401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨34067009, 69988394, 86719199/5000000, 180638401/10000000, ⟨7198961309221, 7198961309221, 296049577/10000000, 14802479/500000, 296049577/10000000, 309325577/10000000⟩⟩,
⟨69988394, 214504226, 90319199/5000000, 191838401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨214504226, 1584983762, 95919199/5000000, 211838401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1584983762, 68072557818, 105919199/5000000, 249438401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨68072557818, 184240392166111, 124719199/5000000, 164236313/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨19318439/500000,[]⟩,⟨30975357/2500000,[]⟩)
private theorem ok2 : check rules2 v2 2307 bins2 (restrictWindow PackedActualS8Row218.row (219) (439/2)) (439/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨65717210178813512, 198588557486257, 387241371/10000000, 193620687/5000000, 329222561/10000000, 19663753/500000⟩, ⟨247318, 247318, 124184301/10000000, 7761519/625000, 124184301/10000000, 137284301/10000000⟩, 0, 1/20, 2667161321142051371013998774304753507124363321771534906264382992413/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2348, 2985, 7761319/1000000, 5000847/625000, ⟨1202837476359316, 198588557486258, 86808649/2500000, 347234599/10000000, 329222561/10000000, 359236431/10000000⟩⟩,
⟨2985, 3795, 80013549/10000000, 41207199/5000000, ⟨1066775980114115, 198588557486258, 86508543/2500000, 13841367/400000, 329222561/10000000, 179074597/5000000⟩⟩,
⟨3795, 4824, 16482879/2000000, 84813589/10000000, ⟨946183714846066, 198588557486258, 344834577/10000000, 17241729/500000, 329222561/10000000, 89264681/2500000⟩⟩,
⟨4824, 6002, 42406793/5000000, 43499241/5000000, ⟨848264169690291, 198588557486258, 343742131/10000000, 171871067/5000000, 329222561/10000000, 178031091/5000000⟩⟩,
⟨6002, 7197, 86998479/10000000, 88814197/10000000, ⟨774646150730720, 198588557486258, 342834273/10000000, 85708569/2500000, 329222561/10000000, 355231497/10000000⟩⟩,
⟨7197, 9150, 44407097/5000000, 91215093/10000000, ⟨687018720856382, 198588557486258, 13665353/400000, 85408457/2500000, 329222561/10000000, 354129559/10000000⟩⟩,
⟨9150, 10737, 9121509/1000000, 92814511/10000000, ⟨634216653879016, 198588557486258, 85208529/2500000, 340834119/10000000, 329222561/10000000, 353393237/10000000⟩⟩,
⟨10737, 13650, 23203627/2500000, 1904299/200000, ⟨562487392691298, 198588557486258, 339633897/10000000, 3396339/100000, 329222561/10000000, 17614239/500000⟩⟩,
⟨13650, 16018, 95214947/10000000, 19362937/2000000, ⟨519248169097957, 198588557486258, 338834029/10000000, 21177127/625000, 329222561/10000000, 175771907/5000000⟩⟩,
⟨16018, 20363, 48407341/5000000, 396859/40000, ⟨460530330297865, 198588557486258, 337633997/10000000, 168817/5000, 329222561/10000000, 87607191/2500000⟩⟩,
⟨20363, 23897, 99214747/10000000, 25203771/2500000, ⟨425115976519692, 198588557486258, 33683383/1000000, 336833833/10000000, 329222561/10000000, 349682997/10000000⟩⟩,
⟨23897, 30379, 100815081/10000000, 10321507/1000000, ⟨377044301642756, 198588557486258, 335633837/10000000, 4195423/125000, 329222561/10000000, 174280589/5000000⟩⟩,
⟨30379, 35650, 103215067/10000000, 52407523/5000000, ⟨348056181633396, 198588557486258, 334833849/10000000, 83708463/2500000, 329222561/10000000, 86952757/2500000⟩⟩,
⟨35650, 41836, 104815043/10000000, 53207563/5000000, ⟨321295054936041, 198588557486258, 20877113/625000, 334033811/10000000, 329222561/10000000, 347059001/10000000⟩⟩,
⟨41836, 49095, 106415123/10000000, 54007563/5000000, ⟨296592719637546, 198588557486258, 20827113/625000, 333233811/10000000, 329222561/10000000, 173152591/5000000⟩⟩,
⟨49095, 59868, 108015123/10000000, 859367/78125, ⟨268584993261015, 198588557486258, 83060471/2500000, 332241887/10000000, 329222561/10000000, 10792749/312500⟩⟩,
⟨59868, 73241, 109998973/10000000, 28003777/2500000, ⟨242829802065839, 198588557486258, 165616909/5000000, 331233821/10000000, 329222561/10000000, 86103151/2500000⟩⟩,
⟨73241, 93108, 22403021/2000000, 22883031/2000000, ⟨215370204072481, 198588557486258, 165016897/5000000, 330033797/10000000, 329222561/10000000, 42908937/1250000⟩⟩,
⟨93108, 118364, 7150947/625000, 116815201/10000000, ⟨191015804475540, 191015804475540, 328833771/10000000, 164416887/5000000, 328833771/10000000, 342109771/10000000⟩⟩,
⟨118364, 150470, 58407599/5000000, 14901899/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨150470, 191285, 119215189/10000000, 121615199/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨191285, 247318, 30403799/2500000, 7761519/625000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨247318, 425712, 124184301/10000000, 25923037/2000000, ⟨100721265178298, 100721265178298, 322433779/10000000, 161216891/5000000, 322433779/10000000, 335709779/10000000⟩⟩,
⟨425712, 687983, 64807591/5000000, 33603799/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨687983, 1111832, 134415193/10000000, 69607599/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1111832, 1796803, 27843039/2000000, 144015197/10000000, ⟨49026273821278, 49026273821278, 315233773/10000000, 19702111/625000, 315233773/10000000, 328509773/10000000⟩⟩,
⟨1796803, 2680516, 72007597/5000000, 185019/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2680516, 3998860, 148015197/10000000, 190019/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3998860, 5965598, 152015197/10000000, 195019/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5965598, 8899627, 156015197/10000000, 160015201/10000000, ⟨22028920522754, 22028920522754, 307233771/10000000, 153616887/5000000, 307233771/10000000, 320509771/10000000⟩⟩,
⟨8899627, 12255924, 80007599/5000000, 163215201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨12255924, 16877973, 81607599/5000000, 166415201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨16877973, 23243126, 83207599/5000000, 169615201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨23243126, 37562621, 84807599/5000000, 174415201/10000000, ⟨10722626397099, 10722626397099, 300033771/10000000, 150016887/5000000, 300033771/10000000, 313309771/10000000⟩⟩,
⟨37562621, 71236793, 87207599/5000000, 180815201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨71236793, 218330384, 90407599/5000000, 192015201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨218330384, 1613255461, 96007599/5000000, 212015201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1613255461, 69286782760, 106007599/5000000, 249615201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨69286782760, 198588557486257, 124807599/5000000, 82305641/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨193620687/5000000,[]⟩,⟨7761519/625000,[]⟩)
private theorem ok3 : check rules3 v3 2348 bins3 (restrictWindow PackedActualS8Row218.row (439/2) (220)) (220) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2227 bins0) (.leaf rules1 v1 2266 bins1)) (.split (.leaf rules2 v2 2307 bins2) (.leaf rules3 v3 2348 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job8 entry :=
  priceJob pe _ _ _ 220 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 30).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row218.row 218 220) 220 entry=true
    exact (windowNode PackedActualS8Row218.row (218) (219) (220) entry (.split (.leaf rules0 v0 2227 bins0) (.leaf rules1 v1 2266 bins1)) (.split (.leaf rules2 v2 2307 bins2) (.leaf rules3 v3 2348 bins3)) (by decide +kernel) (windowNode PackedActualS8Row218.row (218) (437/2) (219) entry (.leaf rules0 v0 2227 bins0) (.leaf rules1 v1 2266 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row218.row (219) (439/2) (220) entry (.leaf rules2 v2 2307 bins2) (.leaf rules3 v3 2348 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon218J8K36End41MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon218J8K42End47MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨929/3200, 187/640, 388180691849/200000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨45481594023542008, 196135134632525, 9589021/250000, 383560843/10000000, 41137281/1250000, 39028979/1000000⟩, ⟨23176653, 23176653, 84793279/5000000, 169586561/10000000, 84793279/5000000, 91431279/5000000⟩, 0, 1/20, 5568473624232021499283814534382235924365921180144425739895039741991/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2227, 2613, 15416821/2000000, 4917659/625000, ⟨889745852876101, 196135134632526, 21513723/625000, 344219571/10000000, 41137281/1250000, 89121707/2500000⟩⟩,
⟨2613, 3067, 78682541/10000000, 80284553/10000000, ⟨821256442144121, 196135134632526, 85854641/2500000, 343418567/10000000, 41137281/1250000, 1778777/50000⟩⟩,
⟨3067, 3899, 1605691/200000, 16536951/2000000, ⟨728381756573434, 196135134632526, 342218463/10000000, 171109233/5000000, 41137281/1250000, 177328097/5000000⟩⟩,
⟨3899, 4956, 5167797/625000, 10635443/1250000, ⟨646055798065029, 196135134632526, 85254767/2500000, 341019071/10000000, 41137281/1250000, 88388403/2500000⟩⟩,
⟨4956, 6002, 85083541/10000000, 43499241/5000000, ⟨587067017689814, 196135134632526, 340061599/10000000, 170030801/5000000, 41137281/1250000, 88167633/2500000⟩⟩,
⟨6002, 7394, 86998479/10000000, 89084243/10000000, ⟨528927264609417, 196135134632526, 339018719/10000000, 169509361/5000000, 41137281/1250000, 351705743/10000000⟩⟩,
⟨7394, 9400, 1113553/125000, 91484651/10000000, ⟨469106823895928, 196135134632526, 67563703/2000000, 168909259/5000000, 41137281/1250000, 87647903/2500000⟩⟩,
⟨9400, 11031, 11435581/1250000, 93084649/10000000, ⟨433040220273338, 196135134632526, 84254629/2500000, 337018519/10000000, 41137281/1250000, 174923361/5000000⟩⟩,
⟨11031, 14023, 46542323/5000000, 95484543/10000000, ⟨384074266901634, 196135134632526, 335818569/10000000, 83954643/2500000, 41137281/1250000, 34872603/1000000⟩⟩,
⟨14023, 17827, 4774227/500000, 12235587/1250000, ⟨340640706665089, 196135134632526, 83654623/2500000, 66923699/2000000, 41137281/1250000, 86900279/2500000⟩⟩,
⟨17827, 22662, 97884693/10000000, 100284449/10000000, ⟨302124927836486, 196135134632526, 41677327/1250000, 333418619/10000000, 41137281/1250000, 173236139/5000000⟩⟩,
⟨22662, 28810, 50142223/5000000, 5134239/500000, ⟨267956346781885, 196135134632526, 6644369/200000, 332218453/10000000, 41137281/1250000, 2158369/62500⟩⟩,
⟨28810, 36624, 102684777/10000000, 6567787/625000, ⟨237658192408322, 196135134632526, 20688659/625000, 331018547/10000000, 41137281/1250000, 172100953/5000000⟩⟩,
⟨36624, 42979, 105084589/10000000, 106684671/10000000, ⟨219385299958474, 196135134632526, 66043701/2000000, 82554627/2500000, 41137281/1250000, 343441413/10000000⟩⟩,
⟨42979, 50436, 26671167/2500000, 54142303/5000000, ⟨202518806480742, 196135134632526, 329418537/10000000, 16470927/500000, 41137281/1250000, 68535827/2000000⟩⟩,
⟨50436, 59868, 108284603/10000000, 859367/78125, ⟨185882413314183, 185882413314183, 328561353/10000000, 82140339/2500000, 328561353/10000000, 341837353/10000000⟩⟩,
⟨59868, 75243, 109998973/10000000, 112284783/10000000, ⟨165806910012407, 165806910012407, 327418449/10000000, 81854613/2500000, 327418449/10000000, 340694449/10000000⟩⟩,
⟨75243, 89997, 5614239/500000, 57037659/5000000, ⟨151607840230183, 151607840230183, 163261591/5000000, 65304637/2000000, 163261591/5000000, 169899591/5000000⟩⟩,
⟨89997, 112249, 22815063/2000000, 465139/40000, ⟨135751437449052, 135751437449052, 65083693/2000000, 81354617/2500000, 65083693/2000000, 67738893/2000000⟩⟩,
⟨112249, 142697, 116284747/10000000, 118684789/10000000, ⟨120400490415089, 120400490415089, 162109223/5000000, 324218449/10000000, 162109223/5000000, 168747223/5000000⟩⟩,
⟨142697, 181403, 59342393/5000000, 24216953/2000000, ⟨106785785047207, 106785785047207, 161509229/5000000, 323018461/10000000, 161509229/5000000, 168147229/5000000⟩⟩,
⟨181403, 212879, 60542381/5000000, 61342397/5000000, ⟨98575563091365, 98575563091365, 80554611/2500000, 322218447/10000000, 80554611/2500000, 83873611/2500000⟩⟩,
⟨212879, 249816, 122684791/10000000, 124284801/10000000, ⟨90996680989512, 90996680989512, 8035461/250000, 321418443/10000000, 8035461/250000, 8367361/250000⟩⟩,
⟨249816, 293161, 62142399/5000000, 62942387/5000000, ⟨84000637119494, 84000637119494, 320618453/10000000, 40077307/1250000, 320618453/10000000, 333894453/10000000⟩⟩,
⟨293161, 344028, 125884771/10000000, 25496957/2000000, ⟨77542318457549, 77542318457549, 19988653/625000, 319818451/10000000, 19988653/625000, 20818403/625000⟩⟩,
⟨344028, 403721, 63742391/5000000, 25816959/2000000, ⟨71580546060552, 71580546060552, 319018443/10000000, 159509223/5000000, 319018443/10000000, 332294443/10000000⟩⟩,
⟨403721, 473771, 16135599/1250000, 26136959/2000000, ⟨66077170920786, 66077170920786, 318218443/10000000, 159109223/5000000, 318218443/10000000, 331494443/10000000⟩⟩,
⟨473771, 555975, 16335599/1250000, 33071197/2500000, ⟨60996939576898, 60996939576898, 317418447/10000000, 6348369/200000, 317418447/10000000, 330694447/10000000⟩⟩,
⟨555975, 652443, 26456957/2000000, 16735599/1250000, ⟨56307259338127, 56307259338127, 79154611/2500000, 316618447/10000000, 79154611/2500000, 82473611/2500000⟩⟩,
⟨652443, 765649, 133884789/10000000, 135484793/10000000, ⟨51978149926770, 51978149926770, 78954611/2500000, 315818447/10000000, 78954611/2500000, 82273611/2500000⟩⟩,
⟨765649, 898498, 13548479/1000000, 137084799/10000000, ⟨47981864495535, 47981864495535, 315018441/10000000, 78754611/2500000, 315018441/10000000, 328294441/10000000⟩⟩,
⟨898498, 1054397, 34271199/2500000, 138684797/10000000, ⟨44292847028450, 44292847028450, 157109221/5000000, 62843689/2000000, 157109221/5000000, 163747221/5000000⟩⟩,
⟨1054397, 1237346, 69342397/5000000, 28056959/2000000, ⟨40887456767945, 40887456767945, 313418443/10000000, 156709223/5000000, 313418443/10000000, 326694443/10000000⟩⟩,
⟨1237346, 1452039, 17535599/1250000, 28376959/2000000, ⟨37743879473040, 37743879473040, 312618443/10000000, 156309223/5000000, 312618443/10000000, 325894443/10000000⟩⟩,
⟨1452039, 1703984, 17735599/1250000, 143484797/10000000, ⟨34841987533351, 34841987533351, 155909221/5000000, 62363689/2000000, 155909221/5000000, 162547221/5000000⟩⟩,
⟨1703984, 1999644, 71742397/5000000, 145084799/10000000, ⟨32163206205962, 32163206205962, 311018441/10000000, 77754611/2500000, 311018441/10000000, 324294441/10000000⟩⟩,
⟨1999644, 2346604, 36271199/2500000, 146684799/10000000, ⟨29690381224511, 29690381224511, 310218441/10000000, 77554611/2500000, 310218441/10000000, 323494441/10000000⟩⟩,
⟨2346604, 2753766, 36671199/2500000, 148284801/10000000, ⟨27407672774789, 27407672774789, 7735461/250000, 309418443/10000000, 7735461/250000, 8067361/250000⟩⟩,
⟨2753766, 3231574, 74142399/5000000, 46839/3125, ⟨25300472074692, 25300472074692, 7715461/250000, 308618443/10000000, 7715461/250000, 8047361/250000⟩⟩,
⟨3231574, 3792287, 149884797/10000000, 47339/3125, ⟨23355280019092, 23355280019092, 7695461/250000, 307818443/10000000, 7695461/250000, 8027361/250000⟩⟩,
⟨3792287, 4450290, 151484797/10000000, 47839/3125, ⟨21559640809526, 21559640809526, 307018441/10000000, 76754611/2500000, 307018441/10000000, 320294441/10000000⟩⟩,
⟨4450290, 5222464, 153084797/10000000, 48339/3125, ⟨19902056270563, 19902056270563, 7655461/250000, 306218443/10000000, 7655461/250000, 7987361/250000⟩⟩,
⟨5222464, 6128619, 154684797/10000000, 156284801/10000000, ⟨18371912386931, 18371912386931, 7635461/250000, 305418443/10000000, 7635461/250000, 7967361/250000⟩⟩,
⟨6128619, 7192001, 78142399/5000000, 157884801/10000000, ⟨16959412663126, 16959412663126, 7615461/250000, 304618443/10000000, 7615461/250000, 7947361/250000⟩⟩,
⟨7192001, 8439891, 78942399/5000000, 159484801/10000000, ⟨15655511386190, 15655511386190, 7595461/250000, 303818443/10000000, 7595461/250000, 7927361/250000⟩⟩,
⟨8439891, 9904304, 79742399/5000000, 161084801/10000000, ⟨14451858353797, 14451858353797, 7575461/250000, 303018443/10000000, 7575461/250000, 7907361/250000⟩⟩,
⟨9904304, 11622808, 80542399/5000000, 162684801/10000000, ⟨13340746919425, 13340746919425, 7555461/250000, 302218443/10000000, 7555461/250000, 7887361/250000⟩⟩,
⟨11622808, 13639492, 81342399/5000000, 164284801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨13639492, 17339193, 82142399/5000000, 166684801/10000000, ⟨10922479466556, 10922479466556, 7505461/250000, 300218443/10000000, 7505461/250000, 7837361/250000⟩⟩,
⟨17339193, 22042434, 83342399/5000000, 169084801/10000000, ⟨9687370339489, 9687370339489, 7475461/250000, 299018443/10000000, 7475461/250000, 7807361/250000⟩⟩,
⟨22042434, 28021426, 84542399/5000000, 171484801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨28021426, 57568148, 85742399/5000000, 178684801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨57568148, 191132984, 89342399/5000000, 190684801/10000000, ⟨3289787584187, 3289787584187, 7205461/250000, 288218443/10000000, 7205461/250000, 7537361/250000⟩⟩,
⟨191132984, 1412292348, 95342399/5000000, 210684801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1412292348, 60655733373, 105342399/5000000, 248284801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨60655733373, 196135134632525, 124142399/5000000, 329098251/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨383560843/10000000,[]⟩,⟨169586561/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2227 bins0 (restrictWindow PackedActualS8Row218.row (218) (437/2)) (437/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨49616495160256824, 211512719058659, 96107749/2500000, 384430999/10000000, 329853061/10000000, 48893999/1250000⟩, ⟨24095893, 24095893, 84987759/5000000, 169975521/10000000, 84987759/5000000, 91625759/5000000⟩, 0, 1/20, 233951244466121805630161883764217806817590026409867745808788093233/500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2266, 2881, 77257713/10000000, 79658929/10000000, ⟨924388329706900, 211512719058660, 86150383/2500000, 68920307/2000000, 329853061/10000000, 356903599/10000000⟩⟩,
⟨2881, 3663, 39829463/5000000, 82060379/10000000, ⟨819799452112320, 211512719058660, 343400807/10000000, 34340081/1000000, 329853061/10000000, 355805027/10000000⟩⟩,
⟨3663, 4657, 10257547/1250000, 84461269/10000000, ⟨727064540192974, 211512719058660, 171100181/5000000, 68440073/2000000, 329853061/10000000, 70940539/2000000⟩⟩,
⟨4657, 6002, 42230633/5000000, 43499241/5000000, ⟨640439467158430, 211512719058660, 85232939/2500000, 340931759/10000000, 329853061/10000000, 176766697/5000000⟩⟩,
⟨6002, 7526, 86998479/10000000, 89261191/10000000, ⟨571931446581715, 211512719058660, 339800401/10000000, 84950101/2500000, 329853061/10000000, 44060849/1250000⟩⟩,
⟨7526, 9567, 22315297/2500000, 91660751/10000000, ⟨507268852091480, 211512719058660, 338600621/10000000, 21162539/625000, 329853061/10000000, 175686477/5000000⟩⟩,
⟨9567, 12163, 22915187/2500000, 4703077/500000, ⟨449889367856845, 211512719058660, 337400227/10000000, 33740023/1000000, 329853061/10000000, 350254477/10000000⟩⟩,
⟨12163, 15462, 94061537/10000000, 3014419/312500, ⟨399018699298104, 211512719058660, 84050073/2500000, 67240059/2000000, 329853061/10000000, 349132347/10000000⟩⟩,
⟨15462, 19656, 19292281/2000000, 98861381/10000000, ⟨353898328424107, 211512719058660, 167500153/5000000, 335000309/10000000, 329853061/10000000, 13920243/400000⟩⟩,
⟨19656, 24988, 49430689/5000000, 101261511/10000000, ⟨313877608110021, 211512719058660, 333800241/10000000, 83450061/2500000, 329853061/10000000, 17343781/500000⟩⟩,
⟨24988, 31766, 25315377/2500000, 1295769/125000, ⟨278384350318311, 211512719058660, 332600237/10000000, 4157503/125000, 329853061/10000000, 345741099/10000000⟩⟩,
⟨31766, 37278, 103661517/10000000, 26315397/2500000, ⟨256980269993479, 211512719058660, 331800203/10000000, 165900103/5000000, 329853061/10000000, 13799297/400000⟩⟩,
⟨37278, 47389, 21052317/2000000, 6728841/625000, ⟨227922558263800, 211512719058660, 330600269/10000000, 20662517/625000, 329853061/10000000, 85960267/2500000⟩⟩,
⟨47389, 59868, 107661453/10000000, 859367/78125, ⟨202781675941397, 202781675941397, 329431509/10000000, 41178939/1250000, 329431509/10000000, 342707509/10000000⟩⟩,
⟨59868, 70697, 109998973/10000000, 55830793/5000000, ⟨186605994367995, 186605994367995, 82150051/2500000, 328600207/10000000, 82150051/2500000, 85469051/2500000⟩⟩,
⟨70697, 89873, 111661583/10000000, 11406153/1000000, ⟨165505131489866, 165505131489866, 40925029/1250000, 65480047/2000000, 40925029/1250000, 42584529/1250000⟩⟩,
⟨89873, 114251, 114061527/10000000, 29115383/2500000, ⟨146789867367203, 146789867367203, 326200231/10000000, 163100117/5000000, 326200231/10000000, 339476231/10000000⟩⟩,
⟨114251, 145242, 116461529/10000000, 118861567/10000000, ⟨130190703204836, 130190703204836, 325000213/10000000, 40625027/1250000, 325000213/10000000, 338276213/10000000⟩⟩,
⟨145242, 184639, 29715391/2500000, 6063079/500000, ⟨115468723140447, 115468723140447, 323800207/10000000, 32380021/1000000, 323800207/10000000, 337076207/10000000⟩⟩,
⟨184639, 234722, 121261577/10000000, 123661573/10000000, ⟨102411607848365, 102411607848365, 32260021/1000000, 322600213/10000000, 32260021/1000000, 33587621/1000000⟩⟩,
⟨234722, 298391, 12366157/1000000, 126061601/10000000, ⟨90830817530637, 90830817530637, 80350049/2500000, 321400199/10000000, 80350049/2500000, 83669049/2500000⟩⟩,
⟨298391, 350165, 63030799/5000000, 127661599/10000000, ⟨83847422272340, 83847422272340, 320600197/10000000, 1603001/50000, 320600197/10000000, 333876197/10000000⟩⟩,
⟨350165, 410922, 31915399/2500000, 32315397/2500000, ⟨77400966989173, 77400966989173, 159900101/5000000, 63960041/2000000, 159900101/5000000, 166538101/5000000⟩⟩,
⟨410922, 482222, 25852317/2000000, 163577/12500, ⟨71450055931756, 71450055931756, 319000197/10000000, 1595001/50000, 319000197/10000000, 332276197/10000000⟩⟩,
⟨482222, 565892, 130861597/10000000, 132461587/10000000, ⟨65956758826382, 65956758826382, 318200203/10000000, 159100103/5000000, 318200203/10000000, 331476203/10000000⟩⟩,
⟨565892, 664081, 8278849/625000, 33515399/2500000, ⟨60885735354992, 60885735354992, 317400199/10000000, 158700101/5000000, 317400199/10000000, 330676199/10000000⟩⟩,
⟨664081, 779306, 134061593/10000000, 16957699/1250000, ⟨56204627402401, 56204627402401, 316600201/10000000, 79150051/2500000, 316600201/10000000, 329876201/10000000⟩⟩,
⟨779306, 914524, 135661589/10000000, 137261591/10000000, ⟨51883412079960, 51883412079960, 315800201/10000000, 78950051/2500000, 315800201/10000000, 329076201/10000000⟩⟩,
⟨914524, 1073204, 34315397/2500000, 138861593/10000000, ⟨47894422579300, 47894422579300, 1575001/50000, 315000203/10000000, 1575001/50000, 1641381/50000⟩⟩,
⟨1073204, 1259417, 13886159/1000000, 35115399/2500000, ⟨44212116674449, 44212116674449, 314200199/10000000, 157100101/5000000, 314200199/10000000, 327476199/10000000⟩⟩,
⟨1259417, 1477940, 140461593/10000000, 142061599/10000000, ⟨40812921267595, 40812921267595, 313400197/10000000, 1567001/50000, 313400197/10000000, 326676197/10000000⟩⟩,
⟨1477940, 1734379, 35515399/2500000, 143661601/10000000, ⟨37675071036952, 37675071036952, 78150049/2500000, 312600199/10000000, 78150049/2500000, 81469049/2500000⟩⟩,
⟨1734379, 2035312, 71830799/5000000, 72630799/5000000, ⟨34778479145046, 34778479145046, 311800197/10000000, 1559001/50000, 311800197/10000000, 325076197/10000000⟩⟩,
⟨2035312, 2388461, 29052319/2000000, 146861599/10000000, ⟨32104580973893, 32104580973893, 311000197/10000000, 1555001/50000, 311000197/10000000, 324276197/10000000⟩⟩,
⟨2388461, 2802885, 36715399/2500000, 185577/12500, ⟨29636263218309, 29636263218309, 310200197/10000000, 1551001/50000, 310200197/10000000, 323476197/10000000⟩⟩,
⟨2802885, 3289216, 148461597/10000000, 150061599/10000000, ⟨27357719095997, 27357719095997, 309400197/10000000, 1547001/50000, 309400197/10000000, 322676197/10000000⟩⟩,
⟨3289216, 3859931, 37515399/2500000, 189577/12500, ⟨25254356824050, 25254356824050, 308600197/10000000, 1543001/50000, 308600197/10000000, 321876197/10000000⟩⟩,
⟨3859931, 4529671, 151661597/10000000, 191577/12500, ⟨23312709575458, 23312709575458, 307800197/10000000, 1539001/50000, 307800197/10000000, 321076197/10000000⟩⟩,
⟨4529671, 5315618, 153261597/10000000, 193577/12500, ⟨21520343612595, 21520343612595, 307000197/10000000, 1535001/50000, 307000197/10000000, 320276197/10000000⟩⟩,
⟨5315618, 6237936, 154861597/10000000, 156461601/10000000, ⟨19865780186870, 19865780186870, 76550049/2500000, 306200199/10000000, 76550049/2500000, 79869049/2500000⟩⟩,
⟨6237936, 7320286, 78230799/5000000, 158061601/10000000, ⟨18338426059162, 18338426059162, 76350049/2500000, 305400199/10000000, 76350049/2500000, 79669049/2500000⟩⟩,
⟨7320286, 8590435, 79030799/5000000, 159661601/10000000, ⟨16928501059050, 16928501059050, 76150049/2500000, 304600199/10000000, 76150049/2500000, 79469049/2500000⟩⟩,
⟨8590435, 10080969, 79830799/5000000, 161261601/10000000, ⟨15626975938185, 15626975938185, 75950049/2500000, 303800199/10000000, 75950049/2500000, 79269049/2500000⟩⟩,
⟨10080969, 11830127, 80630799/5000000, 162861601/10000000, ⟨14425516757312, 14425516757312, 75750049/2500000, 303000199/10000000, 75750049/2500000, 79069049/2500000⟩⟩,
⟨11830127, 13882783, 81430799/5000000, 164461601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨13882783, 17648476, 82230799/5000000, 166861601/10000000, ⟨11810614076066, 11810614076066, 75250049/2500000, 301000199/10000000, 75250049/2500000, 78569049/2500000⟩⟩,
⟨17648476, 22435610, 83430799/5000000, 169261601/10000000, ⟨10475075022131, 10475075022131, 74950049/2500000, 299800199/10000000, 74950049/2500000, 78269049/2500000⟩⟩,
⟨22435610, 24095893, 84630799/5000000, 169975521/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨24095893, 30896701, 84987759/5000000, 172461601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨30896701, 63475210, 86230799/5000000, 179661601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨63475210, 194542265, 89830799/5000000, 190861601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨194542265, 1437483712, 95430799/5000000, 210861601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1437483712, 66879611714, 105430799/5000000, 249261601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨66879611714, 211512719058659, 124630799/5000000, 41231633/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨384430999/10000000,[]⟩,⟨169975521/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2266 bins1 (restrictWindow PackedActualS8Row218.row (437/2) (219)) (219) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨54127315562280488, 228095952351461, 12040661/312500, 77060231/2000000, 330607873/10000000, 392014191/10000000⟩, ⟨25051593, 25051593, 85182239/5000000, 170364481/10000000, 85182239/5000000, 91820239/5000000⟩, 0, 1/20, 982911808167111701236089428830879226506122123173589137000860218767/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2307, 2933, 77437031/10000000, 19959453/2500000, ⟨999448584755139, 228095952351462, 345382247/10000000, 1381529/40000, 330607873/10000000, 17884213/500000⟩⟩,
⟨2933, 3728, 79837809/10000000, 82236273/10000000, ⟨886499585759660, 228095952351462, 43022877/1250000, 344183019/10000000, 330607873/10000000, 356586917/10000000⟩⟩,
⟨3728, 4740, 8223627/1000000, 42318963/5000000, ⟨786189642518776, 228095952351462, 34298219/1000000, 342982193/10000000, 330607873/10000000, 355484109/10000000⟩⟩,
⟨4740, 6002, 84637923/10000000, 43499241/5000000, ⟨698664204826588, 228095952351462, 42725239/1250000, 68360383/2000000, 330607873/10000000, 354396251/10000000⟩⟩,
⟨6002, 7071, 86998479/10000000, 88637573/10000000, ⟨643688974337374, 228095952351462, 170491183/5000000, 340982369/10000000, 330607873/10000000, 70727717/2000000⟩⟩,
⟨7071, 8989, 8863757/1000000, 9103757/1000000, ⟨570900993300522, 228095952351462, 10618199/312500, 339782371/10000000, 330607873/10000000, 176262897/5000000⟩⟩,
⟨8989, 11428, 91037567/10000000, 93438219/10000000, ⟨506327333591141, 228095952351462, 338582043/10000000, 169291023/5000000, 330607873/10000000, 87852161/2500000⟩⟩,
⟨11428, 14528, 11679777/1250000, 95838333/10000000, ⟨449069514162617, 228095952351462, 337381987/10000000, 33738199/1000000, 330607873/10000000, 87571919/2500000⟩⟩,
⟨14528, 18468, 9583833/1000000, 98237949/10000000, ⟨398296560351681, 228095952351462, 168091089/5000000, 336182181/10000000, 330607873/10000000, 349162859/10000000⟩⟩,
⟨18468, 23478, 49118973/5000000, 6289887/625000, ⟨353253065819481, 228095952351462, 334982057/10000000, 16749103/500000, 330607873/10000000, 174016827/5000000⟩⟩,
⟨23478, 29847, 100638189/10000000, 51519199/5000000, ⟨313304148919583, 228095952351462, 166890977/5000000, 333781957/10000000, 330607873/10000000, 346900357/10000000⟩⟩,
⟨29847, 37942, 20607679/2000000, 105438141/10000000, ⟨277879416969407, 228095952351462, 166291041/5000000, 66516417/2000000, 330607873/10000000, 86440789/2500000⟩⟩,
⟨37942, 48234, 52719069/5000000, 26959549/2500000, ⟨246456257497016, 228095952351462, 66276411/2000000, 165691029/5000000, 330607873/10000000, 34462167/1000000⟩⟩,
⟨48234, 59868, 107838193/10000000, 859367/78125, ⟨221217313485697, 221217313485697, 66060333/2000000, 82575417/2500000, 66060333/2000000, 68715533/2000000⟩⟩,
⟨59868, 71958, 109998973/10000000, 5591919/500000, ⟨201779455987847, 201779455987847, 329381963/10000000, 164690983/5000000, 329381963/10000000, 342657963/10000000⟩⟩,
⟨71958, 89997, 111838377/10000000, 57037659/5000000, ⟨180427392355847, 180427392355847, 164131747/5000000, 328263497/10000000, 164131747/5000000, 170769747/5000000⟩⟩,
⟨89997, 107348, 22815063/2000000, 115838313/10000000, ⟨165203601202802, 165203601202802, 81845499/2500000, 327381999/10000000, 81845499/2500000, 85164499/2500000⟩⟩,
⟨107348, 136467, 11583831/1000000, 118238383/10000000, ⟨146521942159136, 146521942159136, 163090981/5000000, 65236393/2000000, 163090981/5000000, 169728981/5000000⟩⟩,
⟨136467, 173483, 5911919/500000, 2412767/200000, ⟨129953513846574, 129953513846574, 162490989/5000000, 324981981/10000000, 162490989/5000000, 169128989/5000000⟩⟩,
⟨173483, 220541, 120638347/10000000, 12303839/1000000, ⟨115258196347090, 115258196347090, 161890979/5000000, 323781961/10000000, 161890979/5000000, 168528979/5000000⟩⟩,
⟨220541, 280362, 123038387/10000000, 125438371/10000000, ⟨102224951724557, 102224951724557, 20161373/625000, 322581971/10000000, 20161373/625000, 20991123/625000⟩⟩,
⟨280362, 356411, 3919949/312500, 79899/6250, ⟨90665265819716, 90665265819716, 321381953/10000000, 80345489/2500000, 321381953/10000000, 334657953/10000000⟩⟩,
⟨356411, 418252, 127838397/10000000, 32359599/2500000, ⟨83694607241442, 83694607241442, 64116391/2000000, 160290979/5000000, 64116391/2000000, 66771591/2000000⟩⟩,
⟨418252, 490823, 129438393/10000000, 13103839/1000000, ⟨77259881205832, 77259881205832, 159890979/5000000, 319781961/10000000, 159890979/5000000, 166528979/5000000⟩⟩,
⟨490823, 575986, 131038387/10000000, 33159597/2500000, ⟨71319867076206, 71319867076206, 318981959/10000000, 159490981/5000000, 318981959/10000000, 332257959/10000000⟩⟩,
⟨575986, 675926, 26527677/2000000, 13423839/1000000, ⟨65836526964654, 65836526964654, 159090979/5000000, 318181961/10000000, 159090979/5000000, 165728979/5000000⟩⟩,
⟨675926, 793207, 134238387/10000000, 135838397/10000000, ⟨60774755419879, 60774755419879, 63476391/2000000, 158690979/5000000, 63476391/2000000, 66131591/2000000⟩⟩,
⟨793207, 930837, 67919197/5000000, 34359599/2500000, ⟨56102171304212, 56102171304212, 63316391/2000000, 158290979/5000000, 63316391/2000000, 65971591/2000000⟩⟩,
⟨930837, 1092347, 137438393/10000000, 139038393/10000000, ⟨51788839425823, 51788839425823, 78945489/2500000, 315781959/10000000, 78945489/2500000, 82264489/2500000⟩⟩,
⟨1092347, 1281882, 13903839/1000000, 87899/6250, ⟨47807107067629, 47807107067629, 314981953/10000000, 78745489/2500000, 314981953/10000000, 328257953/10000000⟩⟩,
⟨1281882, 1504302, 140638397/10000000, 142238397/10000000, ⟨44131528789224, 44131528789224, 157090977/5000000, 314181957/10000000, 157090977/5000000, 163728977/5000000⟩⟩,
⟨1504302, 1765315, 71119197/5000000, 143838399/10000000, ⟨40738532734654, 40738532734654, 156690977/5000000, 313381957/10000000, 156690977/5000000, 163328977/5000000⟩⟩,
⟨1765315, 2071616, 35959599/2500000, 145438397/10000000, ⟨37606408610477, 37606408610477, 156290977/5000000, 312581957/10000000, 156290977/5000000, 162928977/5000000⟩⟩,
⟨2071616, 2431065, 72719197/5000000, 147038401/10000000, ⟨34715082638500, 34715082638500, 4871593/156250, 62356391/2000000, 4871593/156250, 10158061/312500⟩⟩,
⟨2431065, 2852881, 73519199/5000000, 148638401/10000000, ⟨32046061404432, 32046061404432, 310981953/10000000, 77745489/2500000, 310981953/10000000, 324257953/10000000⟩⟩,
⟨2852881, 3347887, 74319199/5000000, 150238401/10000000, ⟨29582242532786, 29582242532786, 4846593/156250, 62036391/2000000, 4846593/156250, 10108061/312500⟩⟩,
⟨3347887, 3928781, 75119199/5000000, 151838399/10000000, ⟨27307854388071, 27307854388071, 309381953/10000000, 77345489/2500000, 309381953/10000000, 322657953/10000000⟩⟩,
⟨3928781, 4610468, 37959599/2500000, 153438401/10000000, ⟨25208324619535, 25208324619535, 4821593/156250, 61716391/2000000, 4821593/156250, 10058061/312500⟩⟩,
⟨4610468, 5410434, 76719199/5000000, 96899/6250, ⟨23270217205945, 23270217205945, 307781953/10000000, 76945489/2500000, 307781953/10000000, 321057953/10000000⟩⟩,
⟨5410434, 6349203, 155038397/10000000, 97899/6250, ⟨21481118082639, 21481118082639, 306981953/10000000, 76745489/2500000, 306981953/10000000, 320257953/10000000⟩⟩,
⟨6349203, 7450859, 156638397/10000000, 98899/6250, ⟨19829570898271, 19829570898271, 306181953/10000000, 76545489/2500000, 306181953/10000000, 319457953/10000000⟩⟩,
⟨7450859, 8743665, 158238397/10000000, 159838401/10000000, ⟨18305000027620, 18305000027620, 4771593/156250, 61076391/2000000, 4771593/156250, 9958061/312500⟩⟩,
⟨8743665, 10260785, 79919199/5000000, 161438401/10000000, ⟨16897645511718, 16897645511718, 304581953/10000000, 76145489/2500000, 304581953/10000000, 317857953/10000000⟩⟩,
⟨10260785, 12041143, 80719199/5000000, 163038401/10000000, ⟨15598492620468, 15598492620468, 4746593/156250, 60756391/2000000, 4746593/156250, 9908061/312500⟩⟩,
⟨12041143, 14130413, 81519199/5000000, 164638401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨14130413, 17963275, 82319199/5000000, 167038401/10000000, ⟨12770965437714, 12770965437714, 4715343/156250, 60356391/2000000, 4715343/156250, 9845561/312500⟩⟩,
⟨17963275, 22835799, 83519199/5000000, 169438401/10000000, ⟨11326830015335, 11326830015335, 4696593/156250, 60116391/2000000, 4696593/156250, 9808061/312500⟩⟩,
⟨22835799, 25051593, 84719199/5000000, 170364481/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨25051593, 31447813, 85182239/5000000, 172638401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨31447813, 64607431, 86319199/5000000, 179838401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨64607431, 214504226, 89919199/5000000, 191838401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨214504226, 1584983762, 95919199/5000000, 211838401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1584983762, 68072557818, 105919199/5000000, 249438401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨68072557818, 228095952351461, 124719199/5000000, 82651969/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨77060231/2000000,[]⟩,⟨170364481/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2307 bins2 (restrictWindow PackedActualS8Row218.row (219) (439/2)) (439/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨59048231450364048, 245979361008028, 96542827/2500000, 386171311/10000000, 165681343/5000000, 98219097/2500000⟩, ⟨26045198, 26045198, 85376719/5000000, 170753441/10000000, 85376719/5000000, 92014719/5000000⟩, 0, 1/20, 3303647731693919176949256032466391467670600813725139315275894367481/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2348, 2985, 7761319/1000000, 5000847/625000, ⟨1080773598087620, 245979361008029, 346164533/10000000, 43270567/1250000, 165681343/5000000, 179233177/5000000⟩⟩,
⟨2985, 3795, 80013549/10000000, 41207199/5000000, ⟨958519614695617, 245979361008029, 34496411/1000000, 344964113/10000000, 165681343/5000000, 71473557/2000000⟩⟩,
⟨3795, 4824, 16482879/2000000, 84813589/10000000, ⟨850165045606391, 245979361008029, 68752903/2000000, 171882259/5000000, 165681343/5000000, 356265979/10000000⟩⟩,
⟨4824, 6002, 42406793/5000000, 43499241/5000000, ⟨762182370289832, 245979361008029, 85668017/2500000, 342672071/10000000, 165681343/5000000, 355259103/10000000⟩⟩,
⟨6002, 7197, 86998479/10000000, 88814197/10000000, ⟨696035103681678, 245979361008029, 341764211/10000000, 170882107/5000000, 165681343/5000000, 177209911/5000000⟩⟩,
⟨7197, 9150, 44407097/5000000, 91215093/10000000, ⟨617300100376737, 245979361008029, 340563763/10000000, 170281883/5000000, 165681343/5000000, 353306509/10000000⟩⟩,
⟨9150, 11632, 9121509/1000000, 93615153/10000000, ⟨547494420764385, 245979361008029, 84840933/2500000, 67872747/2000000, 165681343/5000000, 352189537/10000000⟩⟩,
⟨11632, 14787, 1872303/200000, 48007519/5000000, ⟨485586783948776, 245979361008029, 33816379/1000000, 338163793/10000000, 165681343/5000000, 35106859/1000000⟩⟩,
⟨14787, 18798, 19203007/2000000, 98415059/10000000, ⟨430676397851933, 245979361008029, 16848189/500000, 336963783/10000000, 165681343/5000000, 349943507/10000000⟩⟩,
⟨18798, 23897, 6150941/625000, 25203771/2500000, ⟨381975231548631, 245979361008029, 335763767/10000000, 33576377/1000000, 165681343/5000000, 2725112/78125⟩⟩,
⟨23897, 30379, 100815081/10000000, 10321507/1000000, ⟨338781867487429, 245979361008029, 167281887/5000000, 334563777/10000000, 165681343/5000000, 86920271/2500000⟩⟩,
⟨30379, 38619, 103215067/10000000, 52807499/5000000, ⟨300473643099422, 245979361008029, 33336381/1000000, 333363813/10000000, 165681343/5000000, 173271873/5000000⟩⟩,
⟨38619, 49095, 21122999/2000000, 54007563/5000000, ⟨266494507420476, 245979361008029, 166081873/5000000, 332163749/10000000, 165681343/5000000, 69080437/2000000⟩⟩,
⟨49095, 59868, 108015123/10000000, 859367/78125, ⟨241329003513965, 241329003513965, 331171821/10000000, 20698239/625000, 331171821/10000000, 344447821/10000000⟩⟩,
⟨59868, 73241, 109998973/10000000, 28003777/2500000, ⟨218187447647502, 218187447647502, 66032751/2000000, 165081879/5000000, 66032751/2000000, 68687951/2000000⟩⟩,
⟨73241, 89997, 22403021/2000000, 57037659/5000000, ⟨196830718707172, 196830718707172, 6582673/200000, 329133653/10000000, 6582673/200000, 6848193/200000⟩⟩,
⟨89997, 109263, 22815063/2000000, 29003783/2500000, ⟨178636554800392, 178636554800392, 328163743/10000000, 164081873/5000000, 328163743/10000000, 341439743/10000000⟩⟩,
⟨109263, 138901, 116015129/10000000, 118415169/10000000, ⟨158436123704557, 158436123704557, 13078549/400000, 20435233/625000, 13078549/400000, 13609589/400000⟩⟩,
⟨138901, 176578, 59207583/5000000, 120815181/10000000, ⟨140520147785365, 140520147785365, 162881859/5000000, 325763721/10000000, 162881859/5000000, 169519859/5000000⟩⟩,
⟨176578, 224475, 60407589/5000000, 61607599/5000000, ⟨124630088812355, 124630088812355, 32456371/1000000, 324563713/10000000, 32456371/1000000, 33783971/1000000⟩⟩,
⟨224475, 285363, 24643039/2000000, 5024607/400000, ⟨110537099272665, 110537099272665, 161681861/5000000, 12934549/400000, 161681861/5000000, 168319861/5000000⟩⟩,
⟨285363, 362768, 31403793/2500000, 128015189/10000000, ⟨98037540917793, 98037540917793, 161081857/5000000, 322163717/10000000, 161081857/5000000, 167719857/5000000⟩⟩,
⟨362768, 425712, 64007593/5000000, 25923037/2000000, ⟨90500076951517, 90500076951517, 321363717/10000000, 8034093/250000, 321363717/10000000, 334639717/10000000⟩⟩,
⟨425712, 499578, 64807591/5000000, 16401899/1250000, ⟨83542071947496, 83542071947496, 320563713/10000000, 80140929/2500000, 320563713/10000000, 333839713/10000000⟩⟩,
⟨499578, 586260, 131215189/10000000, 33203797/2500000, ⟨77119066294932, 77119066294932, 63952743/2000000, 159881859/5000000, 63952743/2000000, 66607943/2000000⟩⟩,
⟨586260, 687983, 26563037/2000000, 33603799/2500000, ⟨71189843978101, 71189843978101, 318963711/10000000, 159481857/5000000, 318963711/10000000, 332239711/10000000⟩⟩,
⟨687983, 807356, 134415193/10000000, 136015201/10000000, ⟨65716489526550, 65716489526550, 79540927/2500000, 318163711/10000000, 79540927/2500000, 82859927/2500000⟩⟩,
⟨807356, 947441, 68007599/5000000, 137615201/10000000, ⟨60663967078065, 60663967078065, 317363709/10000000, 2479404/78125, 317363709/10000000, 330639709/10000000⟩⟩,
⟨947441, 1111832, 68807599/5000000, 69607599/5000000, ⟨55999907532001, 55999907532001, 31656371/1000000, 316563713/10000000, 31656371/1000000, 32983971/1000000⟩⟩,
⟨1111832, 1304747, 27843039/2000000, 140815199/10000000, ⟨51694428824897, 51694428824897, 31576371/1000000, 315763713/10000000, 31576371/1000000, 32903971/1000000⟩⟩,
⟨1304747, 1531135, 35203799/2500000, 178019/12500, ⟨47719968967883, 47719968967883, 314963709/10000000, 2460654/78125, 314963709/10000000, 328239709/10000000⟩⟩,
⟨1531135, 1796803, 142415197/10000000, 144015197/10000000, ⟨44051090359295, 44051090359295, 314163711/10000000, 157081857/5000000, 314163711/10000000, 327439711/10000000⟩⟩,
⟨1796803, 2108568, 72007597/5000000, 72807599/5000000, ⟨40664280174471, 40664280174471, 31336371/1000000, 313363713/10000000, 31336371/1000000, 32663971/1000000⟩⟩,
⟨2108568, 2474428, 29123039/2000000, 184019/12500, ⟨37537857724676, 37537857724676, 312563709/10000000, 2441904/78125, 312563709/10000000, 325839709/10000000⟩⟩,
⟨2474428, 2903768, 147215197/10000000, 148815199/10000000, ⟨34651811013658, 34651811013658, 31176371/1000000, 311763713/10000000, 31176371/1000000, 32503971/1000000⟩⟩,
⟨2903768, 3407604, 37203799/2500000, 150415201/10000000, ⟨31987649962753, 31987649962753, 310963709/10000000, 2429404/78125, 310963709/10000000, 324239709/10000000⟩⟩,
⟨3407604, 3998860, 75207599/5000000, 190019/12500, ⟨29528323811169, 29528323811169, 310163709/10000000, 2423154/78125, 310163709/10000000, 323439709/10000000⟩⟩,
⟨3998860, 4692706, 152015197/10000000, 153615201/10000000, ⟨27258077466683, 27258077466683, 309363709/10000000, 2416904/78125, 309363709/10000000, 322639709/10000000⟩⟩,
⟨4692706, 5506941, 76807599/5000000, 194019/12500, ⟨25162378035136, 25162378035136, 308563709/10000000, 2410654/78125, 308563709/10000000, 321839709/10000000⟩⟩,
⟨5506941, 6462456, 155215197/10000000, 156815201/10000000, ⟨23227800913627, 23227800913627, 76940927/2500000, 307763711/10000000, 76940927/2500000, 80259927/2500000⟩⟩,
⟨6462456, 7583762, 78407599/5000000, 158415201/10000000, ⟨21441963236063, 21441963236063, 306963709/10000000, 2398154/78125, 306963709/10000000, 320239709/10000000⟩⟩,
⟨7583762, 8899627, 79207599/5000000, 160015201/10000000, ⟨19793426928653, 19793426928653, 306163709/10000000, 2391904/78125, 306163709/10000000, 319439709/10000000⟩⟩,
⟨8899627, 10443809, 80007599/5000000, 161615201/10000000, ⟨18271635977079, 18271635977079, 305363709/10000000, 2385654/78125, 305363709/10000000, 318639709/10000000⟩⟩,
⟨10443809, 12255924, 80807599/5000000, 163215201/10000000, ⟨16866845430092, 16866845430092, 304563709/10000000, 2379404/78125, 304563709/10000000, 317839709/10000000⟩⟩,
⟨12255924, 14382460, 81607599/5000000, 164815201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨14382460, 18283690, 82407599/5000000, 167215201/10000000, ⟨13809405104690, 13809405104690, 302563709/10000000, 2363779/78125, 302563709/10000000, 315839709/10000000⟩⟩,
⟨18283690, 23243126, 83607599/5000000, 169615201/10000000, ⟨12247843442176, 12247843442176, 75340927/2500000, 301363711/10000000, 75340927/2500000, 78659927/2500000⟩⟩,
⟨23243126, 26045198, 84807599/5000000, 170753441/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨26045198, 32008754, 85376719/5000000, 172815201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨32008754, 65759848, 86407599/5000000, 180015201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨65759848, 218330384, 90007599/5000000, 192015201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨218330384, 1613255461, 96007599/5000000, 212015201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1613255461, 75057475725, 106007599/5000000, 250415201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨75057475725, 245979361008028, 125207599/5000000, 331362689/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨386171311/10000000,[]⟩,⟨170753441/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2348 bins3 (restrictWindow PackedActualS8Row218.row (439/2) (220)) (220) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2227 bins0) (.leaf rules1 v1 2266 bins1)) (.split (.leaf rules2 v2 2307 bins2) (.leaf rules3 v3 2348 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job8 entry :=
  priceJob pe _ _ _ 220 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 30).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row218.row 218 220) 220 entry=true
    exact (windowNode PackedActualS8Row218.row (218) (219) (220) entry (.split (.leaf rules0 v0 2227 bins0) (.leaf rules1 v1 2266 bins1)) (.split (.leaf rules2 v2 2307 bins2) (.leaf rules3 v3 2348 bins3)) (by decide +kernel) (windowNode PackedActualS8Row218.row (218) (437/2) (219) entry (.leaf rules0 v0 2227 bins0) (.leaf rules1 v1 2266 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row218.row (219) (439/2) (220) entry (.leaf rules2 v2 2307 bins2) (.leaf rules3 v3 2348 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon218J8K42End47MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon218J8K48End53MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨187/640, 941/3200, 48402965157/25000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨40896018746878600, 242585417160705, 38249809/1000000, 382498093/10000000, 82805937/2500000, 389861857/10000000⟩, ⟨23176653, 23176653, 84793279/5000000, 169586561/10000000, 84793279/5000000, 91431279/5000000⟩, 0, 1/20, 6887243836315115655203415803425008552147708165701947865428242912021/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2227, 2613, 15416821/2000000, 4917659/625000, ⟨800039309535721, 242585417160706, 171578409/5000000, 343156821/10000000, 82805937/2500000, 177847551/5000000⟩⟩,
⟨2613, 3067, 78682541/10000000, 80284553/10000000, ⟨738455183354745, 242585417160706, 171177907/5000000, 342355817/10000000, 82805937/2500000, 354956143/10000000⟩⟩,
⟨3067, 3899, 1605691/200000, 16536951/2000000, ⟨654944370601717, 242585417160706, 341155713/10000000, 85288929/2500000, 82805937/2500000, 70769129/2000000⟩⟩,
⟨3899, 4956, 5167797/625000, 10635443/1250000, ⟨580918734192140, 242585417160706, 169978159/5000000, 339956321/10000000, 82805937/2500000, 70546353/2000000⟩⟩,
⟨4956, 6002, 85083541/10000000, 43499241/5000000, ⟨527877359546577, 242585417160706, 338998849/10000000, 84749713/2500000, 82805937/2500000, 351839657/10000000⟩⟩,
⟨6002, 7394, 86998479/10000000, 89084243/10000000, ⟨475599411005809, 242585417160706, 337955969/10000000, 84488993/2500000, 82805937/2500000, 350865027/10000000⟩⟩,
⟨7394, 9400, 1113553/125000, 91484651/10000000, ⟨421810226229233, 242585417160706, 67351153/2000000, 42094471/1250000, 82805937/2500000, 349739559/10000000⟩⟩,
⟨9400, 11031, 11435581/1250000, 93084649/10000000, ⟨389379953510075, 242585417160706, 167977883/5000000, 335955769/10000000, 82805937/2500000, 69797421/2000000⟩⟩,
⟨11031, 14023, 46542323/5000000, 95484543/10000000, ⟨345350877791852, 242585417160706, 334755819/10000000, 167377911/5000000, 82805937/2500000, 21740941/625000⟩⟩,
⟨14023, 17827, 4774227/500000, 12235587/1250000, ⟨306296404618419, 242585417160706, 166777871/5000000, 66711149/2000000, 82805937/2500000, 346718773/10000000⟩⟩,
⟨17827, 22662, 97884693/10000000, 100284449/10000000, ⟨271663889051572, 242585417160706, 166177933/5000000, 332355869/10000000, 82805937/2500000, 86394639/2500000⟩⟩,
⟨22662, 28810, 50142223/5000000, 5134239/500000, ⟨240940275216934, 240940275216934, 3311557/100000, 331155703/10000000, 3311557/100000, 3444317/100000⟩⟩,
⟨28810, 36624, 102684777/10000000, 6567787/625000, ⟨213696861351191, 213696861351191, 164977897/5000000, 329955797/10000000, 164977897/5000000, 171615897/5000000⟩⟩,
⟨36624, 42979, 105084589/10000000, 106684671/10000000, ⟨197266290518474, 197266290518474, 65831151/2000000, 164577879/5000000, 65831151/2000000, 68486351/2000000⟩⟩,
⟨42979, 50436, 26671167/2500000, 54142303/5000000, ⟨182100321772911, 182100321772911, 328355787/10000000, 32835579/1000000, 328355787/10000000, 341631787/10000000⟩⟩,
⟨50436, 59874, 108284603/10000000, 54999989/5000000, ⟨167132879153869, 167132879153869, 327498101/10000000, 40937263/1250000, 327498101/10000000, 340774101/10000000⟩⟩,
⟨59874, 75243, 4399999/400000, 112284783/10000000, ⟨149089816348995, 149089816348995, 326355699/10000000, 163177851/5000000, 326355699/10000000, 339631699/10000000⟩⟩,
⟨75243, 89997, 5614239/500000, 57037659/5000000, ⟨136322334547422, 136322334547422, 20341277/625000, 65092087/2000000, 20341277/625000, 21171027/625000⟩⟩,
⟨89997, 112249, 22815063/2000000, 465139/40000, ⟨122064616467895, 122064616467895, 64871143/2000000, 162177859/5000000, 64871143/2000000, 67526343/2000000⟩⟩,
⟨112249, 142697, 116284747/10000000, 118684789/10000000, ⟨108261392742747, 108261392742747, 20197231/625000, 323155699/10000000, 20197231/625000, 21026981/625000⟩⟩,
⟨142697, 167456, 59342393/5000000, 120284761/10000000, ⟨99938004781646, 99938004781646, 32235571/1000000, 322355713/10000000, 32235571/1000000, 33563171/1000000⟩⟩,
⟨167456, 196512, 60142379/5000000, 121884789/10000000, ⟨92254273548454, 92254273548454, 20097231/625000, 321555699/10000000, 20097231/625000, 20926981/625000⟩⟩,
⟨196512, 230609, 60942393/5000000, 123484791/10000000, ⟨85161422079737, 85161422079737, 64151139/2000000, 160377849/5000000, 64151139/2000000, 66806339/2000000⟩⟩,
⟨230609, 270622, 30871197/2500000, 7817799/625000, ⟨78613925269929, 78613925269929, 159977849/5000000, 319955701/10000000, 159977849/5000000, 166615849/5000000⟩⟩,
⟨270622, 317578, 125084781/10000000, 126684789/10000000, ⟨72569783352271, 72569783352271, 19947231/625000, 319155699/10000000, 19947231/625000, 20776981/625000⟩⟩,
⟨317578, 372681, 63342393/5000000, 128284783/10000000, ⟨66990374421994, 66990374421994, 318355699/10000000, 159177851/5000000, 318355699/10000000, 331631699/10000000⟩⟩,
⟨372681, 437346, 6414239/500000, 129884801/10000000, ⟨61839853467504, 61839853467504, 31755569/1000000, 317555693/10000000, 31755569/1000000, 33083169/1000000⟩⟩,
⟨437346, 513230, 64942399/5000000, 26296959/2000000, ⟨57085395465348, 57085395465348, 316755693/10000000, 19797231/625000, 316755693/10000000, 330031693/10000000⟩⟩,
⟨513230, 602281, 16435599/1250000, 26616959/2000000, ⟨52696461008011, 52696461008011, 315955693/10000000, 19747231/625000, 315955693/10000000, 329231693/10000000⟩⟩,
⟨602281, 706783, 16635599/1250000, 134684791/10000000, ⟨48644974907793, 48644974907793, 63031139/2000000, 157577849/5000000, 63031139/2000000, 65686339/2000000⟩⟩,
⟨706783, 829418, 33671197/2500000, 136284797/10000000, ⟨44904958890415, 44904958890415, 78588923/2500000, 62871139/2000000, 78588923/2500000, 81907923/2500000⟩⟩,
⟨829418, 973331, 68142397/5000000, 34471199/2500000, ⟨41452502428731, 41452502428731, 78388923/2500000, 62711139/2000000, 78388923/2500000, 81707923/2500000⟩⟩,
⟨973331, 1142215, 137884793/10000000, 139484801/10000000, ⟨38265474375671, 38265474375671, 31275569/1000000, 312755693/10000000, 31275569/1000000, 32603169/1000000⟩⟩,
⟨1142215, 1340401, 69742399/5000000, 28216959/2000000, ⟨35323494379014, 35323494379014, 311955693/10000000, 19497231/625000, 311955693/10000000, 325231693/10000000⟩⟩,
⟨1340401, 1572976, 17635599/1250000, 142684801/10000000, ⟨32607686210593, 32607686210593, 31115569/1000000, 311155693/10000000, 31115569/1000000, 32443169/1000000⟩⟩,
⟨1572976, 1845904, 71342399/5000000, 72142399/5000000, ⟨30100691712160, 30100691712160, 310355691/10000000, 155177847/5000000, 310355691/10000000, 323631691/10000000⟩⟩,
⟨1845904, 2166189, 28856959/2000000, 145884801/10000000, ⟨27786436778152, 27786436778152, 30955569/1000000, 309555693/10000000, 30955569/1000000, 32283169/1000000⟩⟩,
⟨2166189, 2542046, 72942399/5000000, 46089/3125, ⟨25650115713729, 25650115713729, 30875569/1000000, 308755693/10000000, 30875569/1000000, 32203169/1000000⟩⟩,
⟨2542046, 2983119, 147484797/10000000, 149084801/10000000, ⟨23678039576340, 23678039576340, 30795569/1000000, 307955693/10000000, 30795569/1000000, 32123169/1000000⟩⟩,
⟨2983119, 3500722, 74542399/5000000, 150684799/10000000, ⟨21857587181387, 21857587181387, 307155691/10000000, 153577847/5000000, 307155691/10000000, 320431691/10000000⟩⟩,
⟨3500722, 4108136, 37671199/2500000, 152284801/10000000, ⟨20177094357954, 20177094357954, 30635569/1000000, 306355693/10000000, 30635569/1000000, 31963169/1000000⟩⟩,
⟨4108136, 4820942, 76142399/5000000, 153884801/10000000, ⟨18625806118002, 18625806118002, 30555569/1000000, 305555693/10000000, 30555569/1000000, 31883169/1000000⟩⟩,
⟨4820942, 5657428, 76942399/5000000, 155484801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5657428, 7192001, 77742399/5000000, 157884801/10000000, ⟨15249519571549, 15249519571549, 30355569/1000000, 303555693/10000000, 30355569/1000000, 31683169/1000000⟩⟩,
⟨7192001, 9142825, 78942399/5000000, 160284801/10000000, ⟨13525110676737, 13525110676737, 30235569/1000000, 302355693/10000000, 30235569/1000000, 31563169/1000000⟩⟩,
⟨9142825, 11622808, 80142399/5000000, 162684801/10000000, ⟨11995697332679, 11995697332679, 30115569/1000000, 301155693/10000000, 30115569/1000000, 31443169/1000000⟩⟩,
⟨11622808, 14775485, 81342399/5000000, 165084801/10000000, ⟨10639229042986, 10639229042986, 29995569/1000000, 299955693/10000000, 29995569/1000000, 31323169/1000000⟩⟩,
⟨14775485, 18783323, 82542399/5000000, 167484801/10000000, ⟨9436149606804, 9436149606804, 29875569/1000000, 298755693/10000000, 29875569/1000000, 31203169/1000000⟩⟩,
⟨18783323, 23176653, 83742399/5000000, 169586561/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨23176653, 25867036, 84793279/5000000, 170684801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨25867036, 53142099, 85342399/5000000, 177884801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨53142099, 176437982, 88942399/5000000, 189884801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨176437982, 1412292348, 94942399/5000000, 210684801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1412292348, 65707571544, 105342399/5000000, 249084801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨65707571544, 242585417160705, 124542399/5000000, 331223751/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨382498093/10000000,[]⟩,⟨169586561/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2227 bins0 (restrictWindow PackedActualS8Row218.row (218) (437/2)) (437/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨44603154809290296, 261732406887217, 23960363/625000, 383365811/10000000, 82995859/2500000, 15628907/400000⟩, ⟨24095893, 24095893, 84987759/5000000, 169975521/10000000, 84987759/5000000, 91625759/5000000⟩, 0, 1/20, 2894985350332333431077129472723730701483595523384701705812285538541/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2266, 2881, 77257713/10000000, 79658929/10000000, ⟨830986462075699, 261732406887218, 68707269/2000000, 85884087/2500000, 82995859/2500000, 356105901/10000000⟩⟩,
⟨2881, 3663, 39829463/5000000, 82060379/10000000, ⟨736965433713792, 261732406887218, 17116781/500000, 342335623/10000000, 82995859/2500000, 70999207/2000000⟩⟩,
⟨3663, 4657, 10257547/1250000, 84461269/10000000, ⟨653600624909690, 261732406887218, 13645407/400000, 170567589/5000000, 82995859/2500000, 353882399/10000000⟩⟩,
⟨4657, 6002, 42230633/5000000, 43499241/5000000, ⟨575728305826162, 261732406887218, 42483321/1250000, 339866571/10000000, 82995859/2500000, 176350569/5000000⟩⟩,
⟨6002, 7526, 86998479/10000000, 89261191/10000000, ⟨514142459474228, 261732406887218, 169367607/5000000, 338735217/10000000, 82995859/2500000, 17582193/500000⟩⟩,
⟨7526, 9567, 22315297/2500000, 91660751/10000000, ⟨456013490406527, 261732406887218, 168767717/5000000, 337535437/10000000, 82995859/2500000, 10953709/312500⟩⟩,
⟨9567, 12163, 22915187/2500000, 4703077/500000, ⟨404431732970249, 261732406887218, 336335039/10000000, 168167521/5000000, 82995859/2500000, 349388859/10000000⟩⟩,
⟨12163, 15462, 94061537/10000000, 3014419/312500, ⟨358701128709526, 261732406887218, 67027021/2000000, 83783777/2500000, 82995859/2500000, 34825537/1000000⟩⟩,
⟨15462, 19656, 19292281/2000000, 98861381/10000000, ⟨318139801662034, 261732406887218, 333935119/10000000, 166967561/5000000, 82995859/2500000, 13884709/400000⟩⟩,
⟨19656, 24988, 49430689/5000000, 101261511/10000000, ⟨282162847264451, 261732406887218, 332735053/10000000, 20795941/625000, 82995859/2500000, 172987941/5000000⟩⟩,
⟨24988, 31766, 25315377/2500000, 1295769/125000, ⟨250255892392762, 250255892392762, 331535049/10000000, 82883763/2500000, 331535049/10000000, 344811049/10000000⟩⟩,
⟨31766, 37278, 103661517/10000000, 26315397/2500000, ⟨231014519031034, 231014519031034, 66147003/2000000, 165367509/5000000, 66147003/2000000, 68802203/2000000⟩⟩,
⟨37278, 47389, 21052317/2000000, 6728841/625000, ⟨204892851015258, 204892851015258, 329535081/10000000, 82383771/2500000, 329535081/10000000, 342811081/10000000⟩⟩,
⟨47389, 59868, 107661453/10000000, 859367/78125, ⟨182292248883921, 182292248883921, 328366321/10000000, 82091581/2500000, 328366321/10000000, 341642321/10000000⟩⟩,
⟨59868, 70697, 109998973/10000000, 55830793/5000000, ⟨167750987413641, 167750987413641, 40941877/1250000, 327535019/10000000, 40941877/1250000, 42601377/1250000⟩⟩,
⟨70697, 89873, 111661583/10000000, 11406153/1000000, ⟨148782193859744, 148782193859744, 81583761/2500000, 326335047/10000000, 81583761/2500000, 84902761/2500000⟩⟩,
⟨89873, 114251, 114061527/10000000, 29115383/2500000, ⟨131957953851180, 131957953851180, 325135043/10000000, 162567523/5000000, 325135043/10000000, 338411043/10000000⟩⟩,
⟨114251, 145242, 116461529/10000000, 118861567/10000000, ⟨117035999238152, 117035999238152, 12957401/400000, 80983757/2500000, 12957401/400000, 13488441/400000⟩⟩,
⟨145242, 170443, 29715391/2500000, 30115391/2500000, ⟨108037864906074, 108037864906074, 323135027/10000000, 32313503/1000000, 323135027/10000000, 336411027/10000000⟩⟩,
⟨170443, 200017, 120461561/10000000, 61030789/5000000, ⟨99731447668048, 99731447668048, 16116751/500000, 322335023/10000000, 16116751/500000, 16780551/500000⟩⟩,
⟨200017, 234722, 4882463/400000, 123661573/10000000, ⟨92063753886185, 92063753886185, 321535023/10000000, 160767513/5000000, 321535023/10000000, 334811023/10000000⟩⟩,
⟨234722, 275449, 12366157/1000000, 125261579/10000000, ⟨84985528147358, 84985528147358, 16036751/500000, 320735023/10000000, 16036751/500000, 16700551/500000⟩⟩,
⟨275449, 323243, 15657697/1250000, 63430799/5000000, ⟨78451456931598, 78451456931598, 31993501/1000000, 319935013/10000000, 31993501/1000000, 33321101/1000000⟩⟩,
⟨323243, 379329, 25372319/2000000, 128461593/10000000, ⟨72419838946117, 72419838946117, 79783753/2500000, 63827003/2000000, 79783753/2500000, 83102753/2500000⟩⟩,
⟨379329, 445147, 12846159/1000000, 162577/12500, ⟨66851914996074, 66851914996074, 318335009/10000000, 79583753/2500000, 318335009/10000000, 331611009/10000000⟩⟩,
⟨445147, 522384, 130061597/10000000, 8228849/625000, ⟨61712145354940, 61712145354940, 317535017/10000000, 15876751/500000, 317535017/10000000, 330811017/10000000⟩⟩,
⟨522384, 613024, 131661581/10000000, 26652319/2000000, ⟨56967457754294, 56967457754294, 79183753/2500000, 63347003/2000000, 79183753/2500000, 82502753/2500000⟩⟩,
⟨613024, 719390, 16657699/1250000, 134861591/10000000, ⟨52587603460057, 52587603460057, 157967507/5000000, 315935017/10000000, 157967507/5000000, 164605507/5000000⟩⟩,
⟨719390, 844212, 33715397/2500000, 136461591/10000000, ⟨48544475953888, 48544475953888, 157567507/5000000, 315135017/10000000, 157567507/5000000, 164205507/5000000⟩⟩,
⟨844212, 990693, 34115397/2500000, 138061601/10000000, ⟨44812175745466, 44812175745466, 9822969/312500, 314335011/10000000, 9822969/312500, 2559461/78125⟩⟩,
⟨990693, 1162589, 69030799/5000000, 139661601/10000000, ⟨41366852042358, 41366852042358, 313535009/10000000, 78383753/2500000, 313535009/10000000, 326811009/10000000⟩⟩,
⟨1162589, 1364310, 69830799/5000000, 28252319/2000000, ⟨38186428934455, 38186428934455, 78183753/2500000, 62547003/2000000, 78183753/2500000, 81502753/2500000⟩⟩,
⟨1364310, 1601033, 17657699/1250000, 71430799/5000000, ⟨35250512536628, 35250512536628, 31193501/1000000, 311935013/10000000, 31193501/1000000, 32521101/1000000⟩⟩,
⟨1601033, 1878830, 28572319/2000000, 180577/12500, ⟨32540321139710, 32540321139710, 311135009/10000000, 77783753/2500000, 311135009/10000000, 324411009/10000000⟩⟩,
⟨1878830, 2204827, 144461597/10000000, 73030799/5000000, ⟨30038505288157, 30038505288157, 31033501/1000000, 310335013/10000000, 31033501/1000000, 32361101/1000000⟩⟩,
⟨2204827, 2587389, 29212319/2000000, 184577/12500, ⟨27729032322258, 27729032322258, 309535009/10000000, 77383753/2500000, 309535009/10000000, 322811009/10000000⟩⟩,
⟨2587389, 3036329, 147661597/10000000, 149261599/10000000, ⟨25597123507697, 25597123507697, 308735009/10000000, 77183753/2500000, 308735009/10000000, 322011009/10000000⟩⟩,
⟨3036329, 3563165, 37315399/2500000, 150861599/10000000, ⟨23629123426886, 23629123426886, 30793501/1000000, 307935013/10000000, 30793501/1000000, 32121101/1000000⟩⟩,
⟨3563165, 4181413, 37715399/2500000, 152461599/10000000, ⟨21812429727869, 21812429727869, 307135009/10000000, 76783753/2500000, 307135009/10000000, 320411009/10000000⟩⟩,
⟨4181413, 4906934, 38115399/2500000, 192577/12500, ⟨20135409639327, 20135409639327, 306335009/10000000, 76583753/2500000, 306335009/10000000, 319611009/10000000⟩⟩,
⟨4906934, 6237936, 154061597/10000000, 156461601/10000000, ⟨17858505850128, 17858505850128, 305135009/10000000, 76283753/2500000, 305135009/10000000, 318411009/10000000⟩⟩,
⟨6237936, 7929971, 78230799/5000000, 158861601/10000000, ⟨15839073647682, 15839073647682, 303935009/10000000, 75983753/2500000, 303935009/10000000, 317211009/10000000⟩⟩,
⟨7929971, 10080969, 79430799/5000000, 161261601/10000000, ⟨14047998044211, 14047998044211, 302735009/10000000, 75683753/2500000, 302735009/10000000, 316011009/10000000⟩⟩,
⟨10080969, 12815423, 80630799/5000000, 163661601/10000000, ⟨12459456694378, 12459456694378, 301535009/10000000, 75383753/2500000, 301535009/10000000, 314811009/10000000⟩⟩,
⟨12815423, 16291596, 81830799/5000000, 166061601/10000000, ⟨11050546636895, 11050546636895, 300335009/10000000, 75083753/2500000, 300335009/10000000, 313611009/10000000⟩⟩,
⟨16291596, 20710678, 83030799/5000000, 168461601/10000000, ⟨9800955547976, 9800955547976, 299135009/10000000, 74783753/2500000, 299135009/10000000, 312411009/10000000⟩⟩,
⟨20710678, 26328432, 84230799/5000000, 170861601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨26328432, 54090006, 85430799/5000000, 178061601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨54090006, 179585145, 89030799/5000000, 190061601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨179585145, 1437483712, 95030799/5000000, 210861601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1437483712, 66879611714, 105430799/5000000, 249261601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨66879611714, 261732406887217, 124630799/5000000, 331983439/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨383365811/10000000,[]⟩,⟨169975521/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2266 bins1 (restrictWindow PackedActualS8Row218.row (437/2) (219)) (219) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨48646334775396064, 282390646629818, 384233527/10000000, 38423353/1000000, 332743123/10000000, 97895873/2500000⟩, ⟨25051593, 25051593, 85182239/5000000, 170364481/10000000, 85182239/5000000, 91820239/5000000⟩, 0, 1/20, 121687867858658409008714805229933686677376323879346485605737071663/250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2307, 2933, 77437031/10000000, 19959453/2500000, ⟨898243519740988, 282390646629819, 172157311/5000000, 2754517/80000, 332743123/10000000, 178442169/5000000⟩⟩,
⟨2933, 3728, 79837809/10000000, 82236273/10000000, ⟨796731838243358, 282390646629819, 343115391/10000000, 171557697/5000000, 332743123/10000000, 71155143/2000000⟩⟩,
⟨3728, 4740, 8223627/1000000, 42318963/5000000, ⟨706579370316476, 282390646629819, 68382913/2000000, 42739321/1250000, 332743123/10000000, 177330799/5000000⟩⟩,
⟨4740, 6002, 84637923/10000000, 43499241/5000000, ⟨627916837377108, 282390646629819, 340734287/10000000, 34073429/1000000, 332743123/10000000, 176781307/5000000⟩⟩,
⟨6002, 7071, 86998479/10000000, 88637573/10000000, ⟨578508448304945, 282390646629819, 339914741/10000000, 42489343/1250000, 332743123/10000000, 11024913/312500⟩⟩,
⟨7071, 8989, 8863757/1000000, 9103757/1000000, ⟨513091043869478, 282390646629819, 338714743/10000000, 169357373/5000000, 332743123/10000000, 87918273/2500000⟩⟩,
⟨8989, 11428, 91037567/10000000, 93438219/10000000, ⟨455056171176030, 282390646629819, 168757209/5000000, 337514421/10000000, 332743123/10000000, 70108919/2000000⟩⟩,
⟨11428, 14528, 11679777/1250000, 95838333/10000000, ⟨403596330179038, 282390646629819, 168157181/5000000, 67262873/2000000, 332743123/10000000, 34941227/1000000⟩⟩,
⟨14528, 18468, 9583833/1000000, 98237949/10000000, ⟨357964691459017, 282390646629819, 335114553/10000000, 83778639/2500000, 332743123/10000000, 174138043/5000000⟩⟩,
⟨18468, 23478, 49118973/5000000, 6289887/625000, ⟨317482341804231, 282390646629819, 5217413/156250, 66782887/2000000, 332743123/10000000, 173567749/5000000⟩⟩,
⟨23478, 29847, 100638189/10000000, 51519199/5000000, ⟨281578688256315, 281578688256315, 332714329/10000000, 83178583/2500000, 332714329/10000000, 345990329/10000000⟩⟩,
⟨29847, 37942, 20607679/2000000, 105438141/10000000, ⟨249741096610113, 249741096610113, 331514457/10000000, 16575723/500000, 331514457/10000000, 344790457/10000000⟩⟩,
⟨37942, 48234, 52719069/5000000, 26959549/2500000, ⟨221499874603903, 221499874603903, 33031443/1000000, 330314433/10000000, 33031443/1000000, 34359043/1000000⟩⟩,
⟨48234, 59868, 107838193/10000000, 859367/78125, ⟨198816648824133, 198816648824133, 8230851/250000, 329234043/10000000, 8230851/250000, 8562751/250000⟩⟩,
⟨59868, 71958, 109998973/10000000, 5591919/500000, ⟨181347086305945, 181347086305945, 164157169/5000000, 328314341/10000000, 164157169/5000000, 170795169/5000000⟩⟩,
⟨71958, 89997, 111838377/10000000, 57037659/5000000, ⟨162157151893021, 162157151893021, 327195869/10000000, 10224871/312500, 327195869/10000000, 340471869/10000000⟩⟩,
⟨89997, 107348, 22815063/2000000, 115838313/10000000, ⟨148474935561240, 148474935561240, 326314371/10000000, 163157187/5000000, 326314371/10000000, 339590371/10000000⟩⟩,
⟨107348, 136467, 11583831/1000000, 118238383/10000000, ⟨131684998159813, 131684998159813, 325114337/10000000, 16255717/500000, 325114337/10000000, 338390337/10000000⟩⟩,
⟨136467, 173483, 5911919/500000, 2412767/200000, ⟨116794303839906, 116794303839906, 323914353/10000000, 80978589/2500000, 323914353/10000000, 337190353/10000000⟩⟩,
⟨173483, 203585, 120638347/10000000, 12223839/1000000, ⟨107814515614278, 107814515614278, 323114333/10000000, 10097323/312500, 323114333/10000000, 336390333/10000000⟩⟩,
⟨203585, 238909, 122238387/10000000, 61919191/5000000, ⟨99525385622200, 99525385622200, 322314337/10000000, 16115717/500000, 322314337/10000000, 335590337/10000000⟩⟩,
⟨238909, 280362, 123838379/10000000, 125438371/10000000, ⟨91873560924512, 91873560924512, 321514343/10000000, 160757173/5000000, 321514343/10000000, 334790343/10000000⟩⟩,
⟨280362, 329008, 3919949/312500, 1016307/80000, ⟨84809967177386, 84809967177386, 16035717/500000, 320714343/10000000, 16035717/500000, 16699517/500000⟩⟩,
⟨329008, 386095, 31759593/2500000, 128638389/10000000, ⟨78289412760117, 78289412760117, 319914333/10000000, 9997323/312500, 319914333/10000000, 333190333/10000000⟩⟩,
⟨386095, 453087, 64319193/5000000, 32559599/2500000, ⟨72270211125772, 72270211125772, 31911433/1000000, 319114333/10000000, 31911433/1000000, 33239033/1000000⟩⟩,
⟨453087, 531702, 130238393/10000000, 65919193/5000000, ⟨66713845870092, 66713845870092, 63662867/2000000, 159157169/5000000, 63662867/2000000, 66318067/2000000⟩⟩,
⟨531702, 623959, 131838383/10000000, 133438401/10000000, ⟨61584596109337, 61584596109337, 317514327/10000000, 31751433/1000000, 317514327/10000000, 330790327/10000000⟩⟩,
⟨623959, 732222, 66719199/5000000, 16879799/1250000, ⟨56849773346211, 56849773346211, 79178583/2500000, 63342867/2000000, 79178583/2500000, 82497583/2500000⟩⟩,
⟨732222, 859271, 135038389/10000000, 68319199/5000000, ⟨52478939092828, 52478939092828, 315914329/10000000, 78978583/2500000, 315914329/10000000, 329190329/10000000⟩⟩,
⟨859271, 1008364, 27327679/2000000, 138238399/10000000, ⟨48444163145718, 48444163145718, 39389291/1250000, 315114331/10000000, 39389291/1250000, 41048791/1250000⟩⟩,
⟨1008364, 1183326, 34559599/2500000, 69919199/5000000, ⟨44719601077165, 44719601077165, 314314329/10000000, 78578583/2500000, 314314329/10000000, 327590329/10000000⟩⟩,
⟨1183326, 1388646, 27967679/2000000, 141438399/10000000, ⟨41281393642346, 41281393642346, 39189291/1250000, 313514331/10000000, 39189291/1250000, 40848791/1250000⟩⟩,
⟨1388646, 1629591, 35359599/2500000, 71519199/5000000, ⟨38107531341943, 38107531341943, 312714329/10000000, 78178583/2500000, 312714329/10000000, 325990329/10000000⟩⟩,
⟨1629591, 1912343, 28607679/2000000, 144638399/10000000, ⟨35177682837483, 35177682837483, 38989291/1250000, 311914331/10000000, 38989291/1250000, 40648791/1250000⟩⟩,
⟨1912343, 2244155, 36159599/2500000, 73119199/5000000, ⟨32473096222650, 32473096222650, 311114329/10000000, 77778583/2500000, 311114329/10000000, 324390329/10000000⟩⟩,
⟨2244155, 2633541, 29247679/2000000, 92399/6250, ⟨29976441892652, 29976441892652, 38789291/1250000, 310314331/10000000, 38789291/1250000, 40448791/1250000⟩⟩,
⟨2633541, 3090489, 147838397/10000000, 93399/6250, ⟨27671743484947, 27671743484947, 38689291/1250000, 309514331/10000000, 38689291/1250000, 40348791/1250000⟩⟩,
⟨3090489, 3626722, 149438397/10000000, 151038399/10000000, ⟨25544240287100, 25544240287100, 38589291/1250000, 308714331/10000000, 38589291/1250000, 40248791/1250000⟩⟩,
⟨3626722, 4255998, 37759599/2500000, 95399/6250, ⟨23580304914765, 23580304914765, 38489291/1250000, 307914331/10000000, 38489291/1250000, 40148791/1250000⟩⟩,
⟨4255998, 4994460, 152638397/10000000, 96399/6250, ⟨21767364745093, 21767364745093, 38389291/1250000, 307114331/10000000, 38389291/1250000, 40048791/1250000⟩⟩,
⟨4994460, 6349203, 154238397/10000000, 97899/6250, ⟨19305920693508, 19305920693508, 38239291/1250000, 305914331/10000000, 38239291/1250000, 39898791/1250000⟩⟩,
⟨6349203, 8071420, 156638397/10000000, 159038401/10000000, ⟨17122814466055, 17122814466055, 304714327/10000000, 30471433/1000000, 304714327/10000000, 317990327/10000000⟩⟩,
⟨8071420, 10260785, 79519199/5000000, 161438401/10000000, ⟨15186574688582, 15186574688582, 37939291/1250000, 303514331/10000000, 37939291/1250000, 39598791/1250000⟩⟩,
⟨10260785, 13044015, 80719199/5000000, 163838401/10000000, ⟨13469283048644, 13469283048644, 302314327/10000000, 30231433/1000000, 302314327/10000000, 315590327/10000000⟩⟩,
⟨13044015, 16582193, 81919199/5000000, 166238401/10000000, ⟨11946182398558, 11946182398558, 301114327/10000000, 30111433/1000000, 301114327/10000000, 314390327/10000000⟩⟩,
⟨16582193, 21080099, 83119199/5000000, 168638401/10000000, ⟨10595313250148, 10595313250148, 299914327/10000000, 29991433/1000000, 299914327/10000000, 313190327/10000000⟩⟩,
⟨21080099, 26798058, 84319199/5000000, 171038401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨26798058, 55054821, 85519199/5000000, 178238401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨55054821, 182788444, 89119199/5000000, 190238401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨182788444, 1463124420, 95119199/5000000, 211038401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1463124420, 73742121548, 105519199/5000000, 250238401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨73742121548, 282390646629818, 125119199/5000000, 166371563/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨38423353/1000000,[]⟩,⟨170364481/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2307 bins2 (restrictWindow PackedActualS8Row218.row (219) (439/2)) (439/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨53056020301662656, 304679417625077, 192550623/5000000, 385101249/10000000, 333502811/10000000, 196222153/5000000⟩, ⟨26045198, 26045198, 85376719/5000000, 170753441/10000000, 85376719/5000000, 92014719/5000000⟩, 0, 1/20, 4092024073914313227765695671704226748510659571319890741726465978957/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2348, 2985, 7761319/1000000, 5000847/625000, ⟨971096755198148, 304679417625078, 345094471/10000000, 172547237/5000000, 333502811/10000000, 11177007/312500⟩⟩,
⟨2985, 3795, 80013549/10000000, 41207199/5000000, ⟨861249099045099, 304679417625078, 343894047/10000000, 6877881/200000, 333502811/10000000, 356554361/10000000⟩⟩,
⟨3795, 4824, 16482879/2000000, 84813589/10000000, ⟨763890345426739, 304679417625078, 85673613/2500000, 68538891/2000000, 333502811/10000000, 355441259/10000000⟩⟩,
⟨4824, 6002, 42406793/5000000, 43499241/5000000, ⟨684836146966725, 304679417625078, 170801003/5000000, 341602009/10000000, 333502811/10000000, 70884817/2000000⟩⟩,
⟨6002, 7197, 86998479/10000000, 88814197/10000000, ⟨625401501188861, 304679417625078, 85173537/2500000, 340694151/10000000, 333502811/10000000, 176788119/5000000⟩⟩,
⟨7197, 9150, 44407097/5000000, 91215093/10000000, ⟨554656521513895, 304679417625078, 3394937/100000, 339493703/10000000, 333502811/10000000, 88112897/2500000⟩⟩,
⟨9150, 11632, 9121509/1000000, 93615153/10000000, ⟨491934718274161, 304679417625078, 33829367/1000000, 338293673/10000000, 333502811/10000000, 43915409/1250000⟩⟩,
⟨11632, 14787, 1872303/200000, 48007519/5000000, ⟨436309464900095, 304679417625078, 337093727/10000000, 33709373/1000000, 333502811/10000000, 43773871/1250000⟩⟩,
⟨14787, 18798, 19203007/2000000, 98415059/10000000, ⟨386971381642253, 304679417625078, 335893717/10000000, 8397343/250000, 333502811/10000000, 87263629/2500000⟩⟩,
⟨18798, 23897, 6150941/625000, 25203771/2500000, ⟨343212406908615, 304679417625078, 66938741/2000000, 83673427/2500000, 333502811/10000000, 86978491/2500000⟩⟩,
⟨23897, 30379, 100815081/10000000, 10321507/1000000, ⟨304402302960717, 304402302960717, 20843357/625000, 66698743/2000000, 20843357/625000, 21673107/625000⟩⟩,
⟨30379, 38619, 103215067/10000000, 52807499/5000000, ⟨269981594991516, 269981594991516, 83073437/2500000, 332293751/10000000, 83073437/2500000, 86392437/2500000⟩⟩,
⟨38619, 49095, 21122999/2000000, 54007563/5000000, ⟨239450660056901, 239450660056901, 331093683/10000000, 165546843/5000000, 331093683/10000000, 344369683/10000000⟩⟩,
⟨49095, 59868, 108015123/10000000, 859367/78125, ⟨216838950046793, 216838950046793, 330101759/10000000, 165050881/5000000, 330101759/10000000, 343377759/10000000⟩⟩,
⟨59868, 73241, 109998973/10000000, 28003777/2500000, ⟨196045797945441, 196045797945441, 329093693/10000000, 5142089/156250, 329093693/10000000, 342369693/10000000⟩⟩,
⟨73241, 89997, 22403021/2000000, 57037659/5000000, ⟨176856348635894, 176856348635894, 82015897/2500000, 328063591/10000000, 82015897/2500000, 85334897/2500000⟩⟩,
⟨89997, 109263, 22815063/2000000, 29003783/2500000, ⟨160508527441260, 160508527441260, 4088671/125000, 327093683/10000000, 4088671/125000, 4254621/125000⟩⟩,
⟨109263, 138901, 116015129/10000000, 118415169/10000000, ⟨142358034937114, 142358034937114, 162946831/5000000, 65178733/2000000, 162946831/5000000, 169584831/5000000⟩⟩,
⟨138901, 176578, 59207583/5000000, 120815181/10000000, ⟨126260171229006, 126260171229006, 40586707/1250000, 324693659/10000000, 40586707/1250000, 42246207/1250000⟩⟩,
⟨176578, 207216, 60407589/5000000, 30603793/2500000, ⟨116552884931101, 116552884931101, 323893661/10000000, 10121677/312500, 323893661/10000000, 337169661/10000000⟩⟩,
⟨207216, 243170, 122415169/10000000, 62007581/5000000, ⟨107591923880667, 107591923880667, 161546833/5000000, 323093669/10000000, 161546833/5000000, 168184833/5000000⟩⟩,
⟨243170, 285363, 124015159/10000000, 5024607/400000, ⟨99319800763673, 99319800763673, 322293659/10000000, 161146831/5000000, 322293659/10000000, 335569659/10000000⟩⟩,
⟨285363, 334877, 31403793/2500000, 127215187/10000000, ⟨91683674477010, 91683674477010, 321493653/10000000, 40186707/1250000, 321493653/10000000, 334769653/10000000⟩⟩,
⟨334877, 392982, 7950949/625000, 16101899/1250000, ⟨84634677064074, 84634677064074, 6413873/200000, 320693653/10000000, 6413873/200000, 6679393/200000⟩⟩,
⟨392982, 461169, 128815189/10000000, 163019/12500, ⟨78127624145972, 78127624145972, 319893647/10000000, 6397873/200000, 319893647/10000000, 333169647/10000000⟩⟩,
⟨461169, 541186, 130415197/10000000, 26403037/2000000, ⟨72120942582376, 72120942582376, 159546827/5000000, 319093657/10000000, 159546827/5000000, 166184827/5000000⟩⟩,
⟨541186, 635088, 66007591/5000000, 13361519/1000000, ⟨66576002891060, 66576002891060, 79573413/2500000, 63658731/2000000, 79573413/2500000, 82892413/2500000⟩⟩,
⟨635088, 745283, 133615187/10000000, 67607597/5000000, ⟨61457383023584, 61457383023584, 317493649/10000000, 79373413/2500000, 317493649/10000000, 330769649/10000000⟩⟩,
⟨745283, 874598, 135215191/10000000, 68407599/5000000, ⟨56732305225165, 56732305225165, 19793353/625000, 316693651/10000000, 19793353/625000, 20623103/625000⟩⟩,
⟨874598, 1026350, 27363039/2000000, 27683039/2000000, ⟨52370524973999, 52370524973999, 315893649/10000000, 78973413/2500000, 315893649/10000000, 329169649/10000000⟩⟩,
⟨1026350, 1204433, 17301899/1250000, 35003799/2500000, ⟨48344085313058, 48344085313058, 19693353/625000, 315093651/10000000, 19693353/625000, 20523103/625000⟩⟩,
⟨1204433, 1413415, 140015193/10000000, 28323039/2000000, ⟨44627218859076, 44627218859076, 314293649/10000000, 78573413/2500000, 314293649/10000000, 327569649/10000000⟩⟩,
⟨1413415, 1658658, 17701899/1250000, 28643039/2000000, ⟨41196113579903, 41196113579903, 313493649/10000000, 78373413/2500000, 313493649/10000000, 326769649/10000000⟩⟩,
⟨1658658, 1946454, 17901899/1250000, 181019/12500, ⟨38028797982119, 38028797982119, 312693647/10000000, 6253873/200000, 312693647/10000000, 325969647/10000000⟩⟩,
⟨1946454, 2284185, 144815197/10000000, 183019/12500, ⟨35105004504260, 35105004504260, 311893647/10000000, 6237873/200000, 311893647/10000000, 325169647/10000000⟩⟩,
⟨2284185, 2680516, 146415197/10000000, 185019/12500, ⟨32406003067815, 32406003067815, 311093647/10000000, 6221873/200000, 311093647/10000000, 324369647/10000000⟩⟩,
⟨2680516, 3145615, 148015197/10000000, 149615201/10000000, ⟨29914509564170, 29914509564170, 155146823/5000000, 310293649/10000000, 155146823/5000000, 161784823/5000000⟩⟩,
⟨3145615, 3691413, 74807599/5000000, 189019/12500, ⟨27614574263198, 27614574263198, 309493647/10000000, 6189873/200000, 309493647/10000000, 322769647/10000000⟩⟩,
⟨3691413, 4331913, 151215197/10000000, 191019/12500, ⟨25491465738889, 25491465738889, 308693647/10000000, 6173873/200000, 308693647/10000000, 321969647/10000000⟩⟩,
⟨4331913, 5083547, 152815197/10000000, 193019/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5083547, 6462456, 154415197/10000000, 156815201/10000000, ⟨20870645006063, 20870645006063, 153346823/5000000, 306693649/10000000, 153346823/5000000, 159984823/5000000⟩⟩,
⟨6462456, 8215391, 78407599/5000000, 159215201/10000000, ⟨18510602370814, 18510602370814, 152746823/5000000, 305493649/10000000, 152746823/5000000, 159384823/5000000⟩⟩,
⟨8215391, 10443809, 79607599/5000000, 161615201/10000000, ⟨16417431403672, 16417431403672, 152146823/5000000, 304293649/10000000, 152146823/5000000, 158784823/5000000⟩⟩,
⟨10443809, 13276684, 80807599/5000000, 164015201/10000000, ⟨14560955055987, 14560955055987, 151546823/5000000, 303093649/10000000, 151546823/5000000, 158184823/5000000⟩⟩,
⟨13276684, 16877973, 82007599/5000000, 166415201/10000000, ⟨12914408714484, 12914408714484, 150946823/5000000, 301893649/10000000, 150946823/5000000, 157584823/5000000⟩⟩,
⟨16877973, 21456109, 83207599/5000000, 168815201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨21456109, 27276061, 84407599/5000000, 171215201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨27276061, 56036846, 85607599/5000000, 178415201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨56036846, 186048881, 89207599/5000000, 190415201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨186048881, 1489222487, 95207599/5000000, 211215201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1489222487, 75057475725, 105607599/5000000, 250415201/10000000, ⟨193659003804, 193659003804, 129946823/5000000, 259893649/10000000, 129946823/5000000, 136584823/5000000⟩⟩,
⟨75057475725, 304679417625077, 125207599/5000000, 166751407/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨385101249/10000000,[]⟩,⟨170753441/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2348 bins3 (restrictWindow PackedActualS8Row218.row (439/2) (220)) (220) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2227 bins0) (.leaf rules1 v1 2266 bins1)) (.split (.leaf rules2 v2 2307 bins2) (.leaf rules3 v3 2348 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job8 entry :=
  priceJob pe _ _ _ 220 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 30).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row218.row 218 220) 220 entry=true
    exact (windowNode PackedActualS8Row218.row (218) (219) (220) entry (.split (.leaf rules0 v0 2227 bins0) (.leaf rules1 v1 2266 bins1)) (.split (.leaf rules2 v2 2307 bins2) (.leaf rules3 v3 2348 bins3)) (by decide +kernel) (windowNode PackedActualS8Row218.row (218) (437/2) (219) entry (.leaf rules0 v0 2227 bins0) (.leaf rules1 v1 2266 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row218.row (219) (439/2) (220) entry (.leaf rules2 v2 2307 bins2) (.leaf rules3 v3 2348 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon218J8K48End53MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon218J8K54End59MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨941/3200, 947/3200, 1931754669703/1000000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨36772773365843976, 300036425035670, 19071767/500000, 381435343/10000000, 2604291/78125, 97350269/2500000⟩, ⟨23176653, 23176653, 84793279/5000000, 169586561/10000000, 84793279/5000000, 91431279/5000000⟩, 0, 1/20, 1703667139750615495987374420084007257382867993898002258497950323787/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2227, 2613, 15416821/2000000, 4917659/625000, ⟨719377218487040, 300036425035671, 85523517/2500000, 342094071/10000000, 2604291/78125, 354871837/10000000⟩⟩,
⟨2613, 3067, 78682541/10000000, 80284553/10000000, ⟨664002167702684, 300036425035671, 42661633/1250000, 341293067/10000000, 2604291/78125, 2833003/80000⟩⟩,
⟨3067, 3899, 1605691/200000, 16536951/2000000, ⟨588911137204784, 300036425035671, 340092963/10000000, 170046483/5000000, 2604291/78125, 353003623/10000000⟩⟩,
⟨3899, 4956, 5167797/625000, 10635443/1250000, ⟨522348962343703, 300036425035671, 2647606/78125, 338893571/10000000, 2604291/78125, 87969621/2500000⟩⟩,
⟨4956, 6002, 85083541/10000000, 43499241/5000000, ⟨474655360163834, 300036425035671, 337936099/10000000, 168968051/5000000, 2604291/78125, 17548869/500000⟩⟩,
⟨6002, 7394, 86998479/10000000, 89084243/10000000, ⟨427648213438392, 300036425035671, 336893219/10000000, 168446611/5000000, 2604291/78125, 349992941/10000000⟩⟩,
⟨7394, 9400, 1113553/125000, 91484651/10000000, ⟨379282197333866, 300036425035671, 67138603/2000000, 167846509/5000000, 2604291/78125, 174428087/5000000⟩⟩,
⟨9400, 11031, 11435581/1250000, 93084649/10000000, ⟨350121630964917, 300036425035671, 41861627/1250000, 334893019/10000000, 2604291/78125, 174048091/5000000⟩⟩,
⟨11031, 14023, 46542323/5000000, 95484543/10000000, ⟨310531683764558, 300036425035671, 333693069/10000000, 20855817/625000, 2604291/78125, 21684551/625000⟩⟩,
⟨14023, 17827, 4774227/500000, 12235587/1250000, ⟨275414786449493, 275414786449493, 5195203/156250, 66498599/2000000, 5195203/156250, 10805281/312500⟩⟩,
⟨17827, 22662, 97884693/10000000, 100284449/10000000, ⟨244274013214056, 244274013214056, 82823279/2500000, 331293119/10000000, 82823279/2500000, 86142279/2500000⟩⟩,
⟨22662, 28810, 50142223/5000000, 5134239/500000, ⟨216648035841696, 216648035841696, 6601859/200000, 330092953/10000000, 6601859/200000, 6867379/200000⟩⟩,
⟨28810, 36624, 102684777/10000000, 6567787/625000, ⟨192151375421094, 192151375421094, 82223261/2500000, 328893047/10000000, 82223261/2500000, 85542261/2500000⟩⟩,
⟨36624, 42979, 105084589/10000000, 106684671/10000000, ⟨177377378440054, 177377378440054, 65618601/2000000, 20505813/625000, 65618601/2000000, 68273801/2000000⟩⟩,
⟨42979, 50436, 26671167/2500000, 54142303/5000000, ⟨163740483000284, 163740483000284, 327293037/10000000, 4091163/125000, 327293037/10000000, 340569037/10000000⟩⟩,
⟨50436, 59874, 108284603/10000000, 54999989/5000000, ⟨150282097754939, 150282097754939, 326435351/10000000, 163217677/5000000, 326435351/10000000, 339711351/10000000⟩⟩,
⟨59874, 75243, 4399999/400000, 112284783/10000000, ⟨134058184531112, 134058184531112, 325292949/10000000, 40661619/1250000, 325292949/10000000, 338568949/10000000⟩⟩,
⟨75243, 89997, 5614239/500000, 57037659/5000000, ⟨122577954202393, 122577954202393, 162198841/5000000, 64879537/2000000, 162198841/5000000, 168836841/5000000⟩⟩,
⟨89997, 112249, 22815063/2000000, 465139/40000, ⟨109757737180839, 109757737180839, 64658593/2000000, 40411621/1250000, 64658593/2000000, 67313793/2000000⟩⟩,
⟨112249, 131726, 116284747/10000000, 58942397/5000000, ⟨101318938951736, 101318938951736, 322492943/10000000, 161246473/5000000, 322492943/10000000, 335768943/10000000⟩⟩,
⟨131726, 154582, 117884791/10000000, 119484801/10000000, ⟨93529136372610, 93529136372610, 16084647/500000, 321692943/10000000, 16084647/500000, 16748447/500000⟩⟩,
⟨154582, 181403, 59742399/5000000, 24216953/2000000, ⟨86338431106925, 86338431106925, 160446479/5000000, 320892961/10000000, 160446479/5000000, 167084479/5000000⟩⟩,
⟨181403, 212879, 60542381/5000000, 61342397/5000000, ⟨79700303359925, 79700303359925, 20005809/625000, 320092947/10000000, 20005809/625000, 20835559/625000⟩⟩,
⟨212879, 249816, 122684791/10000000, 124284801/10000000, ⟨73572626441793, 73572626441793, 15964647/500000, 319292943/10000000, 15964647/500000, 16628447/500000⟩⟩,
⟨249816, 293161, 62142399/5000000, 62942387/5000000, ⟨67916185826354, 67916185826354, 318492953/10000000, 79623239/2500000, 318492953/10000000, 331768953/10000000⟩⟩,
⟨293161, 344028, 125884771/10000000, 25496957/2000000, ⟨62694506736628, 62694506736628, 79423237/2500000, 317692951/10000000, 79423237/2500000, 82742237/2500000⟩⟩,
⟨344028, 403721, 63742391/5000000, 25816959/2000000, ⟨57874295178079, 57874295178079, 316892943/10000000, 158446473/5000000, 316892943/10000000, 330168943/10000000⟩⟩,
⟨403721, 473771, 16135599/1250000, 26136959/2000000, ⟨53424706919210, 53424706919210, 316092943/10000000, 158046473/5000000, 316092943/10000000, 329368943/10000000⟩⟩,
⟨473771, 555975, 16335599/1250000, 33071197/2500000, ⟨49317238835348, 49317238835348, 315292947/10000000, 6305859/200000, 315292947/10000000, 328568947/10000000⟩⟩,
⟨555975, 652443, 26456957/2000000, 16735599/1250000, ⟨45525539087768, 45525539087768, 19655809/625000, 314492947/10000000, 19655809/625000, 20485559/625000⟩⟩,
⟨652443, 765649, 133884789/10000000, 135484793/10000000, ⟨42025368025659, 42025368025659, 19605809/625000, 313692947/10000000, 19605809/625000, 20435559/625000⟩⟩,
⟨765649, 898498, 13548479/1000000, 137084799/10000000, ⟨38794291771121, 38794291771121, 312892941/10000000, 19555809/625000, 312892941/10000000, 326168941/10000000⟩⟩,
⟨898498, 1054397, 34271199/2500000, 138684797/10000000, ⟨35811647776947, 35811647776947, 156046471/5000000, 62418589/2000000, 156046471/5000000, 162684471/5000000⟩⟩,
⟨1054397, 1237346, 69342397/5000000, 28056959/2000000, ⟨33058322020445, 33058322020445, 311292943/10000000, 155646473/5000000, 311292943/10000000, 324568943/10000000⟩⟩,
⟨1237346, 1452039, 17535599/1250000, 28376959/2000000, ⟨30516677253911, 30516677253911, 310492943/10000000, 155246473/5000000, 310492943/10000000, 323768943/10000000⟩⟩,
⟨1452039, 1703984, 17735599/1250000, 143484797/10000000, ⟨28170439904026, 28170439904026, 154846471/5000000, 61938589/2000000, 154846471/5000000, 161484471/5000000⟩⟩,
⟨1703984, 1999644, 71742397/5000000, 145084799/10000000, ⟨26004591921702, 26004591921702, 308892941/10000000, 19305809/625000, 308892941/10000000, 322168941/10000000⟩⟩,
⟨1999644, 2542046, 36271199/2500000, 46089/3125, ⟨23064002825962, 23064002825962, 15384647/500000, 307692943/10000000, 15384647/500000, 16048447/500000⟩⟩,
⟨2542046, 3231574, 147484797/10000000, 46839/3125, ⟨20455934881480, 20455934881480, 15324647/500000, 306492943/10000000, 15324647/500000, 15988447/500000⟩⟩,
⟨3231574, 4108136, 149884797/10000000, 152284801/10000000, ⟨18142786039850, 18142786039850, 15264647/500000, 305292943/10000000, 15264647/500000, 15928447/500000⟩⟩,
⟨4108136, 5222464, 76142399/5000000, 48339/3125, ⟨16091208333043, 16091208333043, 15204647/500000, 304092943/10000000, 15204647/500000, 15868447/500000⟩⟩,
⟨5222464, 6639053, 154684797/10000000, 49089/3125, ⟨14271621438841, 14271621438841, 15144647/500000, 302892943/10000000, 15144647/500000, 15808447/500000⟩⟩,
⟨6639053, 8439891, 157084797/10000000, 159484801/10000000, ⟨12657792333152, 12657792333152, 15084647/500000, 301692943/10000000, 15084647/500000, 15748447/500000⟩⟩,
⟨8439891, 10729204, 79742399/5000000, 161884801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨10729204, 13639492, 80942399/5000000, 164284801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨13639492, 17339193, 82142399/5000000, 166684801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨17339193, 23176655, 83342399/5000000, 84793281/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨23176655, 49056340, 169586559/10000000, 177084801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨49056340, 162872785, 88542399/5000000, 189084801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨162872785, 1303710152, 94542399/5000000, 209884801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1303710152, 65707571544, 104942399/5000000, 249084801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨65707571544, 300036425035670, 124542399/5000000, 333349251/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨381435343/10000000,[]⟩,⟨169586561/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2227 bins0 (restrictWindow PackedActualS8Row218.row (218) (437/2)) (437/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨40096371428812104, 323875808130369, 382300621/10000000, 23893789/625000, 334113811/10000000, 390260437/10000000⟩, ⟨24095893, 24095893, 84987759/5000000, 169975521/10000000, 84987759/5000000, 91625759/5000000⟩, 0, 1/20, 1791172386743248783348906505456756385536560429660743378452918515157/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2266, 2881, 77257713/10000000, 79658929/10000000, ⟨747022087970370, 323875808130370, 342471157/10000000, 8561779/250000, 334113811/10000000, 355276607/10000000⟩⟩,
⟨2881, 3663, 39829463/5000000, 82060379/10000000, ⟨662501114253671, 323875808130370, 10664701/312500, 68254087/2000000, 334113811/10000000, 70831097/2000000⟩⟩,
⟨3663, 4657, 10257547/1250000, 84461269/10000000, ⟨587559636409934, 323875808130370, 340069987/10000000, 34006999/1000000, 334113811/10000000, 44128823/1250000⟩⟩,
⟨4657, 6002, 42230633/5000000, 43499241/5000000, ⟨517555677197934, 323875808130370, 338801381/10000000, 42350173/1250000, 334113811/10000000, 175918703/5000000⟩⟩,
⟨6002, 7526, 86998479/10000000, 89261191/10000000, ⟨462192576075532, 323875808130370, 168835013/5000000, 337670029/10000000, 334113811/10000000, 350769487/10000000⟩⟩,
⟨7526, 9567, 22315297/2500000, 91660751/10000000, ⟨409937063108386, 323875808130370, 168235123/5000000, 336470249/10000000, 334113811/10000000, 17481651/500000⟩⟩,
⟨9567, 12163, 22915187/2500000, 4703077/500000, ⟨363567219675582, 323875808130370, 83817463/2500000, 67053971/2000000, 334113811/10000000, 174245939/5000000⟩⟩,
⟨12163, 15462, 94061537/10000000, 3014419/312500, ⟨322457318325733, 322457318325733, 334069917/10000000, 2087937/62500, 334069917/10000000, 347345917/10000000⟩⟩,
⟨15462, 19656, 19292281/2000000, 98861381/10000000, ⟨285994381076216, 285994381076216, 332869931/10000000, 166434967/5000000, 332869931/10000000, 346145931/10000000⟩⟩,
⟨19656, 24988, 49430689/5000000, 101261511/10000000, ⟨253652603177975, 253652603177975, 165834933/5000000, 331669869/10000000, 165834933/5000000, 172472933/5000000⟩⟩,
⟨24988, 31766, 25315377/2500000, 1295769/125000, ⟨224969584697156, 224969584697156, 165234931/5000000, 66093973/2000000, 165234931/5000000, 171872931/5000000⟩⟩,
⟨31766, 37278, 103661517/10000000, 26315397/2500000, ⟨207672394477966, 207672394477966, 82417457/2500000, 329669831/10000000, 82417457/2500000, 85736457/2500000⟩⟩,
⟨37278, 47389, 21052317/2000000, 6728841/625000, ⟨184190107012450, 184190107012450, 164234947/5000000, 328469897/10000000, 164234947/5000000, 170872947/5000000⟩⟩,
⟨47389, 59868, 107661453/10000000, 859367/78125, ⟨163873110570214, 163873110570214, 163650567/5000000, 327301137/10000000, 163650567/5000000, 170288567/5000000⟩⟩,
⟨59868, 70697, 109998973/10000000, 55830793/5000000, ⟨150801124441681, 150801124441681, 326469829/10000000, 40808729/1250000, 326469829/10000000, 339745829/10000000⟩⟩,
⟨70697, 89873, 111661583/10000000, 11406153/1000000, ⟨133748972073860, 133748972073860, 325269857/10000000, 16263493/500000, 325269857/10000000, 338545857/10000000⟩⟩,
⟨89873, 105467, 114061527/10000000, 23132307/2000000, ⟨123465828782409, 123465828782409, 162234927/5000000, 324469857/10000000, 162234927/5000000, 168872927/5000000⟩⟩,
⟨105467, 123767, 28915383/2500000, 58630781/5000000, ⟨113973173300214, 113973173300214, 323669841/10000000, 80917461/2500000, 323669841/10000000, 336945841/10000000⟩⟩,
⟨123767, 145242, 117261559/10000000, 118861567/10000000, ⟨105210470336903, 105210470336903, 161434919/5000000, 322869841/10000000, 161434919/5000000, 168072919/5000000⟩⟩,
⟨145242, 170443, 29715391/2500000, 30115391/2500000, ⟨97121523761533, 97121523761533, 4025873/125000, 322069843/10000000, 4025873/125000, 4191823/125000⟩⟩,
⟨170443, 200017, 120461561/10000000, 61030789/5000000, ⟨89654401934777, 89654401934777, 321269833/10000000, 80317459/2500000, 321269833/10000000, 334545833/10000000⟩⟩,
⟨200017, 234722, 4882463/400000, 123661573/10000000, ⟨82761465791705, 82761465791705, 64093967/2000000, 160234919/5000000, 64093967/2000000, 66749167/2000000⟩⟩,
⟨234722, 275449, 12366157/1000000, 125261579/10000000, ⟨76398436775160, 76398436775160, 39958729/1250000, 63933967/2000000, 39958729/1250000, 41618229/1250000⟩⟩,
⟨275449, 323243, 15657697/1250000, 63430799/5000000, ⟨70524579925132, 70524579925132, 318869823/10000000, 159434913/5000000, 318869823/10000000, 332145823/10000000⟩⟩,
⟨323243, 379329, 25372319/2000000, 128461593/10000000, ⟨65102407522830, 65102407522830, 12722793/400000, 79517457/2500000, 12722793/400000, 13253833/400000⟩⟩,
⟨379329, 445147, 12846159/1000000, 162577/12500, ⟨60097076672515, 60097076672515, 158634911/5000000, 12690793/400000, 158634911/5000000, 165272911/5000000⟩⟩,
⟨445147, 522384, 130061597/10000000, 8228849/625000, ⟨55476638645864, 55476638645864, 31646983/1000000, 316469833/10000000, 31646983/1000000, 32974583/1000000⟩⟩,
⟨522384, 613024, 131661581/10000000, 26652319/2000000, ⟨51211362856234, 51211362856234, 4932341/156250, 315669827/10000000, 4932341/156250, 10279557/312500⟩⟩,
⟨613024, 719390, 16657699/1250000, 134861591/10000000, ⟨47274056956311, 47274056956311, 157434913/5000000, 314869829/10000000, 157434913/5000000, 164072913/5000000⟩⟩,
⟨719390, 844212, 33715397/2500000, 136461591/10000000, ⟨43639454361168, 43639454361168, 157034913/5000000, 314069829/10000000, 157034913/5000000, 163672913/5000000⟩⟩,
⟨844212, 990693, 34115397/2500000, 138061601/10000000, ⟨40284272511799, 40284272511799, 313269821/10000000, 4894841/156250, 313269821/10000000, 326545821/10000000⟩⟩,
⟨990693, 1162589, 69030799/5000000, 139661601/10000000, ⟨37187070542948, 37187070542948, 312469821/10000000, 4882341/156250, 312469821/10000000, 325745821/10000000⟩⟩,
⟨1162589, 1364310, 69830799/5000000, 28252319/2000000, ⟨34328003134364, 34328003134364, 4869841/156250, 311669827/10000000, 4869841/156250, 10154557/312500⟩⟩,
⟨1364310, 1601033, 17657699/1250000, 71430799/5000000, ⟨31688737035934, 31688737035934, 310869823/10000000, 155434913/5000000, 310869823/10000000, 324145823/10000000⟩⟩,
⟨1601033, 1878830, 28572319/2000000, 180577/12500, ⟨29252388276330, 29252388276330, 155034911/5000000, 12402793/400000, 155034911/5000000, 161672911/5000000⟩⟩,
⟨1878830, 2204827, 144461597/10000000, 73030799/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2204827, 2802885, 29212319/2000000, 185577/12500, ⟨23949829868580, 23949829868580, 154034911/5000000, 12322793/400000, 154034911/5000000, 160672911/5000000⟩⟩,
⟨2802885, 3563165, 148461597/10000000, 150861599/10000000, ⟨21241594087070, 21241594087070, 153434911/5000000, 12274793/400000, 153434911/5000000, 160072911/5000000⟩⟩,
⟨3563165, 4529671, 37715399/2500000, 191577/12500, ⟨18839602820199, 18839602820199, 152834911/5000000, 12226793/400000, 152834911/5000000, 159472911/5000000⟩⟩,
⟨4529671, 5758341, 153261597/10000000, 155661601/10000000, ⟨16709227904833, 16709227904833, 304469821/10000000, 4757341/156250, 304469821/10000000, 317745821/10000000⟩⟩,
⟨5758341, 7320286, 77830799/5000000, 158061601/10000000, ⟨14819755815339, 14819755815339, 303269821/10000000, 4738591/156250, 303269821/10000000, 316545821/10000000⟩⟩,
⟨7320286, 9305907, 79030799/5000000, 160461601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9305907, 11830127, 80230799/5000000, 162861601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨11830127, 15039039, 81430799/5000000, 165261601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨15039039, 19118365, 82630799/5000000, 167661601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨19118365, 26328432, 83830799/5000000, 170861601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨26328432, 54090006, 85430799/5000000, 178061601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨54090006, 179585145, 89030799/5000000, 190061601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨179585145, 1437483712, 95030799/5000000, 210861601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1437483712, 72449818461, 105430799/5000000, 250061601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨72449818461, 323875808130369, 125030799/5000000, 167056907/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨23893789/625000,[]⟩,⟨169975521/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2266 bins1 (restrictWindow PackedActualS8Row218.row (437/2) (219)) (219) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨43720363045844496, 349609348530363, 191582951/5000000, 76633181/2000000, 334878373/10000000, 97779949/2500000⟩, ⟨25051593, 25051593, 85182239/5000000, 170364481/10000000, 85182239/5000000, 91820239/5000000⟩, 0, 1/20, 188317215503794987654916584550613967737981423852252708230265859253/312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2307, 2933, 77437031/10000000, 19959453/2500000, ⟨807286570878832, 349609348530364, 343246997/10000000, 343247/10000, 334878373/10000000, 1424211/40000⟩⟩,
⟨2933, 3728, 79837809/10000000, 82236273/10000000, ⟨716054053794828, 349609348530364, 171023883/5000000, 342047769/10000000, 334878373/10000000, 88733221/2500000⟩⟩,
⟨3728, 4740, 8223627/1000000, 42318963/5000000, ⟨635030506071437, 349609348530364, 17042347/500000, 340846943/10000000, 334878373/10000000, 353807499/10000000⟩⟩,
⟨4740, 6002, 84637923/10000000, 43499241/5000000, ⟨564333412156890, 349609348530364, 169833331/5000000, 67933333/2000000, 334878373/10000000, 352697427/10000000⟩⟩,
⟨6002, 7071, 86998479/10000000, 88637573/10000000, ⟨519928161119605, 349609348530364, 84711779/2500000, 338847119/10000000, 334878373/10000000, 351924323/10000000⟩⟩,
⟨7071, 8989, 8863757/1000000, 9103757/1000000, ⟨461134982051940, 349609348530364, 168823559/5000000, 337647121/10000000, 334878373/10000000, 70157781/2000000⟩⟩,
⟨8989, 11428, 91037567/10000000, 93438219/10000000, ⟨408976772904388, 349609348530364, 336446793/10000000, 84111699/2500000, 334878373/10000000, 349649099/10000000⟩⟩,
⟨11428, 14528, 11679777/1250000, 95838333/10000000, ⟨362727801814217, 349609348530364, 335246737/10000000, 16762337/500000, 334878373/10000000, 69701091/2000000⟩⟩,
⟨14528, 18468, 9583833/1000000, 98237949/10000000, ⟨321716863982471, 321716863982471, 20877933/625000, 334046931/10000000, 20877933/625000, 21707683/625000⟩⟩,
⟨18468, 23478, 49118973/5000000, 6289887/625000, ⟨285333793561487, 285333793561487, 332846807/10000000, 33284681/1000000, 332846807/10000000, 346122807/10000000⟩⟩,
⟨23478, 29847, 100638189/10000000, 51519199/5000000, ⟨253065776350435, 253065776350435, 20727919/625000, 331646707/10000000, 20727919/625000, 21557669/625000⟩⟩,
⟨29847, 37942, 20607679/2000000, 105438141/10000000, ⟨224452087946076, 224452087946076, 20652927/625000, 66089367/2000000, 20652927/625000, 21482677/625000⟩⟩,
⟨37942, 48234, 52719069/5000000, 26959549/2500000, ⟨199070597548689, 199070597548689, 65849361/2000000, 41155851/1250000, 65849361/2000000, 68504561/2000000⟩⟩,
⟨48234, 59868, 107838193/10000000, 859367/78125, ⟨178684295667544, 178684295667544, 65633283/2000000, 164083209/5000000, 65633283/2000000, 68288483/2000000⟩⟩,
⟨59868, 71958, 109998973/10000000, 5591919/500000, ⟨162983716804335, 162983716804335, 327246713/10000000, 81811679/2500000, 327246713/10000000, 340522713/10000000⟩⟩,
⟨71958, 89997, 111838377/10000000, 57037659/5000000, ⟨145736972455913, 145736972455913, 81532061/2500000, 326128247/10000000, 81532061/2500000, 84851061/2500000⟩⟩,
⟨89997, 107348, 22815063/2000000, 115838313/10000000, ⟨133440229688773, 133440229688773, 162623373/5000000, 325246749/10000000, 162623373/5000000, 169261373/5000000⟩⟩,
⟨107348, 125975, 11583831/1000000, 117438389/10000000, ⟨123180390371268, 123180390371268, 81111677/2500000, 324446711/10000000, 81111677/2500000, 84430677/2500000⟩⟩,
⟨125975, 147833, 58719193/5000000, 119038387/10000000, ⟨113709844202536, 113709844202536, 323646709/10000000, 40455839/1250000, 323646709/10000000, 336922709/10000000⟩⟩,
⟨147833, 173483, 7439899/625000, 2412767/200000, ⟨104967607305741, 104967607305741, 40355841/1250000, 322846731/10000000, 40355841/1250000, 42015341/1250000⟩⟩,
⟨173483, 203585, 120638347/10000000, 12223839/1000000, ⟨96897120533984, 96897120533984, 80511677/2500000, 322046711/10000000, 80511677/2500000, 83830677/2500000⟩⟩,
⟨203585, 238909, 122238387/10000000, 61919191/5000000, ⟨89447355320200, 89447355320200, 40155839/1250000, 64249343/2000000, 40155839/1250000, 41815339/1250000⟩⟩,
⟨238909, 280362, 123838379/10000000, 125438371/10000000, ⟨82570361291962, 82570361291962, 160223359/5000000, 320446721/10000000, 160223359/5000000, 166861359/5000000⟩⟩,
⟨280362, 329008, 3919949/312500, 1016307/80000, ⟨76222033417754, 76222033417754, 63929343/2000000, 159823359/5000000, 63929343/2000000, 66584543/2000000⟩⟩,
⟨329008, 386095, 31759593/2500000, 128638389/10000000, ⟨70361756221138, 70361756221138, 79711677/2500000, 318846711/10000000, 79711677/2500000, 83030677/2500000⟩⟩,
⟨386095, 453087, 64319193/5000000, 32559599/2500000, ⟨64952064372518, 64952064372518, 63609341/2000000, 79511677/2500000, 63609341/2000000, 66264541/2000000⟩⟩,
⟨453087, 531702, 130238393/10000000, 65919193/5000000, ⟨59958341673464, 59958341673464, 31724671/1000000, 317246713/10000000, 31724671/1000000, 33052271/1000000⟩⟩,
⟨531702, 623959, 131838383/10000000, 133438401/10000000, ⟨55348484369139, 55348484369139, 158223351/5000000, 63289341/2000000, 158223351/5000000, 164861351/5000000⟩⟩,
⟨623959, 732222, 66719199/5000000, 16879799/1250000, ⟨51093114028960, 51093114028960, 315646707/10000000, 31564671/1000000, 315646707/10000000, 328922707/10000000⟩⟩,
⟨732222, 859271, 135038389/10000000, 68319199/5000000, ⟨47164874393777, 47164874393777, 19677919/625000, 314846707/10000000, 19677919/625000, 20507669/625000⟩⟩,
⟨859271, 1008364, 27327679/2000000, 138238399/10000000, ⟨43538663497710, 43538663497710, 314046703/10000000, 157023353/5000000, 314046703/10000000, 327322703/10000000⟩⟩,
⟨1008364, 1183326, 34559599/2500000, 69919199/5000000, ⟨40191253943100, 40191253943100, 19577919/625000, 313246707/10000000, 19577919/625000, 20407669/625000⟩⟩,
⟨1183326, 1388646, 27967679/2000000, 141438399/10000000, ⟨37101202493772, 37101202493772, 312446703/10000000, 156223353/5000000, 312446703/10000000, 325722703/10000000⟩⟩,
⟨1388646, 1629591, 35359599/2500000, 71519199/5000000, ⟨34248728352157, 34248728352157, 19477919/625000, 311646707/10000000, 19477919/625000, 20307669/625000⟩⟩,
⟨1629591, 1912343, 28607679/2000000, 144638399/10000000, ⟨31615558949452, 31615558949452, 310846703/10000000, 155423353/5000000, 310846703/10000000, 324122703/10000000⟩⟩,
⟨1912343, 2244155, 36159599/2500000, 73119199/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2244155, 2852881, 29247679/2000000, 148638401/10000000, ⟨25884628199954, 25884628199954, 308846703/10000000, 154423353/5000000, 308846703/10000000, 322122703/10000000⟩⟩,
⟨2852881, 3626722, 74319199/5000000, 151038399/10000000, ⟨22957607479344, 22957607479344, 307646703/10000000, 153823353/5000000, 307646703/10000000, 320922703/10000000⟩⟩,
⟨3626722, 4610468, 37759599/2500000, 153438401/10000000, ⟨20361569619603, 20361569619603, 153223351/5000000, 61289341/2000000, 153223351/5000000, 159861351/5000000⟩⟩,
⟨4610468, 5861053, 76719199/5000000, 97399/6250, ⟨18059093032061, 18059093032061, 305246703/10000000, 152623353/5000000, 305246703/10000000, 318522703/10000000⟩⟩,
⟨5861053, 7450859, 155838397/10000000, 98899/6250, ⟨16016978298474, 16016978298474, 304046703/10000000, 152023353/5000000, 304046703/10000000, 317322703/10000000⟩⟩,
⟨7450859, 9471899, 158238397/10000000, 160638401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9471899, 12041143, 80319199/5000000, 163038401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨12041143, 15307293, 81519199/5000000, 165438401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨15307293, 19459384, 82719199/5000000, 167838401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨19459384, 25051595, 83919199/5000000, 85182241/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨25051595, 55054821, 170364479/10000000, 178238401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨55054821, 182788444, 89119199/5000000, 190238401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨182788444, 1463124420, 95119199/5000000, 211038401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1463124420, 73742121548, 105519199/5000000, 250238401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨73742121548, 349609348530363, 125119199/5000000, 41859797/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨76633181/2000000,[]⟩,⟨170364481/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2307 bins2 (restrictWindow PackedActualS8Row218.row (219) (439/2)) (439/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨47671898397442448, 377387546434543, 384031183/10000000, 192015593/5000000, 41955367/1250000, 195989577/5000000⟩, ⟨26045198, 26045198, 85376719/5000000, 170753441/10000000, 85376719/5000000, 92014719/5000000⟩, 0, 1/20, 5068537078228004959956353428263904376303891176650801753253100910879/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2348, 2985, 7761319/1000000, 5000847/625000, ⟨872549912049122, 377387546434544, 43003051/1250000, 344024411/10000000, 41955367/1250000, 71366071/2000000⟩⟩,
⟨2985, 3795, 80013549/10000000, 41207199/5000000, ⟨773849589756738, 377387546434544, 68564797/2000000, 85705997/2500000, 41955367/1250000, 8892731/250000⟩⟩,
⟨3795, 4824, 16482879/2000000, 84813589/10000000, ⟨686370796884468, 377387546434544, 34162439/1000000, 341624393/10000000, 41955367/1250000, 4432311/125000⟩⟩,
⟨4824, 6002, 42406793/5000000, 43499241/5000000, ⟨615339013960506, 377387546434544, 340531943/10000000, 170265973/5000000, 41955367/1250000, 176778721/5000000⟩⟩,
⟨6002, 7197, 86998479/10000000, 88814197/10000000, ⟨561935792635187, 377387546434544, 169812043/5000000, 339624089/10000000, 41955367/1250000, 17635053/500000⟩⟩,
⟨7197, 9150, 44407097/5000000, 91215093/10000000, ⟨498370009449443, 377387546434544, 169211819/5000000, 338423641/10000000, 41955367/1250000, 43945639/1250000⟩⟩,
⟨9150, 11632, 9121509/1000000, 93615153/10000000, ⟨442013211213381, 377387546434544, 337223607/10000000, 33722361/1000000, 41955367/1250000, 350425489/10000000⟩⟩,
⟨11632, 14787, 1872303/200000, 48007519/5000000, ⟨392032805368709, 377387546434544, 67204733/2000000, 84005917/2500000, 41955367/1250000, 349281867/10000000⟩⟩,
⟨14787, 18798, 19203007/2000000, 98415059/10000000, ⟨347701547976629, 347701547976629, 66964731/2000000, 167411829/5000000, 66964731/2000000, 69619931/2000000⟩⟩,
⟨18798, 23897, 6150941/625000, 25203771/2500000, ⟨308383231494965, 308383231494965, 166811821/5000000, 66724729/2000000, 166811821/5000000, 173449821/5000000⟩⟩,
⟨23897, 30379, 100815081/10000000, 10321507/1000000, ⟨273511574674892, 273511574674892, 332423649/10000000, 83105913/2500000, 332423649/10000000, 345699649/10000000⟩⟩,
⟨30379, 38619, 103215067/10000000, 52807499/5000000, ⟨242583878180770, 242583878180770, 66244737/2000000, 41402961/1250000, 66244737/2000000, 68899937/2000000⟩⟩,
⟨38619, 49095, 21122999/2000000, 54007563/5000000, ⟨215151220776267, 215151220776267, 330023621/10000000, 41252953/1250000, 330023621/10000000, 343299621/10000000⟩⟩,
⟨49095, 59868, 108015123/10000000, 859367/78125, ⟨194834145804088, 194834145804088, 20564481/625000, 329031699/10000000, 20564481/625000, 21394231/625000⟩⟩,
⟨59868, 73241, 109998973/10000000, 28003777/2500000, ⟨176151081588149, 176151081588149, 32802363/1000000, 328023633/10000000, 32802363/1000000, 34129963/1000000⟩⟩,
⟨73241, 89997, 22403021/2000000, 57037659/5000000, ⟨158908976496467, 158908976496467, 13079741/400000, 40874191/1250000, 13079741/400000, 13610781/400000⟩⟩,
⟨89997, 109263, 22815063/2000000, 29003783/2500000, ⟨144220131261203, 144220131261203, 163011809/5000000, 326023621/10000000, 163011809/5000000, 169649809/5000000⟩⟩,
⟨109263, 138901, 116015129/10000000, 118415169/10000000, ⟨127911549697763, 127911549697763, 812059/25000, 324823603/10000000, 812059/25000, 845249/25000⟩⟩,
⟨138901, 163002, 59207583/5000000, 120015179/10000000, ⟨118077182109024, 118077182109024, 64804719/2000000, 162011799/5000000, 64804719/2000000, 67459919/2000000⟩⟩,
⟨163002, 191285, 15001897/1250000, 121615199/10000000, ⟨108998868386515, 108998868386515, 64644717/2000000, 80805897/2500000, 64644717/2000000, 67299917/2000000⟩⟩,
⟨191285, 224475, 30403799/2500000, 61607599/5000000, ⟨100618643186987, 100618643186987, 64484717/2000000, 80605897/2500000, 64484717/2000000, 67139917/2000000⟩⟩,
⟨224475, 263423, 24643039/2000000, 24963033/2000000, ⟨92882864619276, 92882864619276, 321623601/10000000, 80405901/2500000, 321623601/10000000, 334899601/10000000⟩⟩,
⟨263423, 309130, 62407581/5000000, 126415173/10000000, ⟨85741656536904, 85741656536904, 320823597/10000000, 802059/25000, 320823597/10000000, 334099597/10000000⟩⟩,
⟨309130, 362768, 12641517/1000000, 128015189/10000000, ⟨79149460957129, 79149460957129, 320023589/10000000, 40002949/1250000, 320023589/10000000, 333299589/10000000⟩⟩,
⟨362768, 425712, 64007593/5000000, 25923037/2000000, ⟨73064177663307, 73064177663307, 39902949/1250000, 63844719/2000000, 39902949/1250000, 41562449/1250000⟩⟩,
⟨425712, 499578, 64807591/5000000, 16401899/1250000, ⟨67446713779067, 67446713779067, 79605897/2500000, 318423591/10000000, 79605897/2500000, 82924897/2500000⟩⟩,
⟨499578, 586260, 131215189/10000000, 33203797/2500000, ⟨62261175358114, 62261175358114, 31762359/1000000, 317623593/10000000, 31762359/1000000, 33089959/1000000⟩⟩,
⟨586260, 687983, 26563037/2000000, 33603799/2500000, ⟨57474287132657, 57474287132657, 158411793/5000000, 316823589/10000000, 158411793/5000000, 165049793/5000000⟩⟩,
⟨687983, 807356, 134415193/10000000, 136015201/10000000, ⟨53055438491494, 53055438491494, 316023583/10000000, 158011793/5000000, 316023583/10000000, 329299583/10000000⟩⟩,
⟨807356, 947441, 68007599/5000000, 137615201/10000000, ⟨48976343641423, 48976343641423, 9850737/312500, 315223587/10000000, 9850737/312500, 2566403/78125⟩⟩,
⟨947441, 1111832, 68807599/5000000, 69607599/5000000, ⟨45210869767976, 45210869767976, 62884717/2000000, 78605897/2500000, 62884717/2000000, 65539917/2000000⟩⟩,
⟨1111832, 1304747, 27843039/2000000, 140815199/10000000, ⟨41734891937040, 41734891937040, 62724717/2000000, 78405897/2500000, 62724717/2000000, 65379917/2000000⟩⟩,
⟨1304747, 1531135, 35203799/2500000, 178019/12500, ⟨38526158299564, 38526158299564, 9775737/312500, 312823587/10000000, 9775737/312500, 2547653/78125⟩⟩,
⟨1531135, 1796803, 142415197/10000000, 144015197/10000000, ⟨35564132105635, 35564132105635, 156011793/5000000, 312023589/10000000, 156011793/5000000, 162649793/5000000⟩⟩,
⟨1796803, 2108568, 72007597/5000000, 72807599/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2108568, 2680516, 29123039/2000000, 185019/12500, ⟨29117443730842, 29117443730842, 9688237/312500, 310023587/10000000, 9688237/312500, 2525778/78125⟩⟩,
⟨2680516, 3407604, 148015197/10000000, 150415201/10000000, ⟨25824854725398, 25824854725398, 9650737/312500, 308823587/10000000, 9650737/312500, 2516403/78125⟩⟩,
⟨3407604, 4331913, 75207599/5000000, 191019/12500, ⟨22904593254389, 22904593254389, 9613237/312500, 307623587/10000000, 9613237/312500, 2507028/78125⟩⟩,
⟨4331913, 5506941, 152815197/10000000, 194019/12500, ⟨20314551336518, 20314551336518, 9575737/312500, 306423587/10000000, 9575737/312500, 2497653/78125⟩⟩,
⟨5506941, 7000695, 155215197/10000000, 157615201/10000000, ⟨18017389542641, 18017389542641, 305223583/10000000, 152611793/5000000, 305223583/10000000, 318499583/10000000⟩⟩,
⟨7000695, 8899627, 78807599/5000000, 160015201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨8899627, 11313644, 80007599/5000000, 162415201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨11313644, 14382460, 81207599/5000000, 164815201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨14382460, 19806485, 82407599/5000000, 168015201/10000000, ⟨10711708413747, 10711708413747, 9375737/312500, 300023587/10000000, 9375737/312500, 2447653/78125⟩⟩,
⟨19806485, 26045200, 84007599/5000000, 85376721/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨26045200, 56036846, 170753439/10000000, 178415201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨56036846, 186048881, 89207599/5000000, 190415201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨186048881, 1489222487, 95207599/5000000, 211215201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1489222487, 81308792785, 105607599/5000000, 251215201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨81308792785, 377387546434543, 125607599/5000000, 335642939/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨192015593/5000000,[]⟩,⟨170753441/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2348 bins3 (restrictWindow PackedActualS8Row218.row (439/2) (220)) (220) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2227 bins0) (.leaf rules1 v1 2266 bins1)) (.split (.leaf rules2 v2 2307 bins2) (.leaf rules3 v3 2348 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job8 entry :=
  priceJob pe _ _ _ 220 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 30).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row218.row 218 220) 220 entry=true
    exact (windowNode PackedActualS8Row218.row (218) (219) (220) entry (.split (.leaf rules0 v0 2227 bins0) (.leaf rules1 v1 2266 bins1)) (.split (.leaf rules2 v2 2307 bins2) (.leaf rules3 v3 2348 bins3)) (by decide +kernel) (windowNode PackedActualS8Row218.row (218) (437/2) (219) entry (.leaf rules0 v0 2227 bins0) (.leaf rules1 v1 2266 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row218.row (219) (439/2) (220) entry (.leaf rules2 v2 2307 bins2) (.leaf rules3 v3 2348 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon218J8K54End59MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon218J8K6End11MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨893/3200, 899/3200, 490707140659/250000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨86052512223494048, 54789791169464, 19496867/500000, 389937343/10000000, 9885789/312500, 15685927/400000⟩, ⟨234086204, 2227, 96355999/5000000, 192712001/10000000, 15416821/2000000, 128848023/10000000⟩, 0, 1/20, 24305269455543657825903655470680146726596322191677986091962884913/156250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2227, 3322, 15416821/2000000, 10135403/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3322, 4956, 81083221/10000000, 10635443/1250000, ⟨1222356552219198, 54789791169465, 21712223/625000, 347395571/10000000, 9885789/312500, 357806647/10000000⟩⟩,
⟨4956, 7394, 85083541/10000000, 89084243/10000000, ⟨1000745925474414, 54789791169465, 345395219/10000000, 172697611/5000000, 9885789/312500, 178036707/5000000⟩⟩,
⟨7394, 10183, 1113553/125000, 92284751/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨10183, 14023, 23071187/2500000, 95484543/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨14023, 19311, 4774227/500000, 98684303/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨19311, 26595, 986843/100000, 101884787/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨26595, 36624, 6367799/625000, 6567787/625000, ⟨449656282861256, 54789791169465, 84348761/2500000, 337395047/10000000, 9885789/312500, 349030061/10000000⟩⟩,
⟨36624, 50436, 105084589/10000000, 54142303/5000000, ⟨383171532227980, 54789791169465, 335795037/10000000, 2098719/62500, 9885789/312500, 347599781/10000000⟩⟩,
⟨50436, 64117, 108284603/10000000, 2213693/200000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨64117, 81509, 110684647/10000000, 113084689/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨81509, 103619, 56542343/5000000, 115484761/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨103619, 131726, 57742379/5000000, 58942397/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨131726, 167456, 117884791/10000000, 120284761/10000000, ⟨210287373724382, 54789791169465, 4122437/125000, 329794963/10000000, 9885789/312500, 171085501/5000000⟩⟩,
⟨167456, 212879, 60142379/5000000, 61342397/5000000, ⟨186507861696025, 54789791169465, 2567148/78125, 328594947/10000000, 9885789/312500, 42634099/1250000⟩⟩,
⟨212879, 270622, 122684791/10000000, 7817799/625000, ⟨165417709902232, 54789791169465, 81848737/2500000, 327394951/10000000, 9885789/312500, 67994083/2000000⟩⟩,
⟨270622, 344028, 125084781/10000000, 25496957/2000000, ⟨146712344854325, 54789791169465, 81548737/2500000, 326194951/10000000, 9885789/312500, 169431917/5000000⟩⟩,
⟨344028, 437346, 63742391/5000000, 129884801/10000000, ⟨130122073235251, 54789791169465, 16249747/500000, 324994943/10000000, 9885789/312500, 42219129/1250000⟩⟩,
⟨437346, 555975, 64942399/5000000, 33071197/2500000, ⟨115408001879174, 54789791169465, 323794947/10000000, 6475899/200000, 9885789/312500, 67327603/2000000⟩⟩,
⟨555975, 706783, 26456957/2000000, 134684791/10000000, ⟨102357697060277, 54789791169465, 64518989/2000000, 80648737/2500000, 9885789/312500, 167759373/5000000⟩⟩,
⟨706783, 898498, 33671197/2500000, 137084799/10000000, ⟨90783097418944, 54789791169465, 321394941/10000000, 2510898/78125, 9885789/312500, 66879043/2000000⟩⟩,
⟨898498, 1054397, 34271199/2500000, 138684797/10000000, ⟨83803367981258, 54789791169465, 160297471/5000000, 64118989/2000000, 9885789/312500, 13345753/400000⟩⟩,
⟨1054397, 1237346, 69342397/5000000, 28056959/2000000, ⟨77360269551899, 54789791169465, 319794943/10000000, 159897473/5000000, 9885789/312500, 33289053/1000000⟩⟩,
⟨1237346, 1452039, 17535599/1250000, 28376959/2000000, ⟨71412528945989, 54789791169465, 318994943/10000000, 159497473/5000000, 9885789/312500, 166067663/5000000⟩⟩,
⟨1452039, 1703984, 17735599/1250000, 143484797/10000000, ⟨65922064133299, 54789791169465, 159097471/5000000, 63638989/2000000, 9885789/312500, 10355569/312500⟩⟩,
⟨1703984, 1999644, 71742397/5000000, 145084799/10000000, ⟨60853731154469, 54789791169465, 317394941/10000000, 2479648/78125, 9885789/312500, 82654793/2500000⟩⟩,
⟨1999644, 2346604, 36271199/2500000, 146684799/10000000, ⟨56175073633522, 54789791169465, 316594941/10000000, 2473398/78125, 9885789/312500, 164929107/5000000⟩⟩,
⟨2346604, 2753766, 36671199/2500000, 148284801/10000000, ⟨51856122176573, 51856122176573, 15789747/500000, 315794943/10000000, 15789747/500000, 16453547/500000⟩⟩,
⟨2753766, 3231574, 74142399/5000000, 46839/3125, ⟨47869236538646, 47869236538646, 15749747/500000, 314994943/10000000, 15749747/500000, 16413547/500000⟩⟩,
⟨3231574, 3792287, 149884797/10000000, 47339/3125, ⟨44188876016214, 44188876016214, 15709747/500000, 314194943/10000000, 15709747/500000, 16373547/500000⟩⟩,
⟨3792287, 4450290, 151484797/10000000, 47839/3125, ⟨40791473872609, 40791473872609, 313394941/10000000, 2448398/78125, 313394941/10000000, 326670941/10000000⟩⟩,
⟨4450290, 5222464, 153084797/10000000, 48339/3125, ⟨37655275222079, 37655275222079, 15629747/500000, 312594943/10000000, 15629747/500000, 16293547/500000⟩⟩,
⟨5222464, 6128619, 154684797/10000000, 156284801/10000000, ⟨34760198035869, 34760198035869, 15589747/500000, 311794943/10000000, 15589747/500000, 16253547/500000⟩⟩,
⟨6128619, 7192001, 78142399/5000000, 157884801/10000000, ⟨32087707056651, 32087707056651, 15549747/500000, 310994943/10000000, 15549747/500000, 16213547/500000⟩⟩,
⟨7192001, 8439891, 78942399/5000000, 159484801/10000000, ⟨29620687529725, 29620687529725, 15509747/500000, 310194943/10000000, 15509747/500000, 16173547/500000⟩⟩,
⟨8439891, 9904304, 79742399/5000000, 161084801/10000000, ⟨27343340626950, 27343340626950, 15469747/500000, 309394943/10000000, 15469747/500000, 16133547/500000⟩⟩,
⟨9904304, 11622808, 80542399/5000000, 162684801/10000000, ⟨25241085146668, 25241085146668, 15429747/500000, 308594943/10000000, 15429747/500000, 16093547/500000⟩⟩,
⟨11622808, 13639492, 81342399/5000000, 164284801/10000000, ⟨23300457906046, 23300457906046, 15389747/500000, 307794943/10000000, 15389747/500000, 16053547/500000⟩⟩,
⟨13639492, 16006092, 82142399/5000000, 165884801/10000000, ⟨21509033663285, 21509033663285, 15349747/500000, 306994943/10000000, 15349747/500000, 16013547/500000⟩⟩,
⟨16006092, 18783323, 82942399/5000000, 167484801/10000000, ⟨19855340550581, 19855340550581, 15309747/500000, 306194943/10000000, 15309747/500000, 15973547/500000⟩⟩,
⟨18783323, 22042434, 83742399/5000000, 169084801/10000000, ⟨18328789314660, 18328789314660, 15269747/500000, 305394943/10000000, 15269747/500000, 15933547/500000⟩⟩,
⟨22042434, 28021426, 84542399/5000000, 171484801/10000000, ⟨16256177676541, 16256177676541, 15209747/500000, 304194943/10000000, 15209747/500000, 15873547/500000⟩⟩,
⟨28021426, 35622214, 85742399/5000000, 173884801/10000000, ⟨14417936202872, 14417936202872, 15149747/500000, 302994943/10000000, 15149747/500000, 15813547/500000⟩⟩,
⟨35622214, 45284709, 86942399/5000000, 176284801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨45284709, 67556848, 88142399/5000000, 180284801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨67556848, 118269916, 90142399/5000000, 185884801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨118269916, 308885124, 92942399/5000000, 195484801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨308885124, 1795375447, 97742399/5000000, 213084801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1795375447, 51687406459, 106542399/5000000, 246684801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨51687406459, 54789791169464, 123342399/5000000, 316345251/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨389937343/10000000,[]⟩,⟨192712001/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2227 bins0 (restrictWindow PackedActualS8Row218.row (218) (437/2)) (437/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨94013260564780960, 58912903070187, 390822121/10000000, 97705531/2500000, 317070811/10000000, 196508541/5000000⟩, ⟨244664881, 2266, 96576999/5000000, 193154001/10000000, 77257713/10000000, 32287299/2500000⟩, 0, 1/20, 325813668552009312722258469685726485271211313031705153449226339607/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2266, 3381, 77257713/10000000, 8125927/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3381, 5045, 81259267/10000000, 85261531/10000000, ⟨1323605398577521, 58912903070188, 87047839/2500000, 348191359/10000000, 317070811/10000000, 448249/12500⟩⟩,
⟨5045, 7526, 10657691/1250000, 89261191/10000000, ⟨1083694846623266, 58912903070188, 173095763/5000000, 346191529/10000000, 317070811/10000000, 89216557/2500000⟩⟩,
⟨7526, 10364, 22315297/2500000, 92460937/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨10364, 14273, 46230467/5000000, 95661251/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨14273, 19656, 1494707/156250, 98861381/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨19656, 27069, 49430689/5000000, 51030723/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨27069, 37278, 102061443/10000000, 26315397/2500000, ⟨486925829905385, 58912903070188, 10568479/312500, 338191331/10000000, 317070811/10000000, 87455589/2500000⟩⟩,
⟨37278, 51336, 21052317/2000000, 108461477/10000000, ⟨414933120335456, 58912903070188, 336591383/10000000, 168295693/5000000, 317070811/10000000, 348392079/10000000⟩⟩,
⟨51336, 70697, 54230737/5000000, 55830793/5000000, ⟨353580758068552, 58912903070188, 334991329/10000000, 83747833/2500000, 317070811/10000000, 173477217/5000000⟩⟩,
⟨70697, 89873, 111661583/10000000, 11406153/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨89873, 114251, 114061527/10000000, 29115383/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨114251, 145242, 116461529/10000000, 118861567/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨145242, 184639, 29715391/2500000, 6063079/500000, ⟨218789963310039, 58912903070188, 82547833/2500000, 66038267/2000000, 317070811/10000000, 85649421/2500000⟩⟩,
⟨184639, 234722, 121261577/10000000, 123661573/10000000, ⟨194049360850839, 58912903070188, 65798267/2000000, 164495669/5000000, 317070811/10000000, 341498121/10000000⟩⟩,
⟨234722, 298391, 12366157/1000000, 126061601/10000000, ⟨172106096737358, 58912903070188, 327791321/10000000, 81947831/2500000, 317070811/10000000, 340394361/10000000⟩⟩,
⟨298391, 379329, 63030799/5000000, 128461593/10000000, ⟨152644475889914, 58912903070188, 13063653/400000, 10205979/312500, 317070811/10000000, 42410803/1250000⟩⟩,
⟨379329, 482222, 12846159/1000000, 163577/12500, ⟨135383458746617, 58912903070188, 162695661/5000000, 13015653/400000, 317070811/10000000, 33817427/1000000⟩⟩,
⟨482222, 613024, 130861597/10000000, 26652319/2000000, ⟨120074386497254, 58912903070188, 81047831/2500000, 324191327/10000000, 317070811/10000000, 337057897/10000000⟩⟩,
⟨613024, 779306, 16657699/1250000, 16957699/1250000, ⟨106496443649669, 58912903070188, 161495663/5000000, 322991329/10000000, 317070811/10000000, 167968643/5000000⟩⟩,
⟨779306, 914524, 135661589/10000000, 137261591/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨914524, 1073204, 34315397/2500000, 138861593/10000000, ⟨90750280022885, 58912903070188, 12855653/400000, 10043479/312500, 317070811/10000000, 334436513/10000000⟩⟩,
⟨1073204, 1259417, 13886159/1000000, 35115399/2500000, ⟨83773052320812, 58912903070188, 80147831/2500000, 320591327/10000000, 317070811/10000000, 333683279/10000000⟩⟩,
⟨1259417, 1477940, 140461593/10000000, 142061599/10000000, ⟨77332261965447, 58912903070188, 159895661/5000000, 12791653/400000, 317070811/10000000, 16646407/500000⟩⟩,
⟨1477940, 1734379, 35515399/2500000, 143661601/10000000, ⟨71386668057737, 58912903070188, 318991321/10000000, 79747831/2500000, 317070811/10000000, 332171093/10000000⟩⟩,
⟨1734379, 2035312, 71830799/5000000, 72630799/5000000, ⟨65898210088185, 58912903070188, 159095661/5000000, 12727653/400000, 317070811/10000000, 66282427/2000000⟩⟩,
⟨2035312, 2388461, 29052319/2000000, 146861599/10000000, ⟨60831711846494, 58912903070188, 158695661/5000000, 12695653/400000, 317070811/10000000, 165325629/5000000⟩⟩,
⟨2388461, 2802885, 36715399/2500000, 185577/12500, ⟨56154747067687, 56154747067687, 158295661/5000000, 12663653/400000, 158295661/5000000, 164933661/5000000⟩⟩,
⟨2802885, 3289216, 148461597/10000000, 150061599/10000000, ⟨51837365084389, 51837365084389, 157895661/5000000, 12631653/400000, 157895661/5000000, 164533661/5000000⟩⟩,
⟨3289216, 3859931, 37515399/2500000, 189577/12500, ⟨47851917408249, 47851917408249, 157495661/5000000, 12599653/400000, 157495661/5000000, 164133661/5000000⟩⟩,
⟨3859931, 4529671, 151661597/10000000, 191577/12500, ⟨44172887115657, 44172887115657, 157095661/5000000, 12567653/400000, 157095661/5000000, 163733661/5000000⟩⟩,
⟨4529671, 5315618, 153261597/10000000, 193577/12500, ⟨40776714779224, 40776714779224, 156695661/5000000, 12535653/400000, 156695661/5000000, 163333661/5000000⟩⟩,
⟨5315618, 6237936, 154861597/10000000, 156461601/10000000, ⟨37641650483344, 37641650483344, 312591321/10000000, 78147831/2500000, 312591321/10000000, 325867321/10000000⟩⟩,
⟨6237936, 7320286, 78230799/5000000, 158061601/10000000, ⟨34747622174429, 34747622174429, 311791321/10000000, 77947831/2500000, 311791321/10000000, 325067321/10000000⟩⟩,
⟨7320286, 8590435, 79030799/5000000, 159661601/10000000, ⟨32076098400244, 32076098400244, 310991321/10000000, 77747831/2500000, 310991321/10000000, 324267321/10000000⟩⟩,
⟨8590435, 10080969, 79830799/5000000, 161261601/10000000, ⟨29609970554569, 29609970554569, 310191321/10000000, 77547831/2500000, 310191321/10000000, 323467321/10000000⟩⟩,
⟨10080969, 11830127, 80630799/5000000, 162861601/10000000, ⟨27333447501812, 27333447501812, 309391321/10000000, 77347831/2500000, 309391321/10000000, 322667321/10000000⟩⟩,
⟨11830127, 13882783, 81430799/5000000, 164461601/10000000, ⟨25231951864614, 25231951864614, 308591321/10000000, 77147831/2500000, 308591321/10000000, 321867321/10000000⟩⟩,
⟨13882783, 16291596, 82230799/5000000, 166061601/10000000, ⟨23292027767985, 23292027767985, 307791321/10000000, 76947831/2500000, 307791321/10000000, 321067321/10000000⟩⟩,
⟨16291596, 19118365, 83030799/5000000, 167661601/10000000, ⟨21501251579757, 21501251579757, 306991321/10000000, 76747831/2500000, 306991321/10000000, 320267321/10000000⟩⟩,
⟨19118365, 22435610, 83830799/5000000, 169261601/10000000, ⟨19848156430850, 19848156430850, 306191321/10000000, 76547831/2500000, 306191321/10000000, 319467321/10000000⟩⟩,
⟨22435610, 28521250, 84630799/5000000, 171661601/10000000, ⟨17603735615799, 17603735615799, 304991321/10000000, 76247831/2500000, 304991321/10000000, 318267321/10000000⟩⟩,
⟨28521250, 36257615, 85830799/5000000, 174061601/10000000, ⟨15613112843314, 15613112843314, 303791321/10000000, 75947831/2500000, 303791321/10000000, 317067321/10000000⟩⟩,
⟨36257615, 46092462, 87030799/5000000, 176461601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨46092462, 68761874, 88230799/5000000, 180461601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨68761874, 120379522, 90230799/5000000, 186061601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨120379522, 314394775, 93030799/5000000, 195661601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨314394775, 1827399947, 97830799/5000000, 213261601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1827399947, 52609365911, 106630799/5000000, 246861601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨52609365911, 58912903070187, 123430799/5000000, 158535407/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨97705531/2500000,[]⟩,⟨193154001/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2266 bins1 (restrictWindow PackedActualS8Row218.row (437/2) (219)) (219) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨102710460550717664, 63346292695702, 195853451/5000000, 78341381/2000000, 317796373/10000000, 393885987/10000000⟩, ⟨255721622, 2307, 96797999/5000000, 193596001/10000000, 77437031/10000000, 64730493/5000000⟩, 0, 1/20, 218377637839983654730878512650984518633759173634998509785752100299/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2307, 3442, 77437031/10000000, 81438081/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3442, 5135, 40719039/5000000, 85438353/10000000, ⟨1433324263151049, 63346292695703, 348987727/10000000, 34898773/1000000, 317796373/10000000, 71878451/2000000⟩⟩,
⟨5135, 7660, 1708767/200000, 44718837/5000000, ⟨1173546470912591, 63346292695703, 173494033/5000000, 346988069/10000000, 317796373/10000000, 178829623/5000000⟩⟩,
⟨7660, 10549, 89437671/10000000, 18527573/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨10549, 14528, 46318931/5000000, 95838333/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨14528, 20007, 9583833/1000000, 12379797/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨20007, 27552, 99038373/10000000, 51119153/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨27552, 37942, 102238303/10000000, 105438141/10000000, ⟨527296109145714, 63346292695703, 42373479/1250000, 67797567/2000000, 317796373/10000000, 7012297/200000⟩⟩,
⟨37942, 52252, 52719069/5000000, 848737/78125, ⟨449327725703300, 63346292695703, 67477547/2000000, 168693869/5000000, 317796373/10000000, 349184387/10000000⟩⟩,
⟨52252, 66425, 108638333/10000000, 111038289/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨66425, 89997, 55519143/5000000, 57037659/5000000, ⟨342373908115040, 63346292695703, 83667311/2500000, 334669247/10000000, 317796373/10000000, 346737443/10000000⟩⟩,
⟨89997, 116289, 22815063/2000000, 116638339/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨116289, 147833, 911237/78125, 119038387/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨147833, 187932, 7439899/625000, 30359589/2500000, ⟨236926865473583, 63346292695703, 13239509/400000, 20686733/625000, 317796373/10000000, 34338999/1000000⟩⟩,
⟨187932, 238909, 121438353/10000000, 61919191/5000000, ⟨210135013068121, 63346292695703, 5152933/156250, 65957543/2000000, 317796373/10000000, 68458087/2000000⟩⟩,
⟨238909, 303713, 123838379/10000000, 63119193/5000000, ⟨186372995602989, 63346292695703, 32858771/1000000, 328587713/10000000, 317796373/10000000, 341186719/10000000⟩⟩,
⟨303713, 386095, 126238383/10000000, 128638389/10000000, ⟨165297995788654, 63346292695703, 81846927/2500000, 327387711/10000000, 317796373/10000000, 170039409/5000000⟩⟩,
⟨386095, 490823, 64319193/5000000, 13103839/1000000, ⟨146606161756055, 63346292695703, 81546927/2500000, 326187711/10000000, 317796373/10000000, 338966719/10000000⟩⟩,
⟨490823, 623959, 131038387/10000000, 133438401/10000000, ⟨130027930334830, 63346292695703, 162493851/5000000, 64997541/2000000, 317796373/10000000, 422313/12500⟩⟩,
⟨623959, 793207, 66719199/5000000, 135838397/10000000, ⟨115324454098422, 63346292695703, 64757541/2000000, 80946927/2500000, 317796373/10000000, 336729861/10000000⟩⟩,
⟨793207, 1008364, 67919197/5000000, 138238399/10000000, ⟨102283601234588, 63346292695703, 322587703/10000000, 161293853/5000000, 317796373/10000000, 335605073/10000000⟩⟩,
⟨1008364, 1183326, 34559599/2500000, 69919199/5000000, ⟨94419668891542, 63346292695703, 40223463/1250000, 321787707/10000000, 317796373/10000000, 334852851/10000000⟩⟩,
⟨1183326, 1388646, 27967679/2000000, 141438399/10000000, ⟨87160337418173, 63346292695703, 320987703/10000000, 160493853/5000000, 317796373/10000000, 33409873/1000000⟩⟩,
⟨1388646, 1629591, 35359599/2500000, 71519199/5000000, ⟨80459136595868, 63346292695703, 40023463/1250000, 320187707/10000000, 317796373/10000000, 83335677/2500000⟩⟩,
⟨1629591, 1912343, 28607679/2000000, 144638399/10000000, ⟨74273139426167, 63346292695703, 319387703/10000000, 159693853/5000000, 317796373/10000000, 332584779/10000000⟩⟩,
⟨1912343, 2244155, 36159599/2500000, 73119199/5000000, ⟨68562753677860, 63346292695703, 39823463/1250000, 318587707/10000000, 317796373/10000000, 16591247/500000⟩⟩,
⟨2244155, 2633541, 29247679/2000000, 92399/6250, ⟨63291390125930, 63291390125930, 317787703/10000000, 158893853/5000000, 317787703/10000000, 331063703/10000000⟩⟩,
⟨2633541, 3347887, 147838397/10000000, 150238401/10000000, ⟨56134425347021, 56134425347021, 158293851/5000000, 63317541/2000000, 158293851/5000000, 164931851/5000000⟩⟩,
⟨3347887, 3928781, 75119199/5000000, 151838399/10000000, ⟨51818610838431, 51818610838431, 315787703/10000000, 157893853/5000000, 315787703/10000000, 329063703/10000000⟩⟩,
⟨3928781, 4610468, 37959599/2500000, 153438401/10000000, ⟨47834602630631, 47834602630631, 157493851/5000000, 62997541/2000000, 157493851/5000000, 164131851/5000000⟩⟩,
⟨4610468, 5410434, 76719199/5000000, 96899/6250, ⟨44156904910382, 44156904910382, 314187703/10000000, 157093853/5000000, 314187703/10000000, 327463703/10000000⟩⟩,
⟨5410434, 6349203, 155038397/10000000, 97899/6250, ⟨40761961100280, 40761961100280, 313387703/10000000, 156693853/5000000, 313387703/10000000, 326663703/10000000⟩⟩,
⟨6349203, 7450859, 156638397/10000000, 98899/6250, ⟨37628031952574, 37628031952574, 312587703/10000000, 156293853/5000000, 312587703/10000000, 325863703/10000000⟩⟩,
⟨7450859, 8743665, 158238397/10000000, 159838401/10000000, ⟨34735049460460, 34735049460460, 155893851/5000000, 62357541/2000000, 155893851/5000000, 162531851/5000000⟩⟩,
⟨8743665, 10260785, 79919199/5000000, 161438401/10000000, ⟨32064493402307, 32064493402307, 310987703/10000000, 155493853/5000000, 310987703/10000000, 324263703/10000000⟩⟩,
⟨10260785, 12041143, 80719199/5000000, 163038401/10000000, ⟨29599257681675, 29599257681675, 155093851/5000000, 62037541/2000000, 155093851/5000000, 161731851/5000000⟩⟩,
⟨12041143, 14130413, 81519199/5000000, 164638401/10000000, ⟨27323557842743, 27323557842743, 154693851/5000000, 61877541/2000000, 154693851/5000000, 161331851/5000000⟩⟩,
⟨14130413, 16582193, 82319199/5000000, 166238401/10000000, ⟨25222823089219, 25222823089219, 154293851/5000000, 61717541/2000000, 154293851/5000000, 160931851/5000000⟩⟩,
⟨16582193, 19459384, 83119199/5000000, 167838401/10000000, ⟨23283600146341, 23283600146341, 153893851/5000000, 61557541/2000000, 153893851/5000000, 160531851/5000000⟩⟩,
⟨19459384, 22835799, 83919199/5000000, 169438401/10000000, ⟨21493471741013, 21493471741013, 153493851/5000000, 61397541/2000000, 153493851/5000000, 160131851/5000000⟩⟩,
⟨22835799, 29029990, 84719199/5000000, 171838401/10000000, ⟨19062999367949, 19062999367949, 152893851/5000000, 61157541/2000000, 152893851/5000000, 159531851/5000000⟩⟩,
⟨29029990, 36904350, 85919199/5000000, 174238401/10000000, ⟨16907363752355, 16907363752355, 152293851/5000000, 60917541/2000000, 152293851/5000000, 158931851/5000000⟩⟩,
⟨36904350, 46914624, 87119199/5000000, 176638401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨46914624, 69988394, 88319199/5000000, 180638401/10000000, ⟨12277265920347, 12277265920347, 150693851/5000000, 60277541/2000000, 150693851/5000000, 157331851/5000000⟩⟩,
⟨69988394, 122526758, 90319199/5000000, 186238401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨122526758, 346654789, 93119199/5000000, 196638401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨346654789, 2014909261, 98319199/5000000, 214238401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2014909261, 53547770554, 107119199/5000000, 247038401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨53547770554, 63346292695702, 123519199/5000000, 39724547/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨78341381/2000000,[]⟩,⟨193596001/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2307 bins2 (restrictWindow PackedActualS8Row218.row (219) (439/2)) (439/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨112212241583424160, 68113309464802, 392591683/10000000, 196295843/5000000, 19907621/625000, 39475489/1000000⟩, ⟨267278033, 2348, 97018999/5000000, 194038001/10000000, 7761319/1000000, 64883407/5000000⟩, 0, 1/20, 57175117098599974704943096024714617826698300345389137740647347553/625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2348, 3503, 7761319/1000000, 10201719/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3503, 5226, 81613749/10000000, 1337719/156250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5226, 7797, 85614013/10000000, 17922989/2000000, ⟨1270797848652478, 68113309464803, 86946053/2500000, 69556843/2000000, 19907621/625000, 358451921/10000000⟩⟩,
⟨7797, 10737, 44807471/5000000, 92814511/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨10737, 14787, 23203627/2500000, 48007519/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨14787, 20363, 19203007/2000000, 396859/40000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨20363, 28043, 99214747/10000000, 20482989/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨28043, 38619, 51207471/5000000, 52807499/5000000, ⟨571004756633000, 68113309464803, 67956837/2000000, 84946047/2500000, 19907621/625000, 87851803/2500000⟩⟩,
⟨38619, 53184, 21122999/2000000, 10881513/1000000, ⟨486574941564535, 68113309464803, 338184119/10000000, 169092061/5000000, 19907621/625000, 174988363/5000000⟩⟩,
⟨53184, 67610, 108815127/10000000, 111215113/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨67610, 89997, 11121511/1000000, 57037659/5000000, ⟨374047039447312, 68113309464803, 13422161/400000, 83888507/2500000, 19907621/625000, 10862801/312500⟩⟩,
⟨89997, 118364, 22815063/2000000, 116815201/10000000, ⟨326159791928777, 68113309464803, 83546021/2500000, 334184087/10000000, 19907621/625000, 69273777/2000000⟩⟩,
⟨118364, 150470, 58407599/5000000, 14901899/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨150470, 191285, 119215189/10000000, 121615199/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨191285, 243170, 30403799/2500000, 62007581/5000000, ⟨227554401673516, 68113309464803, 330584103/10000000, 165292053/5000000, 19907621/625000, 68616553/2000000⟩⟩,
⟨243170, 309130, 124015159/10000000, 126415173/10000000, ⟨201822536977010, 68113309464803, 329384097/10000000, 3293841/100000, 19907621/625000, 170989539/5000000⟩⟩,
⟨309130, 392982, 12641517/1000000, 16101899/1250000, ⟨179000361788375, 68113309464803, 41023011/1250000, 328184091/10000000, 19907621/625000, 85217803/2500000⟩⟩,
⟨392982, 499578, 128815189/10000000, 16401899/1250000, ⟨158759084387352, 68113309464803, 40873011/1250000, 326984091/10000000, 19907621/625000, 67951833/2000000⟩⟩,
⟨499578, 635088, 131215189/10000000, 13361519/1000000, ⟨140806688432234, 68113309464803, 325784089/10000000, 81446023/2500000, 19907621/625000, 169321457/5000000⟩⟩,
⟨635088, 807356, 133615187/10000000, 136015201/10000000, ⟨124884258472104, 68113309464803, 324584083/10000000, 162292043/5000000, 19907621/625000, 168761219/5000000⟩⟩,
⟨807356, 1026350, 68007599/5000000, 27683039/2000000, ⟨110762435003987, 68113309464803, 161692043/5000000, 323384089/10000000, 19907621/625000, 67279547/2000000⟩⟩,
⟨1026350, 1204433, 17301899/1250000, 35003799/2500000, ⟨102246609327925, 68113309464803, 161292043/5000000, 322584089/10000000, 19907621/625000, 83911393/2500000⟩⟩,
⟨1204433, 1413415, 140015193/10000000, 28323039/2000000, ⟨94385523741481, 68113309464803, 321784087/10000000, 32178409/1000000, 19907621/625000, 334891517/10000000⟩⟩,
⟨1413415, 1658658, 17701899/1250000, 28643039/2000000, ⟨87128816353786, 68113309464803, 160492043/5000000, 320984089/10000000, 19907621/625000, 167067781/5000000⟩⟩,
⟨1658658, 1946454, 17901899/1250000, 181019/12500, ⟨80430017970329, 68113309464803, 80046021/2500000, 320184087/10000000, 19907621/625000, 66675541/2000000⟩⟩,
⟨1946454, 2284185, 144815197/10000000, 183019/12500, ⟨74246263172811, 68113309464803, 79846021/2500000, 319384087/10000000, 19907621/625000, 332617943/10000000⟩⟩,
⟨2284185, 2680516, 146415197/10000000, 185019/12500, ⟨68537938283413, 68113309464803, 79646021/2500000, 318584087/10000000, 19907621/625000, 33185627/1000000⟩⟩,
⟨2680516, 3407604, 148015197/10000000, 150415201/10000000, ⟨60787695366012, 60787695366012, 79346021/2500000, 317384087/10000000, 79346021/2500000, 82665021/2500000⟩⟩,
⟨3407604, 3998860, 75207599/5000000, 190019/12500, ⟨56114117623281, 56114117623281, 79146021/2500000, 316584087/10000000, 79146021/2500000, 82465021/2500000⟩⟩,
⟨3998860, 4692706, 152015197/10000000, 153615201/10000000, ⟨51799857483662, 51799857483662, 78946021/2500000, 315784087/10000000, 78946021/2500000, 82265021/2500000⟩⟩,
⟨4692706, 5506941, 76807599/5000000, 194019/12500, ⟨47817297377748, 47817297377748, 78746021/2500000, 314984087/10000000, 78746021/2500000, 82065021/2500000⟩⟩,
⟨5506941, 6462456, 155215197/10000000, 156815201/10000000, ⟨44140925876208, 44140925876208, 314184083/10000000, 157092043/5000000, 314184083/10000000, 327460083/10000000⟩⟩,
⟨6462456, 7583762, 78407599/5000000, 158415201/10000000, ⟨40747211213101, 40747211213101, 78346021/2500000, 313384087/10000000, 78346021/2500000, 81665021/2500000⟩⟩,
⟨7583762, 8899627, 79207599/5000000, 160015201/10000000, ⟨37614417057502, 37614417057502, 78146021/2500000, 312584087/10000000, 78146021/2500000, 81465021/2500000⟩⟩,
⟨8899627, 10443809, 80007599/5000000, 161615201/10000000, ⟨34722483299232, 34722483299232, 77946021/2500000, 311784087/10000000, 77946021/2500000, 81265021/2500000⟩⟩,
⟨10443809, 12255924, 80807599/5000000, 163215201/10000000, ⟨32052891130919, 32052891130919, 77746021/2500000, 310984087/10000000, 77746021/2500000, 81065021/2500000⟩⟩,
⟨12255924, 14382460, 81607599/5000000, 164815201/10000000, ⟨29588547801328, 29588547801328, 77546021/2500000, 310184087/10000000, 77546021/2500000, 80865021/2500000⟩⟩,
⟨14382460, 16877973, 82407599/5000000, 166415201/10000000, ⟨27313672272011, 27313672272011, 77346021/2500000, 309384087/10000000, 77346021/2500000, 80665021/2500000⟩⟩,
⟨16877973, 19806485, 83207599/5000000, 168015201/10000000, ⟨25213697224171, 25213697224171, 77146021/2500000, 308584087/10000000, 77146021/2500000, 80465021/2500000⟩⟩,
⟨19806485, 23243126, 84007599/5000000, 169615201/10000000, ⟨23275175791924, 23275175791924, 307784083/10000000, 153892043/5000000, 307784083/10000000, 321060083/10000000⟩⟩,
⟨23243126, 29547804, 84807599/5000000, 172015201/10000000, ⟨20643229140330, 20643229140330, 306584083/10000000, 153292043/5000000, 306584083/10000000, 319860083/10000000⟩⟩,
⟨29547804, 37562621, 86007599/5000000, 174415201/10000000, ⟨18308901738315, 18308901738315, 305384083/10000000, 152692043/5000000, 305384083/10000000, 318660083/10000000⟩⟩,
⟨37562621, 47751450, 87207599/5000000, 176815201/10000000, ⟨16238539130675, 16238539130675, 304184083/10000000, 152092043/5000000, 304184083/10000000, 317460083/10000000⟩⟩,
⟨47751450, 71236793, 88407599/5000000, 180815201/10000000, ⟨13294991320783, 13294991320783, 302184083/10000000, 151092043/5000000, 302184083/10000000, 315460083/10000000⟩⟩,
⟨71236793, 124712294, 90407599/5000000, 186415201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨124712294, 352838146, 93207599/5000000, 196815201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨352838146, 2050849634, 98407599/5000000, 214415201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2050849634, 59042301587, 107207599/5000000, 248015201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨59042301587, 68113309464802, 124007599/5000000, 318521939/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨196295843/5000000,[]⟩,⟨194038001/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2348 bins3 (restrictWindow PackedActualS8Row218.row (439/2) (220)) (220) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2227 bins0) (.leaf rules1 v1 2266 bins1)) (.split (.leaf rules2 v2 2307 bins2) (.leaf rules3 v3 2348 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job8 entry :=
  priceJob pe _ _ _ 220 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 30).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row218.row 218 220) 220 entry=true
    exact (windowNode PackedActualS8Row218.row (218) (219) (220) entry (.split (.leaf rules0 v0 2227 bins0) (.leaf rules1 v1 2266 bins1)) (.split (.leaf rules2 v2 2307 bins2) (.leaf rules3 v3 2348 bins3)) (by decide +kernel) (windowNode PackedActualS8Row218.row (218) (437/2) (219) entry (.leaf rules0 v0 2227 bins0) (.leaf rules1 v1 2266 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row218.row (219) (439/2) (220) entry (.leaf rules2 v2 2307 bins2) (.leaf rules3 v3 2348 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon218J8K6End11MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon218J55K10End11PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 84866920486737307306956957286729045405042966531561756566450394713939687092901962798346520643420014395197319/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 163428456364468365898089917600071161773887959109574023030810420254392421740619195790712695661475905392176157/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 8018207717369856518081377910036082689982668051306429544782728759245295481241004212684658890696297827427379/250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 157357308339277518558771167019729217107338138259336909062763035737994474105853756792526685865213492973633063/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 154406841033451682106142896875794289196415356175807129188306136206552981436311642458896828970223307972609419/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 303023390645766591225209268936321888230334428664886375826164068599376142464518281332100466807983431770717819/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 297341667842824742906251833151961509225605297505857236721137791943354210168679266770427861047022855968162351/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))))
private def physicalStep : AbelStep := (priorityStep (2609/3200) (2611/3200) 1550770572450000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (437/2) (875/4)) (875/4) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (875/4) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row 219 (877/4)) (877/4) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (877/4) (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (439/2) (879/4)) (879/4) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (879/4) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job55 (priorityStep (2609/3200) (2611/3200) 1550770572450000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2)) (by decide +kernel) leafCheck0 (S8FlexTree.windowNode row (437/2) (875/4) 219 physicalStep (.leaf base1 q1 s1) (.leaf base2 q2 s2) (by decide +kernel) leafCheck1 leafCheck2)) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6)) (by decide +kernel) (S8FlexTree.windowNode row 219 (877/4) (439/2) physicalStep (.leaf base3 q3 s3) (.leaf base4 q4 s4) (by decide +kernel) leafCheck3 leafCheck4) (S8FlexTree.windowNode row (439/2) (879/4) 220 physicalStep (.leaf base5 q5 s5) (.leaf base6 q6 s6) (by decide +kernel) leafCheck5 leafCheck6))))
end ClosedCusp.SimplifiedKeptCoupon218J55K10End11PureD3

namespace ClosedCusp.SimplifiedKeptCoupon218J55K12End13PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 91097866826897513932381084970891813919414651446156324095865129258877053276927601569635695428045410006024131/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 685374670745227091504350330619435316733571592879450455763838318843867606860042129484792901038146083273211/19531250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 168965418347305267446734601503209734763382937143682930666797156263063145702878134694327691946212561791046467/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 82905384622666628606898072055408608346705200386225077522204491672991483350005839443950756148961009534760471/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 13017201492067386320875781281281386592563669554436409518221562404067168319974667667340538655854442184696227/400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 319354133812260072913072870739334738045308483496056059491896995668082979239212369272843027845169143250964581/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5))))
private def physicalStep : AbelStep := (priorityStep (2611/3200) (2613/3200) 1549438718648000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (437/2) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 219 (877/4)) (877/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (877/4) (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (439/2) (879/4)) (879/4) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (879/4) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job55 (priorityStep (2611/3200) (2613/3200) 1549438718648000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5))) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (by decide +kernel) (S8FlexTree.windowNode row 219 (877/4) (439/2) physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3) (S8FlexTree.windowNode row (439/2) (879/4) 220 physicalStep (.leaf base4 q4 s4) (.leaf base5 q5 s5) (by decide +kernel) leafCheck4 leafCheck5))))
end ClosedCusp.SimplifiedKeptCoupon218J55K12End13PureD3

namespace ClosedCusp.SimplifiedKeptCoupon218J55K14End15PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 195572580996574853982054359034132917390836002789045334818034320139474100117518361145751132356689507498959593/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 383873520402564601957493564115070668041777416615341623611760389155406982659867720642064823867440802090685281/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 75347412666624745886651119165309316720570722983973178573799058067595329308677154098152663069112453279707183/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 369733277617129076102015589804238799432526831563212453902389398296290972653153289091068744064504803551487109/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 14514387872331835390838430446692397400076674624753013494843037182400193524223046395654569768982587259314809/400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 14244556012526854365257573781910686177722170524069666054680464509169634554229460388518649647421798964862579/400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 349493512538700855722449142463745184184880192900388342064230313900629006525796781411231269241691902969215937/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private def q7 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 171498101027820685909565204899431610847822895850313952132769535396971415012027140252319536661770986723743789/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base7 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s7 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3))) (.split (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7))))
private def physicalStep : AbelStep := (priorityStep (2613/3200) (523/640) 1547344949613000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (873/4)) (873/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (873/4) (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (437/2) (875/4)) (875/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (875/4) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row 219 (877/4)) (877/4) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (877/4) (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (439/2) (879/4)) (879/4) physicalStep = true := by decide +kernel
private theorem leafCheck7 : S8FlexTree.check base7 q7 s7 (H25.restrictWindow row (879/4) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job55 (priorityStep (2613/3200) (523/640) 1547344949613000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3))) (.split (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7))) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 218 (873/4) (437/2) physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row (437/2) (875/4) 219 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7)) (by decide +kernel) (S8FlexTree.windowNode row 219 (877/4) (439/2) physicalStep (.leaf base4 q4 s4) (.leaf base5 q5 s5) (by decide +kernel) leafCheck4 leafCheck5) (S8FlexTree.windowNode row (439/2) (879/4) 220 physicalStep (.leaf base6 q6 s6) (.leaf base7 q7 s7) (by decide +kernel) leafCheck6 leafCheck7))))
end ClosedCusp.SimplifiedKeptCoupon218J55K14End15PureD3

namespace ClosedCusp.SimplifiedKeptCoupon218J55K16End17PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 104965779578409841001053952240343673286548638880540430575025683066602582759096207329734001326065647341423897/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 404462894037796683783725069381878362468293361928578725348706581641892196892905455522117067232679393877120307/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 99243980044142723265930511360398241683877027420120419415803552564155091945380251361300165150084752227159417/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 389627536970816801709172079379853996480560292885165483814417611090061346198068695466555725753838116758909957/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 47801897372774469693996912930240120591891234203971905626833102559478659017600062440567498566519519864060343/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 187668164130476140921309776823365309932252363403940602787956194769411933216351456084272161870477022275418837/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 368388513466857458205880112419111715540418960419590636232588613834448314738090649013645942242651119440199743/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))))
private def physicalStep : AbelStep := (priorityStep (523/640) (2617/3200) 1545996563904000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (437/2) (875/4)) (875/4) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (875/4) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row 219 (877/4)) (877/4) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (877/4) (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (439/2) (879/4)) (879/4) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (879/4) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job55 (priorityStep (523/640) (2617/3200) 1545996563904000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2)) (by decide +kernel) leafCheck0 (S8FlexTree.windowNode row (437/2) (875/4) 219 physicalStep (.leaf base1 q1 s1) (.leaf base2 q2 s2) (by decide +kernel) leafCheck1 leafCheck2)) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6)) (by decide +kernel) (S8FlexTree.windowNode row 219 (877/4) (439/2) physicalStep (.leaf base3 q3 s3) (.leaf base4 q4 s4) (by decide +kernel) leafCheck3 leafCheck4) (S8FlexTree.windowNode row (439/2) (879/4) 220 physicalStep (.leaf base5 q5 s5) (.leaf base6 q6 s6) (by decide +kernel) leafCheck5 leafCheck6))))
end ClosedCusp.SimplifiedKeptCoupon218J55K16End17PureD3

namespace ClosedCusp.SimplifiedKeptCoupon218J55K18End19PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 56336194094080501962919992440039852652616969004564958383924936912312954702361395286417314668463296152255381/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 221191411893663246181213805110046243129091305450888171747458663048101022839777616257114285181191346305455727/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 434229197430404945180565181354676510223327283811917699839044875943757095703829399320882457766821563029518523/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 213112925911993075200754658493979814833658565400448331437230932816074057209640356444357475910933814336920397/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 209185008560138431075428989174012753484563152578731669523247879279732443650831920593170882231668796831467081/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 410658974522977602603528576857260380542987111534664693020535768341206918584999451063067972057498226943721701/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 10077251383658616792675973226448508978958944684308122034983973831495617435560878146034611375464897576315477/250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private def q7 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 395660640091594730768906917981975371705771764807452995504450491406184723232857924921238166459079193779530397/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base7 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s7 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3))) (.split (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7))))
private def physicalStep : AbelStep := (priorityStep (2617/3200) (2619/3200) 1544149826869000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (873/4)) (873/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (873/4) (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (437/2) (875/4)) (875/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (875/4) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row 219 (877/4)) (877/4) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (877/4) (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (439/2) (879/4)) (879/4) physicalStep = true := by decide +kernel
private theorem leafCheck7 : S8FlexTree.check base7 q7 s7 (H25.restrictWindow row (879/4) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job55 (priorityStep (2617/3200) (2619/3200) 1544149826869000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3))) (.split (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7))) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 218 (873/4) (437/2) physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row (437/2) (875/4) 219 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7)) (by decide +kernel) (S8FlexTree.windowNode row 219 (877/4) (439/2) physicalStep (.leaf base4 q4 s4) (.leaf base5 q5 s5) (by decide +kernel) leafCheck4 leafCheck5) (S8FlexTree.windowNode row (439/2) (879/4) 220 physicalStep (.leaf base6 q6 s6) (.leaf base7 q7 s7) (by decide +kernel) leafCheck6 leafCheck7))))
end ClosedCusp.SimplifiedKeptCoupon218J55K18End19PureD3

namespace ClosedCusp.SimplifiedKeptCoupon218J55K20End21PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 483779270196926605987184759440369434542628966929362497342364308699825099610670302296422588282885344351802161/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 93237228275102691877614234859270034017036806363162407753983997359501629500481505914828804534929937287036531/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 28601935836920268400444400053753883260372824967622082704076025129068684271120982807526435998906839034421669/625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 449232804708900265689225734557517664723141626139351102586588127497296987850579152613760768097726347991325247/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 440988754173157561779605537416469403762419300694218463816799605445036706784017998036686450642181457207627949/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 216447996749936260897757201825607329406832540845345788404666576408229952357312854394162823212159107815800457/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 106237936577095832767208734060341489415816399207917991289177879022931547417716641518669485560556213194369991/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))))
private def physicalStep : AbelStep := (priorityStep (2619/3200) (2621/3200) 1542259962485000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (437/2) (875/4)) (875/4) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (875/4) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row 219 (877/4)) (877/4) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (877/4) (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (439/2) (879/4)) (879/4) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (879/4) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job55 (priorityStep (2619/3200) (2621/3200) 1542259962485000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2)) (by decide +kernel) leafCheck0 (S8FlexTree.windowNode row (437/2) (875/4) 219 physicalStep (.leaf base1 q1 s1) (.leaf base2 q2 s2) (by decide +kernel) leafCheck1 leafCheck2)) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6)) (by decide +kernel) (S8FlexTree.windowNode row 219 (877/4) (439/2) physicalStep (.leaf base3 q3 s3) (.leaf base4 q4 s4) (by decide +kernel) leafCheck3 leafCheck4) (S8FlexTree.windowNode row (439/2) (879/4) 220 physicalStep (.leaf base5 q5 s5) (.leaf base6 q6 s6) (by decide +kernel) leafCheck5 leafCheck6))))
end ClosedCusp.SimplifiedKeptCoupon218J55K20End21PureD3

namespace ClosedCusp.SimplifiedKeptCoupon218J55K22End23PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 259649220669557549721913061644859606107237913808941878025554797109272032071749670964315611800183653944541069/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 31280934080529874444375923614650558450372274475348912597670270231184467039883227174082016947089961775403397/625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 241186156474266062115689081396000926879101048014401283914937378267860617803291145846059575554847533132859333/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 18942343245569309550527326356308136865234065749297598593941250425702374877099263716852790072516410628865971/400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 464905890638319029386266591721013409485068708814782056568082530334031271885525943819385929506762067498385109/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 114102824739364853130659323453876472612853826877259614483336605693670991580105006970770811949032633963246693/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5))))
private def physicalStep : AbelStep := (priorityStep (2621/3200) (2623/3200) 1541110590611000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (437/2) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 219 (877/4)) (877/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (877/4) (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (439/2) (879/4)) (879/4) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (879/4) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job55 (priorityStep (2621/3200) (2623/3200) 1541110590611000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5))) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (by decide +kernel) (S8FlexTree.windowNode row 219 (877/4) (439/2) physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3) (S8FlexTree.windowNode row (439/2) (879/4) 220 physicalStep (.leaf base4 q4 s4) (.leaf base5 q5 s5) (by decide +kernel) leafCheck4 leafCheck5))))
end ClosedCusp.SimplifiedKeptCoupon218J55K22End23PureD3

namespace ClosedCusp.SimplifiedKeptCoupon218J55K24End25PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 557425437157450910292727376041770315178816250114858930067649653463942384921855546680131666700614153844952823/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 547284826991380554640176296116317321282346873649315345880741832678289924724126815352278598736893167155330621/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 67166086683801275484042026883951591861596489780205343437230100121241263507408052095740831111142996369234401/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 263776840309849545740801484367811784038496420156637080372915421013331388661046717116841383889395334947271713/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 517956493515858930228634173322555259326189830366910027542439526494079168978629071109484715327690699195413937/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 254266948588156963121370994993531747249999047440359821467736120986985581691926541895376216061557567678790321/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 499282715468865409526751561486232980008652555162149071974114711545039158853457773312780074736105324510496057/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private def q7 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 490199830041093521144692242724144120618423548027109769062784776132163686245179983399681088847887697082705711/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base7 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s7 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3))) (.split (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7))))
private def physicalStep : AbelStep := (priorityStep (2623/3200) (105/128) 1538731678782000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (873/4)) (873/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (873/4) (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (437/2) (875/4)) (875/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (875/4) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row 219 (877/4)) (877/4) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (877/4) (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (439/2) (879/4)) (879/4) physicalStep = true := by decide +kernel
private theorem leafCheck7 : S8FlexTree.check base7 q7 s7 (H25.restrictWindow row (879/4) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job55 (priorityStep (2623/3200) (105/128) 1538731678782000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3))) (.split (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7))) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 218 (873/4) (437/2) physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row (437/2) (875/4) 219 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7)) (by decide +kernel) (S8FlexTree.windowNode row 219 (877/4) (439/2) physicalStep (.leaf base4 q4 s4) (.leaf base5 q5 s5) (by decide +kernel) leafCheck4 leafCheck5) (S8FlexTree.windowNode row (439/2) (879/4) 220 physicalStep (.leaf base6 q6 s6) (.leaf base7 q7 s7) (by decide +kernel) leafCheck6 leafCheck7))))
end ClosedCusp.SimplifiedKeptCoupon218J55K24End25PureD3

namespace ClosedCusp.SimplifiedKeptCoupon218J55K26End27PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 119670344932642276163573798498986575872277796846137428667151505537764581469385436456621090450387987058368199/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 288436604150122413956441849976036225472176735525304992810544084419689984743929477038263126396182396788359343/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 56642482698950021472871846951197786883422092759570138818948717361490234885448938506777654756824122348949071/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 278082843867397391912820530770403970069545327569218434839015548579867944491460644005701018269580180682804281/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 546092362966380075891643742615409436597952850010094850496848671187869970314600745233502175410860998041980023/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 16756296474842495217593384588310295195329815148508756098542534729031719349805256918487768931814122830963313/312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 526489755887297100046417447891845136635614692303576327759743630588562595398738180147947043044487940984767363/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))))
private def physicalStep : AbelStep := (priorityStep (105/128) (2627/3200) 1537075472065000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (437/2) (875/4)) (875/4) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (875/4) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row 219 (877/4)) (877/4) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (877/4) (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (439/2) (879/4)) (879/4) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (879/4) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job55 (priorityStep (105/128) (2627/3200) 1537075472065000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2)) (by decide +kernel) leafCheck0 (S8FlexTree.windowNode row (437/2) (875/4) 219 physicalStep (.leaf base1 q1 s1) (.leaf base2 q2 s2) (by decide +kernel) leafCheck1 leafCheck2)) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6)) (by decide +kernel) (S8FlexTree.windowNode row 219 (877/4) (439/2) physicalStep (.leaf base3 q3 s3) (.leaf base4 q4 s4) (by decide +kernel) leafCheck3 leafCheck4) (S8FlexTree.windowNode row (439/2) (879/4) 220 physicalStep (.leaf base5 q5 s5) (.leaf base6 q6 s6) (by decide +kernel) leafCheck5 leafCheck6))))
end ClosedCusp.SimplifiedKeptCoupon218J55K26End27PureD3

namespace ClosedCusp.SimplifiedKeptCoupon218J55K28End29PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 642282828414070460568936378323198020624612404902073051638823492745769930206761184934520927874667745108547901/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 619327987689049795883537801045643500626754596662378281808465592994181032245153939111450820278115720691808543/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 149298385137461443587333448151118099084866591615307828978220587903600915990623854687882629616443915692095841/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 9162886883809693900272617529755055690807823038138207184825934952226800866845822709403927753112143422871381/156250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 57585016657364598783238707773988636481936700999577530834574678922119492677171475479200502576192032171632283/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 113093251391388868414035425628367224029305093627828564137371274474167116251461761284930335306267886115334539/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5))))
private def physicalStep : AbelStep := (priorityStep (2627/3200) (2629/3200) 1535706927673000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (437/2) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 219 (877/4)) (877/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (877/4) (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (439/2) (879/4)) (879/4) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (879/4) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job55 (priorityStep (2627/3200) (2629/3200) 1535706927673000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5))) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (by decide +kernel) (S8FlexTree.windowNode row 219 (877/4) (439/2) physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3) (S8FlexTree.windowNode row (439/2) (879/4) 220 physicalStep (.leaf base4 q4 s4) (.leaf base5 q5 s5) (by decide +kernel) leafCheck4 leafCheck5))))
end ClosedCusp.SimplifiedKeptCoupon218J55K28End29PureD3

namespace ClosedCusp.SimplifiedKeptCoupon218J55K30End31PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 27577574504879960936819490044761078482107970648909024868088205396828827883544433582785243785095711652326629/400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 677062186299936399282334020520095932773527950848241498512286712904295458891432174626846923497753216877740701/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 166226802881497702441160259377524478030882796894465113349873491390079252810732588035269041485039197938004497/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 326485224610829973784058484653657652942510003819029404028687192852975182245832974485653000338974299453327347/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 641247981922466845977136773131420931848145972723199537024961584600297512823132808075902792534351906519459653/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 2459906103485575819808136406084695453661686896349215910169628382662973057805182380988788972806884008014943/39062500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 309215306430439326413704789699091312963875827980739673916754457685939227928656923570400700098569410503912533/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private def q7 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 75916027847971660425418307797874624981581074124680875257621993524324488693674562679938211034733257448109361/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base7 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s7 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3))) (.split (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7))))
private def physicalStep : AbelStep := (priorityStep (2629/3200) (2631/3200) 1533503319716000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (873/4)) (873/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (873/4) (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (437/2) (875/4)) (875/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (875/4) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row 219 (877/4)) (877/4) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (877/4) (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (439/2) (879/4)) (879/4) physicalStep = true := by decide +kernel
private theorem leafCheck7 : S8FlexTree.check base7 q7 s7 (H25.restrictWindow row (879/4) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job55 (priorityStep (2629/3200) (2631/3200) 1533503319716000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3))) (.split (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7))) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 218 (873/4) (437/2) physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row (437/2) (875/4) 219 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7)) (by decide +kernel) (S8FlexTree.windowNode row 219 (877/4) (439/2) physicalStep (.leaf base4 q4 s4) (.leaf base5 q5 s5) (by decide +kernel) leafCheck4 leafCheck5) (S8FlexTree.windowNode row (439/2) (879/4) 220 physicalStep (.leaf base6 q6 s6) (.leaf base7 q7 s7) (by decide +kernel) leafCheck6 leafCheck7))))
end ClosedCusp.SimplifiedKeptCoupon218J55K30End31PureD3

namespace ClosedCusp.SimplifiedKeptCoupon218J55K32End33PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 185014534759674472756295843863694328523275387493798592674127711596287625369464032445125077342585743126241229/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 713840822193292623100959068576363595075602966272845635795552269910803599651880761694750021731937233643655903/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 701082538738374935355432213952861915745269458314611600923641881415193708538219105424498068613758011989534641/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 344276140312099521273982484703057441642155243618771851682683932914818089874135760315483360889909709095298429/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 169061493103919910430321195786462003150546281231490712900385647345344003490471066432213902577312451667972201/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 41509975719804852670751941007907827540928412773998734103113455652995984711934752501802855145601796447608441/625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 130457853373833171709702187830979278589242568559911589629330788395288084044074899731026242271569496726728239/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))))
private def physicalStep : AbelStep := (priorityStep (2631/3200) (2633/3200) 1532058506151000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (437/2) (875/4)) (875/4) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (875/4) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row 219 (877/4)) (877/4) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (877/4) (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (439/2) (879/4)) (879/4) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (879/4) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job55 (priorityStep (2631/3200) (2633/3200) 1532058506151000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2)) (by decide +kernel) leafCheck0 (S8FlexTree.windowNode row (437/2) (875/4) 219 physicalStep (.leaf base1 q1 s1) (.leaf base2 q2 s2) (by decide +kernel) leafCheck1 leafCheck2)) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6)) (by decide +kernel) (S8FlexTree.windowNode row 219 (877/4) (439/2) physicalStep (.leaf base3 q3 s3) (.leaf base4 q4 s4) (by decide +kernel) leafCheck3 leafCheck4) (S8FlexTree.windowNode row (439/2) (879/4) 220 physicalStep (.leaf base5 q5 s5) (.leaf base6 q6 s6) (by decide +kernel) leafCheck5 leafCheck6))))
end ClosedCusp.SimplifiedKeptCoupon218J55K32End33PureD3

namespace ClosedCusp.SimplifiedKeptCoupon218J55K34End35PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 31775734247288819211061808302508845409325547886803546917605459456597902826031263608567625904803909242279287/400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 191593921150333817687998895160877721782685349574735889610523192429848359781779166094188054528162470265267279/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 150547923480988280334417088615463335308242871562612390280762760880909197051202688992830648450767392449585951/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 739346175767161513880287863390204306077328363287180641276267152535104788199200157485332367339672108078071433/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 726191042668957426463479165242665223684643898415063763441813517367457872828690401611110871484266753279187043/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 356634988951849430890447976141086937723976737593083292607512334306674170452551623098962924476326951394865477/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 700578816710445820242617639403274434824451626119227996317298471073153949750220045166952443930935448487213789/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))))
private def physicalStep : AbelStep := (priorityStep (2633/3200) (527/640) 1530221926450000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (437/2) (875/4)) (875/4) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (875/4) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row 219 (877/4)) (877/4) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (877/4) (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (439/2) (879/4)) (879/4) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (879/4) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job55 (priorityStep (2633/3200) (527/640) 1530221926450000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2)) (by decide +kernel) leafCheck0 (S8FlexTree.windowNode row (437/2) (875/4) 219 physicalStep (.leaf base1 q1 s1) (.leaf base2 q2 s2) (by decide +kernel) leafCheck1 leafCheck2)) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6)) (by decide +kernel) (S8FlexTree.windowNode row 219 (877/4) (439/2) physicalStep (.leaf base3 q3 s3) (.leaf base4 q4 s4) (by decide +kernel) leafCheck3 leafCheck4) (S8FlexTree.windowNode row (439/2) (879/4) 220 physicalStep (.leaf base5 q5 s5) (.leaf base6 q6 s6) (by decide +kernel) leafCheck5 leafCheck6))))
end ClosedCusp.SimplifiedKeptCoupon218J55K34End35PureD3

namespace ClosedCusp.SimplifiedKeptCoupon218J55K36End37PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨3700, 15, 95480767/10000000, 41080441/5000000, 82160879/10000000, 0, 524288/524287, 852717875876849006965601469816780269937466203007392687950750768360104692949743013935271477295098258624009981/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3700, 82160879/10000000, 41080441/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨3700, 15, 95480767/10000000, 41080441/5000000, 82160879/10000000, 0, 524288/524287, 6700908653175094411767592054223924787399499121482086687961057280911219917523355836222040191656573446006931/80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3700, 82160879/10000000, 41080441/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨3700, 15, 95480767/10000000, 41080441/5000000, 82160879/10000000, 0, 524288/524287, 822776831596118302166779123961711046700296415056106757038379241685214669889323802071920245898224472690767577/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3700, 82160879/10000000, 41080441/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 5051268041764620686285234542809176031029444034375981620351189082288722519080634577887442854644111076619257/62500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 793887091806569809140462163427560225573762812803646965045089810474842758062461748598634224931161283140389541/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 779824874326157549187805770501141337908986544466613760179188345911853483458675800609740333903023792898415277/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 766011742594219198495086420777945796898517215546769881313892327774671843293401045318717888796550245768369657/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private def q7 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 752443284524952554780109085604110452269793175871768761208751590328558973135698091129970542804013411762011287/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base7 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s7 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3))) (.split (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7))))
private def physicalStep : AbelStep := (priorityStep (527/640) (2637/3200) 1528218969522000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (873/4)) (873/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (873/4) (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (437/2) (875/4)) (875/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (875/4) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row 219 (877/4)) (877/4) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (877/4) (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (439/2) (879/4)) (879/4) physicalStep = true := by decide +kernel
private theorem leafCheck7 : S8FlexTree.check base7 q7 s7 (H25.restrictWindow row (879/4) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job55 (priorityStep (527/640) (2637/3200) 1528218969522000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3))) (.split (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7))) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 218 (873/4) (437/2) physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row (437/2) (875/4) 219 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7)) (by decide +kernel) (S8FlexTree.windowNode row 219 (877/4) (439/2) physicalStep (.leaf base4 q4 s4) (.leaf base5 q5 s5) (by decide +kernel) leafCheck4 leafCheck5) (S8FlexTree.windowNode row (439/2) (879/4) 220 physicalStep (.leaf base6 q6 s6) (.leaf base7 q7 s7) (by decide +kernel) leafCheck6 leafCheck7))))
end ClosedCusp.SimplifiedKeptCoupon218J55K36End37PureD3

namespace ClosedCusp.SimplifiedKeptCoupon218J55K38End39PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨3700, 15, 95480767/10000000, 41080441/5000000, 82160879/10000000, 0, 524288/524287, 228831148379196170144375370409032103511042925864774078533924584625058056048593806740562055997033914677255283/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3700, 82160879/10000000, 41080441/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨3700, 15, 95480767/10000000, 41080441/5000000, 82160879/10000000, 0, 524288/524287, 441664400511023059452422712007568702525895821573977963866961875646169510653957109749965086438825356651458121/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3700, 82160879/10000000, 41080441/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨3700, 15, 95480767/10000000, 41080441/5000000, 82160879/10000000, 0, 524288/524287, 213112860793228929677248704128256594552781130971492177536416825504026833489774758988332638356779619151976007/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3700, 82160879/10000000, 41080441/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨3700, 15, 95480767/10000000, 41080441/5000000, 82160879/10000000, 0, 524288/524287, 418709952950376100197725250266524193211461145811991272675801268393475147571629449072147140134075181121571769/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3700, 82160879/10000000, 41080441/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨3700, 15, 95480767/10000000, 41080441/5000000, 82160879/10000000, 0, 524288/524287, 411326712163577723258076423550392378547179255030892488845557426028114542694339497253989972435870464657999069/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3700, 82160879/10000000, 41080441/5000000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 404073662321923428759357890885040772213715377824029574146989578909020817456840981581112939070534839109957739/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row218.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5))))
private def physicalStep : AbelStep := (priorityStep (2637/3200) (2639/3200) 1527014704406000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 218 (437/2)) (437/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (437/2) 219) 219 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 219 (877/4)) (877/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (877/4) (439/2)) (439/2) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (439/2) (879/4)) (879/4) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (879/4) 220) 220 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row218.row PackedActualS8Row218.job55 (priorityStep (2637/3200) (2639/3200) 1527014704406000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 220 certificate rfl rfl (S8RowBasis.geometry 30).1 (S8RowBasis.geometry 30).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 218 220) 220 physicalStep=true
      exact (S8FlexTree.windowNode row 218 219 220 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5))) (by decide +kernel) (S8FlexTree.windowNode row 218 (437/2) 219 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 219 (439/2) 220 physicalStep (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (by decide +kernel) (S8FlexTree.windowNode row 219 (877/4) (439/2) physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3) (S8FlexTree.windowNode row (439/2) (879/4) 220 physicalStep (.leaf base4 q4 s4) (.leaf base5 q5 s5) (by decide +kernel) leafCheck4 leafCheck5))))
end ClosedCusp.SimplifiedKeptCoupon218J55K38End39PureD3
