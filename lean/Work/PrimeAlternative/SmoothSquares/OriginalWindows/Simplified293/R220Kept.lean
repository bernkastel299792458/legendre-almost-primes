import CofactorWindow
import FlexWindowJoin
import PrimeAlternative.SmoothSquares.OriginalWindows.Packs.R220Basis00
import S8.S8RawGeometry
import S9High.FlexTree

namespace ClosedCusp.SimplifiedKeptCoupon220J52K78End83PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨180980, 56, 134144733/10000000, 6053071/500000, 121061417/10000000, 0, 524288/524287, 87918888447431314884146992020550586310127271487468533669268740041457611273583305876931250898972954074577/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 180980, 121061417/10000000, 6053071/500000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨185853, 57, 134410537/10000000, 24265423/2000000, 15165889/1250000, 0, 524288/524287, 66695658838847588533627203187413047655001901186962716653109797568819356930315143018382269301345529799319/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 185853, 15165889/1250000, 24265423/2000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨190856, 57, 134676277/10000000, 60796373/5000000, 121592743/10000000, 0, 524288/524287, 7905566046623214247007574292826032480852837919068047161702276576803250629920749202233644919149483305771/250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 190856, 121592743/10000000, 60796373/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨195994, 58, 134942033/10000000, 24371679/2000000, 15232299/1250000, 0, 524288/524287, 299859873847713495760668907413142049296302364089249662062387896773635089076387042074679309804227900751093/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 195994, 15232299/1250000, 24371679/2000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2417/3200) (2423/3200) 1685148346331000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (441/2) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 221 (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (443/2) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job52 (priorityStep (2417/3200) (2423/3200) 1685148346331000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon220J52K78End83PureD2

namespace ClosedCusp.SimplifiedKeptCoupon220J52K84End89PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨162575, 54, 133071811/10000000, 119988949/10000000, 59994473/5000000, 0, 524288/524287, 108952789793314047818114969412946829707344843703416157501292434834418117422483220991556020150827355759713/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 162575, 59994473/5000000, 119988949/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨166911, 55, 4166723/312500, 60126081/5000000, 120252159/10000000, 0, 524288/524287, 206730931065547499802703728009264091358235044870736070655629411693829039574507689691654164182124084359167/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 166911, 120252159/10000000, 60126081/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨171363, 55, 1669981/125000, 24103079/2000000, 1883053/156250, 0, 524288/524287, 196129341618064634223331384836451538763133335010302040950065442411430029459946673361120529179345454269901/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 171363, 1883053/156250, 24103079/2000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨175933, 56, 133861783/10000000, 120778587/10000000, 15097323/1250000, 0, 524288/524287, 93035711795200555553149818319053431510566504626258299070645949866601152225241295908684987172742680145861/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 175933, 15097323/1250000, 120778587/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2423/3200) (2429/3200) 1682535787356000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (441/2) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 221 (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (443/2) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job52 (priorityStep (2423/3200) (2429/3200) 1682535787356000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon220J52K84End89PureD2

namespace ClosedCusp.SimplifiedKeptCoupon220J52K90End95PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨146041, 52, 65999411/5000000, 29729107/2500000, 4756657/400000, 0, 524288/524287, 270037772619109799519458395667206010642668759330085044457183823015355161181423970346266605821334577124207/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 146041, 4756657/400000, 29729107/2500000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨149900, 53, 132259747/10000000, 59588619/5000000, 23835447/2000000, 0, 524288/524287, 512629200799919599489501277535583861060384757357483618758593716238991809108077024603433283255167684505187/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 149900, 23835447/2000000, 59588619/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨153860, 53, 4141269/312500, 23887597/2000000, 59718991/5000000, 0, 524288/524287, 486577664605891166626053646524026572499439441505913419072735507433098390756471928460534492811097004451189/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 153860, 59718991/5000000, 23887597/2000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨157925, 54, 66390747/5000000, 119698757/10000000, 59849377/5000000, 0, 524288/524287, 230925026631218244904169064741064559527088554800958360133777693161081110769570027311811040889729509224441/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 157925, 59849377/5000000, 119698757/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2429/3200) (487/640) 1679881271239000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (441/2) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 221 (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (443/2) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job52 (priorityStep (2429/3200) (487/640) 1679881271239000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon220J52K90End95PureD2

namespace ClosedCusp.SimplifiedKeptCoupon220J52K96End101PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨131189, 50, 65462927/5000000, 23568789/2000000, 58921971/5000000, 0, 524288/524287, 669284364167462712001284878521836214616511889303246667733477513749740815935091120738137712205435727115191/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 131189, 58921971/5000000, 23568789/2000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨134622, 51, 13118429/1000000, 118102263/10000000, 5905113/500000, 0, 524288/524287, 127116293705195187518181798577197640889217280802814710645762311778644171312917724813311155826763044265511/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 134622, 5905113/500000, 118102263/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨138145, 51, 65721369/5000000, 118360593/10000000, 11836059/1000000, 0, 524288/524287, 60357573665438226578043580174387296935771000226057392093235534202428022901039805799879379114003649694613/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 138145, 11836059/1000000, 118360593/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨141761, 52, 131701241/10000000, 5930949/500000, 118618977/10000000, 0, 524288/524287, 286590852564317087076576772432030920457000409205598970117466990403010219893506552723716564410548536422757/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 141761, 118618977/10000000, 5930949/500000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (487/640) (2441/3200) 1677183840095000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (441/2) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 221 (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (443/2) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job52 (priorityStep (487/640) (2441/3200) 1677183840095000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon220J52K96End101PureD2

namespace ClosedCusp.SimplifiedKeptCoupon220J53K0End5PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨113708, 48, 64747563/5000000, 29103473/2500000, 116413889/10000000, 0, 524288/524287, 89087936756163397785282445395367468668335039267234391952111304263914400406134923578952451446363868046237/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 113708, 116413889/10000000, 29103473/2500000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨116646, 48, 32437587/2500000, 116668991/10000000, 29167247/2500000, 0, 524288/524287, 846567787716407938800650934356784744775101557980207825680404448473633840782399898272945957484381223189103/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 116646, 29167247/2500000, 116668991/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨119660, 49, 130005577/10000000, 58462049/5000000, 23384819/2000000, 0, 524288/524287, 50278764253502527954701746068413633704082689360030489286532614671085899369765860913871022765903512900673/625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 119660, 23384819/2000000, 58462049/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨122752, 49, 65130407/5000000, 23435843/2000000, 29294803/2500000, 0, 524288/524287, 382223531248254710904120174540737379218353295464739145015850464340152579025813084571638953257485585207517/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 122752, 29294803/2500000, 23435843/2000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (24500242166666666666666708767/32083029333333333333333388800) (2449/3200) 1671589226646000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (441/2) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 221 (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (443/2) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job53 (priorityStep (24500242166666666666666708767/32083029333333333333333388800) (2449/3200) 1671589226646000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon220J53K0End5PureD2

namespace ClosedCusp.SimplifiedKeptCoupon220J53K12End17PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨91756, 45, 1590613/125000, 114268883/10000000, 1428361/125000, 0, 524288/524287, 85508886492187747284642636783078832083031987534878305115739267885303208866729579443545876910183512524327/625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 91756, 1428361/125000, 114268883/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨94081, 45, 63749701/5000000, 22903823/2000000, 14314889/1250000, 0, 524288/524287, 650680083224913917366236085656998156197980261634300208942000402752950379157143319637841559539591851803861/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 94081, 14314889/1250000, 22903823/2000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨96465, 45, 127749773/10000000, 114769357/10000000, 57384677/5000000, 0, 524288/524287, 618918962803155727568209429986334133588827411842306321858918928239595288987488378934840128504859487574317/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 96465, 57384677/5000000, 114769357/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨98909, 46, 1280001/100000, 115019557/10000000, 57509777/5000000, 0, 524288/524287, 1177416344507736863892143894470980139948650673590873218187422653369362844447658490094374484695503395642431/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 98909, 57509777/5000000, 115019557/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (491/640) (2461/3200) 1669198694887000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (441/2) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 221 (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (443/2) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job53 (priorityStep (491/640) (2461/3200) 1669198694887000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon220J53K12End17PureD2

namespace ClosedCusp.SimplifiedKeptCoupon220J53K18End23PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨82425, 43, 63093117/5000000, 56598221/5000000, 113196439/10000000, 0, 524288/524287, 1695459421739936719771986041071036358614348313350392366359389179092208443987752198784205740916414809081673/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 82425, 113196439/10000000, 56598221/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨84493, 43, 1264341/100000, 113444241/10000000, 56722119/5000000, 0, 524288/524287, 1613486715900558619715384044093711767284667302006558450629749245767630535150032600464825985094410233283893/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 84493, 56722119/5000000, 113444241/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨86612, 44, 126681863/10000000, 56845969/5000000, 22738387/2000000, 0, 524288/524287, 1535477257082293819980749065860639463344381646379802026383687944229243291566773544800477610640338520329549/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 86612, 22738387/2000000, 56845969/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨88785, 44, 63464861/5000000, 113939731/10000000, 7121233/625000, 0, 524288/524287, 182654928592101309135103630116329205079965473874775363819749042946743218254177797966327777030067757569069/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 88785, 7121233/625000, 113939731/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2461/3200) (2467/3200) 1666179830474000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (441/2) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 221 (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (443/2) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job53 (priorityStep (2461/3200) (2467/3200) 1666179830474000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon220J53K18End23PureD2

namespace ClosedCusp.SimplifiedKeptCoupon220J53K24End29PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨74042, 41, 1000907/80000, 112123879/10000000, 28030969/2500000, 0, 524288/524287, 1050542364911586930401249218692117345646343879682895196676501028943235700493231041092753853730390319570647/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 74042, 28030969/2500000, 112123879/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨75881, 42, 125358783/10000000, 56184609/5000000, 22473843/2000000, 0, 524288/524287, 1000237847101768559336002821558859051897635172323442030118886028265925621050224629132389645441287434218959/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 75881, 22473843/2000000, 56184609/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨77766, 42, 12560423/1000000, 112614597/10000000, 56307297/5000000, 0, 524288/524287, 1904684254897193893436807441336599309840057536598738901916363063873118974000573332741752783577287425939819/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 77766, 56307297/5000000, 112614597/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨79697, 43, 5033983/400000, 56429937/5000000, 112859871/10000000, 0, 524288/524287, 1813479724530043867057334523152074728927524051440025035736756299045718836760144755552140893729095092133011/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 79697, 112859871/10000000, 56429937/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2467/3200) (2473/3200) 1663242157831000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (441/2) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 221 (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (443/2) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job53 (priorityStep (2467/3200) (2473/3200) 1663242157831000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon220J53K24End29PureD2

namespace ClosedCusp.SimplifiedKeptCoupon220J53K30End35PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨66512, 40, 124040567/10000000, 55525689/5000000, 888411/80000, 0, 524288/524287, 2603752696933174883815461876895573767245263522188426961774723935535732647470557614893823830066870989117123/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 66512, 888411/80000, 55525689/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨68148, 40, 7767727/625000, 27823593/2500000, 111294369/10000000, 0, 524288/524287, 2480282585323601919601227379471069709521172912492379809383085667802773941214709200345498510915410922732487/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 68148, 111294369/10000000, 27823593/2500000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨69823, 41, 124526519/10000000, 111537189/10000000, 55768593/5000000, 0, 524288/524287, 2362667433933114533366174659618446785946979640703402307694846256613804776040640625763411638398757526703203/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 69823, 55768593/5000000, 111537189/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨71540, 41, 124769521/10000000, 55890061/5000000, 111780119/10000000, 0, 524288/524287, 450125920038242753966069928140311660513746733692418873565366927046980072785373668103072362179623261546717/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 71540, 111780119/10000000, 55890061/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2473/3200) (2479/3200) 1660255377873000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (441/2) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 221 (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (443/2) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job53 (priorityStep (2473/3200) (2479/3200) 1660255377873000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon220J53K30End35PureD2

namespace ClosedCusp.SimplifiedKeptCoupon220J53K36End41PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨59748, 39, 30737773/2500000, 109978911/10000000, 27494727/2500000, 0, 524288/524287, 3226680014640506935779739257451310309670987565857615836532489521127999912734601541030792346006730334000277/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 59748, 27494727/2500000, 109978911/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨61202, 39, 15401037/1250000, 110219353/10000000, 2204387/200000, 0, 524288/524287, 123006777255722496108146706483764594294448772707223617716585924293799309479262219219470742992466944649639/400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 61202, 2204387/200000, 110219353/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨62692, 39, 30862227/2500000, 110459893/10000000, 11045989/1000000, 0, 524288/524287, 1465386556594754794455449206459208045436470800412517774537889312629948764433135114768626087701100412501679/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 62692, 11045989/1000000, 110459893/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨64217, 40, 3092233/250000, 55350117/5000000, 110700231/10000000, 0, 524288/524287, 1396578502847481825528244669382588164458286640339805358619732214393237243212064168811262350209557171863131/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 64217, 110700231/10000000, 55350117/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2479/3200) (497/640) 1657218588937000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (441/2) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 221 (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (443/2) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job53 (priorityStep (2479/3200) (497/640) 1657218588937000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon220J53K36End41PureD2

namespace ClosedCusp.SimplifiedKeptCoupon220J53K42End47PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨53671, 37, 121877633/10000000, 54453141/5000000, 108906279/10000000, 0, 524288/524287, 1999318892524558975019895733512798825468806738524043344257953994930207666759597715202698272229905569811407/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 53671, 108906279/10000000, 54453141/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨54964, 38, 122115877/10000000, 109144339/10000000, 6821521/625000, 0, 524288/524287, 3812737745179384165222068125687931081264587872283468815784790587532056641606410949890108872969000294711563/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 54964, 6821521/625000, 109144339/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨56288, 38, 122354091/10000000, 3418199/312500, 21876473/2000000, 0, 524288/524287, 3635480354802102795332667073353700237782414701882789412452513010599880760146188344811318735221017037705817/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 56288, 21876473/2000000, 3418199/312500, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨57644, 38, 122592323/10000000, 1712819/156250, 109620413/10000000, 0, 524288/524287, 3466463809860148653897120455980182749318571874538856892968300917596597240262259702054519233820181943065751/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 57644, 109620413/10000000, 1712819/156250, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (497/640) (2491/3200) 1654362658765000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (441/2) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 221 (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (443/2) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job53 (priorityStep (497/640) (2491/3200) 1654362658765000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon220J53K42End47PureD2

namespace ClosedCusp.SimplifiedKeptCoupon220J53K48End53PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨48213, 36, 120804329/10000000, 107833841/10000000, 53916919/5000000, 0, 524288/524287, 309705023109561638190959866148526226027061523210737121931170409638310173954367618910972524419364660632229/625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 48213, 53916919/5000000, 107833841/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨49362, 36, 121040043/10000000, 108069363/10000000, 1350867/125000, 0, 524288/524287, 945441832577670279860327065188349633293720447923120558075105496176477552987038572547248838793177803730309/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 49362, 1350867/125000, 108069363/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨50539, 36, 60637939/5000000, 108305007/10000000, 27076251/2500000, 0, 524288/524287, 4509635137115264902205839359718077156576138922765560443766155246325870070653609432934768600964904877442973/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 50539, 27076251/2500000, 108305007/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨51744, 37, 121511699/10000000, 108540639/10000000, 27135159/2500000, 0, 524288/524287, 4302075150294113452030627042140812946056520950198602026842038330247680288603988333534760212210719681902367/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 51744, 27135159/2500000, 108540639/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2491/3200) (2497/3200) 1651231377875000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (441/2) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 221 (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (443/2) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job53 (priorityStep (2491/3200) (2497/3200) 1651231377875000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon220J53K48End53PureD2

namespace ClosedCusp.SimplifiedKeptCoupon220J53K54End59PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨43310, 35, 119730979/10000000, 10676139/1000000, 106761387/10000000, 0, 524288/524287, 153519803885898111019993158591426875339806697858158120312095703997029887279288177895614329550151655844417/250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 43310, 106761387/10000000, 10676139/1000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨44332, 35, 11996441/1000000, 53497311/5000000, 106994619/10000000, 0, 524288/524287, 1465253314232620157476250955239084125595398555047893475141264900061631958053583153406280540065173046739719/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 44332, 106994619/10000000, 53497311/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨45377, 35, 15024699/1250000, 13403451/1250000, 21445521/2000000, 0, 524288/524287, 5593981285868205336374717923753445793909576657277000600839505990901507186550081586496648267724276128835203/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 45377, 21445521/2000000, 13403451/1250000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨46448, 35, 120431067/10000000, 13432611/1250000, 21492177/2000000, 0, 524288/524287, 2669557741542476828660053316663079770792585943721702515956995550852872369484612113123964900106250258302813/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 46448, 21492177/2000000, 13432611/1250000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2497/3200) (2503/3200) 1648047428697000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (441/2) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 221 (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (443/2) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job53 (priorityStep (2497/3200) (2503/3200) 1648047428697000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon220J53K54End59PureD2

namespace ClosedCusp.SimplifiedKeptCoupon220J53K60End65PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨38905, 33, 29664359/2500000, 52844391/5000000, 105688779/10000000, 0, 524288/524287, 7609928295165901981065861030292941058297262104896226845588149528679562526696189194266751220062729415395857/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 38905, 105688779/10000000, 52844391/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨39813, 34, 118888347/10000000, 105919489/10000000, 52959743/5000000, 0, 524288/524287, 3633378089930540522062730373575900478004893259918870622142533064350965626689075994490463587415591968207949/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 39813, 52959743/5000000, 105919489/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨40743, 34, 3722483/312500, 21230079/2000000, 13268799/1250000, 0, 524288/524287, 1734764879818030178910533126580283508111096932999195419617309838471541465803020736048720236571153073890761/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 40743, 13268799/1250000, 21230079/2000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨41693, 34, 119350149/10000000, 106380887/10000000, 26595221/2500000, 0, 524288/524287, 6626140442890369885023330801303908401121399163550306563729280509987992542016291266446978248878512313302291/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 41693, 26595221/2500000, 106380887/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2503/3200) (2509/3200) 1644809982195000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (441/2) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 221 (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (443/2) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job53 (priorityStep (2503/3200) (2509/3200) 1644809982195000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon220J53K60End65PureD2

namespace ClosedCusp.SimplifiedKeptCoupon220J53K66End71PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨34949, 32, 117584133/10000000, 104616453/10000000, 2092329/200000, 0, 524288/524287, 4715271840482575990243676723240712597233576484399567496507237335427171988381717241296511527470782244042231/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 34949, 2092329/200000, 104616453/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨35756, 32, 58906313/5000000, 20968947/2000000, 26211183/2500000, 0, 524288/524287, 1126207685060001095095616156257987435697875957447587965414289505549019093956094824702193729900216299816907/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 35756, 26211183/2500000, 20968947/2000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨36581, 33, 7377559/625000, 26268211/2500000, 105072841/10000000, 0, 524288/524287, 4303781560160146455619116765252945693941056669734197437780451526982913588005866524932030661080691665765877/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 36581, 105072841/10000000, 26268211/2500000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨37426, 33, 59134759/5000000, 105301211/10000000, 13162651/1250000, 0, 524288/524287, 8223410283595994713210335655390717818261782830481792486421166649208624580190686405586138738429208943589377/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 37426, 13162651/1250000, 105301211/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2509/3200) (503/640) 1641517841489000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (441/2) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 221 (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (443/2) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job53 (priorityStep (2509/3200) (503/640) 1641517841489000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon220J53K66End71PureD2

namespace ClosedCusp.SimplifiedKeptCoupon220J53K6End11PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨102144, 46, 8026381/625000, 11534139/1000000, 115341387/10000000, 0, 524288/524287, 276003809247372057706868053600413793558400425102692124329695455075188583637838221121139462855744437665813/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 102144, 115341387/10000000, 11534139/1000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨104758, 47, 32168729/2500000, 28898521/2500000, 115594081/10000000, 0, 524288/524287, 3280043821659805182404411786579966300281524014605202376363447193551826071207328180808900080182915232009/31250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 104758, 115594081/10000000, 28898521/2500000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨107438, 47, 128927651/10000000, 57923347/5000000, 115846691/10000000, 0, 524288/524287, 249473367808277907170249243315373521903322686833339335553063611297514473548814792051619379407183050539901/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 107438, 115846691/10000000, 57923347/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨110188, 47, 25836103/2000000, 58049717/5000000, 116099431/10000000, 0, 524288/524287, 37948859606461267279427651453088466331565343777951382414924602228544036354878359444525358180054253756511/400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 110188, 116099431/10000000, 58049717/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2449/3200) (491/640) 1670717820673000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (441/2) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 221 (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (443/2) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job53 (priorityStep (2449/3200) (491/640) 1670717820673000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon220J53K6End11PureD2

namespace ClosedCusp.SimplifiedKeptCoupon220J53K72End77PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨31394, 31, 116510387/10000000, 51771861/5000000, 103543719/10000000, 0, 524288/524287, 11686726953141873017805931201066626561224208695434169764620909183728611641715751088330599695801582125939883/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 31394, 103543719/10000000, 51771861/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨32111, 31, 14592053/1250000, 103769541/10000000, 51884769/5000000, 0, 524288/524287, 1117059634088309054194805906888384600864930470683634278292155842529319202014114530333975449855753822779737/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 32111, 51884769/5000000, 103769541/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨32845, 32, 14620331/1250000, 2079911/200000, 103995547/10000000, 0, 524288/524287, 10677260032793364745413677844702208620034918033541369182206585599879166891850408591608887565448829020390799/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 32845, 103995547/10000000, 2079911/200000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨33595, 32, 58594319/5000000, 104221327/10000000, 26055331/2500000, 0, 524288/524287, 10205711345118139585114417760644781134514715227024589786021396308356867894284214288395105252479835690033167/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 33595, 26055331/2500000, 104221327/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (503/640) (2521/3200) 1638170363456000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (441/2) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 221 (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (443/2) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job53 (priorityStep (503/640) (2521/3200) 1638170363456000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon220J53K72End77PureD2

namespace ClosedCusp.SimplifiedKeptCoupon220J53K78End83PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨28201, 30, 115436737/10000000, 102471129/10000000, 51235563/5000000, 0, 524288/524287, 362067107416530491566642134373557731117215840726711622866873850253511206610027503158542984704506551227129/250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 28201, 51235563/5000000, 102471129/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨28839, 30, 115660673/10000000, 102694841/10000000, 51347419/5000000, 0, 524288/524287, 13849823645571827167414127464565052990012564905312105734705373782835973374910879369617353352706181216190853/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 28839, 51347419/5000000, 102694841/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨29490, 30, 115884121/10000000, 102918067/10000000, 6432379/625000, 0, 524288/524287, 6622308789043387825648126704523721216925368554132539652092053207367949340864205406468235794537076802970967/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 29490, 6432379/625000, 102918067/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨30156, 31, 116107667/10000000, 103141393/10000000, 10314139/1000000, 0, 524288/524287, 12665857651252607637332379255929949669968494359100843751449932799252393886754454595301333679383015047201811/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 30156, 10314139/1000000, 103141393/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2521/3200) (2527/3200) 1634766575846000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (441/2) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 221 (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (443/2) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job53 (priorityStep (2521/3200) (2527/3200) 1634766575846000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon220J53K78End83PureD2

namespace ClosedCusp.SimplifiedKeptCoupon220J53K84End87PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨26666, 29, 57438243/5000000, 12738931/1250000, 20382289/2000000, 0, 524288/524287, 16198762706212181733124973437060197266392129271367436181280955751137517360505576891264424581824258086132881/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 26666, 20382289/2000000, 12738931/1250000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨27265, 30, 57549429/5000000, 102133593/10000000, 10213359/1000000, 0, 524288/524287, 1549485627607197723605166366033163360645518849145262335688512080949639974996841676956377131388198061448863/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 27265, 10213359/1000000, 102133593/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨27877, 30, 23064213/2000000, 51177787/5000000, 102355571/10000000, 0, 524288/524287, 14821537630405133439370576587420059048939566411351474442888381191793203802787652881432601996435053928752829/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 27877, 102355571/10000000, 51177787/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨28503, 30, 115543363/10000000, 6411103/625000, 20515529/2000000, 0, 524288/524287, 14177477597436926800956801008569998587171844707406959256777011909223008699632923765444503797431386978208191/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 28503, 20515529/2000000, 6411103/625000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2527/3200) (38050457833333333333333398713/48124544000000000000000083200) 1623816635198000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (441/2) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 221 (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (443/2) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job53 (priorityStep (2527/3200) (38050457833333333333333398713/48124544000000000000000083200) 1623816635198000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon220J53K84End87PureD2

namespace ClosedCusp.SimplifiedKeptCoupon220J54K0End5PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨24011, 28, 113826611/10000000, 4034507/400000, 6303917/625000, 0, 524288/524287, 3995888018305083559981227830649221684639069220390116992221994892707552699187279426570361871136571120878119/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 24011, 6303917/625000, 4034507/400000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨24544, 29, 114046399/10000000, 101082229/10000000, 50541113/5000000, 0, 524288/524287, 4780090064448435867961348954223346395503094829171418928236451989714529815518724297397554376641519039057631/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 24544, 50541113/5000000, 101082229/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨25089, 29, 28566563/2500000, 101301849/10000000, 50650923/5000000, 0, 524288/524287, 3659643861019791020255964667553704678436471595754635931552279501600434482150139545830971370305500921537933/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 25089, 50650923/5000000, 101301849/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨25647, 29, 57243227/5000000, 5076091/500000, 101521817/10000000, 0, 524288/524287, 875571446414082360640210734403654612784992756513806618302736180191849640773380554394683422237636886408631/500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 25647, 101521817/10000000, 5076091/500000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (38050457833333333333333398713/48124544000000000000000083200) (317/400) 1629127055308000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (441/2) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 221 (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (443/2) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job54 (priorityStep (38050457833333333333333398713/48124544000000000000000083200) (317/400) 1629127055308000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon220J54K0End5PureD2

namespace ClosedCusp.SimplifiedKeptCoupon220J54K12End17PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨18702, 26, 2233903/200000, 98363859/10000000, 6147741/625000, 0, 524288/524287, 15341423202018693067063197033924546617507911546269940899365201400233914514525044659117565273789759828360277/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 18702, 6147741/625000, 98363859/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨20572, 27, 112644911/10000000, 775913/78125, 99316861/10000000, 0, 524288/524287, 29392182845490820951232099326836870393599877897273245931514354704072400378763648130952163501219798915525951/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 20572, 99316861/10000000, 775913/78125, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨20572, 27, 112644911/10000000, 775913/78125, 99316861/10000000, 0, 524288/524287, 28155810613095173415916831169105289903616436404523324914994720007162107477271857563779329256946568371951977/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 20572, 99316861/10000000, 775913/78125, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨20572, 27, 112644911/10000000, 775913/78125, 99316861/10000000, 0, 524288/524287, 13485722980287189710296315774735617374926342230792898412241749286389084451401755239134383832289571391424053/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 20572, 99316861/10000000, 775913/78125, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (1271/1600) (637/800) 1617038787351000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (441/2) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 221 (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (443/2) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job54 (priorityStep (1271/1600) (637/800) 1617038787351000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon220J54K12End17PureD2

namespace ClosedCusp.SimplifiedKeptCoupon220J54K18End23PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨17002, 25, 110737871/10000000, 6088179/625000, 97410861/10000000, 0, 524288/524287, 38023475655273649197446144370582833970054367067372204533270548328931732880713224298467888651751051633822219/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 17002, 97410861/10000000, 6088179/625000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨18702, 26, 2233903/200000, 98363859/10000000, 6147741/625000, 0, 524288/524287, 7288358410707157916051481945201381395802056450304349388274482808411388467606853954629564363714468568599643/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 18702, 6147741/625000, 98363859/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨18702, 26, 2233903/200000, 98363859/10000000, 6147741/625000, 0, 524288/524287, 8731475655414981041330877657098474351501035009381429696062923849888158488937491615776734590092204969832739/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 18702, 6147741/625000, 98363859/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨18702, 26, 2233903/200000, 98363859/10000000, 6147741/625000, 0, 524288/524287, 4184133810384737433277964548983905783014614552229351420931792012171708703241219082803190522888586188077399/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 18702, 6147741/625000, 98363859/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (637/800) (1277/1600) 1613228392380000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (441/2) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 221 (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (443/2) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job54 (priorityStep (637/800) (1277/1600) 1613228392380000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon220J54K18End23PureD2

namespace ClosedCusp.SimplifiedKeptCoupon220J54K24End29PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨15456, 24, 27445609/2500000, 96457527/10000000, 24114381/2500000, 0, 524288/524287, 23560146308931523960299990716874153387493853937077497276279010346887834848817655997499484887581297797868301/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 15456, 24114381/2500000, 96457527/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨15456, 24, 27445609/2500000, 96457527/10000000, 24114381/2500000, 0, 524288/524287, 45182224643001622799974467814276869934371330791963058103174092924097629816803821035985477319844411354987461/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 15456, 24114381/2500000, 96457527/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨17002, 25, 110737871/10000000, 6088179/625000, 97410861/10000000, 0, 524288/524287, 866477396584233771694178031208319628867196520690411604011629194596182897374987497386802015546425377390283/200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 17002, 97410861/10000000, 6088179/625000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨17002, 25, 110737871/10000000, 6088179/625000, 97410861/10000000, 0, 524288/524287, 20770974778343556981758497154573126859652650593997895303619341005444919969275796039867920185076961334302441/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 17002, 97410861/10000000, 6088179/625000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (1277/1600) (4/5) 1609566241855000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (441/2) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 221 (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (443/2) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job54 (priorityStep (1277/1600) (4/5) 1609566241855000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon220J54K24End29PureD2

namespace ClosedCusp.SimplifiedKeptCoupon220J54K30End35PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨14051, 24, 54410817/5000000, 9550449/1000000, 95504487/10000000, 0, 524288/524287, 58393451364699040820047719884629505147150137486338953110384218387515149296890809205261684495989129538323439/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 14051, 95504487/10000000, 9550449/1000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨14051, 24, 54410817/5000000, 9550449/1000000, 95504487/10000000, 0, 524288/524287, 56019018512910717005539254996696597791081321051781878701683331603069117192799861386124954577484438214854253/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 14051, 95504487/10000000, 9550449/1000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨14051, 24, 54410817/5000000, 9550449/1000000, 95504487/10000000, 0, 524288/524287, 2149645456337555925103085718604540080195569280620263190187387673363582042663542360233042479347037328479619/400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 14051, 95504487/10000000, 9550449/1000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨15456, 24, 27445609/2500000, 96457527/10000000, 24114381/2500000, 0, 524288/524287, 51555879041415436250466600380367219936841164955658649300553829001062278804951594514519864394505801384633697/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 15456, 24114381/2500000, 96457527/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (4/5) (1283/1600) 1605917951698000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (441/2) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 221 (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (443/2) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job54 (priorityStep (4/5) (1283/1600) 1605917951698000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon220J54K30End35PureD2

namespace ClosedCusp.SimplifiedKeptCoupon220J54K36End41PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨12774, 23, 53934029/5000000, 94551673/10000000, 9455167/1000000, 0, 524288/524287, 72363624520210187677499956053166167737727351600050033105631414002431250034094004500328597316153427101451853/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 12774, 9455167/1000000, 94551673/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨12774, 23, 53934029/5000000, 94551673/10000000, 9455167/1000000, 0, 524288/524287, 1085234036983414600171551663044793765553577135470485453492829810314282964932086353128098222900134495116977/156250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 12774, 9455167/1000000, 94551673/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨12774, 23, 53934029/5000000, 94551673/10000000, 9455167/1000000, 0, 524288/524287, 66663244854528025645011719299603364769149649406180214960695074196945265183922950642928036165587622628882203/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 12774, 9455167/1000000, 94551673/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨14051, 24, 54410817/5000000, 9550449/1000000, 95504487/10000000, 0, 524288/524287, 63983724695106276993118352273854982990913687155962831099947138112286781762215470347301452433843185197067439/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 14051, 95504487/10000000, 9550449/1000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (1283/1600) (643/800) 1602407304105000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (441/2) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 221 (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (443/2) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job54 (priorityStep (1283/1600) (643/800) 1602407304105000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon220J54K36End41PureD2

namespace ClosedCusp.SimplifiedKeptCoupon220J54K42End47PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨11613, 22, 53462059/5000000, 46799403/5000000, 93598803/10000000, 0, 524288/524287, 89676051531827164504985721292377420367807031283383405339982108933252887125094899524679176793083658301414011/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 11613, 93598803/10000000, 46799403/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨11613, 22, 53462059/5000000, 46799403/5000000, 93598803/10000000, 0, 524288/524287, 86113504806231860558687747570221161427825161574808969478055139340671078900390696147654315936999989396367751/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 11613, 93598803/10000000, 46799403/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨11613, 22, 53462059/5000000, 46799403/5000000, 93598803/10000000, 0, 524288/524287, 16538497365444442054709068524899177683574354982691753990396519585632888262286734490156016557625218299671691/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 11613, 93598803/10000000, 46799403/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨11613, 22, 53462059/5000000, 46799403/5000000, 93598803/10000000, 0, 524288/524287, 79407375104020423460212610130564879837375382895957755387618903573456597416565714902377158294994182956206103/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 11613, 93598803/10000000, 46799403/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (643/800) (1289/1600) 1598195376611000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (441/2) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 221 (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (443/2) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job54 (priorityStep (643/800) (1289/1600) 1598195376611000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon220J54K42End47PureD2

namespace ClosedCusp.SimplifiedKeptCoupon220J54K48End53PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨9597, 21, 105020169/10000000, 4584603/500000, 91692057/10000000, 0, 524288/524287, 111130340300918759663713288652223716579078361432126449955608379416991857204102937759562733604254858538789303/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 9597, 91692057/10000000, 4584603/500000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨9597, 21, 105020169/10000000, 4584603/500000, 91692057/10000000, 0, 524288/524287, 102575975600830665904036810420283540689865596381395568073747958258875731420401704474683854601346551105849071/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 9597, 91692057/10000000, 4584603/500000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨10557, 21, 105972897/10000000, 46322723/5000000, 92645443/10000000, 0, 524288/524287, 98548986495511470079985369427274751902850173739935511335797935191982859729353721564890312127243549003453429/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 10557, 92645443/10000000, 46322723/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2)))
private def physicalStep : AbelStep := (priorityStep (1289/1600) (323/400) 1593703415174000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row 221 (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (443/2) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job54 (priorityStep (1289/1600) (323/400) 1593703415174000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2)) (by decide +kernel) leafCheck0 (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.leaf base1 q1 s1) (.leaf base2 q2 s2) (by decide +kernel) leafCheck1 leafCheck2)))
end ClosedCusp.SimplifiedKeptCoupon220J54K48End53PureD2

namespace ClosedCusp.SimplifiedKeptCoupon220J54K54End59PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨9597, 21, 105020169/10000000, 4584603/500000, 91692057/10000000, 0, 524288/524287, 13771739861912698297646472534216649273060902275408703997685165261818140561070302654513726990587103175749147/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 9597, 91692057/10000000, 4584603/500000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨9597, 21, 105020169/10000000, 4584603/500000, 91692057/10000000, 0, 524288/524287, 5295012948721191879131943497030776425743548570260606808770775043527030729078877257097726089454981481801587/400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 9597, 91692057/10000000, 4584603/500000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨9597, 21, 105020169/10000000, 4584603/500000, 91692057/10000000, 0, 524288/524287, 15905058570264280409555256574211505894515643839564688515111086772584468184110562047478563742324189946561407/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 9597, 91692057/10000000, 4584603/500000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨9597, 21, 105020169/10000000, 4584603/500000, 91692057/10000000, 0, 524288/524287, 24460959014374448264758528734939592517356713938567107995783015833522490103203708678648107419077616765860403/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 9597, 91692057/10000000, 4584603/500000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (323/400) (259/320) 1585254583844000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (441/2) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 221 (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (443/2) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job54 (priorityStep (323/400) (259/320) 1585254583844000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon220J54K54End59PureD2

namespace ClosedCusp.SimplifiedKeptCoupon220J54K60End65PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨8725, 20, 20813423/2000000, 90739479/10000000, 22684869/2500000, 0, 524288/524287, 6826608046394230819198738525893122607895098769275429358805512106309641515455417072219292163002750695428577/400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 8725, 22684869/2500000, 90739479/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨8725, 20, 20813423/2000000, 90739479/10000000, 22684869/2500000, 0, 524288/524287, 32825013680071067550081583810326434987718118357731313070410566563622670213603050022950808595918043401521593/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 8725, 22684869/2500000, 90739479/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨8725, 20, 20813423/2000000, 90739479/10000000, 22684869/2500000, 0, 524288/524287, 78917781405801622838413567860440250999541576776246100950182344240994805136526095218029356551752860960986697/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 8725, 22684869/2500000, 90739479/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨8725, 20, 20813423/2000000, 90739479/10000000, 22684869/2500000, 0, 524288/524287, 1517870800046631883177816602813733198300382226220334166298169103785108391484571851487277272709768188111077/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 8725, 22684869/2500000, 90739479/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (259/320) (649/800) 1580602675867000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (441/2) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 221 (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (443/2) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job54 (priorityStep (259/320) (649/800) 1580602675867000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon220J54K60End65PureD2

namespace ClosedCusp.SimplifiedKeptCoupon220J54K66End69PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨7932, 19, 103125251/10000000, 44893303/5000000, 89786603/10000000, 0, 524288/524287, 47993825683546025708107067580924118053934654569360644596804869358978692039047672612022594757369047370676899/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7932, 89786603/10000000, 44893303/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨7932, 19, 103125251/10000000, 44893303/5000000, 89786603/10000000, 0, 524288/524287, 11541744572625825244146167773571570756424567087165664876848404678189869594278854282190995264696483566293593/625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7932, 89786603/10000000, 44893303/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨7932, 19, 103125251/10000000, 44893303/5000000, 89786603/10000000, 0, 524288/524287, 177638673651850067925493457296479799312707614200251363921041698392183584540486113866553931214512694190682843/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7932, 89786603/10000000, 44893303/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨8725, 20, 20813423/2000000, 90739479/10000000, 22684869/2500000, 0, 524288/524287, 21359624579923748183190073936709194632381537519878050789551755457175157787825459159422221648943375297139727/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 8725, 22684869/2500000, 90739479/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (649/800) (13030177833333333333333355721/16041514666666666666666694400) 1568537407264000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (441/2) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 221 (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (443/2) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job54 (priorityStep (649/800) (13030177833333333333333355721/16041514666666666666666694400) 1568537407264000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon220J54K66End69PureD2

namespace ClosedCusp.SimplifiedKeptCoupon220J54K6End11PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨20572, 27, 112644911/10000000, 775913/78125, 99316861/10000000, 0, 524288/524287, 24759363714904651429873344413707482479896746158483466911896534926313963747617268570944583367376154029043971/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 20572, 99316861/10000000, 775913/78125, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨20572, 27, 112644911/10000000, 775913/78125, 99316861/10000000, 0, 524288/524287, 453960878187204310730427173633494538790736484755091630054590494314194155432829224227631142752953157725747/200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 20572, 99316861/10000000, 775913/78125, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨20572, 27, 112644911/10000000, 775913/78125, 99316861/10000000, 0, 524288/524287, 10866330556259403549513290367925182386536343993606340764028067795944175703681290974061585045444653635367267/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 20572, 99316861/10000000, 775913/78125, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2)))
private def physicalStep : AbelStep := (priorityStep (317/400) (1271/1600) 1624147240776000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row 221 (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (443/2) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job54 (priorityStep (317/400) (1271/1600) 1624147240776000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2)) (by decide +kernel) leafCheck0 (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.leaf base1 q1 s1) (.leaf base2 q2 s2) (by decide +kernel) leafCheck1 leafCheck2)))
end ClosedCusp.SimplifiedKeptCoupon220J54K6End11PureD2

namespace ClosedCusp.SimplifiedKeptCoupon220J55K0End5PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨7210, 19, 102151159/10000000, 22208061/2500000, 88832241/10000000, 0, 524288/524287, 23543944564665931154409723000760038974111006929139215340297652121241132553954775673606204635984276655351047/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7210, 88832241/10000000, 22208061/2500000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨7210, 19, 102151159/10000000, 22208061/2500000, 88832241/10000000, 0, 524288/524287, 113291349964344265477865387506095056748974174509345402922368757730882975121196467879810724426894062622982217/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7210, 88832241/10000000, 22208061/2500000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨7210, 19, 102151159/10000000, 22208061/2500000, 88832241/10000000, 0, 524288/524287, 109029563346881288230706061716299956614997376825677438260473746160596410872828410859542118317796272349411593/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7210, 88832241/10000000, 22208061/2500000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨7932, 19, 103125251/10000000, 44893303/5000000, 89786603/10000000, 0, 524288/524287, 104928096340566938840930265545162616875172706269147619676966971786250880311908951979378276539669859792579039/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7932, 89786603/10000000, 44893303/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (13030177833333333333333355721/16041514666666666666666694400) (521/640) 1572815905356000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (441/2) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 221 (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (443/2) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job55 (priorityStep (13030177833333333333333355721/16041514666666666666666694400) (521/640) 1572815905356000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon220J55K0End5PureD2

namespace ClosedCusp.SimplifiedKeptCoupon220J55K6End11PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 72941619496055794773606284695068183170205681110576267196423120655552927714290213778255633669407410927463093/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 70231936133630178293887555657064043248942589217712451124556262404958425977179951671382497370178026101683919/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 270491655499643904311817456015596494972872634123792085379403303526558262859494208195504816355266659588576573/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 130221626589728578590220463358989839551054267307505968591327798045296004233103474830937308208390737078754897/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (521/640) (2611/3200) 1569388690113000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (441/2) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 221 (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (443/2) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job55 (priorityStep (521/640) (2611/3200) 1569388690113000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon220J55K6End11PureD2

namespace ClosedCusp.SimplifiedKeptCoupon220J7K12End17MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨173/640, 871/3200, 996915355543/500000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨170608288307778656, 26916214756763, 79356293/2000000, 99195367/2500000, 154618749/5000000, 98749193/2500000⟩, ⟨279356695, 2390, 97239999/5000000, 194480001/10000000, 15558097/2000000, 130074707/10000000⟩, 0, 1/20, 140837124833308713838833512840289257040377660812209902994226164651/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2390, 3038, 15558097/2000000, 20047387/2500000, ⟨3319761276188747, 26916214756764, 357386691/10000000, 178693347/5000000, 154618749/5000000, 364948937/10000000⟩⟩,
⟨3038, 3863, 16037909/2000000, 16518399/2000000, ⟨3253627526270467, 26916214756764, 89296367/2500000, 357185471/10000000, 154618749/5000000, 2918281/80000⟩⟩,
⟨3863, 4910, 10323999/1250000, 42495147/5000000, ⟨2885954246909440, 26916214756764, 355986319/10000000, 177993161/5000000, 154618749/5000000, 181903333/5000000⟩⟩,
⟨4910, 6002, 84990291/10000000, 43499241/5000000, ⟨2610250527193081, 26916214756764, 22186389/625000, 354982227/10000000, 154618749/5000000, 72596877/2000000⟩⟩,
⟨6002, 7326, 86998479/10000000, 88991851/10000000, ⟨2362635528944110, 26916214756764, 17699277/500000, 353985543/10000000, 154618749/5000000, 181082741/5000000⟩⟩,
⟨7326, 9313, 11123981/1250000, 91391667/10000000, ⟨2095489003923488, 26916214756764, 11024551/312500, 70557127/2000000, 154618749/5000000, 90294009/2500000⟩⟩,
⟨9313, 11839, 5711979/625000, 46895773/5000000, ⟨1858543273255719, 26916214756764, 87896423/2500000, 70317139/2000000, 154618749/5000000, 360182653/10000000⟩⟩,
⟨11839, 15051, 93791543/10000000, 96191999/10000000, ⟨1648342702776429, 26916214756764, 175192733/5000000, 350385469/10000000, 154618749/5000000, 359185109/10000000⟩⟩,
⟨15051, 19133, 24047999/2500000, 985917/100000, ⟨1461970643171689, 26916214756764, 69837123/2000000, 174592809/5000000, 154618749/5000000, 179091971/5000000⟩⟩,
⟨19133, 24323, 98591697/10000000, 50495889/5000000, ⟨1296646576694927, 26916214756764, 43498197/1250000, 347985579/10000000, 154618749/5000000, 89294667/2500000⟩⟩,
⟨24323, 30921, 4039671/400000, 10339191/1000000, ⟨1150014780965581, 26916214756764, 34678551/1000000, 346785513/10000000, 154618749/5000000, 356169409/10000000⟩⟩,
⟨30921, 39308, 103391907/10000000, 21158367/2000000, ⟨1019975438819362, 26916214756764, 86396387/2500000, 345585551/10000000, 154618749/5000000, 177578131/5000000⟩⟩,
⟨39308, 49971, 13223979/1250000, 108191983/10000000, ⟨904630377904679, 26916214756764, 172192737/5000000, 344385477/10000000, 154618749/5000000, 44267379/1250000⟩⟩,
⟨49971, 59874, 5409599/500000, 54999989/5000000, ⟨826439471276839, 26916214756764, 85870369/2500000, 343481479/10000000, 154618749/5000000, 2826961/80000⟩⟩,
⟨59874, 74548, 4399999/400000, 56095993/5000000, ⟨740648571296682, 26916214756764, 5349773/156250, 13695419/400000, 154618749/5000000, 88108713/2500000⟩⟩,
⟨74548, 89997, 112191983/10000000, 57037659/5000000, ⟨674087340904802, 26916214756764, 341443807/10000000, 34144381/1000000, 154618749/5000000, 175814301/5000000⟩⟩,
⟨89997, 111212, 22815063/2000000, 116191937/10000000, ⟨606393255347339, 26916214756764, 340385497/10000000, 680771/20000, 154618749/5000000, 350719517/10000000⟩⟩,
⟨111212, 141379, 58095967/5000000, 118591997/10000000, ⟨537820974084132, 26916214756764, 339185467/10000000, 33918547/1000000, 154618749/5000000, 174842443/5000000⟩⟩,
⟨141379, 179728, 59295997/5000000, 7562/625, ⟨477004325127281, 26916214756764, 67597093/2000000, 84496367/2500000, 154618749/5000000, 348646219/10000000⟩⟩,
⟨179728, 228479, 120991997/10000000, 123391997/10000000, ⟨423064946655920, 26916214756764, 336785467/10000000, 33678547/1000000, 154618749/5000000, 347603481/10000000⟩⟩,
⟨228479, 290453, 61695997/5000000, 31447993/2500000, ⟨375225421758607, 26916214756764, 335585479/10000000, 167792741/5000000, 154618749/5000000, 43319583/1250000⟩⟩,
⟨290453, 369239, 125791969/10000000, 32047999/2500000, ⟨332794702623695, 26916214756764, 83596367/2500000, 334385471/10000000, 154618749/5000000, 13820229/400000⟩⟩,
⟨369239, 469395, 128191993/10000000, 130592001/10000000, ⟨295162349107323, 26916214756764, 66637093/2000000, 83296367/2500000, 154618749/5000000, 172225339/5000000⟩⟩,
⟨469395, 596718, 65295999/5000000, 132992001/10000000, ⟨261785518457337, 26916214756764, 66397093/2000000, 82996367/2500000, 154618749/5000000, 343391503/10000000⟩⟩,
⟨596718, 758577, 66495999/5000000, 135391997/10000000, ⟨232182964689709, 26916214756764, 330785467/10000000, 33078547/1000000, 154618749/5000000, 171164093/5000000⟩⟩,
⟨758577, 964340, 67695997/5000000, 68895997/5000000, ⟨205927855594299, 26916214756764, 329585469/10000000, 5149773/156250, 154618749/5000000, 34126071/1000000⟩⟩,
⟨964340, 1225917, 137791991/10000000, 70095999/5000000, ⟨182641579339530, 26916214756764, 164192733/5000000, 328385469/10000000, 154618749/5000000, 340189057/10000000⟩⟩,
⟨1225917, 1558446, 28038399/2000000, 142591999/10000000, ⟨161988546432080, 26916214756764, 163592733/5000000, 327185469/10000000, 154618749/5000000, 339113219/10000000⟩⟩,
⟨1558446, 1981173, 35647999/2500000, 72495999/5000000, ⟨143670957904023, 26916214756764, 162992733/5000000, 325985469/10000000, 154618749/5000000, 338033179/10000000⟩⟩,
⟨1981173, 2518565, 28998399/2000000, 9212/625, ⟨127424695899395, 26916214756764, 64957093/2000000, 81196367/2500000, 154618749/5000000, 336948921/10000000⟩⟩,
⟨2518565, 3201724, 147391997/10000000, 149792001/10000000, ⟨113015560163287, 26916214756764, 64717093/2000000, 80896367/2500000, 154618749/5000000, 20991277/625000⟩⟩,
⟨3201724, 4070189, 74895999/5000000, 152192001/10000000, ⟨100235808923844, 26916214756764, 64477093/2000000, 80596367/2500000, 154618749/5000000, 334767697/10000000⟩⟩,
⟨4070189, 5174224, 76095999/5000000, 154592001/10000000, ⟨88901190070512, 26916214756764, 64237093/2000000, 80296367/2500000, 154618749/5000000, 3336707/100000⟩⟩,
⟨5174224, 6577728, 77295999/5000000, 156992001/10000000, ⟨78848281504325, 26916214756764, 63997093/2000000, 79996367/2500000, 154618749/5000000, 332569427/10000000⟩⟩,
⟨6577728, 8361931, 78495999/5000000, 159392001/10000000, ⟨69932152814189, 26916214756764, 63757093/2000000, 79696367/2500000, 154618749/5000000, 331463861/10000000⟩⟩,
⟨8361931, 10630098, 79695999/5000000, 161792001/10000000, ⟨62024254577456, 26916214756764, 63517093/2000000, 79396367/2500000, 154618749/5000000, 82588497/2500000⟩⟩,
⟨10630098, 13513503, 80895999/5000000, 164192001/10000000, ⟨55010579059341, 26916214756764, 63277093/2000000, 79096367/2500000, 154618749/5000000, 20577487/625000⟩⟩,
⟨13513503, 17179029, 82095999/5000000, 166592001/10000000, ⟨48790007096778, 26916214756764, 63037093/2000000, 78796367/2500000, 154618749/5000000, 328121257/10000000⟩⟩,
⟨17179029, 21838827, 83295999/5000000, 168992001/10000000, ⟨43272853430391, 26916214756764, 62797093/2000000, 78496367/2500000, 154618749/5000000, 10218699/312500⟩⟩,
⟨21838827, 25628100, 84495999/5000000, 170592001/10000000, ⟨39945879053278, 26916214756764, 62637093/2000000, 78296367/2500000, 154618749/5000000, 326247349/10000000⟩⟩,
⟨25628100, 32579701, 85295999/5000000, 172992001/10000000, ⟨35428816141210, 26916214756764, 62397093/2000000, 77996367/2500000, 154618749/5000000, 20319823/625000⟩⟩,
⟨32579701, 41416917, 86495999/5000000, 175392001/10000000, ⟨31422541165504, 26916214756764, 62157093/2000000, 77696367/2500000, 154618749/5000000, 32398259/1000000⟩⟩,
⟨41416917, 52651221, 87695999/5000000, 177792001/10000000, ⟨27869293812900, 26916214756764, 61917093/2000000, 77396367/2500000, 154618749/5000000, 807109/25000⟩⟩,
⟨52651221, 66932820, 88895999/5000000, 180192001/10000000, ⟨24717846232082, 24717846232082, 61677093/2000000, 77096367/2500000, 61677093/2000000, 64332293/2000000⟩⟩,
⟨66932820, 85088291, 90095999/5000000, 182592001/10000000, ⟨21922762917361, 21922762917361, 61437093/2000000, 76796367/2500000, 61437093/2000000, 64092293/2000000⟩⟩,
⟨85088291, 117177448, 91295999/5000000, 185792001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨117177448, 189367475, 92895999/5000000, 190592001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨189367475, 456545991, 95295999/5000000, 199392001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨456545991, 2261287096, 99695999/5000000, 215392001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2261287096, 47272756783, 107695999/5000000, 245792001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨47272756783, 26916214756763, 122895999/5000000, 309237501/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨99195367/2500000,[]⟩,⟨194480001/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2390 bins0 (restrictWindow PackedActualS8Row220.row (220) (441/2)) (441/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨186603462161017216, 28875980762653, 397677621/10000000, 49709703/1250000, 309940311/10000000, 49483593/1250000⟩, ⟨291981207, 2432, 97460999/5000000, 194922001/10000000, 77964691/10000000, 6518839/500000⟩, 0, 1/20, 23545504657882044545774472263183948775347132807563561083187940227/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2432, 3092, 77964691/10000000, 10045717/1250000, ⟨3599155149784727, 28875980762654, 179097377/5000000, 358194757/10000000, 309940311/10000000, 365749691/10000000⟩⟩,
⟨3092, 3931, 80365733/10000000, 82766493/10000000, ⟨3527753547125850, 28875980762654, 572791/16000, 178997189/5000000, 309940311/10000000, 73117309/2000000⟩⟩,
⟨3931, 4998, 8276649/1000000, 85167933/10000000, ⟨3128611470455952, 28875980762654, 71358731/2000000, 178396829/5000000, 309940311/10000000, 364606683/10000000⟩⟩,
⟨4998, 6002, 8516793/1000000, 43499241/5000000, ⟨2854971410317144, 28875980762654, 355878381/10000000, 22242399/625000, 309940311/10000000, 363857161/10000000⟩⟩,
⟨6002, 7456, 86998479/10000000, 17833549/2000000, ⟨2561514445821661, 28875980762654, 354793749/10000000, 44349219/1250000, 309940311/10000000, 36296603/1000000⟩⟩,
⟨7456, 9479, 44583871/5000000, 91568343/10000000, ⟨2271791642328659, 28875980762654, 7071869/200000, 353593453/10000000, 309940311/10000000, 361976163/10000000⟩⟩,
⟨9479, 12050, 4578417/500000, 93968201/10000000, ⟨2014912706651455, 28875980762654, 352393521/10000000, 88098381/2500000, 309940311/10000000, 360982699/10000000⟩⟩,
⟨12050, 15319, 46984099/5000000, 96368493/10000000, ⟨1787041141636280, 28875980762654, 2809547/80000, 175596689/5000000, 309940311/10000000, 17999257/500000⟩⟩,
⟨15319, 19474, 9636849/1000000, 98768357/10000000, ⟨1584974123596276, 28875980762654, 349993443/10000000, 174996723/5000000, 309940311/10000000, 358983831/10000000⟩⟩,
⟨19474, 24757, 49384177/5000000, 101168637/10000000, ⟨1405726237153670, 28875980762654, 348793303/10000000, 174396653/5000000, 309940311/10000000, 357978407/10000000⟩⟩,
⟨24757, 31472, 50584317/5000000, 103568537/10000000, ⟨1246773571777086, 28875980762654, 347593353/10000000, 86898339/2500000, 309940311/10000000, 35696919/1000000⟩⟩,
⟨31472, 40009, 51784267/5000000, 105968599/10000000, ⟨1105785550985292, 28875980762654, 173196661/5000000, 13855733/400000, 309940311/10000000, 355955937/10000000⟩⟩,
⟨40009, 50862, 26492149/2500000, 21673743/2000000, ⟨980738088993833, 28875980762654, 21574579/625000, 345193267/10000000, 309940311/10000000, 177469341/5000000⟩⟩,
⟨50862, 59874, 13546089/1250000, 54999989/5000000, ⟨903921304975354, 28875980762654, 344377633/10000000, 86094409/2500000, 309940311/10000000, 354245017/10000000⟩⟩,
⟨59874, 75877, 4399999/400000, 11236869/1000000, ⟨802961427709351, 28875980762654, 85798319/2500000, 343193279/10000000, 309940311/10000000, 35323447/1000000⟩⟩,
⟨75877, 89997, 112368687/10000000, 57037659/5000000, ⟨737285584770824, 28875980762654, 342339963/10000000, 171169983/5000000, 309940311/10000000, 176251981/5000000⟩⟩,
⟨89997, 113196, 22815063/2000000, 116368763/10000000, ⟨657406840737284, 28875980762654, 8529831/250000, 341193243/10000000, 309940311/10000000, 43939883/1250000⟩⟩,
⟨113196, 143900, 2909219/250000, 5938437/500000, ⟨583068208199198, 28875980762654, 339993251/10000000, 169996627/5000000, 309940311/10000000, 350484469/10000000⟩⟩,
⟨143900, 182933, 118768737/10000000, 60584377/5000000, ⟨517134760348566, 28875980762654, 67758649/2000000, 10587289/312500, 309940311/10000000, 21840363/625000⟩⟩,
⟨182933, 232554, 121168751/10000000, 123568779/10000000, ⟨458656816338107, 28875980762654, 21099577/625000, 67518647/2000000, 309940311/10000000, 87100769/2500000⟩⟩,
⟨232554, 295634, 15446097/1250000, 15746097/1250000, ⟨406792155383702, 28875980762654, 336393233/10000000, 84098309/2500000, 309940311/10000000, 173678139/5000000⟩⟩,
⟨295634, 375825, 125968773/10000000, 12836879/1000000, ⟨360792022332680, 28875980762654, 167596613/5000000, 335193229/10000000, 309940311/10000000, 346305381/10000000⟩⟩,
⟨375825, 477767, 128368787/10000000, 65384393/5000000, ⟨319993888979993, 28875980762654, 333993229/10000000, 20874577/625000, 309940311/10000000, 172625193/5000000⟩⟩,
⟨477767, 607361, 130768783/10000000, 33292197/2500000, ⟨283809094714992, 28875980762654, 83198307/2500000, 332793231/10000000, 309940311/10000000, 344191267/10000000⟩⟩,
⟨607361, 772108, 26633757/2000000, 135568799/10000000, ⟨251715948519731, 28875980762654, 165796611/5000000, 13263729/400000, 309940311/10000000, 343128009/10000000⟩⟩,
⟨772108, 981541, 33892199/2500000, 17246099/1250000, ⟨223252091655263, 28875980762654, 165196613/5000000, 330393229/10000000, 309940311/10000000, 342060611/10000000⟩⟩,
⟨981541, 1247784, 137968789/10000000, 140368799/10000000, ⟨198006776159407, 28875980762654, 164596611/5000000, 13167729/400000, 309940311/10000000, 340989043/10000000⟩⟩,
⟨1247784, 1586244, 35092199/2500000, 142768797/10000000, ⟨175616275746937, 28875980762654, 327993223/10000000, 163996613/5000000, 309940311/10000000, 169956651/5000000⟩⟩,
⟨1586244, 2016512, 71384397/5000000, 181461/12500, ⟨155757638382496, 28875980762654, 163396611/5000000, 13071729/400000, 309940311/10000000, 169416683/5000000⟩⟩,
⟨2016512, 2563489, 145168797/10000000, 147568799/10000000, ⟨138144637145563, 28875980762654, 162796611/5000000, 13023729/400000, 309940311/10000000, 13509969/400000⟩⟩,
⟨2563489, 3258833, 36892199/2500000, 149968799/10000000, ⟨122523305913423, 28875980762654, 162196611/5000000, 12975729/400000, 309940311/10000000, 336660861/10000000⟩⟩,
⟨3258833, 4142789, 37492199/2500000, 152368799/10000000, ⟨108668419821870, 28875980762654, 161596611/5000000, 12927729/400000, 309940311/10000000, 167784131/5000000⟩⟩,
⟨4142789, 5266518, 38092199/2500000, 154768801/10000000, ⟨96380233180823, 28875980762654, 321993221/10000000, 40249153/1250000, 309940311/10000000, 33447141/1000000⟩⟩,
⟨5266518, 6695056, 77384399/5000000, 157168801/10000000, ⟨85481601904055, 28875980762654, 320793221/10000000, 40099153/1250000, 309940311/10000000, 83342573/2500000⟩⟩,
⟨6695056, 8511085, 78584399/5000000, 159568801/10000000, ⟨75815376357618, 28875980762654, 319593221/10000000, 39949153/1250000, 309940311/10000000, 83066223/2500000⟩⟩,
⟨8511085, 10819709, 79784399/5000000, 161968801/10000000, ⟨67242208494369, 28875980762654, 318393221/10000000, 39799153/1250000, 309940311/10000000, 66231039/2000000⟩⟩,
⟨10819709, 13754546, 80984399/5000000, 164368801/10000000, ⟨59638488648267, 28875980762654, 317193221/10000000, 39649153/1250000, 309940311/10000000, 165020593/5000000⟩⟩,
⟨13754546, 17485455, 82184399/5000000, 166768801/10000000, ⟨52894594269349, 28875980762654, 315993221/10000000, 39499153/1250000, 309940311/10000000, 328922849/10000000⟩⟩,
⟨17485455, 22228370, 83384399/5000000, 169168801/10000000, ⟨46913296450678, 28875980762654, 314793221/10000000, 39349153/1250000, 309940311/10000000, 40975021/1250000⟩⟩,
⟨22228370, 26085234, 84584399/5000000, 170768801/10000000, ⟨43306430683213, 28875980762654, 313993221/10000000, 39249153/1250000, 309940311/10000000, 327049293/10000000⟩⟩,
⟨26085234, 33160832, 85384399/5000000, 173168801/10000000, ⟨38409358158490, 28875980762654, 312793221/10000000, 39099153/1250000, 309940311/10000000, 162959669/5000000⟩⟩,
⟨33160832, 42155680, 86584399/5000000, 175568801/10000000, ⟨34066044511524, 28875980762654, 311593221/10000000, 38949153/1250000, 309940311/10000000, 324784997/10000000⟩⟩,
⟨42155680, 53590372, 87784399/5000000, 177968801/10000000, ⟨30213871182852, 28875980762654, 310393221/10000000, 38799153/1250000, 309940311/10000000, 161823127/5000000⟩⟩,
⟨53590372, 68126716, 88984399/5000000, 180368801/10000000, ⟨26797299602251, 26797299602251, 309193221/10000000, 38649153/1250000, 309193221/10000000, 322469221/10000000⟩⟩,
⟨68126716, 86606029, 90184399/5000000, 182768801/10000000, ⟨23767072779845, 23767072779845, 307993221/10000000, 38499153/1250000, 307993221/10000000, 321269221/10000000⟩⟩,
⟨86606029, 119267568, 91384399/5000000, 185968801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨119267568, 208798451, 92984399/5000000, 191568801/10000000, ⟨15306860452069, 15306860452069, 303593221/10000000, 37949153/1250000, 303593221/10000000, 316869221/10000000⟩⟩,
⟨208798451, 503392126, 95784399/5000000, 200368801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨503392126, 2493317524, 100184399/5000000, 216368801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2493317524, 52123409322, 108184399/5000000, 246768801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨52123409322, 28875980762653, 123384399/5000000, 154970157/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨49709703/1250000,[]⟩,⟨194922001/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2432 bins1 (restrictWindow PackedActualS8Row220.row (441/2) (221)) (221) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨204098244205235264, 30978437070005, 398573777/10000000, 19928689/500000, 310643123/10000000, 198370357/5000000⟩, ⟨305176238, 2476, 97681999/5000000, 195364001/10000000, 15628799/2000000, 32672077/2500000⟩, 0, 1/20, 98409916818898759140406461961436252466368320610883086826732427417/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2476, 3148, 15628799/2000000, 20136307/2500000, ⟨3901418333935867, 30978437070006, 89750291/2500000, 359001167/10000000, 310643123/10000000, 183274549/5000000⟩⟩,
⟨3148, 4002, 3221809/400000, 82945497/10000000, ⟨3824113629544508, 30978437070006, 35880103/1000000, 358801033/10000000, 310643123/10000000, 36638613/1000000⟩⟩,
⟨4002, 5087, 41472747/5000000, 85344437/10000000, ⟨3391864244081762, 30978437070006, 357601559/10000000, 178800781/5000000, 310643123/10000000, 91351791/2500000⟩⟩,
⟨5087, 6467, 42672217/5000000, 43872339/5000000, ⟨3008277531928194, 30978437070006, 356401439/10000000, 178200721/5000000, 310643123/10000000, 2847061/78125⟩⟩,
⟨6467, 8221, 3509787/400000, 90144473/10000000, ⟨2668130125612876, 30978437070006, 355201541/10000000, 44400193/1250000, 310643123/10000000, 363436761/10000000⟩⟩,
⟨8221, 10452, 9014447/1000000, 5784093/625000, ⟨2366299053573517, 30978437070006, 177000517/5000000, 354001037/10000000, 310643123/10000000, 181222663/5000000⟩⟩,
⟨10452, 13287, 18509097/2000000, 18989083/2000000, ⟨2098726581130762, 30978437070006, 35280107/1000000, 352801073/10000000, 310643123/10000000, 361450441/10000000⟩⟩,
⟨13287, 16891, 23736353/2500000, 24336341/2500000, ⟨1861408314983430, 30978437070006, 43950137/1250000, 351601099/10000000, 310643123/10000000, 180225819/5000000⟩⟩,
⟨16891, 21473, 97345361/10000000, 49872759/5000000, ⟨1650908366655793, 30978437070006, 350401019/10000000, 175200511/5000000, 310643123/10000000, 14377953/400000⟩⟩,
⟨21473, 27297, 19949103/2000000, 51072661/5000000, ⟨1464238664784453, 30978437070006, 349201117/10000000, 2182507/62500, 310643123/10000000, 358442223/10000000⟩⟩,
⟨27297, 34702, 102145319/10000000, 13068191/1250000, ⟨1298649874321194, 30978437070006, 174000507/5000000, 348001017/10000000, 310643123/10000000, 178715751/5000000⟩⟩,
⟨34702, 44115, 4181821/400000, 106945553/10000000, ⟨1151797651758651, 30978437070006, 346801001/10000000, 86700251/2500000, 310643123/10000000, 2784507/78125⟩⟩,
⟨44115, 56081, 2138911/200000, 4373821/400000, ⟨1021554299555285, 30978437070006, 69120203/2000000, 172800509/5000000, 310643123/10000000, 355398337/10000000⟩⟩,
⟨56081, 71293, 54672761/5000000, 873012/78125, ⟨906036900016269, 30978437070006, 34440101/1000000, 344401013/10000000, 310643123/10000000, 354375773/10000000⟩⟩,
⟨71293, 89997, 111745533/10000000, 57037659/5000000, ⟨806408903601744, 30978437070006, 343236119/10000000, 171618061/5000000, 310643123/10000000, 44172413/1250000⟩⟩,
⟨89997, 106357, 22815063/2000000, 3617049/312500, ⟨741799081393943, 30978437070006, 171200497/5000000, 342400997/10000000, 310643123/10000000, 70532519/2000000⟩⟩,
⟨106357, 135206, 23149113/2000000, 2362911/200000, ⟨657917363457826, 30978437070006, 341201003/10000000, 170600503/5000000, 310643123/10000000, 10988417/312500⟩⟩,
⟨135206, 171881, 118145547/10000000, 60272789/5000000, ⟨583519528013061, 30978437070006, 340000989/10000000, 10625031/312500, 310643123/10000000, 70118407/2000000⟩⟩,
⟨171881, 218504, 4821823/400000, 122945597/10000000, ⟨517534891547834, 30978437070006, 338800979/10000000, 169400491/5000000, 310643123/10000000, 174775339/5000000⟩⟩,
⟨218504, 277773, 61472797/5000000, 125345597/10000000, ⟨459012292140072, 30978437070006, 16880049/500000, 337600983/10000000, 310643123/10000000, 174252633/5000000⟩⟩,
⟨277773, 353118, 62672797/5000000, 127745577/10000000, ⟨407107780485282, 30978437070006, 336400989/10000000, 10512531/312500, 310643123/10000000, 347455783/10000000⟩⟩,
⟨353118, 448902, 63872787/5000000, 81341/6250, ⟨361071791178931, 30978437070006, 167600489/5000000, 335200981/10000000, 310643123/10000000, 34640219/1000000⟩⟩,
⟨448902, 570666, 130145597/10000000, 26509119/2000000, ⟨320242030988058, 30978437070006, 16700049/500000, 334000983/10000000, 310643123/10000000, 172672251/5000000⟩⟩,
⟨570666, 725459, 16568199/1250000, 84341/6250, ⟨284029136912451, 30978437070006, 166400489/5000000, 332800981/10000000, 310643123/10000000, 344282691/10000000⟩⟩,
⟨725459, 922239, 134945597/10000000, 68672799/5000000, ⟨251911264908534, 30978437070006, 331600979/10000000, 165800491/5000000, 310643123/10000000, 343216747/10000000⟩⟩,
⟨922239, 1172395, 27469119/2000000, 69872797/5000000, ⟨223425301031068, 30978437070006, 330400981/10000000, 41300123/1250000, 310643123/10000000, 10692083/312500⟩⟩,
⟨1172395, 1490407, 139745591/10000000, 142145599/10000000, ⟨198160408897141, 30978437070006, 164600489/5000000, 329200981/10000000, 310643123/10000000, 341072397/10000000⟩⟩,
⟨1490407, 1894679, 35536399/2500000, 144545601/10000000, ⟨175752499348825, 30978437070006, 328000977/10000000, 16400049/500000, 310643123/10000000, 169996981/5000000⟩⟩,
⟨1894679, 2408609, 72272799/5000000, 146945601/10000000, ⟨155878485705512, 30978437070006, 326800977/10000000, 16340049/500000, 310643123/10000000, 42363917/1250000⟩⟩,
⟨2408609, 3061942, 73472799/5000000, 149345601/10000000, ⟨138251817883612, 30978437070006, 162800489/5000000, 325600981/10000000, 310643123/10000000, 42228063/1250000⟩⟩,
⟨3061942, 3892491, 74672799/5000000, 94841/6250, ⟨122618365306255, 30978437070006, 162200489/5000000, 324400981/10000000, 310643123/10000000, 6734669/200000⟩⟩,
⟨3892491, 4948326, 151745597/10000000, 96341/6250, ⟨108752732748568, 30978437070006, 161600489/5000000, 323200981/10000000, 310643123/10000000, 335638159/10000000⟩⟩,
⟨4948326, 6290555, 154145597/10000000, 97841/6250, ⟨96455022933310, 30978437070006, 161000489/5000000, 322000981/10000000, 310643123/10000000, 41817327/1250000⟩⟩,
⟨6290555, 7996863, 156545597/10000000, 99341/6250, ⟨85547929452503, 30978437070006, 160400489/5000000, 320800981/10000000, 310643123/10000000, 41679351/1250000⟩⟩,
⟨7996863, 10166006, 158945597/10000000, 161345601/10000000, ⟨75874204315590, 30978437070006, 319600977/10000000, 15980049/500000, 310643123/10000000, 83081679/2500000⟩⟩,
⟨10166006, 12923526, 80672799/5000000, 163745601/10000000, ⟨67294383702015, 30978437070006, 318400977/10000000, 15920049/500000, 310643123/10000000, 331214329/10000000⟩⟩,
⟨12923526, 16429022, 81872799/5000000, 166145601/10000000, ⟨59684763176487, 30978437070006, 317200977/10000000, 15860049/500000, 310643123/10000000, 330097629/10000000⟩⟩,
⟨16429022, 20885381, 83072799/5000000, 168545601/10000000, ⟨52935635281663, 30978437070006, 316000977/10000000, 15800049/500000, 310643123/10000000, 328976601/10000000⟩⟩,
⟨20885381, 26550522, 84272799/5000000, 170945601/10000000, ⟨46949697513790, 30978437070006, 314800977/10000000, 15740049/500000, 310643123/10000000, 32785123/1000000⟩⟩,
⟨26550522, 33752329, 85472799/5000000, 173345601/10000000, ⟨41640645934653, 30978437070006, 313600977/10000000, 15680049/500000, 310643123/10000000, 326721499/10000000⟩⟩,
⟨33752329, 42907620, 86672799/5000000, 175745601/10000000, ⟨36931939689313, 30978437070006, 312400977/10000000, 15620049/500000, 310643123/10000000, 162793697/5000000⟩⟩,
⟨42907620, 54546275, 87872799/5000000, 178145601/10000000, ⟨32755692218371, 30978437070006, 311200977/10000000, 15560049/500000, 310643123/10000000, 324448897/10000000⟩⟩,
⟨54546275, 69341906, 89072799/5000000, 180545601/10000000, ⟨29051692794280, 29051692794280, 310000977/10000000, 15500049/500000, 310000977/10000000, 323276977/10000000⟩⟩,
⟨69341906, 88150840, 90272799/5000000, 182945601/10000000, ⟨25766539926626, 25766539926626, 308800977/10000000, 15440049/500000, 308800977/10000000, 322076977/10000000⟩⟩,
⟨88150840, 121394969, 91472799/5000000, 186145601/10000000, ⟨21956796980936, 21956796980936, 307200977/10000000, 15360049/500000, 307200977/10000000, 320476977/10000000⟩⟩,
⟨121394969, 212522835, 93072799/5000000, 191745601/10000000, ⟨16594590129791, 16594590129791, 304400977/10000000, 15220049/500000, 304400977/10000000, 317676977/10000000⟩⟩,
⟨212522835, 512371240, 95872799/5000000, 200545601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨512371240, 2537791369, 100272799/5000000, 216545601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2537791369, 53053145851, 108272799/5000000, 246945601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨53053145851, 30978437070005, 123472799/5000000, 155321563/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨19928689/500000,[]⟩,⟨195364001/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2476 bins2 (restrictWindow PackedActualS8Row220.row (221) (443/2)) (443/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨223233228393776800, 33233972940632, 399469933/10000000, 24966871/625000, 19459121/625000, 99403171/2500000⟩, ⟨318967571, 2520, 97902999/5000000, 195806001/10000000, 3916007/500000, 4093559/312500⟩, 0, 1/20, 164524173408372567854873715962994242880555396061410131935277265593/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2520, 2957, 3916007/500000, 79919307/10000000, ⟨4402849003723862, 33233972940633, 360210281/10000000, 90052571/2500000, 19459121/625000, 73535229/2000000⟩⟩,
⟨2957, 3760, 9989913/1250000, 5145109/625000, ⟨4315140884595506, 33233972940633, 180004531/5000000, 72001813/2000000, 19459121/625000, 45939061/1250000⟩⟩,
⟨3760, 4780, 82321741/10000000, 2118049/250000, ⟨3827145325323978, 33233972940633, 179404477/5000000, 358808957/10000000, 19459121/625000, 183267081/5000000⟩⟩,
⟨4780, 6002, 84721957/10000000, 43499241/5000000, ⟨3415394749466589, 33233972940633, 357670693/10000000, 44708837/1250000, 19459121/625000, 182801349/5000000⟩⟩,
⟨6002, 7131, 86998479/10000000, 88722069/10000000, ⟨3133384449498179, 33233972940633, 3568089/100000, 356808903/10000000, 19459121/625000, 91223791/2500000⟩⟩,
⟨7131, 9065, 44361033/5000000, 91121763/10000000, ⟨2779105269968328, 33233972940633, 355609053/10000000, 11112783/312500, 19459121/625000, 90976691/2500000⟩⟩,
⟨9065, 11524, 569511/62500, 5845117/625000, ⟨2464831736367775, 33233972940633, 177204499/5000000, 354409001/10000000, 19459121/625000, 362914311/10000000⟩⟩,
⟨11524, 14650, 93521869/10000000, 47960979/5000000, ⟨2186100329169297, 33233972940633, 70641791/2000000, 176604479/5000000, 19459121/625000, 14476719/400000⟩⟩,
⟨14650, 18624, 19184391/2000000, 19664413/2000000, ⟨1938886650599555, 33233972940633, 176004451/5000000, 70401781/2000000, 19459121/625000, 360917723/10000000⟩⟩,
⟨18624, 23676, 49161031/5000000, 100722173/10000000, ⟨1719628904334294, 33233972940633, 21925553/625000, 350808851/10000000, 19459121/625000, 22494597/625000⟩⟩,
⟨23676, 30098, 10072217/1000000, 51561071/5000000, ⟨1525176422853571, 33233972940633, 349608863/10000000, 174804433/5000000, 19459121/625000, 179452753/5000000⟩⟩,
⟨30098, 38263, 103122139/10000000, 26380597/2500000, ⟨1352693468705271, 33233972940633, 17420437/500000, 348408743/10000000, 19459121/625000, 1789467/50000⟩⟩,
⟨38263, 48641, 21104477/2000000, 53961111/5000000, ⟨1199741424916770, 33233972940633, 347208823/10000000, 173604413/5000000, 19459121/625000, 35687751/1000000⟩⟩,
⟨48641, 59868, 107922219/10000000, 859367/78125, ⟨1081412852913630, 33233972940633, 173085223/5000000, 346170449/10000000, 19459121/625000, 355995181/10000000⟩⟩,
⟨59868, 72565, 109998973/10000000, 111922381/10000000, ⟨982257383846464, 33233972940633, 345208743/10000000, 172604373/5000000, 19459121/625000, 22198459/625000⟩⟩,
⟨72565, 89997, 55961189/5000000, 57037659/5000000, ⟨882012795639158, 33233972940633, 13765291/400000, 172066139/5000000, 19459121/625000, 35425463/1000000⟩⟩,
⟨89997, 108254, 22815063/2000000, 115922357/10000000, ⟨804205290315151, 33233972940633, 68641751/2000000, 171604379/5000000, 19459121/625000, 176731083/5000000⟩⟩,
⟨108254, 137618, 57961177/5000000, 29580593/2500000, ⟨713265603304240, 33233972940633, 85502187/2500000, 342008751/10000000, 19459121/625000, 176214449/5000000⟩⟩,
⟨137618, 174947, 118322369/10000000, 24144477/2000000, ⟨632609416525411, 33233972940633, 170404371/5000000, 68161749/2000000, 19459121/625000, 351391603/10000000⟩⟩,
⟨174947, 222401, 60361191/5000000, 984979/80000, ⟨561074503919280, 33233972940633, 339608747/10000000, 271687/8000, 19459121/625000, 14014011/400000⟩⟩,
⟨222401, 282727, 30780593/2500000, 31380593/2500000, ⟨497628516458109, 33233972940633, 84602187/2500000, 338408751/10000000, 19459121/625000, 349304889/10000000⟩⟩,
⟨282727, 359417, 125522369/10000000, 127922387/10000000, ⟨441356568678288, 33233972940633, 337208741/10000000, 42151093/1250000, 19459121/625000, 174127713/5000000⟩⟩,
⟨359417, 456909, 7995149/625000, 130322397/10000000, ⟨391447970386265, 33233972940633, 10500273/312500, 336008739/10000000, 19459121/625000, 173600941/5000000⟩⟩,
⟨456909, 580845, 65161197/5000000, 66361197/5000000, ⟨347183258051421, 33233972940633, 334808737/10000000, 16740437/500000, 19459121/625000, 346144247/10000000⟩⟩,
⟨580845, 738399, 132722391/10000000, 67561199/5000000, ⟨307923866951394, 33233972940633, 66721747/2000000, 166804369/5000000, 19459121/625000, 172541249/5000000⟩⟩,
⟨738399, 938689, 27024479/2000000, 34380599/2500000, ⟨273103985295382, 33233972940633, 10387773/312500, 332408739/10000000, 19459121/625000, 172008313/5000000⟩⟩,
⟨938689, 1193308, 137522393/10000000, 174903/12500, ⟨242221464667886, 33233972940633, 165604367/5000000, 331208737/10000000, 19459121/625000, 342946613/10000000⟩⟩,
⟨1193308, 1516992, 139922397/10000000, 142322401/10000000, ⟨214831151723578, 33233972940633, 330008733/10000000, 10312773/312500, 19459121/625000, 341872447/10000000⟩⟩,
⟨1516992, 1928474, 71161199/5000000, 144722397/10000000, ⟨190538177985720, 33233972940633, 65761747/2000000, 164404369/5000000, 19459121/625000, 340794117/10000000⟩⟩,
⟨1928474, 2451571, 72361197/5000000, 73561199/5000000, ⟨168992201752760, 33233972940633, 65521747/2000000, 163804369/5000000, 19459121/625000, 169855801/5000000⟩⟩,
⟨2451571, 3116558, 29424479/2000000, 149522399/10000000, ⟨149882626576464, 33233972940633, 65281747/2000000, 163204369/5000000, 19459121/625000, 33862489/1000000⟩⟩,
⟨3116558, 3961922, 37380599/2500000, 189903/12500, ⟨132933959744736, 33233972940633, 162604367/5000000, 325208737/10000000, 19459121/625000, 67506793/2000000⟩⟩,
⟨3961922, 5036590, 151922397/10000000, 192903/12500, ⟨117901845352068, 33233972940633, 162004367/5000000, 324008737/10000000, 19459121/625000, 67287763/2000000⟩⟩,
⟨5036590, 6402761, 154322397/10000000, 195903/12500, ⟨104569554193390, 33233972940633, 161404367/5000000, 322808737/10000000, 19459121/625000, 10479357/312500⟩⟩,
⟨6402761, 8139505, 156722397/10000000, 159122401/10000000, ⟨92744871715448, 33233972940633, 160804367/5000000, 321608737/10000000, 19459121/625000, 2611217/78125⟩⟩,
⟨8139505, 10347339, 79561199/5000000, 161522401/10000000, ⟨82257321390943, 33233972940633, 160204367/5000000, 320408737/10000000, 19459121/625000, 333127857/10000000⟩⟩,
⟨10347339, 13154046, 80761199/5000000, 163922401/10000000, ⟨72955699166753, 33233972940633, 159604367/5000000, 319208737/10000000, 19459121/625000, 83003913/2500000⟩⟩,
⟨13154046, 16722070, 81961199/5000000, 166322401/10000000, ⟨64705900180559, 33233972940633, 159004367/5000000, 318008737/10000000, 19459121/625000, 41362393/1250000⟩⟩,
⟨16722070, 21257918, 83161199/5000000, 168722401/10000000, ⟨57388984273249, 33233972940633, 316808733/10000000, 9900273/312500, 19459121/625000, 164889159/5000000⟩⟩,
⟨21257918, 27024110, 84361199/5000000, 171122401/10000000, ⟨50899463178119, 33233972940633, 315608733/10000000, 9862773/312500, 19459121/625000, 8216329/250000⟩⟩,
⟨27024110, 34354377, 85561199/5000000, 173522401/10000000, ⟨45143774028932, 33233972940633, 314408733/10000000, 9825273/312500, 19459121/625000, 327523653/10000000⟩⟩,
⟨34354377, 43672972, 86761199/5000000, 175922401/10000000, ⟨40038936038577, 33233972940633, 313208733/10000000, 9787773/312500, 19459121/625000, 326389781/10000000⟩⟩,
⟨43672972, 55519229, 87961199/5000000, 178322401/10000000, ⟨35511350492154, 33233972940633, 312008733/10000000, 9750273/312500, 19459121/625000, 32525153/1000000⟩⟩,
⟨55519229, 70578773, 89161199/5000000, 180722401/10000000, ⟨31495742418362, 31495742418362, 310808733/10000000, 9712773/312500, 310808733/10000000, 324084733/10000000⟩⟩,
⟨70578773, 89723205, 90361199/5000000, 183122401/10000000, ⟨27934217652645, 27934217652645, 309608733/10000000, 9675273/312500, 309608733/10000000, 322884733/10000000⟩⟩,
⟨89723205, 123560318, 91561199/5000000, 186322401/10000000, ⟨23803969948140, 23803969948140, 308008733/10000000, 9625273/312500, 308008733/10000000, 321284733/10000000⟩⟩,
⟨123560318, 216313650, 93161199/5000000, 191922401/10000000, ⟨17990653504270, 17990653504270, 305208733/10000000, 9537773/312500, 305208733/10000000, 318484733/10000000⟩⟩,
⟨216313650, 521510517, 95961199/5000000, 200722401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨521510517, 2583058502, 100361199/5000000, 216722401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2583058502, 53999466293, 108361199/5000000, 247122401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨53999466293, 33233972940632, 123561199/5000000, 311345939/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨24966871/625000,[]⟩,⟨195806001/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2520 bins3 (restrictWindow PackedActualS8Row220.row (443/2) (222)) (222) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1)) (.split (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job7 entry :=
  priceJob pe _ _ _ 222 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 31).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row220.row 220 222) 222 entry=true
    exact (windowNode PackedActualS8Row220.row (220) (221) (222) entry (.split (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1)) (.split (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3)) (by decide +kernel) (windowNode PackedActualS8Row220.row (220) (441/2) (221) entry (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row220.row (221) (443/2) (222) entry (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon220J7K12End17MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon220J7K18End23MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨871/3200, 877/3200, 993168853239/500000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨153257607877801984, 33355707063777, 79141793/2000000, 49463621/1250000, 155691249/5000000, 98730823/2500000⟩, ⟨279356695, 2390, 97239999/5000000, 194480001/10000000, 15558097/2000000, 130074707/10000000⟩, 0, 1/20, 349062594580755553446953338575460141886770753670770739852067445551/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2390, 3038, 15558097/2000000, 20047387/2500000, ⟨3295780043945963, 33355707063778, 357314191/10000000, 178657097/5000000, 155691249/5000000, 91329347/2500000⟩⟩,
⟨3038, 3863, 16037909/2000000, 16518399/2000000, ⟨2922737087087056, 33355707063778, 44514121/1250000, 356112971/10000000, 155691249/5000000, 364329343/10000000⟩⟩,
⟨3863, 4910, 10323999/1250000, 42495147/5000000, ⟨2592455786955800, 33355707063778, 354913819/10000000, 177456911/5000000, 155691249/5000000, 36333913/1000000⟩⟩,
⟨4910, 6002, 84990291/10000000, 43499241/5000000, ⟨2344790840628500, 33355707063778, 88477431/2500000, 353909727/10000000, 155691249/5000000, 362507/10000⟩⟩,
⟨6002, 7326, 86998479/10000000, 88991851/10000000, ⟨2122358022840386, 33355707063778, 4411413/125000, 352913043/10000000, 155691249/5000000, 361678311/10000000⟩⟩,
⟨7326, 9313, 11123981/1250000, 91391667/10000000, ⟨1882380013661456, 33355707063778, 87928283/2500000, 70342627/2000000, 155691249/5000000, 14427083/400000⟩⟩,
⟨9313, 11839, 5711979/625000, 46895773/5000000, ⟨1669531410353906, 33355707063778, 43814149/1250000, 70102639/2000000, 155691249/5000000, 359671891/10000000⟩⟩,
⟨11839, 15051, 93791543/10000000, 96191999/10000000, ⟨1480708013051605, 33355707063778, 174656483/5000000, 349312969/10000000, 155691249/5000000, 35866253/1000000⟩⟩,
⟨15051, 19133, 24047999/2500000, 985917/100000, ⟨1313289792556055, 33355707063778, 69622623/2000000, 174056559/5000000, 155691249/5000000, 178824769/5000000⟩⟩,
⟨19133, 24323, 98591697/10000000, 50495889/5000000, ⟨1164779006801306, 33355707063778, 86728269/2500000, 346913079/10000000, 155691249/5000000, 356632427/10000000⟩⟩,
⟨24323, 30921, 4039671/400000, 10339191/1000000, ⟨1033059507853134, 33355707063778, 34571301/1000000, 345713013/10000000, 155691249/5000000, 177805659/5000000⟩⟩,
⟨30921, 39308, 103391907/10000000, 21158367/2000000, ⟨916245027706779, 33355707063778, 43064131/1250000, 344513051/10000000, 155691249/5000000, 354586311/10000000⟩⟩,
⟨39308, 49971, 13223979/1250000, 108191983/10000000, ⟨812630436108437, 33355707063778, 171656487/5000000, 343312977/10000000, 155691249/5000000, 44194651/1250000⟩⟩,
⟨49971, 59874, 5409599/500000, 54999989/5000000, ⟨742391461047845, 33355707063778, 21400561/625000, 342408979/10000000, 155691249/5000000, 352779349/10000000⟩⟩,
⟨59874, 74548, 4399999/400000, 56095993/5000000, ⟨665325403829550, 33355707063778, 85328243/2500000, 13652519/400000, 155691249/5000000, 351833213/10000000⟩⟩,
⟨74548, 89997, 112191983/10000000, 57037659/5000000, ⟨605533379371394, 33355707063778, 340371307/10000000, 34037131/1000000, 155691249/5000000, 351017623/10000000⟩⟩,
⟨89997, 111212, 22815063/2000000, 116191937/10000000, ⟨544723709906238, 33355707063778, 339312997/10000000, 339313/10000, 155691249/5000000, 350098031/10000000⟩⟩,
⟨111212, 141379, 58095967/5000000, 118591997/10000000, ⟨483125156299252, 33355707063778, 338112967/10000000, 33811297/1000000, 155691249/5000000, 13962059/400000⟩⟩,
⟨141379, 179728, 59295997/5000000, 7562/625, ⟨428493495488867, 33355707063778, 67382593/2000000, 42114121/1250000, 155691249/5000000, 348000871/10000000⟩⟩,
⟨179728, 228479, 120991997/10000000, 123391997/10000000, ⟨380039694111860, 33355707063778, 335712967/10000000, 33571297/1000000, 155691249/5000000, 346946183/10000000⟩⟩,
⟨228479, 290453, 61695997/5000000, 31447993/2500000, ⟨337065397725123, 33355707063778, 334512979/10000000, 167256491/5000000, 155691249/5000000, 69177481/2000000⟩⟩,
⟨290453, 369239, 125791969/10000000, 32047999/2500000, ⟨298949837340270, 33355707063778, 41664121/1250000, 333312971/10000000, 155691249/5000000, 344824491/10000000⟩⟩,
⟨369239, 469395, 128191993/10000000, 130592001/10000000, ⟨265144653923115, 33355707063778, 66422593/2000000, 41514121/1250000, 155691249/5000000, 343757457/10000000⟩⟩,
⟨469395, 596718, 65295999/5000000, 132992001/10000000, ⟨235162211248751, 33355707063778, 66182593/2000000, 41364121/1250000, 155691249/5000000, 171343141/5000000⟩⟩,
⟨596718, 758577, 66495999/5000000, 135391997/10000000, ⟨208570205534959, 33355707063778, 329712967/10000000, 32971297/1000000, 155691249/5000000, 42701369/1250000⟩⟩,
⟨758577, 964340, 67695997/5000000, 68895997/5000000, ⟨184985212950812, 33355707063778, 328512969/10000000, 82128243/2500000, 155691249/5000000, 340531451/10000000⟩⟩,
⟨964340, 1225917, 137791991/10000000, 70095999/5000000, ⟨164067126083018, 33355707063778, 163656483/5000000, 327312969/10000000, 155691249/5000000, 339447759/10000000⟩⟩,
⟨1225917, 1558446, 28038399/2000000, 142591999/10000000, ⟨145514484530768, 33355707063778, 163056483/5000000, 326112969/10000000, 155691249/5000000, 33835987/1000000⟩⟩,
⟨1558446, 1981173, 35647999/2500000, 72495999/5000000, ⟨129059775162629, 33355707063778, 162456483/5000000, 324912969/10000000, 155691249/5000000, 67453553/2000000⟩⟩,
⟨1981173, 2518565, 28998399/2000000, 9212/625, ⟨114465740626080, 33355707063778, 64742593/2000000, 40464121/1250000, 155691249/5000000, 336171429/10000000⟩⟩,
⟨2518565, 3201724, 147391997/10000000, 149792001/10000000, ⟨101521998581622, 33355707063778, 64502593/2000000, 40314121/1250000, 155691249/5000000, 335070849/10000000⟩⟩,
⟨3201724, 4070189, 74895999/5000000, 152192001/10000000, ⟨90041934373387, 33355707063778, 64262593/2000000, 40164121/1250000, 155691249/5000000, 333966009/10000000⟩⟩,
⟨4070189, 5174224, 76095999/5000000, 154592001/10000000, ⟨79860034133379, 33355707063778, 64022593/2000000, 40014121/1250000, 155691249/5000000, 166428447/5000000⟩⟩,
⟨5174224, 6577728, 77295999/5000000, 156992001/10000000, ⟨70829495615293, 33355707063778, 63782593/2000000, 39864121/1250000, 155691249/5000000, 331743489/10000000⟩⟩,
⟨6577728, 8361931, 78495999/5000000, 159392001/10000000, ⟨62820127675819, 33355707063778, 63542593/2000000, 39714121/1250000, 155691249/5000000, 330625777/10000000⟩⟩,
⟨8361931, 10630098, 79695999/5000000, 161792001/10000000, ⟨55716454231088, 33355707063778, 63302593/2000000, 39564121/1250000, 155691249/5000000, 65900749/2000000⟩⟩,
⟨10630098, 13513503, 80895999/5000000, 164192001/10000000, ⟨49416062010997, 33355707063778, 63062593/2000000, 39414121/1250000, 155691249/5000000, 2627019/80000⟩⟩,
⟨13513503, 17179029, 82095999/5000000, 166592001/10000000, ⟨43828115563201, 33355707063778, 62822593/2000000, 39264121/1250000, 155691249/5000000, 327246653/10000000⟩⟩,
⟨17179029, 21838827, 83295999/5000000, 168992001/10000000, ⟨38872050523269, 33355707063778, 62582593/2000000, 39114121/1250000, 155691249/5000000, 326111563/10000000⟩⟩,
⟨21838827, 27762590, 84495999/5000000, 171392001/10000000, ⟨34476416192449, 33355707063778, 62342593/2000000, 38964121/1250000, 155691249/5000000, 40621511/1250000⟩⟩,
⟨27762590, 35293169, 85695999/5000000, 173792001/10000000, ⟨30577838083419, 30577838083419, 62102593/2000000, 38814121/1250000, 62102593/2000000, 64757793/2000000⟩⟩,
⟨35293169, 44866411, 86895999/5000000, 176192001/10000000, ⟨27120109538063, 27120109538063, 61862593/2000000, 38664121/1250000, 61862593/2000000, 64517793/2000000⟩⟩,
⟨44866411, 57036387, 88095999/5000000, 178592001/10000000, ⟨24053379366159, 24053379366159, 61622593/2000000, 38514121/1250000, 61622593/2000000, 64277793/2000000⟩⟩,
⟨57036387, 72507459, 89295999/5000000, 180992001/10000000, ⟨21333433660042, 21333433660042, 61382593/2000000, 38364121/1250000, 61382593/2000000, 64037793/2000000⟩⟩,
⟨72507459, 99852035, 90495999/5000000, 184192001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨99852035, 174808212, 92095999/5000000, 189792001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨174808212, 456545991, 94895999/5000000, 199392001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨456545991, 2261287096, 99695999/5000000, 215392001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2261287096, 47272756783, 107695999/5000000, 245792001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨47272756783, 33355707063777, 122895999/5000000, 311382501/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨49463621/1250000,[]⟩,⟨194480001/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2390 bins0 (restrictWindow PackedActualS8Row220.row (220) (441/2)) (441/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨167585235779297376, 35801780760083, 396602683/10000000, 198301343/5000000, 156045093/5000000, 395794717/10000000⟩, ⟨291981207, 2432, 97460999/5000000, 194922001/10000000, 77964691/10000000, 6518839/500000⟩, 0, 1/20, 145964045788749650035698019513853081710069212586400794488037800643/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2432, 3092, 77964691/10000000, 10045717/1250000, ⟨3572284786518258, 35801780760084, 44764977/1250000, 358119819/10000000, 156045093/5000000, 183058421/5000000⟩⟩,
⟨3092, 3931, 80365733/10000000, 82766493/10000000, ⟨3168212438932099, 35801780760084, 178459719/5000000, 356919441/10000000, 156045093/5000000, 91282341/2500000⟩⟩,
⟨3931, 4998, 8276649/1000000, 85167933/10000000, ⟨2809750070369826, 35801780760084, 177859359/5000000, 355718721/10000000, 156045093/5000000, 91034433/2500000⟩⟩,
⟨4998, 6002, 8516793/1000000, 43499241/5000000, ⟨2563998820816628, 35801780760084, 354803443/10000000, 177401723/5000000, 156045093/5000000, 363379231/10000000⟩⟩,
⟨6002, 7456, 86998479/10000000, 17833549/2000000, ⟨2300450363480846, 35801780760084, 88429703/2500000, 70743763/2000000, 156045093/5000000, 362477453/10000000⟩⟩,
⟨7456, 9479, 44583871/5000000, 91568343/10000000, ⟨2040255489432273, 35801780760084, 352518513/10000000, 88129629/2500000, 156045093/5000000, 361475791/10000000⟩⟩,
⟨9479, 12050, 4578417/500000, 93968201/10000000, ⟨1809557106328026, 35801780760084, 43914823/1250000, 351318587/10000000, 156045093/5000000, 14418821/400000⟩⟩,
⟨12050, 15319, 46984099/5000000, 96368493/10000000, ⟨1604909724611650, 35801780760084, 175059219/5000000, 350118441/10000000, 156045093/5000000, 7189223/200000⟩⟩,
⟨15319, 19474, 9636849/1000000, 98768357/10000000, ⟨1423436945546956, 35801780760084, 174459253/5000000, 348918509/10000000, 156045093/5000000, 22403001/625000⟩⟩,
⟨19474, 24757, 49384177/5000000, 101168637/10000000, ⟨1262457620916289, 35801780760084, 173859183/5000000, 347718369/10000000, 156045093/5000000, 357430753/10000000⟩⟩,
⟨24757, 31472, 50584317/5000000, 103568537/10000000, ⟨1119705071759957, 35801780760084, 21657401/625000, 346518419/10000000, 156045093/5000000, 356409687/10000000⟩⟩,
⟨31472, 40009, 51784267/5000000, 105968599/10000000, ⟨993086248974872, 35801780760084, 69063677/2000000, 86329597/2500000, 156045093/5000000, 177692287/5000000⟩⟩,
⟨40009, 50862, 26492149/2500000, 21673743/2000000, ⟨880783357277405, 35801780760084, 344118327/10000000, 34411833/1000000, 156045093/5000000, 70871089/2000000⟩⟩,
⟨50862, 59874, 13546089/1250000, 54999989/5000000, ⟨811795575847948, 35801780760084, 68660539/2000000, 171651349/5000000, 156045093/5000000, 176826851/5000000⟩⟩,
⟨59874, 75877, 4399999/400000, 11236869/1000000, ⟨721125313678464, 35801780760084, 342118339/10000000, 171059171/5000000, 156045093/5000000, 352631419/10000000⟩⟩,
⟨75877, 89997, 112368687/10000000, 57037659/5000000, ⟨662143012404981, 35801780760084, 13650601/400000, 85316257/2500000, 156045093/5000000, 175946223/5000000⟩⟩,
⟨89997, 113196, 22815063/2000000, 116368763/10000000, ⟨590405339386546, 35801780760084, 340118303/10000000, 170059153/5000000, 156045093/5000000, 87724041/2500000⟩⟩,
⟨113196, 143900, 2909219/250000, 5938437/500000, ⟨523643141530562, 35801780760084, 169459157/5000000, 338918317/10000000, 156045093/5000000, 69969929/2000000⟩⟩,
⟨143900, 182933, 118768737/10000000, 60584377/5000000, ⟨464429489887509, 35801780760084, 337718307/10000000, 33771831/1000000, 156045093/5000000, 174399523/5000000⟩⟩,
⟨182933, 232554, 121168751/10000000, 123568779/10000000, ⟨411911493054069, 35801780760084, 67303659/2000000, 168259149/5000000, 156045093/5000000, 173872183/5000000⟩⟩,
⟨232554, 295634, 15446097/1250000, 15746097/1250000, ⟨365332767589922, 35801780760084, 41914787/1250000, 335318299/10000000, 156045093/5000000, 173342803/5000000⟩⟩,
⟨295634, 375825, 125968773/10000000, 12836879/1000000, ⟨324020869868633, 35801780760084, 334118289/10000000, 83529573/2500000, 156045093/5000000, 172811367/5000000⟩⟩,
⟨375825, 477767, 128368787/10000000, 65384393/5000000, ⟨287380795145016, 35801780760084, 332918291/10000000, 166459147/5000000, 156045093/5000000, 344555751/10000000⟩⟩,
⟨477767, 607361, 130768783/10000000, 33292197/2500000, ⟨254883877840808, 35801780760084, 33171829/1000000, 331718293/10000000, 156045093/5000000, 343484633/10000000⟩⟩,
⟨607361, 772108, 26633757/2000000, 135568799/10000000, ⟨226061596572567, 35801780760084, 66103657/2000000, 20657393/625000, 156045093/5000000, 342409363/10000000⟩⟩,
⟨772108, 981541, 33892199/2500000, 17246099/1250000, ⟨200498715216678, 35801780760084, 20582393/625000, 329318291/10000000, 156045093/5000000, 341329939/10000000⟩⟩,
⟨981541, 1247784, 137968789/10000000, 140368799/10000000, ⟨177826348366138, 35801780760084, 65623657/2000000, 20507393/625000, 156045093/5000000, 340246333/10000000⟩⟩,
⟨1247784, 1586244, 35092199/2500000, 142768797/10000000, ⟨157717839941989, 35801780760084, 163459143/5000000, 326918289/10000000, 156045093/5000000, 339158541/10000000⟩⟩,
⟨1586244, 2016512, 71384397/5000000, 181461/12500, ⟨139883152490671, 35801780760084, 81429571/2500000, 325718287/10000000, 156045093/5000000, 16903327/500000⟩⟩,
⟨2016512, 2563489, 145168797/10000000, 147568799/10000000, ⟨124065230728184, 35801780760084, 81129571/2500000, 324518287/10000000, 156045093/5000000, 336970321/10000000⟩⟩,
⟨2563489, 3258833, 36892199/2500000, 149968799/10000000, ⟨110035992216704, 35801780760084, 64663657/2000000, 20207393/625000, 156045093/5000000, 83967467/2500000⟩⟩,
⟨3258833, 4142789, 37492199/2500000, 152368799/10000000, ⟨97593166529233, 35801780760084, 80529571/2500000, 322118287/10000000, 156045093/5000000, 334765163/10000000⟩⟩,
⟨4142789, 5266518, 38092199/2500000, 154768801/10000000, ⟨86557365629875, 35801780760084, 320918283/10000000, 160459143/5000000, 156045093/5000000, 333656193/10000000⟩⟩,
⟨5266518, 6695056, 77384399/5000000, 157168801/10000000, ⟨76769499579390, 35801780760084, 79929571/2500000, 319718287/10000000, 156045093/5000000, 10391967/312500⟩⟩,
⟨6695056, 8511085, 78584399/5000000, 159568801/10000000, ⟨68088435098937, 35801780760084, 318518283/10000000, 159259143/5000000, 156045093/5000000, 165712699/5000000⟩⟩,
⟨8511085, 10819709, 79784399/5000000, 161968801/10000000, ⟨60389026196769, 35801780760084, 79329571/2500000, 317318287/10000000, 156045093/5000000, 41287943/1250000⟩⟩,
⟨10819709, 13754546, 80984399/5000000, 164368801/10000000, ⟨53560261240044, 35801780760084, 79029571/2500000, 316118287/10000000, 156045093/5000000, 164588681/5000000⟩⟩,
⟨13754546, 17485455, 82184399/5000000, 166768801/10000000, ⟨47503690174998, 35801780760084, 78729571/2500000, 314918287/10000000, 156045093/5000000, 164023419/5000000⟩⟩,
⟨17485455, 22228370, 83384399/5000000, 169168801/10000000, ⟨42131993457264, 35801780760084, 78429571/2500000, 313718287/10000000, 156045093/5000000, 81727989/2500000⟩⟩,
⟨22228370, 28257797, 84584399/5000000, 171568801/10000000, ⟨37367725690105, 35801780760084, 312518283/10000000, 156259143/5000000, 156045093/5000000, 3257727/100000⟩⟩,
⟨28257797, 35922701, 85784399/5000000, 173968801/10000000, ⟨33142199323504, 33142199323504, 311318283/10000000, 155659143/5000000, 311318283/10000000, 324594283/10000000⟩⟩,
⟨35922701, 45666703, 86984399/5000000, 176368801/10000000, ⟨29394493937516, 29394493937516, 310118283/10000000, 155059143/5000000, 310118283/10000000, 323394283/10000000⟩⟩,
⟨45666703, 58053757, 88184399/5000000, 178768801/10000000, ⟨26070577486977, 26070577486977, 308918283/10000000, 154459143/5000000, 308918283/10000000, 322194283/10000000⟩⟩,
⟨58053757, 73800790, 89384399/5000000, 181168801/10000000, ⟨23122527854170, 23122527854170, 307718283/10000000, 153859143/5000000, 307718283/10000000, 320994283/10000000⟩⟩,
⟨73800790, 101633117, 90584399/5000000, 184368801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨101633117, 177926303, 92184399/5000000, 189968801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨177926303, 464689500, 94984399/5000000, 199568801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨464689500, 2301622164, 99784399/5000000, 215568801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2301622164, 52123409322, 107784399/5000000, 246768801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨52123409322, 35801780760083, 123384399/5000000, 312090189/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨198301343/5000000,[]⟩,⟨194922001/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2432 bins1 (restrictWindow PackedActualS8Row220.row (441/2) (221)) (221) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨183252313800927712, 38427232351641, 198748201/5000000, 79499281/2000000, 312797873/10000000, 198333071/5000000⟩, ⟨305176238, 2476, 97681999/5000000, 195364001/10000000, 15628799/2000000, 32672077/2500000⟩, 0, 1/20, 244145353799471095907641168090161895462216307466835654615486864037/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2476, 3148, 15628799/2000000, 20136307/2500000, ⟨3871347595770359, 38427232351642, 358923789/10000000, 22432737/625000, 312797873/10000000, 183457469/5000000⟩⟩,
⟨3148, 4002, 3221809/400000, 82945497/10000000, ⟨3433531109395597, 38427232351642, 71544731/2000000, 178861829/5000000, 312797873/10000000, 182963763/5000000⟩⟩,
⟨4002, 5087, 41472747/5000000, 85344437/10000000, ⟨3045430269363747, 38427232351642, 44565523/1250000, 356524187/10000000, 312797873/10000000, 364936803/10000000⟩⟩,
⟨5087, 6467, 42672217/5000000, 43872339/5000000, ⟨2701021855566973, 38427232351642, 11103877/312500, 355324067/10000000, 312797873/10000000, 363941673/10000000⟩⟩,
⟨6467, 8221, 3509787/400000, 90144473/10000000, ⟨2395615998287837, 38427232351642, 177062083/5000000, 354124169/10000000, 312797873/10000000, 362942843/10000000⟩⟩,
⟨8221, 10452, 9014447/1000000, 5784093/625000, ⟨2124612969606181, 38427232351642, 352923659/10000000, 176461831/5000000, 312797873/10000000, 361939607/10000000⟩⟩,
⟨10452, 13287, 18509097/2000000, 18989083/2000000, ⟨1884369478656482, 38427232351642, 70344739/2000000, 175861849/5000000, 312797873/10000000, 72186583/2000000⟩⟩,
⟨13287, 16891, 23736353/2500000, 24336341/2500000, ⟨1671290127836631, 38427232351642, 350523721/10000000, 87630931/2500000, 312797873/10000000, 179961147/5000000⟩⟩,
⟨16891, 21473, 97345361/10000000, 49872759/5000000, ⟨1482289959137357, 38427232351642, 87330911/2500000, 349323647/10000000, 312797873/10000000, 7178153/200000⟩⟩,
⟨21473, 27297, 19949103/2000000, 51072661/5000000, ⟨1314686093079332, 38427232351642, 174061871/5000000, 69624749/2000000, 312797873/10000000, 357889207/10000000⟩⟩,
⟨27297, 34702, 102145319/10000000, 13068191/1250000, ⟨1166010002748169, 38427232351642, 346923639/10000000, 173461821/5000000, 312797873/10000000, 356866633/10000000⟩⟩,
⟨34702, 44115, 4181821/400000, 106945553/10000000, ⟨1034156788252446, 38427232351642, 172861813/5000000, 345723629/10000000, 312797873/10000000, 355840161/10000000⟩⟩,
⟨44115, 56081, 2138911/200000, 4373821/400000, ⟨917216068152683, 38427232351642, 8613091/250000, 344523643/10000000, 312797873/10000000, 14192389/400000⟩⟩,
⟨56081, 71293, 54672761/5000000, 873012/78125, ⟨813497239839275, 38427232351642, 68664727/2000000, 171661819/5000000, 312797873/10000000, 353775273/10000000⟩⟩,
⟨71293, 89997, 111745533/10000000, 57037659/5000000, ⟨724044922728925, 38427232351642, 42769843/1250000, 342158747/10000000, 312797873/10000000, 88191813/2500000⟩⟩,
⟨89997, 115215, 22815063/2000000, 58272777/5000000, ⟨639919017115430, 38427232351642, 170461813/5000000, 340923629/10000000, 312797873/10000000, 87923579/2500000⟩⟩,
⟨115215, 146467, 116545551/10000000, 29736389/2500000, ⟨567557197654037, 38427232351642, 2717789/80000, 84930907/2500000, 312797873/10000000, 175323893/5000000⟩⟩,
⟨146467, 186196, 118945553/10000000, 121345553/10000000, ⟨503378144246351, 38427232351642, 169261813/5000000, 338523629/10000000, 312797873/10000000, 87399301/2500000⟩⟩,
⟨186196, 236702, 2426911/200000, 61872787/5000000, ⟨446455898396718, 38427232351642, 10541363/312500, 337323619/10000000, 312797873/10000000, 69708509/2000000⟩⟩,
⟨236702, 300908, 123745571/10000000, 78841/6250, ⟨395970344789602, 38427232351642, 336123603/10000000, 168061803/5000000, 312797873/10000000, 347483801/10000000⟩⟩,
⟨300908, 382529, 126145597/10000000, 128545599/10000000, ⟨351194209179644, 38427232351642, 334923603/10000000, 167461803/5000000, 312797873/10000000, 346420973/10000000⟩⟩,
⟨382529, 486289, 32136399/2500000, 26189117/2000000, ⟨311481534745140, 38427232351642, 33372361/1000000, 333723613/10000000, 312797873/10000000, 172677021/5000000⟩⟩,
⟨486289, 618195, 65472791/5000000, 66672797/5000000, ⟨276259222203185, 38427232351642, 166261803/5000000, 332523609/10000000, 312797873/10000000, 172141489/5000000⟩⟩,
⟨618195, 785880, 133345591/10000000, 27149119/2000000, ⟨245019929501540, 38427232351642, 66264721/2000000, 41415451/1250000, 312797873/10000000, 171603889/5000000⟩⟩,
⟨785880, 999049, 16968199/1250000, 138145593/10000000, ⟨217313213575925, 38427232351642, 330123607/10000000, 33012361/1000000, 312797873/10000000, 342128429/10000000⟩⟩,
⟨999049, 1270041, 13814559/1000000, 140545599/10000000, ⟨192739469007513, 38427232351642, 328923603/10000000, 164461803/5000000, 312797873/10000000, 85261227/2500000⟩⟩,
⟨1270041, 1614538, 35136399/2500000, 35736399/2500000, ⟨170944602724328, 38427232351642, 65544721/2000000, 40965451/1250000, 312797873/10000000, 84989303/2500000⟩⟩,
⟨1614538, 2052481, 142945593/10000000, 90841/6250, ⟨151614227008810, 38427232351642, 326523603/10000000, 163261803/5000000, 312797873/10000000, 84716329/2500000⟩⟩,
⟨2052481, 2609215, 145345597/10000000, 147745601/10000000, ⟨134469749404210, 38427232351642, 162661801/5000000, 65064721/2000000, 312797873/10000000, 337769211/10000000⟩⟩,
⟨2609215, 3316962, 73872799/5000000, 93841/6250, ⟨119263975190657, 38427232351642, 324123603/10000000, 162061803/5000000, 312797873/10000000, 336668883/10000000⟩⟩,
⟨3316962, 4216685, 150145597/10000000, 95341/6250, ⟨105777658517884, 38427232351642, 322923603/10000000, 161461803/5000000, 312797873/10000000, 67112863/2000000⟩⟩,
⟨4216685, 5360458, 152545597/10000000, 154945601/10000000, ⟨93816360291946, 38427232351642, 160861801/5000000, 64344721/2000000, 312797873/10000000, 33445549/1000000⟩⟩,
⟨5360458, 6814477, 77472799/5000000, 98341/6250, ⟨83207651379665, 38427232351642, 320523603/10000000, 160261803/5000000, 312797873/10000000, 333342397/10000000⟩⟩,
⟨6814477, 8662899, 157345597/10000000, 159745601/10000000, ⟨73798562649882, 38427232351642, 159661801/5000000, 63864721/2000000, 312797873/10000000, 332225017/10000000⟩⟩,
⟨8662899, 11012703, 79872799/5000000, 162145601/10000000, ⟨65453453393938, 38427232351642, 159061801/5000000, 63624721/2000000, 312797873/10000000, 165551669/5000000⟩⟩,
⟨11012703, 13999889, 81072799/5000000, 164545601/10000000, ⟨58052006156081, 38427232351642, 158461801/5000000, 63384721/2000000, 312797873/10000000, 164988671/5000000⟩⟩,
⟨13999889, 17797347, 82272799/5000000, 166945601/10000000, ⟨51487510646246, 38427232351642, 157861801/5000000, 63144721/2000000, 312797873/10000000, 65769403/2000000⟩⟩,
⟨17797347, 22624863, 83472799/5000000, 169345601/10000000, ⟨45665324672701, 38427232351642, 157261801/5000000, 62904721/2000000, 312797873/10000000, 327712341/10000000⟩⟩,
⟨22624863, 28761838, 84672799/5000000, 171745601/10000000, ⟨40501509606412, 38427232351642, 156661801/5000000, 62664721/2000000, 312797873/10000000, 40821663/1250000⟩⟩,
⟨28761838, 36563462, 85872799/5000000, 174145601/10000000, ⟨35921616646368, 35921616646368, 156061801/5000000, 62424721/2000000, 156061801/5000000, 162699801/5000000⟩⟩,
⟨36563462, 46481270, 87072799/5000000, 176545601/10000000, ⟨31859615923689, 31859615923689, 155461801/5000000, 62184721/2000000, 155461801/5000000, 162099801/5000000⟩⟩,
⟨46481270, 59089275, 88272799/5000000, 178945601/10000000, ⟨28256944467091, 28256944467091, 154861801/5000000, 61944721/2000000, 154861801/5000000, 161499801/5000000⟩⟩,
⟨59089275, 75117191, 89472799/5000000, 181345601/10000000, ⟨25061661466467, 25061661466467, 154261801/5000000, 61704721/2000000, 154261801/5000000, 160899801/5000000⟩⟩,
⟨75117191, 103445969, 90672799/5000000, 184545601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨103445969, 181100013, 92272799/5000000, 190145601/10000000, ⟨16140622789737, 16140622789737, 152061801/5000000, 60824721/2000000, 152061801/5000000, 158699801/5000000⟩⟩,
⟨181100013, 472978267, 95072799/5000000, 199745601/10000000, ⟨9987549297632, 9987549297632, 149661801/5000000, 59864721/2000000, 149661801/5000000, 156299801/5000000⟩⟩,
⟨472978267, 2342676696, 99872799/5000000, 215745601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2342676696, 53053145851, 107872799/5000000, 246945601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨53053145851, 38427232351641, 123472799/5000000, 78199469/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨79499281/2000000,[]⟩,⟨195364001/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2476 bins2 (restrictWindow PackedActualS8Row220.row (221) (443/2)) (443/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨200384063412477280, 41245216155656, 398390121/10000000, 99597531/2500000, 313505561/10000000, 79507513/2000000⟩, ⟨318967571, 2520, 97902999/5000000, 195806001/10000000, 3916007/500000, 4093559/312500⟩, 0, 1/20, 204183685988456645565140294083581353820648181004025704644683819881/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2520, 3204, 3916007/500000, 16144311/2000000, ⟨4196111185110554, 41245216155657, 5620771/156250, 359729347/10000000, 313505561/10000000, 367714331/10000000⟩⟩,
⟨3204, 4073, 5045097/625000, 83121353/10000000, ⟨3721654354335700, 41245216155657, 71705889/2000000, 44816181/1250000, 313505561/10000000, 45840873/1250000⟩⟩,
⟨4073, 5178, 1662427/200000, 85521743/10000000, ⟨3300746853151117, 41245216155657, 1429317/40000, 357329253/10000000, 313505561/10000000, 182867771/5000000⟩⟩,
⟨5178, 6582, 4276087/500000, 87920941/10000000, ⟨2927617280684240, 41245216155657, 356129651/10000000, 178064827/5000000, 313505561/10000000, 364740731/10000000⟩⟩,
⟨6582, 8368, 43960469/5000000, 90321703/10000000, ⟨2596464596195235, 41245216155657, 35492927/1000000, 354929273/10000000, 313505561/10000000, 72748279/2000000⟩⟩,
⟨8368, 9820, 903217/100000, 45960883/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9820, 12484, 91921763/10000000, 94322033/10000000, ⟨2125770426811382, 41245216155657, 70585821/2000000, 88232277/2500000, 313505561/10000000, 362067577/10000000⟩⟩,
⟨12484, 15870, 9432203/1000000, 4836093/500000, ⟨1885405534446018, 41245216155657, 43966149/1250000, 70345839/2000000, 313505561/10000000, 361058233/10000000⟩⟩,
⟨15870, 20175, 96721857/10000000, 24780499/2500000, ⟨1672193262478426, 41245216155657, 350529123/10000000, 175264563/5000000, 313505561/10000000, 360044837/10000000⟩⟩,
⟨20175, 25648, 99121993/10000000, 10152221/1000000, ⟨1483086523084248, 41245216155657, 43666127/1250000, 349329019/10000000, 313505561/10000000, 359027473/10000000⟩⟩,
⟨25648, 32605, 101522207/10000000, 103922211/10000000, ⟨1315379710584759, 41245216155657, 43516127/1250000, 348129019/10000000, 313505561/10000000, 89501563/2500000⟩⟩,
⟨32605, 38263, 3247569/312500, 26380597/2500000, ⟨1214237753765510, 41245216155657, 10854029/312500, 347328931/10000000, 313505561/10000000, 357323163/10000000⟩⟩,
⟨38263, 48641, 21104477/2000000, 53961111/5000000, ⟨1076941204044334, 41245216155657, 34612901/1000000, 346129013/10000000, 313505561/10000000, 89073851/2500000⟩⟩,
⟨48641, 59868, 107922219/10000000, 859367/78125, ⟨970724220818353, 41245216155657, 172545317/5000000, 345090637/10000000, 313505561/10000000, 88850699/2500000⟩⟩,
⟨59868, 72565, 109998973/10000000, 111922381/10000000, ⟨881717866593164, 41245216155657, 344128931/10000000, 172064467/5000000, 313505561/10000000, 354573431/10000000⟩⟩,
⟨72565, 89997, 55961189/5000000, 57037659/5000000, ⟨791733870641368, 41245216155657, 343052463/10000000, 171526233/5000000, 313505561/10000000, 176821021/5000000⟩⟩,
⟨89997, 108254, 22815063/2000000, 115922357/10000000, ⟨721890397100284, 41245216155657, 342128943/10000000, 171064473/5000000, 313505561/10000000, 88210103/2500000⟩⟩,
⟨108254, 137618, 57961177/5000000, 29580593/2500000, ⟨640258893852203, 41245216155657, 42616117/1250000, 340928939/10000000, 313505561/10000000, 351795223/10000000⟩⟩,
⟨137618, 174947, 118322369/10000000, 24144477/2000000, ⟨567858317278598, 41245216155657, 339728929/10000000, 84932233/2500000, 313505561/10000000, 350745993/10000000⟩⟩,
⟨174947, 222401, 60361191/5000000, 984979/80000, ⟨503645401634210, 41245216155657, 169264467/5000000, 338528937/10000000, 313505561/10000000, 349692721/10000000⟩⟩,
⟨222401, 282727, 30780593/2500000, 31380593/2500000, ⟨446693464567476, 41245216155657, 42166117/1250000, 337328939/10000000, 313505561/10000000, 348635377/10000000⟩⟩,
⟨282727, 359417, 125522369/10000000, 127922387/10000000, ⟨396181264240542, 41245216155657, 10504029/312500, 336128931/10000000, 313505561/10000000, 43446743/1250000⟩⟩,
⟨359417, 456909, 7995149/625000, 130322397/10000000, ⟨351381089119050, 41245216155657, 334928923/10000000, 167464463/5000000, 313505561/10000000, 346508417/10000000⟩⟩,
⟨456909, 580845, 65161197/5000000, 66361197/5000000, ⟨311647116774244, 41245216155657, 13349157/400000, 10429029/312500, 313505561/10000000, 86359697/2500000⟩⟩,
⟨580845, 738399, 132722391/10000000, 67561199/5000000, ⟨276406143141744, 41245216155657, 332528923/10000000, 166264463/5000000, 313505561/10000000, 344365031/10000000⟩⟩,
⟨738399, 938689, 27024479/2000000, 34380599/2500000, ⟨245150270420746, 41245216155657, 331328923/10000000, 165664463/5000000, 313505561/10000000, 171643569/5000000⟩⟩,
⟨938689, 1193308, 137522393/10000000, 174903/12500, ⟨217428747884497, 41245216155657, 165064461/5000000, 13205157/400000, 313505561/10000000, 85551273/2500000⟩⟩,
⟨1193308, 1516992, 139922397/10000000, 142322401/10000000, ⟨192841986113359, 41245216155657, 328928921/10000000, 82232231/2500000, 313505561/10000000, 2131993/62500⟩⟩,
⟨1516992, 1928474, 71161199/5000000, 144722397/10000000, ⟨171035533619746, 41245216155657, 327728923/10000000, 163864463/5000000, 313505561/10000000, 34002849/1000000⟩⟩,
⟨1928474, 2451571, 72361197/5000000, 73561199/5000000, ⟨151694908127679, 41245216155657, 326528923/10000000, 163264463/5000000, 313505561/10000000, 338933903/10000000⟩⟩,
⟨2451571, 3116558, 29424479/2000000, 149522399/10000000, ⟨134541304466321, 41245216155657, 162664461/5000000, 13013157/400000, 313505561/10000000, 10557347/312500⟩⟩,
⟨3116558, 3961922, 37380599/2500000, 189903/12500, ⟨119327428137949, 41245216155657, 162064461/5000000, 12965157/400000, 313505561/10000000, 336732081/10000000⟩⟩,
⟨3961922, 5036590, 151922397/10000000, 192903/12500, ⟨105833934425756, 41245216155657, 161464461/5000000, 12917157/400000, 313505561/10000000, 335624819/10000000⟩⟩,
⟨5036590, 6402761, 154322397/10000000, 195903/12500, ⟨93866277566620, 41245216155657, 160864461/5000000, 12869157/400000, 313505561/10000000, 167256651/5000000⟩⟩,
⟨6402761, 8139505, 156722397/10000000, 159122401/10000000, ⟨83251917238001, 41245216155657, 320528921/10000000, 80132231/2500000, 313505561/10000000, 166698757/5000000⟩⟩,
⟨8139505, 10347339, 79561199/5000000, 161522401/10000000, ⟨73837826135219, 41245216155657, 319328921/10000000, 79832231/2500000, 313505561/10000000, 332277441/10000000⟩⟩,
⟨10347339, 13154046, 80761199/5000000, 163922401/10000000, ⟨65488276782632, 41245216155657, 318128921/10000000, 79532231/2500000, 313505561/10000000, 331153069/10000000⟩⟩,
⟨13154046, 16722070, 81961199/5000000, 166322401/10000000, ⟨58082890697933, 41245216155657, 316928921/10000000, 79232231/2500000, 313505561/10000000, 16501219/500000⟩⟩,
⟨16722070, 21257918, 83161199/5000000, 168722401/10000000, ⟨51514901910136, 41245216155657, 315728921/10000000, 78932231/2500000, 313505561/10000000, 2055571/62500⟩⟩,
⟨21257918, 24946397, 84361199/5000000, 170322401/10000000, ⟨47554248862735, 41245216155657, 314928921/10000000, 78732231/2500000, 313505561/10000000, 328133599/10000000⟩⟩,
⟨24946397, 31713087, 85161199/5000000, 172722401/10000000, ⟨42176834497355, 41245216155657, 313728921/10000000, 78432231/2500000, 313505561/10000000, 13079733/400000⟩⟩,
⟨31713087, 40315235, 86361199/5000000, 175122401/10000000, ⟨37407496426656, 37407496426656, 312528921/10000000, 78132231/2500000, 312528921/10000000, 325804921/10000000⟩⟩,
⟨40315235, 51250708, 87561199/5000000, 177522401/10000000, ⟨33177473144505, 33177473144505, 311328921/10000000, 77832231/2500000, 311328921/10000000, 324604921/10000000⟩⟩,
⟨51250708, 65152419, 88761199/5000000, 179922401/10000000, ⟨29425778970128, 29425778970128, 310128921/10000000, 77532231/2500000, 310128921/10000000, 323404921/10000000⟩⟩,
⟨65152419, 82824958, 89961199/5000000, 182322401/10000000, ⟨26098324623876, 26098324623876, 308928921/10000000, 77232231/2500000, 308928921/10000000, 322204921/10000000⟩⟩,
⟨82824958, 114060549, 91161199/5000000, 185522401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨114060549, 199682667, 92761199/5000000, 191122401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨199682667, 481414883, 95561199/5000000, 199922401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨481414883, 2583058502, 99961199/5000000, 216722401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2583058502, 58496923496, 108361199/5000000, 247922401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨58496923496, 41245216155656, 123961199/5000000, 78376391/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨99597531/2500000,[]⟩,⟨195806001/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2520 bins3 (restrictWindow PackedActualS8Row220.row (443/2) (222)) (222) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1)) (.split (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job7 entry :=
  priceJob pe _ _ _ 222 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 31).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row220.row 220 222) 222 entry=true
    exact (windowNode PackedActualS8Row220.row (220) (221) (222) entry (.split (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1)) (.split (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3)) (by decide +kernel) (windowNode PackedActualS8Row220.row (220) (441/2) (221) entry (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row220.row (221) (443/2) (222) entry (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon220J7K18End23MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon220J7K24End29MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨877/3200, 883/3200, 1979147722787/1000000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨137671473088422112, 41335797168319, 78927293/2000000, 98659117/2500000, 156763749/5000000, 49351591/1250000⟩, ⟨279356695, 2390, 97239999/5000000, 194480001/10000000, 15558097/2000000, 130074707/10000000⟩, 0, 1/20, 108143267515278071049784508312016262306989916731695844836905552111/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2390, 3038, 15558097/2000000, 20047387/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3038, 3863, 16037909/2000000, 16518399/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3863, 4910, 10323999/1250000, 42495147/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4910, 6242, 84990291/10000000, 87390561/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6242, 7936, 43695279/5000000, 2805989/312500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7936, 10088, 17958329/2000000, 4609551/500000, ⟨1624693655530644, 41335797168320, 70048191/2000000, 175120479/5000000, 156763749/5000000, 89951129/2500000⟩⟩,
⟨10088, 12825, 92191017/10000000, 47295759/5000000, ⟨1440938132168509, 41335797168320, 174520353/5000000, 349040709/10000000, 156763749/5000000, 179393/5000⟩⟩,
⟨12825, 16304, 18918303/2000000, 96991659/10000000, ⟨1277988476929126, 41335797168320, 86960159/2500000, 347840639/10000000, 156763749/5000000, 71552737/2000000⟩⟩,
⟨16304, 20727, 12123957/1250000, 49695963/5000000, ⟨1133458954004412, 41335797168320, 173320251/5000000, 69328101/2000000, 156763749/5000000, 356737351/10000000⟩⟩,
⟨20727, 26349, 99391923/10000000, 50895929/5000000, ⟨1005291365954407, 41335797168320, 345440537/10000000, 17272027/500000, 156763749/5000000, 22231699/625000⟩⟩,
⟨26349, 33496, 20358371/2000000, 20838363/2000000, ⟨891615372011513, 41335797168320, 172120279/5000000, 344240561/10000000, 156763749/5000000, 44334127/1250000⟩⟩,
⟨33496, 42582, 26047953/2500000, 106591871/10000000, ⟨790789680892600, 41335797168320, 34304053/1000000, 343040533/10000000, 156763749/5000000, 176817401/5000000⟩⟩,
⟨42582, 49971, 26647967/2500000, 108191983/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨49971, 59874, 5409599/500000, 54999989/5000000, ⟨666891043557300, 41335797168320, 85334119/2500000, 341336479/10000000, 156763749/5000000, 352153621/10000000⟩⟩,
⟨59874, 74548, 4399999/400000, 56095993/5000000, ⟨597662521924502, 41335797168320, 42530059/1250000, 13609619/400000, 156763749/5000000, 70239333/2000000⟩⟩,
⟨74548, 89997, 112191983/10000000, 57037659/5000000, ⟨543951282397282, 41335797168320, 339298807/10000000, 33929881/1000000, 156763749/5000000, 35037177/1000000⟩⟩,
⟨89997, 111212, 22815063/2000000, 116191937/10000000, ⟨489325891271752, 41335797168320, 338240497/10000000, 676481/20000, 156763749/5000000, 21840107/625000⟩⟩,
⟨111212, 141379, 58095967/5000000, 118591997/10000000, ⟨433991844677790, 41335797168320, 337040467/10000000, 33704047/1000000, 156763749/5000000, 348383277/10000000⟩⟩,
⟨141379, 179728, 59295997/5000000, 7562/625, ⟨384916165335136, 41335797168320, 67168093/2000000, 83960117/2500000, 156763749/5000000, 347320781/10000000⟩⟩,
⟨179728, 228479, 120991997/10000000, 123391997/10000000, ⟨341390063729628, 41335797168320, 334640467/10000000, 33464047/1000000, 156763749/5000000, 34625419/1000000⟩⟩,
⟨228479, 290453, 61695997/5000000, 31447993/2500000, ⟨302786207318024, 41335797168320, 333440479/10000000, 166720241/5000000, 156763749/5000000, 43147937/1250000⟩⟩,
⟨290453, 369239, 125791969/10000000, 32047999/2500000, ⟨268546958654053, 41335797168320, 83060117/2500000, 332240471/10000000, 156763749/5000000, 172054327/5000000⟩⟩,
⟨369239, 469395, 128191993/10000000, 130592001/10000000, ⟨238179726230754, 41335797168320, 66208093/2000000, 82760117/2500000, 156763749/5000000, 343029677/10000000⟩⟩,
⟨469395, 596718, 65295999/5000000, 132992001/10000000, ⟨211246465905694, 41335797168320, 65968093/2000000, 82460117/2500000, 156763749/5000000, 341946549/10000000⟩⟩,
⟨596718, 758577, 66495999/5000000, 135391997/10000000, ⟨187358838728892, 41335797168320, 328640467/10000000, 32864047/1000000, 156763749/5000000, 85214813/2500000⟩⟩,
⟨758577, 964340, 67695997/5000000, 68895997/5000000, ⟨166172414662896, 41335797168320, 327440469/10000000, 40930059/1250000, 156763749/5000000, 33976777/1000000⟩⟩,
⟨964340, 1225917, 137791991/10000000, 70095999/5000000, ⟨147381674854554, 41335797168320, 163120233/5000000, 326240469/10000000, 156763749/5000000, 67734417/2000000⟩⟩,
⟨1225917, 1558446, 28038399/2000000, 142591999/10000000, ⟨130715817103360, 41335797168320, 162520233/5000000, 325040469/10000000, 156763749/5000000, 337572189/10000000⟩⟩,
⟨1558446, 1981173, 35647999/2500000, 72495999/5000000, ⟨115934534077203, 41335797168320, 161920233/5000000, 323840469/10000000, 156763749/5000000, 67293613/2000000⟩⟩,
⟨1981173, 2518565, 28998399/2000000, 9212/625, ⟨102824697242532, 41335797168320, 64528093/2000000, 80660117/2500000, 156763749/5000000, 20959981/625000⟩⟩,
⟨2518565, 3201724, 147391997/10000000, 149792001/10000000, ⟨91197319918739, 41335797168320, 64288093/2000000, 80360117/2500000, 156763749/5000000, 33424707/1000000⟩⟩,
⟨3201724, 4070189, 74895999/5000000, 152192001/10000000, ⟨80884765960847, 41335797168320, 64048093/2000000, 80060117/2500000, 156763749/5000000, 33313017/1000000⟩⟩,
⟨4070189, 5174224, 76095999/5000000, 154592001/10000000, ⟨71738354084191, 41335797168320, 63808093/2000000, 79760117/2500000, 156763749/5000000, 166004491/5000000⟩⟩,
⟨5174224, 6577728, 77295999/5000000, 156992001/10000000, ⟨63626211673891, 41335797168320, 63568093/2000000, 79460117/2500000, 156763749/5000000, 330883489/10000000⟩⟩,
⟨6577728, 8361931, 78495999/5000000, 159392001/10000000, ⟨56431387886653, 41335797168320, 63328093/2000000, 79160117/2500000, 156763749/5000000, 82438419/2500000⟩⟩,
⟨8361931, 10630098, 79695999/5000000, 161792001/10000000, ⟨50050150432816, 41335797168320, 63088093/2000000, 78860117/2500000, 156763749/5000000, 328619529/10000000⟩⟩,
⟨10630098, 13513503, 80895999/5000000, 164192001/10000000, ⟨44390501362303, 41335797168320, 62848093/2000000, 78560117/2500000, 156763749/5000000, 32748103/1000000⟩⟩,
⟨13513503, 17179029, 82095999/5000000, 166592001/10000000, ⟨39370843091108, 39370843091108, 62608093/2000000, 78260117/2500000, 62608093/2000000, 65263293/2000000⟩⟩,
⟨17179029, 20159778, 83295999/5000000, 168192001/10000000, ⟨36343868183552, 36343868183552, 62448093/2000000, 78060117/2500000, 62448093/2000000, 65103293/2000000⟩⟩,
⟨20159778, 23657718, 84095999/5000000, 169792001/10000000, ⟨33549619264803, 33549619264803, 62288093/2000000, 77860117/2500000, 62288093/2000000, 64943293/2000000⟩⟩,
⟨23657718, 30074855, 84895999/5000000, 172192001/10000000, ⟨29755842428857, 29755842428857, 62048093/2000000, 77560117/2500000, 62048093/2000000, 64703293/2000000⟩⟩,
⟨30074855, 38232633, 86095999/5000000, 174592001/10000000, ⟨26391065060360, 26391065060360, 61808093/2000000, 77260117/2500000, 61808093/2000000, 64463293/2000000⟩⟩,
⟨38232633, 48603203, 87295999/5000000, 176992001/10000000, ⟨23406774759935, 23406774759935, 61568093/2000000, 76960117/2500000, 61568093/2000000, 64223293/2000000⟩⟩,
⟨48603203, 61786781, 88495999/5000000, 179392001/10000000, ⟨20759946811020, 20759946811020, 61328093/2000000, 76660117/2500000, 61328093/2000000, 63983293/2000000⟩⟩,
⟨61786781, 85088291, 89695999/5000000, 182592001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨85088291, 148961732, 91295999/5000000, 188192001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨148961732, 389042830, 94095999/5000000, 197792001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨389042830, 2087431082, 98895999/5000000, 214592001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2087431082, 51209966077, 107295999/5000000, 246592001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨51209966077, 41335797168319, 123295999/5000000, 313527501/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨98659117/2500000,[]⟩,⟨194480001/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2390 bins0 (restrictWindow PackedActualS8Row220.row (220) (441/2)) (441/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨150505306417994272, 44388708945630, 197763873/5000000, 395527749/10000000, 314240061/10000000, 15827341/400000⟩, ⟨291981207, 2432, 97460999/5000000, 194922001/10000000, 77964691/10000000, 6518839/500000⟩, 0, 1/20, 361945993047769127922536917071245218584150408267431395895736129811/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2432, 3350, 77964691/10000000, 40583579/5000000, ⟨3082190451451240, 44388708945631, 44580521/1250000, 356644171/10000000, 314240061/10000000, 73060537/2000000⟩⟩,
⟨3350, 4259, 16233431/2000000, 41783949/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4259, 5414, 16713579/2000000, 21491859/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5414, 6883, 85967433/10000000, 883681/100000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6883, 8750, 88368097/10000000, 90768091/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨8750, 11124, 11346011/1250000, 23292151/2500000, ⟨1691419698354720, 44388708945631, 70128689/2000000, 43830431/1250000, 314240061/10000000, 180131149/5000000⟩⟩,
⟨11124, 14141, 93168601/10000000, 47784169/5000000, ⟨1500174617507736, 44388708945631, 174721789/5000000, 349443581/10000000, 314240061/10000000, 71848541/2000000⟩⟩,
⟨14141, 17977, 19113667/2000000, 48984243/5000000, ⟨1330525691803562, 44388708945631, 21765219/625000, 348243507/10000000, 314240061/10000000, 35821899/1000000⟩⟩,
⟨17977, 22853, 97968483/10000000, 50184189/5000000, ⟨1180076778388903, 44388708945631, 347043557/10000000, 8676089/250000, 314240061/10000000, 357191423/10000000⟩⟩,
⟨22853, 29053, 802947/80000, 25692193/2500000, ⟨1046613620139846, 44388708945631, 345843361/10000000, 86460841/2500000, 314240061/10000000, 35615967/1000000⟩⟩,
⟨29053, 36933, 102768769/10000000, 105168609/10000000, ⟨928270568786492, 44388708945631, 172321721/5000000, 68928689/2000000, 314240061/10000000, 35512417/1000000⟩⟩,
⟨36933, 46951, 52584303/5000000, 107568599/10000000, ⟨823302531654905, 44388708945631, 343443447/10000000, 6868869/200000, 314240061/10000000, 70816921/2000000⟩⟩,
⟨46951, 59868, 26892149/2500000, 859367/78125, ⟨729095636716876, 44388708945631, 342228259/10000000, 171114131/5000000, 314240061/10000000, 35302779/1000000⟩⟩,
⟨59868, 75877, 109998973/10000000, 11236869/1000000, ⟨647629761632963, 44388708945631, 341043401/10000000, 85260851/2500000, 314240061/10000000, 351993377/10000000⟩⟩,
⟨75877, 89997, 112368687/10000000, 57037659/5000000, ⟨594658810551718, 44388708945631, 42523761/1250000, 340190091/10000000, 314240061/10000000, 175622987/5000000⟩⟩,
⟨89997, 113196, 22815063/2000000, 116368763/10000000, ⟨530232487975351, 44388708945631, 67808673/2000000, 42380421/1250000, 314240061/10000000, 21889897/625000⟩⟩,
⟨113196, 132837, 2909219/250000, 58984391/5000000, ⟨489465791671325, 44388708945631, 67648671/2000000, 169121679/5000000, 314240061/10000000, 34953319/1000000⟩⟩,
⟨132837, 168869, 117968779/10000000, 120368787/10000000, ⟨434117115224022, 44388708945631, 337043353/10000000, 84260839/2500000, 314240061/10000000, 2722438/78125⟩⟩,
⟨168869, 214674, 7523049/625000, 3069219/250000, ⟨385027855060819, 44388708945631, 167921683/5000000, 335843369/10000000, 314240061/10000000, 347406867/10000000⟩⟩,
⟨214674, 272905, 122768757/10000000, 15646099/1250000, ⟨341488535354710, 44388708945631, 334643351/10000000, 167321677/5000000, 314240061/10000000, 173168773/5000000⟩⟩,
⟨272905, 346930, 125168789/10000000, 25513757/2000000, ⟨302873269761192, 44388708945631, 166721677/5000000, 333443357/10000000, 314240061/10000000, 345264129/10000000⟩⟩,
⟨346930, 441035, 63784391/5000000, 129968797/10000000, ⟨268624330586923, 44388708945631, 83060837/2500000, 332243351/10000000, 314240061/10000000, 21511661/625000⟩⟩,
⟨441035, 560665, 64984397/5000000, 13236879/1000000, ⟨238248487000785, 44388708945631, 41380419/1250000, 66208671/2000000, 314240061/10000000, 85776223/2500000⟩⟩,
⟨560665, 712745, 132368787/10000000, 134768791/10000000, ⟨211307438035598, 44388708945631, 329843351/10000000, 164921677/5000000, 314240061/10000000, 342019047/10000000⟩⟩,
⟨712745, 906077, 33692197/2500000, 137168797/10000000, ⟨187412830995423, 44388708945631, 82160837/2500000, 328643351/10000000, 314240061/10000000, 340929031/10000000⟩⟩,
⟨906077, 1151850, 68584397/5000000, 139568801/10000000, ⟨166220242232984, 44388708945631, 163721673/5000000, 327443349/10000000, 314240061/10000000, 339834831/10000000⟩⟩,
⟨1151850, 1464288, 69784399/5000000, 70984399/5000000, ⟨147424146635842, 44388708945631, 326243347/10000000, 6524867/200000, 314240061/10000000, 84684109/2500000⟩⟩,
⟨1464288, 1861475, 28393759/2000000, 144368799/10000000, ⟨130753484155802, 44388708945631, 325043347/10000000, 6500867/200000, 314240061/10000000, 13505353/400000⟩⟩,
⟨1861475, 2366399, 36092199/2500000, 146768801/10000000, ⟨115967925314586, 44388708945631, 161921673/5000000, 323843349/10000000, 314240061/10000000, 67305397/2000000⟩⟩,
⟨2366399, 3008282, 73384399/5000000, 149168799/10000000, ⟨102854335240764, 44388708945631, 322643347/10000000, 6452867/200000, 314240061/10000000, 10481747/312500⟩⟩,
⟨3008282, 3824277, 37292199/2500000, 151568801/10000000, ⟨91223599244854, 44388708945631, 160721673/5000000, 321443349/10000000, 314240061/10000000, 167150281/5000000⟩⟩,
⟨3824277, 4861608, 75784399/5000000, 192461/12500, ⟨80908081860692, 44388708945631, 320243347/10000000, 6404867/200000, 314240061/10000000, 333180949/10000000⟩⟩,
⟨4861608, 6180316, 153968797/10000000, 156368801/10000000, ⟨71759025719931, 44388708945631, 159521673/5000000, 319043349/10000000, 314240061/10000000, 66411409/2000000⟩⟩,
⟨6180316, 7856721, 78184399/5000000, 158768801/10000000, ⟨63644548308126, 44388708945631, 158921673/5000000, 317843349/10000000, 314240061/10000000, 165464419/5000000⟩⟩,
⟨7856721, 9987850, 79384399/5000000, 161168801/10000000, ⟨56447650284988, 44388708945631, 158321673/5000000, 316643349/10000000, 314240061/10000000, 329796311/10000000⟩⟩,
⟨9987850, 12697046, 80584399/5000000, 163568801/10000000, ⟨50064574299451, 44388708945631, 157721673/5000000, 315443349/10000000, 314240061/10000000, 328659449/10000000⟩⟩,
⟨12697046, 16141110, 81784399/5000000, 165968801/10000000, ⟨44403292642478, 44388708945631, 157121673/5000000, 314243349/10000000, 314240061/10000000, 327518237/10000000⟩⟩,
⟨16141110, 20519372, 82984399/5000000, 168368801/10000000, ⟨39382188059845, 39382188059845, 156521673/5000000, 313043349/10000000, 156521673/5000000, 163159673/5000000⟩⟩,
⟨20519372, 24079706, 84184399/5000000, 169968801/10000000, ⟨36354341635985, 36354341635985, 156121673/5000000, 312243349/10000000, 156121673/5000000, 162759673/5000000⟩⟩,
⟨24079706, 30611306, 84984399/5000000, 172368801/10000000, ⟨32243408451065, 32243408451065, 155521673/5000000, 311043349/10000000, 155521673/5000000, 162159673/5000000⟩⟩,
⟨30611306, 38914597, 86184399/5000000, 174768801/10000000, ⟨28597337810137, 28597337810137, 154921673/5000000, 309843349/10000000, 154921673/5000000, 161559673/5000000⟩⟩,
⟨38914597, 49470149, 87384399/5000000, 177168801/10000000, ⟨25363563178359, 25363563178359, 154321673/5000000, 308643349/10000000, 154321673/5000000, 160959673/5000000⟩⟩,
⟨49470149, 62888885, 88584399/5000000, 179568801/10000000, ⟨22495462509843, 22495462509843, 153721673/5000000, 307443349/10000000, 153721673/5000000, 160359673/5000000⟩⟩,
⟨62888885, 86606029, 89784399/5000000, 182768801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨86606029, 151618794, 91384399/5000000, 188368801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨151618794, 395982271, 94184399/5000000, 197968801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨395982271, 2124665042, 98984399/5000000, 214768801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2124665042, 52123409322, 107384399/5000000, 246768801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨52123409322, 44388708945630, 123384399/5000000, 4910001/156250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨395527749/10000000,[]⟩,⟨194922001/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2432 bins1 (restrictWindow PackedActualS8Row220.row (441/2) (221)) (221) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨164535518882882688, 47667097693473, 396419027/10000000, 39641903/1000000, 314952623/10000000, 396554319/10000000⟩, ⟨305176238, 2476, 97681999/5000000, 195364001/10000000, 15628799/2000000, 32672077/2500000⟩, 0, 1/20, 151425170624731533614949879335500238279779257881685164952779451163/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2476, 3410, 15628799/2000000, 81344677/10000000, ⟨3339739072796703, 47667097693474, 357446689/10000000, 89361673/2500000, 314952623/10000000, 91525013/2500000⟩⟩,
⟨3410, 4335, 40672337/5000000, 8374477/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4335, 5511, 83744767/10000000, 17229003/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5511, 7006, 21536253/2500000, 11068153/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7006, 8906, 88545221/10000000, 45472403/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨8906, 11322, 90944803/10000000, 11668129/1250000, ⟨1832855182228959, 47667097693474, 21965407/625000, 70289303/2000000, 314952623/10000000, 22566223/625000⟩⟩,
⟨11322, 14393, 93345029/10000000, 47872487/5000000, ⟨1625601399032924, 47667097693474, 350246541/10000000, 21890409/625000, 314952623/10000000, 360039801/10000000⟩⟩,
⟨14393, 18298, 95744971/10000000, 1533523/156250, ⟨1441743212293646, 47667097693474, 87261573/2500000, 69809259/2000000, 314952623/10000000, 359015859/10000000⟩⟩,
⟨18298, 23261, 98145469/10000000, 12568167/1250000, ⟨1278720231263772, 47667097693474, 8696159/250000, 347846363/10000000, 314952623/10000000, 178994119/5000000⟩⟩,
⟨23261, 29571, 100545333/10000000, 12868187/1250000, ⟨1134114025674537, 47667097693474, 8666157/250000, 346646283/10000000, 314952623/10000000, 14278261/400000⟩⟩,
⟨29571, 37592, 102945493/10000000, 105345467/10000000, ⟨1005870360194061, 47667097693474, 172723147/5000000, 345446297/10000000, 314952623/10000000, 355920917/10000000⟩⟩,
⟨37592, 47789, 13168183/1250000, 107745509/10000000, ⟨892125094219707, 47667097693474, 344246273/10000000, 86061569/2500000, 314952623/10000000, 44360161/1250000⟩⟩,
⟨47789, 59868, 53872753/5000000, 859367/78125, ⟨797062454192070, 47667097693474, 17155977/500000, 343119543/10000000, 314952623/10000000, 88475377/2500000⟩⟩,
⟨59868, 71293, 109998973/10000000, 873012/78125, ⟨730409279372877, 47667097693474, 17112313/500000, 342246263/10000000, 314952623/10000000, 353139689/10000000⟩⟩,
⟨71293, 89997, 111745533/10000000, 57037659/5000000, ⟨650093330800373, 47667097693474, 341081369/10000000, 85270343/2500000, 314952623/10000000, 2200751/62500⟩⟩,
⟨89997, 106357, 22815063/2000000, 3617049/312500, ⟨598007578356553, 47667097693474, 85061561/2500000, 340246247/10000000, 314952623/10000000, 175693453/5000000⟩⟩,
⟨106357, 135206, 23149113/2000000, 2362911/200000, ⟨530385624825547, 47667097693474, 339046253/10000000, 21190391/625000, 314952623/10000000, 350329859/10000000⟩⟩,
⟨135206, 171881, 118145547/10000000, 60272789/5000000, ⟨470409183056855, 47667097693474, 337846239/10000000, 168923121/5000000, 314952623/10000000, 349268729/10000000⟩⟩,
⟨171881, 218504, 4821823/400000, 122945597/10000000, ⟨417215112518026, 47667097693474, 336646229/10000000, 42080779/1250000, 314952623/10000000, 43525441/1250000⟩⟩,
⟨218504, 277773, 61472797/5000000, 125345597/10000000, ⟨370036626013024, 47667097693474, 33544623/1000000, 335446233/10000000, 314952623/10000000, 347134247/10000000⟩⟩,
⟨277773, 353118, 62672797/5000000, 127745577/10000000, ⟨328193366700635, 47667097693474, 334246239/10000000, 167123121/5000000, 314952623/10000000, 346060869/10000000⟩⟩,
⟨353118, 448902, 63872787/5000000, 81341/6250, ⟨291081066115673, 47667097693474, 83261557/2500000, 333046231/10000000, 314952623/10000000, 344983357/10000000⟩⟩,
⟨448902, 570666, 130145597/10000000, 26509119/2000000, ⟨258165810989259, 47667097693474, 33184623/1000000, 331846233/10000000, 314952623/10000000, 85975431/2500000⟩⟩,
⟨570666, 725459, 16568199/1250000, 84341/6250, ⟨228972481373989, 47667097693474, 82661557/2500000, 330646231/10000000, 314952623/10000000, 171407971/5000000⟩⟩,
⟨725459, 922239, 134945597/10000000, 68672799/5000000, ⟨203080388298145, 47667097693474, 329446229/10000000, 41180779/1250000, 314952623/10000000, 170863001/5000000⟩⟩,
⟨922239, 1172395, 27469119/2000000, 69872797/5000000, ⟨180116188553512, 47667097693474, 328246231/10000000, 164123117/5000000, 314952623/10000000, 340631889/10000000⟩⟩,
⟨1172395, 1490407, 139745591/10000000, 142145599/10000000, ⟨159748682929134, 47667097693474, 81761557/2500000, 327046231/10000000, 314952623/10000000, 169766791/5000000⟩⟩,
⟨1490407, 1894679, 35536399/2500000, 144545601/10000000, ⟨141684357883274, 47667097693474, 325846227/10000000, 32584623/1000000, 314952623/10000000, 338431073/10000000⟩⟩,
⟨1894679, 2408609, 72272799/5000000, 146945601/10000000, ⟨125662754366686, 47667097693474, 324646227/10000000, 32464623/1000000, 314952623/10000000, 168662173/5000000⟩⟩,
⟨2408609, 3061942, 73472799/5000000, 149345601/10000000, ⟨111452867615596, 47667097693474, 80861557/2500000, 323446231/10000000, 314952623/10000000, 336213387/10000000⟩⟩,
⟨3061942, 3892491, 74672799/5000000, 94841/6250, ⟨98849828124675, 47667097693474, 80561557/2500000, 322246231/10000000, 314952623/10000000, 335098179/10000000⟩⟩,
⟨3892491, 4948326, 151745597/10000000, 96341/6250, ⟨87671931634667, 47667097693474, 80261557/2500000, 321046231/10000000, 314952623/10000000, 333978707/10000000⟩⟩,
⟨4948326, 6290555, 154145597/10000000, 97841/6250, ⟨77758029271598, 47667097693474, 79961557/2500000, 319846231/10000000, 314952623/10000000, 83213739/2500000⟩⟩,
⟨6290555, 7996863, 156545597/10000000, 99341/6250, ⟨68965183981052, 47667097693474, 79661557/2500000, 318646231/10000000, 314952623/10000000, 5183233/156250⟩⟩,
⟨7996863, 10166006, 158945597/10000000, 161345601/10000000, ⟨61166628970790, 47667097693474, 317446227/10000000, 31744623/1000000, 314952623/10000000, 165297279/5000000⟩⟩,
⟨10166006, 12923526, 80672799/5000000, 163745601/10000000, ⟨54249934307033, 47667097693474, 316246227/10000000, 31624623/1000000, 314952623/10000000, 8236447/250000⟩⟩,
⟨12923526, 16429022, 81872799/5000000, 166145601/10000000, ⟨48115374617188, 47667097693474, 315046227/10000000, 31504623/1000000, 314952623/10000000, 328316861/10000000⟩⟩,
⟨16429022, 20885381, 83072799/5000000, 168545601/10000000, ⟨42674508310346, 42674508310346, 313846227/10000000, 31384623/1000000, 313846227/10000000, 327122227/10000000⟩⟩,
⟨20885381, 24509221, 84272799/5000000, 170145601/10000000, ⟨39393536716302, 39393536716302, 313046227/10000000, 31304623/1000000, 313046227/10000000, 326322227/10000000⟩⟩,
⟨24509221, 31157327, 85072799/5000000, 172545601/10000000, ⟨34938932435747, 34938932435747, 311846227/10000000, 31184623/1000000, 311846227/10000000, 325122227/10000000⟩⟩,
⟨31157327, 39608725, 86272799/5000000, 174945601/10000000, ⟨30988053400167, 30988053400167, 310646227/10000000, 31064623/1000000, 310646227/10000000, 323922227/10000000⟩⟩,
⟨39608725, 50352558, 87472799/5000000, 177345601/10000000, ⟨27483937855118, 27483937855118, 309446227/10000000, 30944623/1000000, 309446227/10000000, 322722227/10000000⟩⟩,
⟨50352558, 64010647, 88672799/5000000, 179745601/10000000, ⟨24376066084057, 24376066084057, 308246227/10000000, 30824623/1000000, 308246227/10000000, 321522227/10000000⟩⟩,
⟨64010647, 95492665, 89872799/5000000, 183745601/10000000, ⟨19957434848720, 19957434848720, 306246227/10000000, 30624623/1000000, 306246227/10000000, 319522227/10000000⟩⟩,
⟨95492665, 167176383, 91872799/5000000, 189345601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨167176383, 436613970, 94672799/5000000, 198945601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨436613970, 2342676696, 99472799/5000000, 215745601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2342676696, 57471786800, 107872799/5000000, 247745601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨57471786800, 47667097693473, 123872799/5000000, 157476313/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨39641903/1000000,[]⟩,⟨195364001/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2476 bins2 (restrictWindow PackedActualS8Row220.row (221) (443/2)) (443/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨179873637802996128, 51187616321578, 99327577/2500000, 397310311/10000000, 157832593/5000000, 397425113/10000000⟩, ⟨318967571, 2520, 97902999/5000000, 195806001/10000000, 3916007/500000, 4093559/312500⟩, 0, 1/20, 253403355629389114849208724817781947575827632778526566619151505379/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2520, 3471, 3916007/500000, 40760991/5000000, ⟨3618847424895416, 51187616321579, 179124659/5000000, 358249321/10000000, 157832593/5000000, 366897507/10000000⟩⟩,
⟨3471, 4412, 81521979/10000000, 16784167/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4412, 5609, 1311263/156250, 86321279/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5609, 7131, 21580319/2500000, 88722069/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7131, 9065, 44361033/5000000, 91121763/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9065, 11524, 569511/62500, 5845117/625000, ⟨1986076419638909, 51187616321579, 352249373/10000000, 11007793/312500, 157832593/5000000, 361856663/10000000⟩⟩,
⟨11524, 14650, 93521869/10000000, 47960979/5000000, ⟨1761484263070267, 51187616321579, 35104933/1000000, 351049333/10000000, 157832593/5000000, 360836751/10000000⟩⟩,
⟨14650, 18624, 19184391/2000000, 19664413/2000000, ⟨1562288005421021, 51187616321579, 349849277/10000000, 1093279/31250, 157832593/5000000, 3598129/100000⟩⟩,
⟨18624, 23676, 49161031/5000000, 100722173/10000000, ⟨1385617674032674, 51187616321579, 348649223/10000000, 174324613/5000000, 157832593/5000000, 179392553/5000000⟩⟩,
⟨23676, 30098, 10072217/1000000, 51561071/5000000, ⟨1228934569660510, 51187616321579, 173724619/5000000, 347449241/10000000, 157832593/5000000, 44719177/1250000⟩⟩,
⟨30098, 38263, 103122139/10000000, 26380597/2500000, ⟨1089953752848889, 51187616321579, 69249823/2000000, 173124559/5000000, 157832593/5000000, 356717639/10000000⟩⟩,
⟨38263, 48641, 21104477/2000000, 53961111/5000000, ⟨966710270130849, 51187616321579, 172524599/5000000, 345049201/10000000, 157832593/5000000, 355678059/10000000⟩⟩,
⟨48641, 59868, 107922219/10000000, 859367/78125, ⟨871365187074072, 51187616321579, 344010821/10000000, 43001353/1250000, 157832593/5000000, 35477521/1000000⟩⟩,
⟨59868, 72565, 109998973/10000000, 111922381/10000000, ⟨791469129226834, 51187616321579, 171524559/5000000, 343049121/10000000, 157832593/5000000, 353936353/10000000⟩⟩,
⟨72565, 89997, 55961189/5000000, 57037659/5000000, ⟨710695496732012, 51187616321579, 6839453/200000, 341972653/10000000, 157832593/5000000, 352994331/10000000⟩⟩,
⟨89997, 108254, 22815063/2000000, 115922357/10000000, ⟨648000891938153, 51187616321579, 34104913/1000000, 341049133/10000000, 157832593/5000000, 35218357/1000000⟩⟩,
⟨108254, 137618, 57961177/5000000, 29580593/2500000, ⟨574724827971260, 51187616321579, 339849123/10000000, 169924563/5000000, 157832593/5000000, 175563253/5000000⟩⟩,
⟨137618, 174947, 118322369/10000000, 24144477/2000000, ⟨509734853890724, 51187616321579, 338649117/10000000, 2116557/62500, 157832593/5000000, 350065391/10000000⟩⟩,
⟨174947, 222401, 60361191/5000000, 984979/80000, ⟨452094488014338, 51187616321579, 168724561/5000000, 2699593/80000, 157832593/5000000, 349000219/10000000⟩⟩,
⟨222401, 282727, 30780593/2500000, 31380593/2500000, ⟨400971899093511, 51187616321579, 336249123/10000000, 168124563/5000000, 157832593/5000000, 347930963/10000000⟩⟩,
⟨282727, 359417, 125522369/10000000, 127922387/10000000, ⟨355629903969192, 51187616321579, 83762279/2500000, 335049119/10000000, 157832593/5000000, 173428803/5000000⟩⟩,
⟨359417, 456909, 7995149/625000, 130322397/10000000, ⟨315415276438030, 51187616321579, 333849111/10000000, 166924557/5000000, 157832593/5000000, 172890071/5000000⟩⟩,
⟨456909, 580845, 65161197/5000000, 66361197/5000000, ⟨279748297595943, 51187616321579, 41581139/1250000, 66529823/2000000, 157832593/5000000, 172349281/5000000⟩⟩,
⟨580845, 738399, 132722391/10000000, 67561199/5000000, ⟨248114434008952, 51187616321579, 33144911/1000000, 331449113/10000000, 157832593/5000000, 343612843/10000000⟩⟩,
⟨738399, 938689, 27024479/2000000, 34380599/2500000, ⟨220057774046625, 51187616321579, 330249111/10000000, 165124557/5000000, 157832593/5000000, 10703843/312500⟩⟩,
⟨938689, 1193308, 137522393/10000000, 174903/12500, ⟨195173703831079, 51187616321579, 329049109/10000000, 41131139/1250000, 157832593/5000000, 170714471/5000000⟩⟩,
⟨1193308, 1516992, 139922397/10000000, 142322401/10000000, ⟨173103534146642, 51187616321579, 81962277/2500000, 327849111/10000000, 157832593/5000000, 42541341/1250000⟩⟩,
⟨1516992, 1928474, 71161199/5000000, 144722397/10000000, ⟨153529093590807, 51187616321579, 32664911/1000000, 326649113/10000000, 157832593/5000000, 84807081/2500000⟩⟩,
⟨1928474, 2451571, 72361197/5000000, 73561199/5000000, ⟨136168088901115, 51187616321579, 32544911/1000000, 325449113/10000000, 157832593/5000000, 338121709/10000000⟩⟩,
⟨2451571, 3116558, 29424479/2000000, 149522399/10000000, ⟨120770252169717, 51187616321579, 32424911/1000000, 324249113/10000000, 157832593/5000000, 337010871/10000000⟩⟩,
⟨3116558, 3961922, 37380599/2500000, 189903/12500, ⟨107113600868880, 51187616321579, 323049109/10000000, 40381139/1250000, 157832593/5000000, 335895793/10000000⟩⟩,
⟨3961922, 5036590, 151922397/10000000, 192903/12500, ⟨95001241435945, 51187616321579, 321849109/10000000, 40231139/1250000, 157832593/5000000, 334776463/10000000⟩⟩,
⟨5036590, 6402761, 154322397/10000000, 195903/12500, ⟨84258540950828, 51187616321579, 320649109/10000000, 40081139/1250000, 157832593/5000000, 66730573/2000000⟩⟩,
⟨6402761, 8139505, 156722397/10000000, 159122401/10000000, ⟨74730619554552, 51187616321579, 319449109/10000000, 39931139/1250000, 157832593/5000000, 332524983/10000000⟩⟩,
⟨8139505, 10347339, 79561199/5000000, 161522401/10000000, ⟨66280113139875, 51187616321579, 318249109/10000000, 39781139/1250000, 157832593/5000000, 165696401/5000000⟩⟩,
⟨10347339, 13154046, 80761199/5000000, 163922401/10000000, ⟨58785186694682, 51187616321579, 317049109/10000000, 39631139/1250000, 157832593/5000000, 165128153/5000000⟩⟩,
⟨13154046, 16722070, 81961199/5000000, 166322401/10000000, ⟨52137783145187, 51187616321579, 315849109/10000000, 39481139/1250000, 157832593/5000000, 329115481/10000000⟩⟩,
⟨16722070, 21257918, 83161199/5000000, 168722401/10000000, ⟨46242064612527, 46242064612527, 78662277/2500000, 314649111/10000000, 78662277/2500000, 81981277/2500000⟩⟩,
⟨21257918, 27024110, 84361199/5000000, 171122401/10000000, ⟨41013032288894, 41013032288894, 78362277/2500000, 313449111/10000000, 78362277/2500000, 81681277/2500000⟩⟩,
⟨27024110, 34354377, 85561199/5000000, 173522401/10000000, ⟨36375296442950, 36375296442950, 78062277/2500000, 312249111/10000000, 78062277/2500000, 81381277/2500000⟩⟩,
⟨34354377, 43672972, 86761199/5000000, 175922401/10000000, ⟨32261994017828, 32261994017828, 77762277/2500000, 311049111/10000000, 77762277/2500000, 81081277/2500000⟩⟩,
⟨43672972, 55519229, 87961199/5000000, 178322401/10000000, ⟨28613821706926, 28613821706926, 77462277/2500000, 309849111/10000000, 77462277/2500000, 80781277/2500000⟩⟩,
⟨55519229, 70578773, 89161199/5000000, 180722401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨70578773, 97195988, 90361199/5000000, 183922401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨97195988, 170158344, 91961199/5000000, 189522401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨170158344, 444401948, 94761199/5000000, 199122401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨444401948, 2384463527, 99561199/5000000, 215922401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2384463527, 58496923496, 107961199/5000000, 247922401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨58496923496, 51187616321578, 123961199/5000000, 315665189/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨397310311/10000000,[]⟩,⟨195806001/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2520 bins3 (restrictWindow PackedActualS8Row220.row (443/2) (222)) (222) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1)) (.split (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job7 entry :=
  priceJob pe _ _ _ 222 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 31).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row220.row 220 222) 222 entry=true
    exact (windowNode PackedActualS8Row220.row (220) (221) (222) entry (.split (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1)) (.split (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3)) (by decide +kernel) (windowNode PackedActualS8Row220.row (220) (441/2) (221) entry (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row220.row (221) (443/2) (222) entry (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon220J7K24End29MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon220J7K30End34MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨883/3200, 8899107166666666666666682017/32083029333333333333333388800, 493304973019/250000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨150281184801802368, 51225060955039, 395512843/10000000, 197756423/5000000, 157836249/5000000, 396106497/10000000⟩, ⟨279356695, 2390, 97239999/5000000, 194480001/10000000, 15558097/2000000, 130074707/10000000⟩, 0, 1/20, 510033028437748044094383690489174841309176592102710668727342158373/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2390, 3291, 15558097/2000000, 80989469/10000000, ⟨2619634305990399, 51225060955040, 35501811/1000000, 355018113/10000000, 157836249/5000000, 182098069/5000000⟩⟩,
⟨3291, 4533, 40494733/5000000, 42095697/5000000, ⟨2232090251956825, 51225060955040, 353417147/10000000, 7068343/200000, 157836249/5000000, 362846609/10000000⟩⟩,
⟨4533, 5762, 84191391/10000000, 86590401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5762, 7326, 43295199/5000000, 88991851/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7326, 9313, 11123981/1250000, 91391667/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9313, 11839, 5711979/625000, 46895773/5000000, ⟨1381169883810674, 51225060955040, 348617071/10000000, 174308537/5000000, 157836249/5000000, 179379311/5000000⟩⟩,
⟨11839, 15051, 93791543/10000000, 96191999/10000000, ⟨1224960070628739, 51225060955040, 69483369/2000000, 21713553/625000, 157836249/5000000, 35772659/1000000⟩⟩,
⟨15051, 19133, 24047999/2500000, 985917/100000, ⟨1086458331328960, 51225060955040, 173108497/5000000, 346216997/10000000, 157836249/5000000, 356690913/10000000⟩⟩,
⟨19133, 24323, 98591697/10000000, 50495889/5000000, ⟨963598333946798, 51225060955040, 69003391/2000000, 172508479/5000000, 157836249/5000000, 355651093/10000000⟩⟩,
⟨24323, 30921, 4039671/400000, 10339191/1000000, ⟨854629431696991, 51225060955040, 343816889/10000000, 85954223/2500000, 157836249/5000000, 177303627/5000000⟩⟩,
⟨30921, 39308, 103391907/10000000, 21158367/2000000, ⟨757991152853860, 51225060955040, 342616927/10000000, 34261693/1000000, 157836249/5000000, 353559497/10000000⟩⟩,
⟨39308, 49971, 13223979/1250000, 108191983/10000000, ⟨672272877323695, 51225060955040, 341416853/10000000, 42677107/1250000, 157836249/5000000, 352507621/10000000⟩⟩,
⟨49971, 59874, 5409599/500000, 54999989/5000000, ⟨614165580616499, 51225060955040, 68102571/2000000, 170256429/5000000, 157836249/5000000, 175856297/5000000⟩⟩,
⟨59874, 74548, 4399999/400000, 56095993/5000000, ⟨550410375632739, 51225060955040, 339416851/10000000, 169708427/5000000, 157836249/5000000, 350745627/10000000⟩⟩,
⟨74548, 89997, 112191983/10000000, 57037659/5000000, ⟨500945631836053, 51225060955040, 67695037/2000000, 84618797/2500000, 157836249/5000000, 2799297/80000⟩⟩,
⟨89997, 111212, 22815063/2000000, 116191937/10000000, ⟨450639010715369, 51225060955040, 84354219/2500000, 337416879/10000000, 157836249/5000000, 348972387/10000000⟩⟩,
⟨111212, 141379, 58095967/5000000, 118591997/10000000, ⟨399679761550822, 51225060955040, 168108423/5000000, 336216849/10000000, 157836249/5000000, 69580593/2000000⟩⟩,
⟨141379, 179728, 59295997/5000000, 7562/625, ⟨354484083203043, 51225060955040, 83754211/2500000, 335016847/10000000, 157836249/5000000, 13873179/400000⟩⟩,
⟨179728, 228479, 120991997/10000000, 123391997/10000000, ⟨314399224180307, 51225060955040, 166908423/5000000, 333816849/10000000, 157836249/5000000, 345751879/10000000⟩⟩,
⟨228479, 290453, 61695997/5000000, 31447993/2500000, ⟨278847449844577, 51225060955040, 166308429/5000000, 332616861/10000000, 157836249/5000000, 34467017/1000000⟩⟩,
⟨290453, 369239, 125791969/10000000, 32047999/2500000, ⟨247315210449951, 51225060955040, 165708423/5000000, 331416849/10000000, 157836249/5000000, 343584303/10000000⟩⟩,
⟨369239, 469395, 128191993/10000000, 130592001/10000000, ⟨219348859554779, 51225060955040, 82554211/2500000, 330216847/10000000, 157836249/5000000, 171247147/5000000⟩⟩,
⟨469395, 596718, 65295999/5000000, 132992001/10000000, ⟨194544985480835, 51225060955040, 82254211/2500000, 329016847/10000000, 157836249/5000000, 341400121/10000000⟩⟩,
⟨596718, 758577, 66495999/5000000, 135391997/10000000, ⟨172545951971052, 51225060955040, 163908423/5000000, 327816849/10000000, 157836249/5000000, 34030177/1000000⟩⟩,
⟨758577, 964340, 67695997/5000000, 68895997/5000000, ⟨153034560172669, 51225060955040, 326616847/10000000, 6532337/200000, 157836249/5000000, 42399903/1250000⟩⟩,
⟨964340, 1225917, 137791991/10000000, 70095999/5000000, ⟨135729446037315, 51225060955040, 65083369/2000000, 20338553/625000, 157836249/5000000, 169046233/5000000⟩⟩,
⟨1225917, 1558446, 28038399/2000000, 142591999/10000000, ⟨120381217415686, 51225060955040, 64843369/2000000, 20263553/625000, 157836249/5000000, 168490743/5000000⟩⟩,
⟨1558446, 1981173, 35647999/2500000, 72495999/5000000, ⟨106768566054240, 51225060955040, 64603369/2000000, 20188553/625000, 157836249/5000000, 335866267/10000000⟩⟩,
⟨1981173, 2518565, 28998399/2000000, 9212/625, ⟨94695213699101, 51225060955040, 80454211/2500000, 321816847/10000000, 157836249/5000000, 167373397/5000000⟩⟩,
⟨2518565, 3201724, 147391997/10000000, 149792001/10000000, ⟨83987115256180, 51225060955040, 80154211/2500000, 320616847/10000000, 157836249/5000000, 333623053/10000000⟩⟩,
⟨3201724, 4070189, 74895999/5000000, 152192001/10000000, ⟨74489888159826, 51225060955040, 79854211/2500000, 319416847/10000000, 157836249/5000000, 83123757/2500000⟩⟩,
⟨4070189, 5174224, 76095999/5000000, 154592001/10000000, ⟨66066606103406, 51225060955040, 79554211/2500000, 318216847/10000000, 157836249/5000000, 331362703/10000000⟩⟩,
⟨5174224, 6577728, 77295999/5000000, 156992001/10000000, ⟨58595822529990, 51225060955040, 79254211/2500000, 317016847/10000000, 157836249/5000000, 20639129/625000⟩⟩,
⟨6577728, 8361931, 78495999/5000000, 159392001/10000000, ⟨51969832915327, 51225060955040, 78954211/2500000, 315816847/10000000, 157836249/5000000, 164542547/5000000⟩⟩,
⟨8361931, 10630098, 79695999/5000000, 161792001/10000000, ⟨46093106208994, 46093106208994, 78654211/2500000, 314616847/10000000, 78654211/2500000, 81973211/2500000⟩⟩,
⟨10630098, 13513503, 80895999/5000000, 164192001/10000000, ⟨40880917964665, 40880917964665, 78354211/2500000, 313416847/10000000, 78354211/2500000, 81673211/2500000⟩⟩,
⟨13513503, 17179029, 82095999/5000000, 166592001/10000000, ⟨36258121832661, 36258121832661, 78054211/2500000, 312216847/10000000, 78054211/2500000, 81373211/2500000⟩⟩,
⟨17179029, 21838827, 83295999/5000000, 168992001/10000000, ⟨32158068528537, 32158068528537, 77754211/2500000, 311016847/10000000, 77754211/2500000, 81073211/2500000⟩⟩,
⟨21838827, 25628100, 84495999/5000000, 170592001/10000000, ⟨29685639244806, 29685639244806, 77554211/2500000, 310216847/10000000, 77554211/2500000, 80873211/2500000⟩⟩,
⟨25628100, 32579701, 85295999/5000000, 172992001/10000000, ⟨26328799860326, 26328799860326, 77254211/2500000, 309016847/10000000, 77254211/2500000, 80573211/2500000⟩⟩,
⟨32579701, 41416917, 86495999/5000000, 175392001/10000000, ⟨23351550730680, 23351550730680, 76954211/2500000, 307816847/10000000, 76954211/2500000, 80273211/2500000⟩⟩,
⟨41416917, 52651221, 87695999/5000000, 177792001/10000000, ⟨20710967482624, 20710967482624, 76654211/2500000, 306616847/10000000, 76654211/2500000, 79973211/2500000⟩⟩,
⟨52651221, 66932820, 88895999/5000000, 180192001/10000000, ⟨18368980318984, 18368980318984, 76354211/2500000, 305416847/10000000, 76354211/2500000, 79673211/2500000⟩⟩,
⟨66932820, 99852035, 90095999/5000000, 184192001/10000000, ⟨15039249011425, 15039249011425, 75854211/2500000, 303416847/10000000, 75854211/2500000, 79173211/2500000⟩⟩,
⟨99852035, 174808212, 92095999/5000000, 189792001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨174808212, 456545991, 94895999/5000000, 199392001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨456545991, 2449623068, 99695999/5000000, 216192001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2449623068, 60095451894, 108095999/5000000, 248192001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨60095451894, 51225060955039, 124095999/5000000, 315672501/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨197756423/5000000,[]⟩,⟨194480001/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2390 bins0 (restrictWindow PackedActualS8Row220.row (220) (441/2)) (441/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨164259754383064416, 55035180933142, 396402253/10000000, 24775141/625000, 19774371/625000, 99244301/2500000⟩, ⟨291981207, 2432, 97460999/5000000, 194922001/10000000, 77964691/10000000, 6518839/500000⟩, 0, 1/20, 213459352460902948056929239165986732100768807920728187876066262773/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2432, 3350, 77964691/10000000, 40583579/5000000, ⟨2837976308105239, 55035180933143, 14232747/400000, 177909339/5000000, 19774371/625000, 22812023/625000⟩⟩,
⟨3350, 4614, 16233431/2000000, 42184253/5000000, ⟨2418200875128105, 55035180933143, 354218001/10000000, 88554501/2500000, 19774371/625000, 363642911/10000000⟩⟩,
⟨4614, 6002, 84368503/10000000, 43499241/5000000, ⟨2120230968206887, 55035180933143, 352903013/10000000, 44112877/1250000, 19774371/625000, 362529119/10000000⟩⟩,
⟨6002, 8077, 86998479/10000000, 89967759/10000000, ⟨1827705116685740, 55035180933143, 175709187/5000000, 351418377/10000000, 19774371/625000, 361265989/10000000⟩⟩,
⟨8077, 10268, 22491939/2500000, 92367877/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨10268, 13054, 46183937/5000000, 189537/20000, ⟨1437670511599129, 55035180933143, 349018003/10000000, 174509003/5000000, 19774371/625000, 89802759/2500000⟩⟩,
⟨13054, 16595, 94768497/10000000, 97168569/10000000, ⟨1275094994008989, 55035180933143, 347817969/10000000, 86954493/2500000, 19774371/625000, 44772221/1250000⟩⟩,
⟨16595, 21096, 48584283/5000000, 99568389/10000000, ⟨1130917984964961, 55035180933143, 346618059/10000000, 173309031/5000000, 19774371/625000, 89285161/2500000⟩⟩,
⟨21096, 26819, 49784193/5000000, 5098433/500000, ⟨1003020660780065, 55035180933143, 86354481/2500000, 345417927/10000000, 19774371/625000, 356099347/10000000⟩⟩,
⟨26819, 34094, 101968657/10000000, 815381/78125, ⟨889594707916588, 55035180933143, 344217869/10000000, 21513617/625000, 19774371/625000, 355054129/10000000⟩⟩,
⟨34094, 43342, 20873753/2000000, 13346097/1250000, ⟨788999440415583, 55035180933143, 171508933/5000000, 343017869/10000000, 19774371/625000, 354004953/10000000⟩⟩,
⟨43342, 55098, 106768773/10000000, 6823043/625000, ⟨699782780684564, 55035180933143, 341817909/10000000, 42727239/1250000, 19774371/625000, 1764759/50000⟩⟩,
⟨55098, 64658, 21833737/2000000, 110768673/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨64658, 82197, 11076867/1000000, 56584371/5000000, ⟨572932139772705, 55035180933143, 169908941/5000000, 67963577/2000000, 19774371/625000, 43898437/1250000⟩⟩,
⟨82197, 104493, 113168739/10000000, 23113751/2000000, ⟨508144898792513, 55035180933143, 84654469/2500000, 338617879/10000000, 19774371/625000, 175061761/5000000⟩⟩,
⟨104493, 132837, 7223047/625000, 58984391/5000000, ⟨450683480554271, 55035180933143, 168708931/5000000, 67483573/2000000, 19774371/625000, 174527737/5000000⟩⟩,
⟨132837, 168869, 117968779/10000000, 120368787/10000000, ⟨399720298714402, 55035180933143, 16810893/500000, 336217863/10000000, 19774371/625000, 347983357/10000000⟩⟩,
⟨168869, 214674, 7523049/625000, 3069219/250000, ⟨354520574842700, 55035180933143, 335017873/10000000, 83754469/2500000, 19774371/625000, 173453579/5000000⟩⟩,
⟨214674, 272905, 122768757/10000000, 15646099/1250000, ⟨314431047688798, 55035180933143, 166908929/5000000, 333817861/10000000, 19774371/625000, 172913413/5000000⟩⟩,
⟨272905, 346930, 125168789/10000000, 25513757/2000000, ⟨278875422359418, 55035180933143, 332617861/10000000, 41577233/1250000, 19774371/625000, 86185597/2500000⟩⟩,
⟨346930, 441035, 63784391/5000000, 129968797/10000000, ⟨247340162132863, 55035180933143, 66283571/2000000, 165708929/5000000, 19774371/625000, 68730761/2000000⟩⟩,
⟨441035, 560665, 64984397/5000000, 13236879/1000000, ⟨219371116808107, 55035180933143, 330217859/10000000, 165108931/5000000, 19774371/625000, 8564027/250000⟩⟩,
⟨560665, 712745, 132368787/10000000, 134768791/10000000, ⟨194564713737621, 55035180933143, 164508929/5000000, 329017861/10000000, 19774371/625000, 68292837/2000000⟩⟩,
⟨712745, 906077, 33692197/2500000, 137168797/10000000, ⟨172563370945980, 55035180933143, 65563571/2000000, 163908929/5000000, 19774371/625000, 85090777/2500000⟩⟩,
⟨906077, 1151850, 68584397/5000000, 139568801/10000000, ⟨153049954834105, 55035180933143, 326617853/10000000, 2551702/78125, 19774371/625000, 169628919/5000000⟩⟩,
⟨1151850, 1464288, 69784399/5000000, 70984399/5000000, ⟨135743148252943, 55035180933143, 65083571/2000000, 162708929/5000000, 19774371/625000, 338148363/10000000⟩⟩,
⟨1464288, 1861475, 28393759/2000000, 144368799/10000000, ⟨120393368314297, 55035180933143, 162108927/5000000, 324217857/10000000, 19774371/625000, 337034661/10000000⟩⟩,
⟨1861475, 2366399, 36092199/2500000, 146768801/10000000, ⟨106779327795253, 55035180933143, 323017853/10000000, 2523577/78125, 19774371/625000, 4198959/125000⟩⟩,
⟨2366399, 3008282, 73384399/5000000, 149168799/10000000, ⟨94704779343458, 55035180933143, 160908927/5000000, 321817857/10000000, 19774371/625000, 10462329/312500⟩⟩,
⟨3008282, 3824277, 37292199/2500000, 151568801/10000000, ⟨83995592574457, 55035180933143, 320617853/10000000, 2504827/78125, 19774371/625000, 10427127/312500⟩⟩,
⟨3824277, 4861608, 75784399/5000000, 192461/12500, ⟨74497414443279, 55035180933143, 159708927/5000000, 319417857/10000000, 19774371/625000, 332537319/10000000⟩⟩,
⟨4861608, 6180316, 153968797/10000000, 156368801/10000000, ⟨66073274216390, 55035180933143, 318217853/10000000, 2486077/78125, 19774371/625000, 10356321/312500⟩⟩,
⟨6180316, 7856721, 78184399/5000000, 158768801/10000000, ⟨58601738952723, 55035180933143, 317017853/10000000, 2476702/78125, 19774371/625000, 2580179/78125⟩⟩,
⟨7856721, 9987850, 79384399/5000000, 161168801/10000000, ⟨51975079632596, 51975079632596, 315817853/10000000, 2467327/78125, 315817853/10000000, 329093853/10000000⟩⟩,
⟨9987850, 12697046, 80584399/5000000, 163568801/10000000, ⟨46097760010358, 46097760010358, 314617853/10000000, 2457952/78125, 314617853/10000000, 327893853/10000000⟩⟩,
⟨12697046, 16141110, 81784399/5000000, 165968801/10000000, ⟨40885044096442, 40885044096442, 313417853/10000000, 2448577/78125, 313417853/10000000, 326693853/10000000⟩⟩,
⟨16141110, 20519372, 82984399/5000000, 168368801/10000000, ⟨36261781494573, 36261781494573, 312217853/10000000, 2439202/78125, 312217853/10000000, 325493853/10000000⟩⟩,
⟨20519372, 26085234, 84184399/5000000, 170768801/10000000, ⟨32161315215010, 32161315215010, 311017853/10000000, 2429827/78125, 311017853/10000000, 324293853/10000000⟩⟩,
⟨26085234, 33160832, 85384399/5000000, 173168801/10000000, ⟨28524527545981, 28524527545981, 309817853/10000000, 2420452/78125, 309817853/10000000, 323093853/10000000⟩⟩,
⟨33160832, 42155680, 86584399/5000000, 175568801/10000000, ⟨25298986279384, 25298986279384, 308617853/10000000, 2411077/78125, 308617853/10000000, 321893853/10000000⟩⟩,
⟨42155680, 53590372, 87784399/5000000, 177968801/10000000, ⟨22438188039221, 22438188039221, 307417853/10000000, 2401702/78125, 307417853/10000000, 320693853/10000000⟩⟩,
⟨53590372, 68126716, 88984399/5000000, 180368801/10000000, ⟨19900887369902, 19900887369902, 306217853/10000000, 2392327/78125, 306217853/10000000, 319493853/10000000⟩⟩,
⟨68126716, 101633117, 90184399/5000000, 184368801/10000000, ⟨16293468543198, 16293468543198, 304217853/10000000, 2376702/78125, 304217853/10000000, 317493853/10000000⟩⟩,
⟨101633117, 177926303, 92184399/5000000, 189968801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨177926303, 464689500, 94984399/5000000, 199568801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨464689500, 2493317524, 99784399/5000000, 216368801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2493317524, 61167387472, 108184399/5000000, 248368801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨61167387472, 55035180933142, 124184399/5000000, 316389939/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨24775141/625000,[]⟩,⟨194922001/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2432 bins1 (restrictWindow PackedActualS8Row220.row (441/2) (221)) (221) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨179538555978040544, 59128697631071, 198645831/5000000, 79458333/2000000, 317107373/10000000, 99461977/2500000⟩, ⟨305176238, 2476, 97681999/5000000, 195364001/10000000, 15628799/2000000, 32672077/2500000⟩, 0, 1/20, 71469716841821211498843604213992708476113673532988512089096607473/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2476, 3410, 15628799/2000000, 81344677/10000000, ⟨3074542766123927, 59128697631072, 89154831/2500000, 356619327/10000000, 317107373/10000000, 182894333/5000000⟩⟩,
⟨3410, 4335, 40672337/5000000, 8374477/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4335, 5511, 83744767/10000000, 17229003/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5511, 7006, 21536253/2500000, 11068153/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7006, 8906, 88545221/10000000, 45472403/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨8906, 11322, 90944803/10000000, 11668129/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨11322, 14393, 93345029/10000000, 47872487/5000000, ⟨1496518414479695, 59128697631072, 43677397/1250000, 349419179/10000000, 317107373/10000000, 89915791/2500000⟩⟩,
⟨14393, 18298, 95744971/10000000, 1533523/156250, ⟨1327259725189773, 59128697631072, 348218927/10000000, 34821893/1000000, 317107373/10000000, 179314157/5000000⟩⟩,
⟨18298, 23261, 98145469/10000000, 12568167/1250000, ⟨1177181795114346, 59128697631072, 69403799/2000000, 173509499/5000000, 317107373/10000000, 178794889/5000000⟩⟩,
⟨23261, 29571, 100545333/10000000, 12868187/1250000, ⟨1044058232572466, 59128697631072, 69163783/2000000, 172909459/5000000, 317107373/10000000, 356547141/10000000⟩⟩,
⟨29571, 37592, 102945493/10000000, 105345467/10000000, ⟨925997921449408, 59128697631072, 34461893/1000000, 344618933/10000000, 317107373/10000000, 1777503/50000⟩⟩,
⟨37592, 47789, 13168183/1250000, 107745509/10000000, ⟨821284745641502, 59128697631072, 85854727/2500000, 343418911/10000000, 317107373/10000000, 88612507/2500000⟩⟩,
⟨47789, 59868, 53872753/5000000, 859367/78125, ⟨733770677669460, 59128697631072, 13691687/400000, 171146089/5000000, 317107373/10000000, 176729983/5000000⟩⟩,
⟨59868, 71293, 109998973/10000000, 873012/78125, ⟨672410184525320, 59128697631072, 68283779/2000000, 170709449/5000000, 317107373/10000000, 88172543/2500000⟩⟩,
⟨71293, 89997, 111745533/10000000, 57037659/5000000, ⟨598471827873647, 59128697631072, 85063501/2500000, 340254007/10000000, 317107373/10000000, 175829999/5000000⟩⟩,
⟨89997, 106357, 22815063/2000000, 3617049/312500, ⟨550522012063589, 59128697631072, 339418879/10000000, 169709441/5000000, 317107373/10000000, 175459553/5000000⟩⟩,
⟨106357, 135206, 23149113/2000000, 2362911/200000, ⟨488269667336005, 59128697631072, 42277361/1250000, 338218891/10000000, 317107373/10000000, 87462769/2500000⟩⟩,
⟨135206, 171881, 118145547/10000000, 60272789/5000000, ⟨433055732606856, 59128697631072, 168509437/5000000, 337018877/10000000, 317107373/10000000, 69755791/2000000⟩⟩,
⟨171881, 218504, 4821823/400000, 122945597/10000000, ⟨384085606135602, 59128697631072, 20988679/625000, 335818867/10000000, 317107373/10000000, 10865711/312500⟩⟩,
⟨218504, 277773, 61472797/5000000, 125345597/10000000, ⟨340653388456644, 59128697631072, 66923773/2000000, 83654717/2500000, 317107373/10000000, 346622459/10000000⟩⟩,
⟨277773, 353118, 62672797/5000000, 127745577/10000000, ⟨302132747344935, 59128697631072, 166709437/5000000, 333418877/10000000, 317107373/10000000, 345538061/10000000⟩⟩,
⟨353118, 448902, 63872787/5000000, 81341/6250, ⟨267967397055411, 59128697631072, 332218863/10000000, 166109433/5000000, 317107373/10000000, 172224759/5000000⟩⟩,
⟨448902, 570666, 130145597/10000000, 26509119/2000000, ⟨237665820393825, 59128697631072, 66203773/2000000, 82754717/2500000, 317107373/10000000, 68671369/2000000⟩⟩,
⟨570666, 725459, 16568199/1250000, 84341/6250, ⟨210790624927571, 59128697631072, 329818863/10000000, 164909433/5000000, 317107373/10000000, 342260013/10000000⟩⟩,
⟨725459, 922239, 134945597/10000000, 68672799/5000000, ⟨186954527037599, 59128697631072, 20538679/625000, 328618867/10000000, 317107373/10000000, 341159013/10000000⟩⟩,
⟨922239, 1172395, 27469119/2000000, 69872797/5000000, ⟨165813829316695, 59128697631072, 163709433/5000000, 327418869/10000000, 317107373/10000000, 340053829/10000000⟩⟩,
⟨1172395, 1490407, 139745591/10000000, 142145599/10000000, ⟨147063631856216, 59128697631072, 326218863/10000000, 163109433/5000000, 317107373/10000000, 169472221/5000000⟩⟩,
⟨1490407, 1894679, 35536399/2500000, 144545601/10000000, ⟨130433727937358, 59128697631072, 162509431/5000000, 65003773/2000000, 317107373/10000000, 337830843/10000000⟩⟩,
⟨1894679, 2408609, 72272799/5000000, 146945601/10000000, ⟨115684340599029, 59128697631072, 161909431/5000000, 64763773/2000000, 317107373/10000000, 67342603/2000000⟩⟩,
⟨2408609, 3061942, 73472799/5000000, 149345601/10000000, ⟨102602808309917, 59128697631072, 322618863/10000000, 161309433/5000000, 317107373/10000000, 67118189/2000000⟩⟩,
⟨3061942, 3892491, 74672799/5000000, 94841/6250, ⟨91000529493105, 59128697631072, 321418863/10000000, 160709433/5000000, 317107373/10000000, 41808077/1250000⟩⟩,
⟨3892491, 4948326, 151745597/10000000, 96341/6250, ⟨80710228351388, 59128697631072, 320218863/10000000, 160109433/5000000, 317107373/10000000, 83333503/2500000⟩⟩,
⟨4948326, 6290555, 154145597/10000000, 97841/6250, ⟨71583552245848, 59128697631072, 319018863/10000000, 159509433/5000000, 317107373/10000000, 4152489/125000⟩⟩,
⟨6290555, 7996863, 156545597/10000000, 99341/6250, ⟨63488914224006, 59128697631072, 317818863/10000000, 158909433/5000000, 317107373/10000000, 165529961/5000000⟩⟩,
⟨7996863, 10166006, 158945597/10000000, 161345601/10000000, ⟨56309613574945, 56309613574945, 158309431/5000000, 63323773/2000000, 158309431/5000000, 164947431/5000000⟩⟩,
⟨10166006, 12923526, 80672799/5000000, 163745601/10000000, ⟨49942148009399, 49942148009399, 315418863/10000000, 157709433/5000000, 315418863/10000000, 328694863/10000000⟩⟩,
⟨12923526, 16429022, 81872799/5000000, 166145601/10000000, ⟨44294710977148, 44294710977148, 157109431/5000000, 62843773/2000000, 157109431/5000000, 163747431/5000000⟩⟩,
⟨16429022, 20885381, 83072799/5000000, 168545601/10000000, ⟨39285883706357, 39285883706357, 156509431/5000000, 62603773/2000000, 156509431/5000000, 163147431/5000000⟩⟩,
⟨20885381, 26550522, 84272799/5000000, 170945601/10000000, ⟨34843453691664, 34843453691664, 155909431/5000000, 62363773/2000000, 155909431/5000000, 162547431/5000000⟩⟩,
⟨26550522, 33752329, 85472799/5000000, 173345601/10000000, ⟨30903370951195, 30903370951195, 155309431/5000000, 62123773/2000000, 155309431/5000000, 161947431/5000000⟩⟩,
⟨33752329, 42907620, 86672799/5000000, 175745601/10000000, ⟨27408831120369, 27408831120369, 154709431/5000000, 61883773/2000000, 154709431/5000000, 161347431/5000000⟩⟩,
⟨42907620, 54546275, 87872799/5000000, 178145601/10000000, ⟨24309452571318, 24309452571318, 154109431/5000000, 61643773/2000000, 154109431/5000000, 160747431/5000000⟩⟩,
⟨54546275, 69341906, 89072799/5000000, 180545601/10000000, ⟨21560550251567, 21560550251567, 153509431/5000000, 61403773/2000000, 153509431/5000000, 160147431/5000000⟩⟩,
⟨69341906, 103445969, 90272799/5000000, 184545601/10000000, ⟨17652285454852, 17652285454852, 152509431/5000000, 61003773/2000000, 152509431/5000000, 159147431/5000000⟩⟩,
⟨103445969, 181100013, 92272799/5000000, 190145601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨181100013, 472978267, 95072799/5000000, 199745601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨472978267, 2749156570, 99872799/5000000, 217345601/10000000, ⟨3424191072126, 3424191072126, 144309431/5000000, 57723773/2000000, 144309431/5000000, 150947431/5000000⟩⟩,
⟨2749156570, 67443766586, 108672799/5000000, 249345601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨67443766586, 59128697631071, 124672799/5000000, 19819211/625000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨79458333/2000000,[]⟩,⟨195364001/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2476 bins2 (restrictWindow PackedActualS8Row220.row (221) (443/2)) (443/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨196238532096596192, 63526690096538, 24886317/625000, 15927243/400000, 317824811/10000000, 398718611/10000000⟩, ⟨318967571, 2520, 97902999/5000000, 195806001/10000000, 3916007/500000, 4093559/312500⟩, 0, 1/20, 299115520505576456200274107375675202773281067332597636493512440191/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2520, 3471, 3916007/500000, 40760991/5000000, ⟨3330864606382166, 63526690096539, 178710041/5000000, 71484017/2000000, 317824811/10000000, 11455783/312500⟩⟩,
⟨3471, 4412, 81521979/10000000, 16784167/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4412, 5609, 1311263/156250, 86321279/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5609, 7131, 21580319/2500000, 88722069/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7131, 9065, 44361033/5000000, 91121763/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9065, 11524, 569511/62500, 5845117/625000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨11524, 14650, 93521869/10000000, 47960979/5000000, ⟨1621307808170290, 63526690096539, 175110047/5000000, 350220097/10000000, 317824811/10000000, 360459047/10000000⟩⟩,
⟨14650, 18624, 19184391/2000000, 19664413/2000000, ⟨1437963310205768, 63526690096539, 8725501/250000, 349020043/10000000, 317824811/10000000, 359424289/10000000⟩⟩,
⟨18624, 23676, 49161031/5000000, 100722173/10000000, ⟨1275352156784108, 63526690096539, 173909993/5000000, 347819989/10000000, 317824811/10000000, 358385579/10000000⟩⟩,
⟨23676, 30098, 10072217/1000000, 51561071/5000000, ⟨1131137674797097, 63526690096539, 173310001/5000000, 69324001/2000000, 317824811/10000000, 357342967/10000000⟩⟩,
⟨30098, 38263, 103122139/10000000, 26380597/2500000, ⟨1003216757076371, 63526690096539, 172709939/5000000, 345419881/10000000, 317824811/10000000, 178148127/5000000⟩⟩,
⟨38263, 48641, 21104477/2000000, 53961111/5000000, ⟨889780818404640, 63526690096539, 344219961/10000000, 86054991/2500000, 317824811/10000000, 355245733/10000000⟩⟩,
⟨48641, 59868, 107922219/10000000, 859367/78125, ⟨802023163754261, 63526690096539, 68636317/2000000, 85795397/2500000, 317824811/10000000, 354333409/10000000⟩⟩,
⟨59868, 72565, 109998973/10000000, 111922381/10000000, ⟨728485122486738, 63526690096539, 171109941/5000000, 68443977/2000000, 317824811/10000000, 35348577/1000000⟩⟩,
⟨72565, 89997, 55961189/5000000, 57037659/5000000, ⟨654139342735139, 63526690096539, 170571707/5000000, 341143417/10000000, 317824811/10000000, 35253391/1000000⟩⟩,
⟨89997, 108254, 22815063/2000000, 115922357/10000000, ⟨596433886936593, 63526690096539, 170109947/5000000, 340219897/10000000, 317824811/10000000, 21982169/625000⟩⟩,
⟨108254, 127037, 57961177/5000000, 58761169/5000000, ⟨550578403279387, 63526690096539, 339419903/10000000, 169709953/5000000, 317824811/10000000, 2742212/78125⟩⟩,
⟨127037, 161496, 23504467/2000000, 59961179/5000000, ⟨488318751531617, 63526690096539, 338219893/10000000, 42277487/1250000, 317824811/10000000, 17496619/500000⟩⟩,
⟨161496, 205302, 23984471/2000000, 978579/80000, ⟨433099514122525, 63526690096539, 67403977/2000000, 21063743/625000, 317824811/10000000, 69771511/2000000⟩⟩,
⟨205302, 260990, 30580593/2500000, 997779/80000, ⟨384124805099869, 63526690096539, 67163977/2000000, 20988743/625000, 317824811/10000000, 86944663/2500000⟩⟩,
⟨260990, 331784, 31180593/2500000, 31780599/2500000, ⟨340687788582314, 63526690096539, 167309937/5000000, 334619877/10000000, 317824811/10000000, 8667391/250000⟩⟩,
⟨331784, 421780, 127122393/10000000, 129522393/10000000, ⟨302163008115513, 63526690096539, 83354969/2500000, 333419879/10000000, 317824811/10000000, 345608527/10000000⟩⟩,
⟨421780, 536187, 12952239/1000000, 8245149/625000, ⟨267994663730138, 63526690096539, 8305497/250000, 332219883/10000000, 317824811/10000000, 43064661/1250000⟩⟩,
⟨536187, 681628, 131922381/10000000, 26864479/2000000, ⟨237689816594293, 63526690096539, 2648159/80000, 165509939/5000000, 317824811/10000000, 3434219/100000⟩⟩,
⟨681628, 866519, 16790299/1250000, 27344479/2000000, ⟨210811957863283, 63526690096539, 2638559/80000, 164909939/5000000, 317824811/10000000, 342322361/10000000⟩⟩,
⟨866519, 1101562, 17090299/1250000, 139122399/10000000, ⟨186973394905382, 63526690096539, 328619873/10000000, 82154969/2500000, 317824811/10000000, 341218649/10000000⟩⟩,
⟨1101562, 1400360, 34780599/2500000, 141522401/10000000, ⟨165830510647905, 63526690096539, 10231871/312500, 2619359/80000, 317824811/10000000, 170055377/5000000⟩⟩,
⟨1400360, 1780206, 70761199/5000000, 71961199/5000000, ⟨147078487933142, 63526690096539, 326219873/10000000, 81554969/2500000, 317824811/10000000, 169499331/5000000⟩⟩,
⟨1780206, 2263086, 28784479/2000000, 146322401/10000000, ⟨130446898445323, 63526690096539, 10156871/312500, 2600159/80000, 317824811/10000000, 337882353/10000000⟩⟩,
⟨2263086, 2876946, 73161199/5000000, 185903/12500, ⟨115696023246220, 63526690096539, 10119371/312500, 2590559/80000, 317824811/10000000, 336761817/10000000⟩⟩,
⟨2876946, 3657315, 148722397/10000000, 188903/12500, ⟨102613169680765, 63526690096539, 10081871/312500, 2580959/80000, 317824811/10000000, 167818519/5000000⟩⟩,
⟨3657315, 4649359, 151122397/10000000, 153522401/10000000, ⟨91009713216270, 63526690096539, 10044371/312500, 2571359/80000, 317824811/10000000, 334507999/10000000⟩⟩,
⟨4649359, 5910494, 76761199/5000000, 155922401/10000000, ⟨80718372394509, 63526690096539, 10006871/312500, 2561759/80000, 317824811/10000000, 333374687/10000000⟩⟩,
⟨5910494, 7513710, 77961199/5000000, 158322401/10000000, ⟨71590776360426, 63526690096539, 9969371/312500, 2552159/80000, 317824811/10000000, 66447417/2000000⟩⟩,
⟨7513710, 9551798, 79161199/5000000, 160722401/10000000, ⟨63495320817294, 63495320817294, 9931871/312500, 2542559/80000, 9931871/312500, 5173373/156250⟩⟩,
⟨9551798, 12142715, 80361199/5000000, 163122401/10000000, ⟨56315297881046, 56315297881046, 9894371/312500, 2532959/80000, 9894371/312500, 5154623/156250⟩⟩,
⟨12142715, 15436416, 81561199/5000000, 165522401/10000000, ⟨49947188794919, 49947188794919, 9856871/312500, 2523359/80000, 9856871/312500, 5135873/156250⟩⟩,
⟨15436416, 19623531, 82761199/5000000, 167922401/10000000, ⟨44299182187265, 44299182187265, 9819371/312500, 2513759/80000, 9819371/312500, 5117123/156250⟩⟩,
⟨19623531, 24946397, 83961199/5000000, 170322401/10000000, ⟨39289850098409, 39289850098409, 9781871/312500, 2504159/80000, 9781871/312500, 5098373/156250⟩⟩,
⟨24946397, 29274869, 85161199/5000000, 171922401/10000000, ⟨36269102297803, 36269102297803, 9756871/312500, 2497759/80000, 9756871/312500, 5085873/156250⟩⟩,
⟨29274869, 37215652, 85961199/5000000, 174322401/10000000, ⟨32167808197121, 32167808197121, 9719371/312500, 2488159/80000, 9719371/312500, 5067123/156250⟩⟩,
⟨37215652, 47310366, 87161199/5000000, 176722401/10000000, ⟨28530286489497, 28530286489497, 9681871/312500, 2478559/80000, 9681871/312500, 5048373/156250⟩⟩,
⟨47310366, 60143263, 88361199/5000000, 179122401/10000000, ⟨25304094064344, 25304094064344, 9644371/312500, 2468959/80000, 9644371/312500, 5029623/156250⟩⟩,
⟨60143263, 76457072, 89561199/5000000, 181522401/10000000, ⟨22442718156270, 22442718156270, 9606871/312500, 2459359/80000, 9606871/312500, 5010873/156250⟩⟩,
⟨76457072, 114060549, 90761199/5000000, 185522401/10000000, ⟨18374543482342, 18374543482342, 9544371/312500, 2443359/80000, 9544371/312500, 4979623/156250⟩⟩,
⟨114060549, 199682667, 92761199/5000000, 191122401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨199682667, 521510517, 95561199/5000000, 200722401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨521510517, 2798193871, 100361199/5000000, 217522401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2798193871, 68646775642, 108761199/5000000, 249522401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨68646775642, 63526690096538, 124761199/5000000, 158912407/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨15927243/400000,[]⟩,⟨195806001/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2520 bins3 (restrictWindow PackedActualS8Row220.row (443/2) (222)) (222) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1)) (.split (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job7 entry :=
  priceJob pe _ _ _ 222 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 31).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row220.row 220 222) 222 entry=true
    exact (windowNode PackedActualS8Row220.row (220) (221) (222) entry (.split (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1)) (.split (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3)) (by decide +kernel) (windowNode PackedActualS8Row220.row (220) (441/2) (221) entry (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row220.row (221) (443/2) (222) entry (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon220J7K30End34MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon220J8K0End5MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨8899107166666666666666682017/32083029333333333333333388800, 893/3200, 393747553769/200000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨136472102597023216, 60397825891278, 78909793/2000000, 49318621/1250000, 317319741/10000000, 395878449/10000000⟩, ⟨279356695, 2390, 97239999/5000000, 194480001/10000000, 15558097/2000000, 130074707/10000000⟩, 0, 1/20, 38654474496878124921662631134718398067694675965563555975084016689/625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2390, 3291, 15558097/2000000, 80989469/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3291, 4533, 40494733/5000000, 42095697/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4533, 6242, 84191391/10000000, 87390561/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6242, 8597, 43695279/5000000, 90591687/10000000, ⟨1471873273268937, 60397825891279, 174626561/5000000, 111761/3200, 317319741/10000000, 179775803/5000000⟩⟩,
⟨8597, 11839, 22647921/2500000, 46895773/5000000, ⟨1254256534747977, 60397825891279, 43456649/1250000, 69530639/2000000, 317319741/10000000, 358169473/10000000⟩⟩,
⟨11839, 16304, 93791543/10000000, 96991659/10000000, ⟨1068800871742565, 60397825891279, 21628321/625000, 346053139/10000000, 317319741/10000000, 356780181/10000000⟩⟩,
⟨16304, 20727, 12123957/1250000, 49695963/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨20727, 26349, 99391923/10000000, 50895929/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨26349, 33496, 20358371/2000000, 20838363/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨33496, 42582, 26047953/2500000, 106591871/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨42582, 54133, 26647967/2500000, 54495997/5000000, ⟨586560528664285, 60397825891279, 42506621/1250000, 340052971/10000000, 317319741/10000000, 175753521/5000000⟩⟩,
⟨54133, 68816, 108991991/10000000, 111391917/10000000, ⟨520234524538214, 60397825891279, 338853007/10000000, 33885301/1000000, 317319741/10000000, 175220191/5000000⟩⟩,
⟨68816, 87483, 55695957/5000000, 113791999/10000000, ⟨461404736998166, 60397825891279, 168826483/5000000, 337652969/10000000, 317319741/10000000, 174684793/5000000⟩⟩,
⟨87483, 111212, 28447999/2500000, 116191937/10000000, ⟨409230559272455, 60397825891279, 336452997/10000000, 336453/10000, 317319741/10000000, 43536847/1250000⟩⟩,
⟨111212, 141379, 58095967/5000000, 118591997/10000000, ⟨362953868751126, 60397825891279, 335252967/10000000, 33525297/1000000, 317319741/10000000, 17360791/500000⟩⟩,
⟨141379, 179728, 59295997/5000000, 7562/625, ⟨321911144337193, 60397825891279, 66810593/2000000, 41756621/1250000, 317319741/10000000, 21633299/625000⟩⟩,
⟨179728, 228479, 120991997/10000000, 123391997/10000000, ⟨285509614762132, 60397825891279, 332852967/10000000, 33285297/1000000, 317319741/10000000, 2695669/78125⟩⟩,
⟨228479, 290453, 61695997/5000000, 31447993/2500000, ⟨253224632440153, 60397825891279, 331652979/10000000, 165826491/5000000, 317319741/10000000, 171977177/5000000⟩⟩,
⟨290453, 369239, 125791969/10000000, 32047999/2500000, ⟨224589836837147, 60397825891279, 41306621/1250000, 330452971/10000000, 317319741/10000000, 85714727/2500000⟩⟩,
⟨369239, 469395, 128191993/10000000, 130592001/10000000, ⟨199193266310612, 60397825891279, 65850593/2000000, 41156621/1250000, 317319741/10000000, 170879653/5000000⟩⟩,
⟨469395, 596718, 65295999/5000000, 132992001/10000000, ⟨176668577994592, 60397825891279, 65610593/2000000, 41006621/1250000, 317319741/10000000, 340655531/10000000⟩⟩,
⟨596718, 758577, 66495999/5000000, 135391997/10000000, ⟨156690998218774, 60397825891279, 326852967/10000000, 32685297/1000000, 317319741/10000000, 67909513/2000000⟩⟩,
⟨758577, 964340, 67695997/5000000, 68895997/5000000, ⟨138972474992918, 60397825891279, 325652969/10000000, 81413243/2500000, 317319741/10000000, 169217697/5000000⟩⟩,
⟨964340, 1225917, 137791991/10000000, 70095999/5000000, ⟨123257498332016, 60397825891279, 162226483/5000000, 324452969/10000000, 317319741/10000000, 337318997/10000000⟩⟩,
⟨1225917, 1558446, 28038399/2000000, 142591999/10000000, ⟨109319592306747, 60397825891279, 161626483/5000000, 323252969/10000000, 317319741/10000000, 168099183/5000000⟩⟩,
⟨1558446, 1981173, 35647999/2500000, 72495999/5000000, ⟨96957784302194, 60397825891279, 161026483/5000000, 322052969/10000000, 317319741/10000000, 67014697/2000000⟩⟩,
⟨1981173, 2518565, 28998399/2000000, 9212/625, ⟨85993831739047, 60397825891279, 64170593/2000000, 40106621/1250000, 317319741/10000000, 166972169/5000000⟩⟩,
⟨2518565, 3201724, 147391997/10000000, 149792001/10000000, ⟨76269682230586, 60397825891279, 63930593/2000000, 39956621/1250000, 317319741/10000000, 33281091/1000000⟩⟩,
⟨3201724, 4070189, 74895999/5000000, 152192001/10000000, ⟨67645139162268, 60397825891279, 63690593/2000000, 39806621/1250000, 317319741/10000000, 165836593/5000000⟩⟩,
⟨4070189, 5174224, 76095999/5000000, 154592001/10000000, ⟨59995858152650, 59995858152650, 63450593/2000000, 39656621/1250000, 63450593/2000000, 66105793/2000000⟩⟩,
⟨5174224, 6577728, 77295999/5000000, 156992001/10000000, ⟨53211552162143, 53211552162143, 63210593/2000000, 39506621/1250000, 63210593/2000000, 65865793/2000000⟩⟩,
⟨6577728, 8361931, 78495999/5000000, 159392001/10000000, ⟨47194413451853, 47194413451853, 62970593/2000000, 39356621/1250000, 62970593/2000000, 65625793/2000000⟩⟩,
⟨8361931, 10630098, 79695999/5000000, 161792001/10000000, ⟨41857689156932, 41857689156932, 62730593/2000000, 39206621/1250000, 62730593/2000000, 65385793/2000000⟩⟩,
⟨10630098, 13513503, 80895999/5000000, 164192001/10000000, ⟨37124440016175, 37124440016175, 62490593/2000000, 39056621/1250000, 62490593/2000000, 65145793/2000000⟩⟩,
⟨13513503, 17179029, 82095999/5000000, 166592001/10000000, ⟨32926424750033, 32926424750033, 62250593/2000000, 38906621/1250000, 62250593/2000000, 64905793/2000000⟩⟩,
⟨17179029, 21838827, 83295999/5000000, 168992001/10000000, ⟨29203118363331, 29203118363331, 62010593/2000000, 38756621/1250000, 62010593/2000000, 64665793/2000000⟩⟩,
⟨21838827, 27762590, 84495999/5000000, 171392001/10000000, ⟨25900842617213, 25900842617213, 61770593/2000000, 38606621/1250000, 61770593/2000000, 64425793/2000000⟩⟩,
⟨27762590, 35293169, 85695999/5000000, 173792001/10000000, ⟨22971986628550, 22971986628550, 61530593/2000000, 38456621/1250000, 61530593/2000000, 64185793/2000000⟩⟩,
⟨35293169, 44866411, 86895999/5000000, 176192001/10000000, ⟨20374324436331, 20374324436331, 61290593/2000000, 38306621/1250000, 61290593/2000000, 63945793/2000000⟩⟩,
⟨44866411, 57036387, 88095999/5000000, 178592001/10000000, ⟨18070404704983, 18070404704983, 61050593/2000000, 38156621/1250000, 61050593/2000000, 63705793/2000000⟩⟩,
⟨57036387, 85088291, 89295999/5000000, 182592001/10000000, ⟨14794796034349, 14794796034349, 60650593/2000000, 37906621/1250000, 60650593/2000000, 63305793/2000000⟩⟩,
⟨85088291, 148961732, 91295999/5000000, 188192001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨148961732, 389042830, 94095999/5000000, 197792001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨389042830, 2261287096, 98895999/5000000, 215392001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2261287096, 60095451894, 107695999/5000000, 248192001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨60095451894, 60397825891278, 124095999/5000000, 4958121/156250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨49318621/1250000,[]⟩,⟨194480001/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2390 bins0 (restrictWindow PackedActualS8Row220.row (220) (441/2)) (441/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨149133531944879584, 64914513823650, 395436183/10000000, 197718093/5000000, 159020461/5000000, 198374153/5000000⟩, ⟨291981207, 2432, 97460999/5000000, 194922001/10000000, 77964691/10000000, 6518839/500000⟩, 0, 1/20, 103582624417969563092112997235806935693917091125479105149077475201/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2432, 3350, 77964691/10000000, 40583579/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3350, 4614, 16233431/2000000, 42184253/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4614, 6354, 84368503/10000000, 218921/25000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6354, 8750, 87568397/10000000, 90768091/10000000, ⟨1594304518334790, 64914513823651, 175026069/5000000, 350052141/10000000, 159020461/5000000, 2882771/80000⟩⟩,
⟨8750, 12050, 11346011/1250000, 93968201/10000000, ⟨1358569248333914, 64914513823651, 87113021/2500000, 348452087/10000000, 159020461/5000000, 358964011/10000000⟩⟩,
⟨12050, 16595, 46984099/5000000, 97168569/10000000, ⟨1157675053977808, 64914513823651, 3468519/100000, 346851903/10000000, 159020461/5000000, 357574499/10000000⟩⟩,
⟨16595, 22853, 48584283/5000000, 50184189/5000000, ⟨986515001140436, 64914513823651, 69050399/2000000, 172625999/5000000, 159020461/5000000, 356178163/10000000⟩⟩,
⟨22853, 29053, 802947/80000, 25692193/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨29053, 36933, 102768769/10000000, 105168609/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨36933, 46951, 52584303/5000000, 107568599/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨46951, 59874, 26892149/2500000, 54999989/5000000, ⟨609475380148970, 64914513823651, 68087239/2000000, 170218099/5000000, 159020461/5000000, 175966081/5000000⟩⟩,
⟨59874, 75877, 4399999/400000, 11236869/1000000, ⟨541402463582221, 64914513823651, 339251839/10000000, 169625921/5000000, 159020461/5000000, 87719497/2500000⟩⟩,
⟨75877, 96459, 112368687/10000000, 22953747/2000000, ⟨480179843578907, 64914513823651, 338051817/10000000, 16902591/500000, 159020461/5000000, 349805837/10000000⟩⟩,
⟨96459, 122624, 28692183/2500000, 58584391/5000000, ⟨425880312489163, 64914513823651, 336851793/10000000, 84212949/2500000, 159020461/5000000, 34872961/1000000⟩⟩,
⟨122624, 155885, 117168779/10000000, 5978437/500000, ⟨377722747280409, 64914513823651, 167825907/5000000, 335651817/10000000, 159020461/5000000, 347649337/10000000⟩⟩,
⟨155885, 198169, 119568737/10000000, 30492189/2500000, ⟨335009748249081, 64914513823651, 167225903/5000000, 334451809/10000000, 159020461/5000000, 346564937/10000000⟩⟩,
⟨198169, 251923, 121968753/10000000, 124368789/10000000, ⟨297126504447858, 64914513823651, 33325179/1000000, 333251793/10000000, 159020461/5000000, 172738207/5000000⟩⟩,
⟨251923, 320257, 62184393/5000000, 15846099/1250000, ⟨263527527817091, 64914513823651, 83012947/2500000, 332051791/10000000, 159020461/5000000, 13775351/400000⟩⟩,
⟨320257, 407126, 126768789/10000000, 129168781/10000000, ⟨233728076110381, 64914513823651, 330851793/10000000, 82712949/2500000, 159020461/5000000, 171643499/5000000⟩⟩,
⟨407126, 517559, 64584389/5000000, 13156879/1000000, ⟨207298123540609, 64914513823651, 329651789/10000000, 20603237/625000, 159020461/5000000, 42773257/1250000⟩⟩,
⟨517559, 657947, 131568787/10000000, 66984399/5000000, ⟨183856863877019, 64914513823651, 65690357/2000000, 82112947/2500000, 159020461/5000000, 170540471/5000000⟩⟩,
⟨657947, 836414, 26793759/2000000, 136368791/10000000, ⟨163066465050543, 64914513823651, 81812947/2500000, 327251791/10000000, 159020461/5000000, 339971647/10000000⟩⟩,
⟨836414, 1063291, 34092197/2500000, 27753759/2000000, ⟨144626952296329, 64914513823651, 326051787/10000000, 32605179/1000000, 159020461/5000000, 84714537/2500000⟩⟩,
⟨1063291, 1351708, 17346099/1250000, 141168797/10000000, ⟨128272589267065, 64914513823651, 162425893/5000000, 324851789/10000000, 159020461/5000000, 21108777/625000⟩⟩,
⟨1351708, 1718358, 70584397/5000000, 143568799/10000000, ⟨113767569188897, 64914513823651, 64730357/2000000, 80912947/2500000, 159020461/5000000, 168309243/5000000⟩⟩,
⟨1718358, 2184461, 35892199/2500000, 72984399/5000000, ⟨100902785554663, 64914513823651, 64490357/2000000, 80612947/2500000, 159020461/5000000, 67098459/2000000⟩⟩,
⟨2184461, 2776995, 29193759/2000000, 148368801/10000000, ⟨89492729580980, 64914513823651, 40156473/1250000, 321251787/10000000, 159020461/5000000, 167180921/5000000⟩⟩,
⟨2776995, 3530252, 74184399/5000000, 188461/12500, ⟨79372936808319, 64914513823651, 40006473/1250000, 320051787/10000000, 159020461/5000000, 166613557/5000000⟩⟩,
⟨3530252, 4487830, 150768797/10000000, 191461/12500, ⟨70397478643598, 64914513823651, 39856473/1250000, 318851787/10000000, 159020461/5000000, 66417619/2000000⟩⟩,
⟨4487830, 5705150, 153168797/10000000, 194461/12500, ⟨62436962908863, 62436962908863, 39706473/1250000, 317651787/10000000, 39706473/1250000, 41365973/1250000⟩⟩,
⟨5705150, 7252668, 155568797/10000000, 157968801/10000000, ⟨55376614936172, 55376614936172, 39556473/1250000, 316451787/10000000, 39556473/1250000, 41215973/1250000⟩⟩,
⟨7252668, 9219948, 78984399/5000000, 160368801/10000000, ⟨49114651589840, 49114651589840, 39406473/1250000, 315251787/10000000, 39406473/1250000, 41065973/1250000⟩⟩,
⟨9219948, 11720851, 80184399/5000000, 162768801/10000000, ⟨43560788350640, 43560788350640, 39256473/1250000, 314051787/10000000, 39256473/1250000, 40915973/1250000⟩⟩,
⟨11720851, 14900122, 81384399/5000000, 165168801/10000000, ⟨38634953265368, 38634953265368, 39106473/1250000, 312851787/10000000, 39106473/1250000, 40765973/1250000⟩⟩,
⟨14900122, 18941768, 82584399/5000000, 167568801/10000000, ⟨34266129109071, 34266129109071, 311651783/10000000, 155825893/5000000, 311651783/10000000, 324927783/10000000⟩⟩,
⟨18941768, 24079706, 83784399/5000000, 169968801/10000000, ⟨30391330494145, 30391330494145, 38806473/1250000, 310451787/10000000, 38806473/1250000, 40465973/1250000⟩⟩,
⟨24079706, 30611306, 84984399/5000000, 172368801/10000000, ⟨26954692022921, 26954692022921, 309251783/10000000, 154625893/5000000, 309251783/10000000, 322527783/10000000⟩⟩,
⟨30611306, 38914597, 86184399/5000000, 174768801/10000000, ⟨23906667141520, 23906667141520, 308051783/10000000, 154025893/5000000, 308051783/10000000, 321327783/10000000⟩⟩,
⟨38914597, 49470149, 87384399/5000000, 177168801/10000000, ⟨21203311526886, 21203311526886, 306851783/10000000, 153425893/5000000, 306851783/10000000, 320127783/10000000⟩⟩,
⟨49470149, 62888885, 88584399/5000000, 179568801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨62888885, 93819192, 89784399/5000000, 183568801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨93819192, 164246679, 91784399/5000000, 189168801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨164246679, 428962474, 94584399/5000000, 198768801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨428962474, 2301622164, 99384399/5000000, 215568801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2301622164, 61167387472, 107784399/5000000, 248368801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨61167387472, 64914513823650, 124184399/5000000, 12721637/400000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨197718093/5000000,[]⟩,⟨194922001/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2432 bins1 (restrictWindow PackedActualS8Row220.row (441/2) (221)) (221) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨162969646741850240, 69768970037867, 198161701/5000000, 79264681/2000000, 318762103/10000000, 198809081/5000000⟩, ⟨305176238, 2476, 97681999/5000000, 195364001/10000000, 15628799/2000000, 32672077/2500000⟩, 0, 1/20, 43370464468239825265278326497013509756447535933852835678578619699/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2476, 3410, 15628799/2000000, 81344677/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3410, 4696, 40672337/5000000, 16908933/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4696, 6467, 42272331/5000000, 43872339/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6467, 8906, 3509787/400000, 45472403/5000000, ⟨1726892799894131, 69768970037868, 350851/10000, 350851003/10000000, 318762103/10000000, 90285253/2500000⟩⟩,
⟨8906, 12265, 90944803/10000000, 94145051/10000000, ⟨1471542968605211, 69768970037868, 349250877/10000000, 1091409/31250, 318762103/10000000, 71951693/2000000⟩⟩,
⟨12265, 16891, 11768131/1250000, 24336341/2500000, ⟨1253946602816907, 69768970037868, 347650721/10000000, 86912681/2500000, 318762103/10000000, 89592217/2500000⟩⟩,
⟨16891, 23261, 97345361/10000000, 12568167/1250000, ⟨1068544303788356, 69768970037868, 69210147/2000000, 173025369/5000000, 318762103/10000000, 22310773/625000⟩⟩,
⟨23261, 29571, 100545333/10000000, 12868187/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨29571, 37592, 102945493/10000000, 105345467/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨37592, 47789, 13168183/1250000, 107745509/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨47789, 60752, 53872753/5000000, 55072777/5000000, ⟨661190240071088, 69768970037868, 170625313/5000000, 341250629/10000000, 318762103/10000000, 352740121/10000000⟩⟩,
⟨60752, 77231, 110145551/10000000, 28136391/2500000, ⟨586422864569038, 69768970037868, 340050621/10000000, 5313291/156250, 318762103/10000000, 351672021/10000000⟩⟩,
⟨77231, 98180, 112545561/10000000, 5747279/500000, ⟨520110007629377, 69768970037868, 338850613/10000000, 42356327/1250000, 318762103/10000000, 350599867/10000000⟩⟩,
⟨98180, 124811, 114945577/10000000, 2933639/250000, ⟨461296641539472, 69768970037868, 337650623/10000000, 168825313/5000000, 318762103/10000000, 174761833/5000000⟩⟩,
⟨124811, 158666, 117345557/10000000, 3742049/312500, ⟨409133261090966, 69768970037868, 336450619/10000000, 168225311/5000000, 318762103/10000000, 174221687/5000000⟩⟩,
⟨158666, 201704, 23949113/2000000, 122145567/10000000, ⟨362868666510014, 69768970037868, 335250619/10000000, 167625311/5000000, 318762103/10000000, 347358993/10000000⟩⟩,
⟨201704, 256416, 30536391/2500000, 62272783/5000000, ⟨321835660406370, 69768970037868, 16702531/500000, 334050623/10000000, 318762103/10000000, 86567627/2500000⟩⟩,
⟨256416, 325969, 124545563/10000000, 126945577/10000000, ⟨285442459032711, 69768970037868, 166425307/5000000, 332850617/10000000, 318762103/10000000, 345177897/10000000⟩⟩,
⟨325969, 414388, 63472787/5000000, 64672791/5000000, ⟨253164693691684, 69768970037868, 82912653/2500000, 66330123/2000000, 318762103/10000000, 86020289/2500000⟩⟩,
⟨414388, 526791, 129345579/10000000, 131745593/10000000, ⟨224536811307340, 69768970037868, 165225303/5000000, 330450609/10000000, 318762103/10000000, 342980263/10000000⟩⟩,
⟨526791, 669683, 13174559/1000000, 134145599/10000000, ⟨199146228926391, 69768970037868, 329250603/10000000, 164625303/5000000, 318762103/10000000, 34187521/1000000⟩⟩,
⟨669683, 851334, 33536399/2500000, 85341/6250, ⟨176626854597004, 69768970037868, 328050603/10000000, 164025303/5000000, 318762103/10000000, 340765983/10000000⟩⟩,
⟨851334, 1082257, 136545597/10000000, 69472797/5000000, ⟨156654012186470, 69768970037868, 163425303/5000000, 326850609/10000000, 318762103/10000000, 339652567/10000000⟩⟩,
⟨1082257, 1375819, 138945591/10000000, 141345599/10000000, ⟨138939609136377, 69768970037868, 325650603/10000000, 162825303/5000000, 318762103/10000000, 338534939/10000000⟩⟩,
⟨1375819, 1749009, 35336399/2500000, 89841/6250, ⟨123228369468164, 69768970037868, 324450603/10000000, 162225303/5000000, 318762103/10000000, 337413093/10000000⟩⟩,
⟨1749009, 2223426, 143745597/10000000, 91341/6250, ⟨109293764306890, 69768970037868, 323250603/10000000, 161625303/5000000, 318762103/10000000, 84071753/2500000⟩⟩,
⟨2223426, 2826528, 146145597/10000000, 74272799/5000000, ⟨96934880256567, 69768970037868, 80512651/2500000, 322050607/10000000, 318762103/10000000, 8378917/250000⟩⟩,
⟨2826528, 3593222, 29709119/2000000, 94341/6250, ⟨85973518175617, 69768970037868, 320850603/10000000, 160425303/5000000, 318762103/10000000, 334022081/10000000⟩⟩,
⟨3593222, 4567881, 150945597/10000000, 153345601/10000000, ⟨76251665398851, 69768970037868, 159825301/5000000, 63930121/2000000, 318762103/10000000, 104026/3125⟩⟩,
⟨4567881, 5806914, 76672799/5000000, 97341/6250, ⟨67629165267525, 67629165267525, 318450603/10000000, 159225303/5000000, 318450603/10000000, 331726603/10000000⟩⟩,
⟨5806914, 7382035, 155745597/10000000, 158145601/10000000, ⟨59981686715786, 59981686715786, 317250603/10000000, 158625303/5000000, 317250603/10000000, 330526603/10000000⟩⟩,
⟨7382035, 9384406, 79072799/5000000, 160545601/10000000, ⟨53198982987303, 53198982987303, 158025301/5000000, 63210121/2000000, 158025301/5000000, 164663301/5000000⟩⟩,
⟨9384406, 11929918, 80272799/5000000, 162945601/10000000, ⟨47183265528092, 47183265528092, 314850603/10000000, 157425303/5000000, 314850603/10000000, 328126603/10000000⟩⟩,
⟨11929918, 15165899, 81472799/5000000, 165345601/10000000, ⟨41847801255057, 41847801255057, 156825301/5000000, 62730121/2000000, 156825301/5000000, 163463301/5000000⟩⟩,
⟨15165899, 19279636, 82672799/5000000, 167745601/10000000, ⟨37115670374251, 37115670374251, 156225301/5000000, 62490121/2000000, 156225301/5000000, 162863301/5000000⟩⟩,
⟨19279636, 24509221, 83872799/5000000, 170145601/10000000, ⟨32918646499148, 32918646499148, 155625301/5000000, 62250121/2000000, 155625301/5000000, 162263301/5000000⟩⟩,
⟨24509221, 31157327, 85072799/5000000, 172545601/10000000, ⟨29196220034593, 29196220034593, 155025301/5000000, 62010121/2000000, 155025301/5000000, 161663301/5000000⟩⟩,
⟨31157327, 39608725, 86272799/5000000, 174945601/10000000, ⟨25894724378852, 25894724378852, 154425301/5000000, 61770121/2000000, 154425301/5000000, 161063301/5000000⟩⟩,
⟨39608725, 50352558, 87472799/5000000, 177345601/10000000, ⟨22966560255119, 22966560255119, 153825301/5000000, 61530121/2000000, 153825301/5000000, 160463301/5000000⟩⟩,
⟨50352558, 64010647, 88672799/5000000, 179745601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨64010647, 95492665, 89872799/5000000, 183745601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨95492665, 167176383, 91872799/5000000, 189345601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨167176383, 436613970, 94672799/5000000, 198945601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨436613970, 2537791369, 99472799/5000000, 216545601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2537791369, 67443766586, 108272799/5000000, 249345601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨67443766586, 69768970037867, 124672799/5000000, 159381053/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨79264681/2000000,[]⟩,⟨195364001/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2476 bins2 (restrictWindow PackedActualS8Row220.row (221) (443/2)) (443/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨178089430410459360, 74986453620659, 397210621/10000000, 3103208/78125, 79870821/2500000, 79697603/2000000⟩, ⟨318967571, 2520, 97902999/5000000, 195806001/10000000, 3916007/500000, 4093559/312500⟩, 0, 1/20, 363187783426066018889483539240680310509919218606236166015885350407/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2520, 3471, 3916007/500000, 40760991/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3471, 4780, 81521979/10000000, 2118049/250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4780, 6582, 84721957/10000000, 87920941/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6582, 9065, 43960469/5000000, 91121763/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9065, 12484, 569511/62500, 94322033/10000000, ⟨1593900712984071, 74986453620660, 70009921/2000000, 43756201/1250000, 79870821/2500000, 360552863/10000000⟩⟩,
⟨12484, 17192, 9432203/1000000, 24380499/2500000, ⟨1358235081808101, 74986453620660, 43556203/1250000, 348449627/10000000, 79870821/2500000, 35916331/1000000⟩⟩,
⟨17192, 23676, 97521993/10000000, 100722173/10000000, ⟨1157401335751077, 74986453620660, 69369907/2000000, 173424769/5000000, 79870821/2500000, 89441657/2500000⟩⟩,
⟨23676, 30098, 10072217/1000000, 51561071/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨30098, 38263, 103122139/10000000, 26380597/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨38263, 48641, 21104477/2000000, 53961111/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨48641, 61835, 107922219/10000000, 441289/40000, ⟨716177977538302, 74986453620660, 342049497/10000000, 684099/20000, 79870821/2500000, 17676713/500000⟩⟩,
⟨61835, 78608, 110322247/10000000, 112722289/10000000, ⟨635191637014113, 74986453620660, 340849477/10000000, 8521237/250000, 79870821/2500000, 352466123/10000000⟩⟩,
⟨78608, 99931, 56361143/5000000, 57561177/5000000, ⟨563362620941948, 74986453620660, 67929889/2000000, 42456181/1250000, 79870821/2500000, 351393933/10000000⟩⟩,
⟨99931, 127037, 115122351/10000000, 58761169/5000000, ⟨499658212832846, 74986453620660, 338449453/10000000, 21153091/625000, 79870821/2500000, 87579431/2500000⟩⟩,
⟨127037, 161496, 23504467/2000000, 59961179/5000000, ⟨443156638963261, 74986453620660, 337249443/10000000, 168624723/5000000, 79870821/2500000, 349237431/10000000⟩⟩,
⟨161496, 205302, 23984471/2000000, 978579/80000, ⟨393044347392285, 74986453620660, 168024717/5000000, 336049437/10000000, 79870821/2500000, 69630611/2000000⟩⟩,
⟨205302, 260990, 30580593/2500000, 997779/80000, ⟨348599059603088, 74986453620660, 167424717/5000000, 334849437/10000000, 79870821/2500000, 21691537/625000⟩⟩,
⟨260990, 331784, 31180593/2500000, 31780599/2500000, ⟨309179311362548, 74986453620660, 20853089/625000, 333649427/10000000, 79870821/2500000, 345972009/10000000⟩⟩,
⟨331784, 421780, 127122393/10000000, 129522393/10000000, ⟨274217491496085, 74986453620660, 13297977/400000, 83112357/2500000, 79870821/2500000, 344875311/10000000⟩⟩,
⟨421780, 536187, 12952239/1000000, 8245149/625000, ⟨243209203140848, 74986453620660, 33124943/1000000, 331249433/10000000, 79870821/2500000, 343774479/10000000⟩⟩,
⟨536187, 681628, 131922381/10000000, 26864479/2000000, ⟨215707096865193, 74986453620660, 20628089/625000, 330049427/10000000, 79870821/2500000, 342669483/10000000⟩⟩,
⟨681628, 866519, 16790299/1250000, 27344479/2000000, ⟨191315034302770, 74986453620660, 20553089/625000, 328849427/10000000, 79870821/2500000, 170780163/5000000⟩⟩,
⟨866519, 1101562, 17090299/1250000, 139122399/10000000, ⟨169681178537448, 74986453620660, 163824711/5000000, 13105977/400000, 79870821/2500000, 68089397/2000000⟩⟩,
⟨1101562, 1400360, 34780599/2500000, 141522401/10000000, ⟨150493691888317, 74986453620660, 326449421/10000000, 20403089/625000, 79870821/2500000, 42416181/1250000⟩⟩,
⟨1400360, 1780206, 70761199/5000000, 71961199/5000000, ⟨133475948183058, 74986453620660, 325249423/10000000, 162624713/5000000, 79870821/2500000, 338207703/10000000⟩⟩,
⟨1780206, 2263086, 28784479/2000000, 146322401/10000000, ⟨118382529642564, 74986453620660, 324049421/10000000, 20253089/625000, 79870821/2500000, 337081729/10000000⟩⟩,
⟨2263086, 2876946, 73161199/5000000, 185903/12500, ⟨104995887711452, 74986453620660, 161424711/5000000, 12913977/400000, 79870821/2500000, 83987879/2500000⟩⟩,
⟨2876946, 3657315, 148722397/10000000, 188903/12500, ⟨93123000594316, 74986453620660, 160824711/5000000, 12865977/400000, 79870821/2500000, 334817047/10000000⟩⟩,
⟨3657315, 4649359, 151122397/10000000, 153522401/10000000, ⟨82592688680155, 74986453620660, 320449421/10000000, 20028089/625000, 79870821/2500000, 66735661/2000000⟩⟩,
⟨4649359, 5910494, 76761199/5000000, 155922401/10000000, ⟨73253141520246, 73253141520246, 319249421/10000000, 19953089/625000, 319249421/10000000, 332525421/10000000⟩⟩,
⟨5910494, 7513710, 77961199/5000000, 158322401/10000000, ⟨64969710323734, 64969710323734, 318049421/10000000, 19878089/625000, 318049421/10000000, 331325421/10000000⟩⟩,
⟨7513710, 9551798, 79161199/5000000, 160722401/10000000, ⟨57622962204564, 57622962204564, 316849421/10000000, 19803089/625000, 316849421/10000000, 330125421/10000000⟩⟩,
⟨9551798, 12142715, 80361199/5000000, 163122401/10000000, ⟨51106982996051, 51106982996051, 315649421/10000000, 19728089/625000, 315649421/10000000, 328925421/10000000⟩⟩,
⟨12142715, 15436416, 81561199/5000000, 165522401/10000000, ⟨45327827863655, 45327827863655, 314449421/10000000, 19653089/625000, 314449421/10000000, 327725421/10000000⟩⟩,
⟨15436416, 19623531, 82761199/5000000, 167922401/10000000, ⟨40202176601564, 40202176601564, 313249421/10000000, 19578089/625000, 313249421/10000000, 326525421/10000000⟩⟩,
⟨19623531, 24946397, 83961199/5000000, 170322401/10000000, ⟨35656132107091, 35656132107091, 312049421/10000000, 19503089/625000, 312049421/10000000, 325325421/10000000⟩⟩,
⟨24946397, 31713087, 85161199/5000000, 172722401/10000000, ⟨31624151756398, 31624151756398, 310849421/10000000, 19428089/625000, 310849421/10000000, 324125421/10000000⟩⟩,
⟨31713087, 40315235, 86361199/5000000, 175122401/10000000, ⟨28048106452788, 28048106452788, 309649421/10000000, 19353089/625000, 309649421/10000000, 322925421/10000000⟩⟩,
⟨40315235, 51250708, 87561199/5000000, 177522401/10000000, ⟨24876438882141, 24876438882141, 308449421/10000000, 19278089/625000, 308449421/10000000, 321725421/10000000⟩⟩,
⟨51250708, 65152419, 88761199/5000000, 179922401/10000000, ⟨22063422037040, 22063422037040, 307249421/10000000, 19203089/625000, 307249421/10000000, 320525421/10000000⟩⟩,
⟨65152419, 97195988, 89961199/5000000, 183922401/10000000, ⟨18064002118980, 18064002118980, 305249421/10000000, 19078089/625000, 305249421/10000000, 318525421/10000000⟩⟩,
⟨97195988, 170158344, 91961199/5000000, 189522401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨170158344, 444401948, 94761199/5000000, 199122401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨444401948, 2583058502, 99561199/5000000, 216722401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2583058502, 68646775642, 108361199/5000000, 249522401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨68646775642, 74986453620659, 124761199/5000000, 319483287/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨3103208/78125,[]⟩,⟨195806001/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2520 bins3 (restrictWindow PackedActualS8Row220.row (443/2) (222)) (222) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1)) (.split (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job8 entry :=
  priceJob pe _ _ _ 222 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 31).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row220.row 220 222) 222 entry=true
    exact (windowNode PackedActualS8Row220.row (220) (221) (222) entry (.split (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1)) (.split (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3)) (by decide +kernel) (windowNode PackedActualS8Row220.row (220) (441/2) (221) entry (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row220.row (221) (443/2) (222) entry (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon220J8K0End5MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon220J8K12End17MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨899/3200, 181/640, 979221603031/500000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨110125455136811408, 90760927949478, 78480793/2000000, 3065656/78125, 160696249/5000000, 197698293/5000000⟩, ⟨279356695, 2390, 97239999/5000000, 194480001/10000000, 15558097/2000000, 130074707/10000000⟩, 0, 1/20, 237449958233727613892957121363546596907262031829319837141678772079/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2390, 3863, 15558097/2000000, 16518399/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3863, 6002, 10323999/1250000, 43499241/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6002, 9313, 86998479/10000000, 91391667/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9313, 13893, 5711979/625000, 19078281/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨13893, 20727, 47695701/5000000, 49695963/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨20727, 30921, 99391923/10000000, 10339191/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨30921, 46129, 103391907/10000000, 26847993/2500000, ⟨512744129027249, 90760927949479, 338707979/10000000, 169353991/5000000, 160696249/5000000, 4384339/125000⟩⟩,
⟨46129, 63525, 107391969/10000000, 11059189/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨63525, 87483, 110591887/10000000, 113791999/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨87483, 120475, 28447999/2500000, 116991977/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨120475, 165909, 58495987/5000000, 120191949/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨165909, 228479, 60095973/5000000, 123391997/10000000, ⟨230390502331874, 90760927949479, 330707967/10000000, 33070797/1000000, 160696249/5000000, 171712961/5000000⟩⟩,
⟨228479, 314644, 61695997/5000000, 126591973/10000000, ⟨196326077217898, 90760927949479, 329107979/10000000, 164553991/5000000, 160696249/5000000, 170969823/5000000⟩⟩,
⟨314644, 433306, 12659197/1000000, 32447999/2500000, ⟨167297852002638, 90760927949479, 327507967/10000000, 32750797/1000000, 160696249/5000000, 2127787/62500⟩⟩,
⟨433306, 550840, 129791993/10000000, 66095999/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨550840, 700255, 26438399/2000000, 8412/625, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨700255, 890198, 134591997/10000000, 136991993/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨890198, 1131664, 13699199/1000000, 69695999/5000000, ⟨103521120966108, 90760927949479, 161353983/5000000, 322707969/10000000, 160696249/5000000, 335919853/10000000⟩⟩,
⟨1131664, 1438627, 27878399/2000000, 141791999/10000000, ⟨91814994576164, 90760927949479, 160753983/5000000, 321507969/10000000, 160696249/5000000, 33477773/1000000⟩⟩,
⟨1438627, 1828853, 35447999/2500000, 144191997/10000000, ⟨81432602909538, 81432602909538, 320307967/10000000, 32030797/1000000, 320307967/10000000, 333583967/10000000⟩⟩,
⟨1828853, 2324928, 72095997/5000000, 73295999/5000000, ⟨72224236975602, 72224236975602, 159553983/5000000, 319107969/10000000, 159553983/5000000, 166191983/5000000⟩⟩,
⟨2324928, 2955563, 29318399/2000000, 148991999/10000000, ⟨64057149031818, 64057149031818, 158953983/5000000, 317907969/10000000, 158953983/5000000, 165591983/5000000⟩⟩,
⟨2955563, 3757258, 37247999/2500000, 151392001/10000000, ⟨56813586674302, 56813586674302, 63341593/2000000, 2474281/78125, 63341593/2000000, 65996793/2000000⟩⟩,
⟨3757258, 4776411, 75695999/5000000, 153792001/10000000, ⟨50389131315834, 50389131315834, 63101593/2000000, 2464906/78125, 63101593/2000000, 65756793/2000000⟩⟩,
⟨4776411, 6072008, 76895999/5000000, 156192001/10000000, ⟨44691151917714, 44691151917714, 62861593/2000000, 2455531/78125, 62861593/2000000, 65516793/2000000⟩⟩,
⟨6072008, 7125567, 78095999/5000000, 9862/625, ⟨41255134022627, 41255134022627, 62701593/2000000, 2449281/78125, 62701593/2000000, 65356793/2000000⟩⟩,
⟨7125567, 8361931, 157791997/10000000, 159392001/10000000, ⟨38083287077703, 38083287077703, 62541593/2000000, 2443031/78125, 62541593/2000000, 65196793/2000000⟩⟩,
⟨8361931, 9812817, 79695999/5000000, 160992001/10000000, ⟨35155304701933, 35155304701933, 62381593/2000000, 2436781/78125, 62381593/2000000, 65036793/2000000⟩⟩,
⟨9812817, 11515448, 80495999/5000000, 162592001/10000000, ⟨32452435621706, 32452435621706, 62221593/2000000, 2430531/78125, 62221593/2000000, 64876793/2000000⟩⟩,
⟨11515448, 13513503, 81295999/5000000, 164192001/10000000, ⟨29957374259505, 29957374259505, 62061593/2000000, 2424281/78125, 62061593/2000000, 64716793/2000000⟩⟩,
⟨13513503, 15858243, 82095999/5000000, 165792001/10000000, ⟨27654141590991, 27654141590991, 61901593/2000000, 2418031/78125, 61901593/2000000, 64556793/2000000⟩⟩,
⟨15858243, 18609820, 82895999/5000000, 167392001/10000000, ⟨25527990528821, 25527990528821, 61741593/2000000, 2411781/78125, 61741593/2000000, 64396793/2000000⟩⟩,
⟨18609820, 21838827, 83695999/5000000, 168992001/10000000, ⟨23565304849682, 23565304849682, 61581593/2000000, 2405531/78125, 61581593/2000000, 64236793/2000000⟩⟩,
⟨21838827, 25628100, 84495999/5000000, 170592001/10000000, ⟨21753518493835, 21753518493835, 61421593/2000000, 2399281/78125, 61421593/2000000, 64076793/2000000⟩⟩,
⟨25628100, 32579701, 85295999/5000000, 172992001/10000000, ⟨19293639930030, 19293639930030, 61181593/2000000, 2389906/78125, 61181593/2000000, 63836793/2000000⟩⟩,
⟨32579701, 41416917, 86495999/5000000, 175392001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨41416917, 61786781, 87695999/5000000, 179392001/10000000, ⟨14010057943461, 14010057943461, 60541593/2000000, 2364906/78125, 60541593/2000000, 63196793/2000000⟩⟩,
⟨61786781, 117177448, 89695999/5000000, 185792001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨117177448, 331520431, 92895999/5000000, 196192001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨331520431, 2087431082, 98095999/5000000, 214592001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2087431082, 65100625863, 107295999/5000000, 248992001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨65100625863, 90760927949478, 124495999/5000000, 321392501/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨3065656/78125,[]⟩,⟨194480001/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2390 bins0 (restrictWindow PackedActualS8Row220.row (220) (441/2)) (441/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨120283877172622144, 97638573348111, 98321577/2500000, 393286311/10000000, 40265367/1250000, 396264561/10000000⟩, ⟨291981207, 2432, 97460999/5000000, 194922001/10000000, 77964691/10000000, 6518839/500000⟩, 0, 1/20, 398072969789857422241135363904103016415020798688332921232270840841/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2432, 3931, 77964691/10000000, 82766493/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3931, 6002, 8276649/1000000, 43499241/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6002, 9479, 86998479/10000000, 91568343/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9479, 14141, 4578417/500000, 47784169/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨14141, 21096, 19113667/2000000, 99568389/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨21096, 31472, 49784193/5000000, 103568537/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨31472, 46951, 51784267/5000000, 107568599/10000000, ⟨555117597844052, 97638573348112, 339502009/10000000, 84875503/2500000, 40265367/1250000, 351537789/10000000⟩⟩,
⟨46951, 64658, 26892149/2500000, 110768673/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨64658, 89043, 11076867/1000000, 28492187/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨89043, 122624, 22793749/2000000, 58584391/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨122624, 168869, 117168779/10000000, 120368787/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨168869, 232554, 7523049/625000, 123568779/10000000, ⟨249428176394711, 97638573348112, 2071887/62500, 331501923/10000000, 40265367/1250000, 172108237/5000000⟩⟩,
⟨232554, 320257, 15446097/1250000, 15846099/1250000, ⟨212548528651970, 97638573348112, 329901913/10000000, 82475479/2500000, 40265367/1250000, 342730221/10000000⟩⟩,
⟨320257, 441035, 126768789/10000000, 129968797/10000000, ⟨181121868796080, 97638573348112, 328301911/10000000, 164150957/5000000, 40265367/1250000, 170618281/5000000⟩⟩,
⟨441035, 560665, 64984397/5000000, 13236879/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨560665, 712745, 132368787/10000000, 134768791/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨712745, 906077, 33692197/2500000, 137168797/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨906077, 1151850, 68584397/5000000, 139568801/10000000, ⟨112075182613562, 97638573348112, 323501909/10000000, 40437739/1250000, 40265367/1250000, 336710771/10000000⟩⟩,
⟨1151850, 1464288, 69784399/5000000, 70984399/5000000, ⟨99401781238541, 97638573348112, 32230191/1000000, 322301913/10000000, 40265367/1250000, 335568743/10000000⟩⟩,
⟨1464288, 1861475, 28393759/2000000, 144368799/10000000, ⟨88161468286038, 88161468286038, 32110191/1000000, 321101913/10000000, 32110191/1000000, 33437791/1000000⟩⟩,
⟨1861475, 2366399, 36092199/2500000, 146768801/10000000, ⟨78192199893022, 78192199893022, 319901909/10000000, 39987739/1250000, 319901909/10000000, 333177909/10000000⟩⟩,
⟨2366399, 3008282, 73384399/5000000, 149168799/10000000, ⟨69350268353884, 69350268353884, 31870191/1000000, 318701913/10000000, 31870191/1000000, 33197791/1000000⟩⟩,
⟨3008282, 3824277, 37292199/2500000, 151568801/10000000, ⟨61508161741835, 61508161741835, 79375477/2500000, 317501911/10000000, 79375477/2500000, 82694477/2500000⟩⟩,
⟨3824277, 4861608, 75784399/5000000, 192461/12500, ⟨54552850649441, 54552850649441, 316301909/10000000, 39537739/1250000, 316301909/10000000, 329577909/10000000⟩⟩,
⟨4861608, 6180316, 153968797/10000000, 156368801/10000000, ⟨48384034361229, 48384034361229, 315101909/10000000, 39387739/1250000, 315101909/10000000, 328377909/10000000⟩⟩,
⟨6180316, 7252668, 78184399/5000000, 157968801/10000000, ⟨44664093060440, 44664093060440, 314301909/10000000, 39287739/1250000, 314301909/10000000, 327577909/10000000⟩⟩,
⟨7252668, 8511085, 78984399/5000000, 159568801/10000000, ⟨41230153774972, 41230153774972, 78375477/2500000, 313501911/10000000, 78375477/2500000, 81694477/2500000⟩⟩,
⟨8511085, 9987850, 79784399/5000000, 161168801/10000000, ⟨38060230383548, 38060230383548, 312701909/10000000, 39087739/1250000, 312701909/10000000, 325977909/10000000⟩⟩,
⟨9987850, 11720851, 80584399/5000000, 162768801/10000000, ⟨35134020144092, 35134020144092, 311901909/10000000, 38987739/1250000, 311901909/10000000, 325177909/10000000⟩⟩,
⟨11720851, 13754546, 81384399/5000000, 164368801/10000000, ⟨32432788386836, 32432788386836, 311101909/10000000, 38887739/1250000, 311101909/10000000, 324377909/10000000⟩⟩,
⟨13754546, 16141110, 82184399/5000000, 165968801/10000000, ⟨29939236429302, 29939236429302, 77575477/2500000, 310301911/10000000, 77575477/2500000, 80894477/2500000⟩⟩,
⟨16141110, 18941768, 82984399/5000000, 167568801/10000000, ⟨27637398586256, 27637398586256, 77375477/2500000, 309501911/10000000, 77375477/2500000, 80694477/2500000⟩⟩,
⟨18941768, 22228370, 83784399/5000000, 169168801/10000000, ⟨25512534787515, 25512534787515, 308701909/10000000, 38587739/1250000, 308701909/10000000, 321977909/10000000⟩⟩,
⟨22228370, 26085234, 84584399/5000000, 170768801/10000000, ⟨23551037827627, 23551037827627, 307901909/10000000, 38487739/1250000, 307901909/10000000, 321177909/10000000⟩⟩,
⟨26085234, 33160832, 85384399/5000000, 173168801/10000000, ⟨20887896616151, 20887896616151, 76675477/2500000, 306701911/10000000, 76675477/2500000, 79994477/2500000⟩⟩,
⟨33160832, 42155680, 86584399/5000000, 175568801/10000000, ⟨18525902279902, 18525902279902, 76375477/2500000, 305501911/10000000, 76375477/2500000, 79694477/2500000⟩⟩,
⟨42155680, 62888885, 87784399/5000000, 179568801/10000000, ⟨15167725873202, 15167725873202, 75875477/2500000, 303501911/10000000, 75875477/2500000, 79194477/2500000⟩⟩,
⟨62888885, 119267568, 89784399/5000000, 185968801/10000000, ⟨11014029533882, 11014029533882, 75075477/2500000, 300301911/10000000, 75075477/2500000, 78394477/2500000⟩⟩,
⟨119267568, 337433833, 92984399/5000000, 196368801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨337433833, 2124665042, 98184399/5000000, 214768801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2124665042, 66261839812, 107384399/5000000, 249168801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨66261839812, 97638573348111, 124584399/5000000, 322122939/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨393286311/10000000,[]⟩,⟨194922001/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2432 bins1 (restrictWindow PackedActualS8Row220.row (441/2) (221)) (221) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨131379353571835472, 105037390216649, 98542163/2500000, 78833731/2000000, 322853373/10000000, 198566267/5000000⟩, ⟨305176238, 2476, 97681999/5000000, 195364001/10000000, 15628799/2000000, 32672077/2500000⟩, 0, 1/20, 667349408928254142946407926319153903547912233419589501176548161099/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2476, 4002, 15628799/2000000, 82945497/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4002, 6467, 41472747/5000000, 43872339/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6467, 9648, 3509787/400000, 91745061/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9648, 14393, 45872529/5000000, 47872487/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨14393, 21473, 95744971/10000000, 49872759/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨21473, 32034, 19949103/2000000, 103745533/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨32034, 47789, 10374553/1000000, 107745509/10000000, ⟨600984331153840, 105037390216650, 170147949/5000000, 340295901/10000000, 322853373/10000000, 352328333/10000000⟩⟩,
⟨47789, 65812, 53872753/5000000, 13868197/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨65812, 89997, 110945573/10000000, 57037659/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨89997, 124811, 22815063/2000000, 2933639/250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨124811, 171881, 117345557/10000000, 60272789/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨171881, 236702, 4821823/400000, 61872787/5000000, ⟨270038792242526, 105037390216650, 166147933/5000000, 332295869/10000000, 322853373/10000000, 345007023/10000000⟩⟩,
⟨236702, 325969, 123745571/10000000, 126945577/10000000, ⟨230111842907015, 105037390216650, 41336983/1250000, 330695867/10000000, 322853373/10000000, 68704163/2000000⟩⟩,
⟨325969, 448902, 63472787/5000000, 81341/6250, ⟨196088150601885, 105037390216650, 329095853/10000000, 20568491/625000, 322853373/10000000, 68405441/2000000⟩⟩,
⟨448902, 570666, 130145597/10000000, 26509119/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨570666, 725459, 16568199/1250000, 84341/6250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨725459, 922239, 134945597/10000000, 68672799/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨922239, 1172395, 27469119/2000000, 69872797/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1172395, 1490407, 139745591/10000000, 142145599/10000000, ⟨107615463330111, 105037390216650, 323095853/10000000, 20193491/625000, 322853373/10000000, 84089939/2500000⟩⟩,
⟨1490407, 1894679, 35536399/2500000, 144545601/10000000, ⟨95446344474725, 95446344474725, 80473963/2500000, 64379171/2000000, 80473963/2500000, 83792963/2500000⟩⟩,
⟨1894679, 2408609, 72272799/5000000, 146945601/10000000, ⟨84653314735044, 84653314735044, 80173963/2500000, 64139171/2000000, 80173963/2500000, 83492963/2500000⟩⟩,
⟨2408609, 3061942, 73472799/5000000, 149345601/10000000, ⟨75080756648508, 75080756648508, 319495853/10000000, 19968491/625000, 319495853/10000000, 332771853/10000000⟩⟩,
⟨3061942, 3892491, 74672799/5000000, 94841/6250, ⟨66590658894244, 66590658894244, 318295853/10000000, 19893491/625000, 318295853/10000000, 331571853/10000000⟩⟩,
⟨3892491, 4948326, 151745597/10000000, 96341/6250, ⟨59060615530056, 59060615530056, 317095853/10000000, 19818491/625000, 317095853/10000000, 330371853/10000000⟩⟩,
⟨4948326, 6290555, 154145597/10000000, 97841/6250, ⟨52382067847228, 52382067847228, 315895853/10000000, 19743491/625000, 315895853/10000000, 329171853/10000000⟩⟩,
⟨6290555, 7996863, 156545597/10000000, 99341/6250, ⟨46458725616283, 46458725616283, 314695853/10000000, 19668491/625000, 314695853/10000000, 327971853/10000000⟩⟩,
⟨7996863, 9384406, 158945597/10000000, 160545601/10000000, ⟨42886808281680, 42886808281680, 78473963/2500000, 62779171/2000000, 78473963/2500000, 81792963/2500000⟩⟩,
⟨9384406, 11012703, 80272799/5000000, 162145601/10000000, ⟨39589512796392, 39589512796392, 78273963/2500000, 62619171/2000000, 78273963/2500000, 81592963/2500000⟩⟩,
⟨11012703, 12923526, 81072799/5000000, 163745601/10000000, ⟨36545727382737, 36545727382737, 78073963/2500000, 62459171/2000000, 78073963/2500000, 81392963/2500000⟩⟩,
⟨12923526, 15165899, 81872799/5000000, 165345601/10000000, ⟨33735957506252, 33735957506252, 77873963/2500000, 62299171/2000000, 77873963/2500000, 81192963/2500000⟩⟩,
⟨15165899, 17797347, 82672799/5000000, 166945601/10000000, ⟨31142214136752, 31142214136752, 77673963/2500000, 62139171/2000000, 77673963/2500000, 80992963/2500000⟩⟩,
⟨17797347, 20885381, 83472799/5000000, 168545601/10000000, ⟨28747886367487, 28747886367487, 77473963/2500000, 61979171/2000000, 77473963/2500000, 80792963/2500000⟩⟩,
⟨20885381, 24509221, 84272799/5000000, 170145601/10000000, ⟨26537644180873, 26537644180873, 77273963/2500000, 61819171/2000000, 77273963/2500000, 80592963/2500000⟩⟩,
⟨24509221, 28761838, 85072799/5000000, 171745601/10000000, ⟨24497332832628, 24497332832628, 77073963/2500000, 61659171/2000000, 77073963/2500000, 80392963/2500000⟩⟩,
⟨28761838, 36563462, 85872799/5000000, 174145601/10000000, ⟨21727185169731, 21727185169731, 76773963/2500000, 61419171/2000000, 76773963/2500000, 80092963/2500000⟩⟩,
⟨36563462, 46481270, 87072799/5000000, 176545601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨46481270, 69341906, 88272799/5000000, 180545601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨69341906, 131505600, 90272799/5000000, 186945601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨131505600, 372057883, 93472799/5000000, 197345601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨372057883, 2342676696, 98672799/5000000, 215745601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2342676696, 73060960137, 107872799/5000000, 250145601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨73060960137, 105037390216649, 125072799/5000000, 2522292/78125, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨78833731/2000000,[]⟩,⟨195364001/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2476 bins2 (restrictWindow PackedActualS8Row220.row (221) (443/2)) (443/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨143498322058428240, 112996871678871, 98762749/2500000, 395050999/10000000, 323583811/10000000, 79600101/2000000⟩, ⟨318967571, 2520, 97902999/5000000, 195806001/10000000, 3916007/500000, 4093559/312500⟩, 0, 1/20, 559388940464844984158589738682834978908454406330346366682968445067/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2520, 4073, 3916007/500000, 83121353/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4073, 6582, 1662427/200000, 87920941/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6582, 10638, 43960469/5000000, 92721879/10000000, ⟨1391287328990148, 112996871678872, 348690057/10000000, 17434503/500000, 323583811/10000000, 359908049/10000000⟩⟩,
⟨10638, 15870, 23180469/2500000, 4836093/500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨15870, 23676, 96721857/10000000, 100722173/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨23676, 35321, 10072217/1000000, 104722331/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨35321, 52693, 13090291/1250000, 5436119/500000, ⟨625130027406935, 112996871678872, 170344903/5000000, 340689809/10000000, 323583811/10000000, 352757127/10000000⟩⟩,
⟨52693, 72565, 108722377/10000000, 111922381/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨72565, 99931, 55961189/5000000, 57561177/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨99931, 137618, 115122351/10000000, 29580593/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨137618, 189518, 118322369/10000000, 60761197/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨189518, 260990, 121522391/10000000, 997779/80000, ⟨280889101665921, 112996871678872, 332689809/10000000, 83172453/2500000, 323583811/10000000, 345426721/10000000⟩⟩,
⟨260990, 359417, 31180593/2500000, 127922387/10000000, ⟨239357761927314, 112996871678872, 331089803/10000000, 165544903/5000000, 323583811/10000000, 343938709/10000000⟩⟩,
⟨359417, 494963, 7995149/625000, 8195149/625000, ⟨203967256885688, 112996871678872, 82372451/2500000, 329489807/10000000, 323583811/10000000, 342443317/10000000⟩⟩,
⟨494963, 629222, 131122381/10000000, 33380599/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨629222, 799898, 133522393/10000000, 33980599/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨799898, 1016870, 135922393/10000000, 172903/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1016870, 1292695, 138322397/10000000, 140722399/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1292695, 1643337, 35180599/2500000, 35780599/2500000, ⟨111939536948239, 111939536948239, 161744899/5000000, 323489801/10000000, 161744899/5000000, 168382899/5000000⟩⟩,
⟨1643337, 2089091, 143122393/10000000, 72761199/5000000, ⟨99281457410622, 99281457410622, 161144899/5000000, 322289801/10000000, 161144899/5000000, 167782899/5000000⟩⟩,
⟨2089091, 2655756, 29104479/2000000, 147922401/10000000, ⟨88054739617294, 88054739617294, 80272449/2500000, 321089799/10000000, 80272449/2500000, 83591449/2500000⟩⟩,
⟨2655756, 3376127, 73961199/5000000, 150322399/10000000, ⟨78097554575626, 78097554575626, 319889797/10000000, 1599449/50000, 319889797/10000000, 333165797/10000000⟩⟩,
⟨3376127, 4291899, 37580599/2500000, 190903/12500, ⟨69266313822624, 69266313822624, 318689797/10000000, 1593449/50000, 318689797/10000000, 331965797/10000000⟩⟩,
⟨4291899, 5456073, 152722397/10000000, 193903/12500, ⟨61433709063352, 61433709063352, 317489797/10000000, 1587449/50000, 317489797/10000000, 330765797/10000000⟩⟩,
⟨5456073, 6936029, 155122397/10000000, 157522401/10000000, ⟨54486808793242, 54486808793242, 79072449/2500000, 316289799/10000000, 79072449/2500000, 82391449/2500000⟩⟩,
⟨6936029, 8817421, 78761199/5000000, 159922401/10000000, ⟨48325464175839, 48325464175839, 78772449/2500000, 315089799/10000000, 78772449/2500000, 82091449/2500000⟩⟩,
⟨8817421, 11209139, 79961199/5000000, 162322401/10000000, ⟨42860841703977, 42860841703977, 78472449/2500000, 313889799/10000000, 78472449/2500000, 81791449/2500000⟩⟩,
⟨11209139, 14249608, 81161199/5000000, 164722401/10000000, ⟨38014157015164, 38014157015164, 78172449/2500000, 312689799/10000000, 78172449/2500000, 81491449/2500000⟩⟩,
⟨14249608, 18114802, 82361199/5000000, 167122401/10000000, ⟨33715532799406, 33715532799406, 77872449/2500000, 311489799/10000000, 77872449/2500000, 81191449/2500000⟩⟩,
⟨18114802, 21257918, 83561199/5000000, 168722401/10000000, ⟨31123358775565, 31123358775565, 77672449/2500000, 310689799/10000000, 77672449/2500000, 80991449/2500000⟩⟩,
⟨21257918, 24946397, 84361199/5000000, 170322401/10000000, ⟨28730481739812, 28730481739812, 77472449/2500000, 309889799/10000000, 77472449/2500000, 80791449/2500000⟩⟩,
⟨24946397, 29274869, 85161199/5000000, 171922401/10000000, ⟨26521576913031, 26521576913031, 77272449/2500000, 309089799/10000000, 77272449/2500000, 80591449/2500000⟩⟩,
⟨29274869, 37215652, 85961199/5000000, 174322401/10000000, ⟨23522528686222, 23522528686222, 76972449/2500000, 307889799/10000000, 76972449/2500000, 80291449/2500000⟩⟩,
⟨37215652, 47310366, 87161199/5000000, 176722401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨47310366, 70578773, 88361199/5000000, 180722401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨70578773, 133851294, 90361199/5000000, 187122401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨133851294, 378694360, 93561199/5000000, 197522401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨378694360, 2384463527, 98761199/5000000, 215922401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2384463527, 74364164291, 107961199/5000000, 250322401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨74364164291, 112996871678871, 125161199/5000000, 161791907/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨395050999/10000000,[]⟩,⟨195806001/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2520 bins3 (restrictWindow PackedActualS8Row220.row (443/2) (222)) (222) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1)) (.split (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job8 entry :=
  priceJob pe _ _ _ 222 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 31).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row220.row 220 222) 222 entry=true
    exact (windowNode PackedActualS8Row220.row (220) (221) (222) entry (.split (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1)) (.split (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3)) (by decide +kernel) (windowNode PackedActualS8Row220.row (220) (441/2) (221) entry (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row220.row (221) (443/2) (222) entry (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon220J8K12End17MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon220J8K18End23MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨181/640, 911/3200, 1953844605529/1000000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨98925814144941568, 112474764853724, 78266293/2000000, 97832867/2500000, 161768749/5000000, 395134089/10000000⟩, ⟨279356695, 2390, 97239999/5000000, 194480001/10000000, 15558097/2000000, 130074707/10000000⟩, 0, 1/20, 117703195946746994639580065482832598053934091851495622975961244347/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2390, 4184, 15558097/2000000, 10423779/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4184, 6762, 83390229/10000000, 88190741/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6762, 10929, 44095369/5000000, 11623969/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨10929, 17662, 92991749/10000000, 97791709/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨17662, 28543, 48895853/5000000, 12823959/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨28543, 42582, 102591669/10000000, 106591871/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨42582, 63525, 26647967/2500000, 11059189/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨63525, 94769, 110591887/10000000, 57295989/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨94769, 141379, 4583679/400000, 118591997/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨141379, 210912, 59295997/5000000, 30647991/2500000, ⟨215406591231460, 112474764853725, 330035483/10000000, 165017743/5000000, 161768749/5000000, 342951103/10000000⟩⟩,
⟨210912, 290453, 122591961/10000000, 31447993/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨290453, 399992, 125791969/10000000, 8062/625, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨399992, 550840, 128991997/10000000, 66095999/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨550840, 758577, 26438399/2000000, 135391997/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨758577, 1044657, 67695997/5000000, 138591993/10000000, ⟨96788280353278, 96788280353278, 322035469/10000000, 20127217/625000, 322035469/10000000, 335311469/10000000⟩⟩,
⟨1044657, 1438627, 13859199/1000000, 141791999/10000000, ⟨82477507837552, 82477507837552, 160217733/5000000, 320435469/10000000, 160217733/5000000, 166855733/5000000⟩⟩,
⟨1438627, 1828853, 35447999/2500000, 144191997/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1828853, 2324928, 72095997/5000000, 73295999/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2324928, 2955563, 29318399/2000000, 148991999/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2955563, 3757258, 37247999/2500000, 151392001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3757258, 4776411, 75695999/5000000, 153792001/10000000, ⟨45264610559680, 45264610559680, 62887093/2000000, 78608867/2500000, 62887093/2000000, 65542293/2000000⟩⟩,
⟨4776411, 6072008, 76895999/5000000, 156192001/10000000, ⟨40146109571513, 40146109571513, 62647093/2000000, 78308867/2500000, 62647093/2000000, 65302293/2000000⟩⟩,
⟨6072008, 7719035, 78095999/5000000, 158592001/10000000, ⟨35606405058443, 35606405058443, 62407093/2000000, 78008867/2500000, 62407093/2000000, 65062293/2000000⟩⟩,
⟨7719035, 9812817, 79295999/5000000, 160992001/10000000, ⟨31580047817571, 31580047817571, 62167093/2000000, 77708867/2500000, 62167093/2000000, 64822293/2000000⟩⟩,
⟨9812817, 12474535, 80495999/5000000, 163392001/10000000, ⟨28008990108963, 28008990108963, 61927093/2000000, 77408867/2500000, 61927093/2000000, 64582293/2000000⟩⟩,
⟨12474535, 15858243, 81695999/5000000, 165792001/10000000, ⟨24841744971403, 24841744971403, 61687093/2000000, 77108867/2500000, 61687093/2000000, 64342293/2000000⟩⟩,
⟨15858243, 20159778, 82895999/5000000, 168192001/10000000, ⟨22032651265705, 22032651265705, 61447093/2000000, 76808867/2500000, 61447093/2000000, 64102293/2000000⟩⟩,
⟨20159778, 23657718, 84095999/5000000, 169792001/10000000, ⟨20338700812621, 20338700812621, 61287093/2000000, 76608867/2500000, 61287093/2000000, 63942293/2000000⟩⟩,
⟨23657718, 30074855, 84895999/5000000, 172192001/10000000, ⟨18038809078913, 18038809078913, 61047093/2000000, 76308867/2500000, 61047093/2000000, 63702293/2000000⟩⟩,
⟨30074855, 38232633, 86095999/5000000, 174592001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨38232633, 57036387, 87295999/5000000, 178592001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨57036387, 108168418, 89295999/5000000, 184992001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨108168418, 306031929, 92495999/5000000, 195392001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨306031929, 1926941754, 97695999/5000000, 213792001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1926941754, 65100625863, 106895999/5000000, 248992001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨65100625863, 112474764853724, 124495999/5000000, 323537501/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨97832867/2500000,[]⟩,⟨194480001/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2390 bins0 (restrictWindow PackedActualS8Row220.row (220) (441/2)) (441/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨108024801270985712, 121056833548572, 392211371/10000000, 196105687/5000000, 324272811/10000000, 396001061/10000000⟩, ⟨291981207, 2432, 97460999/5000000, 194922001/10000000, 77964691/10000000, 6518839/500000⟩, 0, 1/20, 197419735219712238038218213191094165529185925032388868616996465293/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2432, 4259, 77964691/10000000, 41783949/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4259, 6883, 16713579/2000000, 883681/100000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6883, 11124, 88368097/10000000, 23292151/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨11124, 17977, 93168601/10000000, 48984243/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨17977, 29053, 97968483/10000000, 25692193/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨29053, 43342, 102768769/10000000, 13346097/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨43342, 64658, 106768773/10000000, 110768673/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨64658, 96459, 11076867/1000000, 22953747/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨96459, 143900, 28692183/2500000, 5938437/500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨143900, 214674, 118768737/10000000, 3069219/250000, ⟨233149104524697, 121056833548573, 330826991/10000000, 165413497/5000000, 324272811/10000000, 34373979/1000000⟩⟩,
⟨214674, 295634, 122768757/10000000, 15746097/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨295634, 407126, 125968773/10000000, 129168781/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨407126, 560665, 64584389/5000000, 13236879/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨560665, 772108, 132368787/10000000, 135568799/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨772108, 1063291, 33892199/2500000, 27753759/2000000, ⟨104760462496212, 104760462496212, 161413487/5000000, 322826977/10000000, 161413487/5000000, 168051487/5000000⟩⟩,
⟨1063291, 1464288, 17346099/1250000, 70984399/5000000, ⟨89270963961906, 89270963961906, 80306743/2500000, 12849079/400000, 80306743/2500000, 83625743/2500000⟩⟩,
⟨1464288, 1861475, 28393759/2000000, 144368799/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1861475, 2366399, 36092199/2500000, 146768801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2366399, 3008282, 73384399/5000000, 149168799/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3008282, 3824277, 37292199/2500000, 151568801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3824277, 4861608, 75784399/5000000, 192461/12500, ⟨48992940605950, 48992940605950, 78806743/2500000, 12609079/400000, 78806743/2500000, 82125743/2500000⟩⟩,
⟨4861608, 6180316, 153968797/10000000, 156368801/10000000, ⟨43452836900654, 43452836900654, 314026971/10000000, 157013487/5000000, 314026971/10000000, 327302971/10000000⟩⟩,
⟨6180316, 7856721, 78184399/5000000, 158768801/10000000, ⟨38539210217854, 38539210217854, 312826971/10000000, 156413487/5000000, 312826971/10000000, 326102971/10000000⟩⟩,
⟨7856721, 9987850, 79384399/5000000, 161168801/10000000, ⟨34181212978446, 34181212978446, 311626971/10000000, 155813487/5000000, 311626971/10000000, 324902971/10000000⟩⟩,
⟨9987850, 12697046, 80584399/5000000, 163568801/10000000, ⟨30316016134686, 30316016134686, 310426971/10000000, 155213487/5000000, 310426971/10000000, 323702971/10000000⟩⟩,
⟨12697046, 16141110, 81784399/5000000, 165968801/10000000, ⟨26887893386068, 26887893386068, 309226971/10000000, 154613487/5000000, 309226971/10000000, 322502971/10000000⟩⟩,
⟨16141110, 20519372, 82984399/5000000, 168368801/10000000, ⟨23847422360976, 23847422360976, 308026971/10000000, 154013487/5000000, 308026971/10000000, 321302971/10000000⟩⟩,
⟨20519372, 24079706, 84184399/5000000, 169968801/10000000, ⟨22013945449936, 22013945449936, 307226971/10000000, 153613487/5000000, 307226971/10000000, 320502971/10000000⟩⟩,
⟨24079706, 30611306, 84984399/5000000, 172368801/10000000, ⟨19524618046147, 19524618046147, 306026971/10000000, 153013487/5000000, 306026971/10000000, 319302971/10000000⟩⟩,
⟨30611306, 38914597, 86184399/5000000, 174768801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨38914597, 58053757, 87384399/5000000, 178768801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨58053757, 110097841, 89384399/5000000, 185168801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨110097841, 311490687, 92584399/5000000, 195568801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨311490687, 2124665042, 97784399/5000000, 214768801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2124665042, 71780594149, 107384399/5000000, 249968801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨71780594149, 121056833548572, 124984399/5000000, 162136407/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨196105687/5000000,[]⟩,⟨194922001/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2432 bins1 (restrictWindow PackedActualS8Row220.row (441/2) (221)) (221) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨117960693985683360, 130293732712982, 393091277/10000000, 4913641/125000, 325008123/10000000, 396868031/10000000⟩, ⟨305176238, 2476, 97681999/5000000, 195364001/10000000, 15628799/2000000, 32672077/2500000⟩, 0, 1/20, 827814222475631218106323298785915125501417187888719975274383584591/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2476, 4335, 15628799/2000000, 8374477/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4335, 7589, 83744767/10000000, 89344553/10000000, ⟨1354082241704241, 130293732712983, 174209501/5000000, 69683801/2000000, 325008123/10000000, 71967947/2000000⟩⟩,
⟨7589, 12265, 1786891/200000, 94145051/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨12265, 19822, 11768131/1250000, 98945479/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨19822, 32034, 24736369/2500000, 103745533/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨32034, 51769, 10374553/1000000, 108545469/10000000, ⟨518444690261824, 130293732712983, 338818543/10000000, 169409273/5000000, 325008123/10000000, 351187631/10000000⟩⟩,
⟨51769, 77231, 54272733/5000000, 28136391/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨77231, 115215, 112545561/10000000, 58272777/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨115215, 171881, 116545551/10000000, 60272789/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨171881, 256416, 4821823/400000, 62272783/5000000, ⟨232951096169534, 130293732712983, 66163699/2000000, 165409249/5000000, 325008123/10000000, 343779411/10000000⟩⟩,
⟨256416, 353118, 124545563/10000000, 127745577/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨353118, 486289, 63872787/5000000, 26189117/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨486289, 669683, 65472791/5000000, 134145599/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨669683, 922239, 33536399/2500000, 68672799/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨922239, 1270041, 27469119/2000000, 140545599/10000000, ⟨104671500097728, 104671500097728, 161409239/5000000, 322818481/10000000, 161409239/5000000, 168047239/5000000⟩⟩,
⟨1270041, 1749009, 35136399/2500000, 89841/6250, ⟨89195161625492, 89195161625492, 160609239/5000000, 321218481/10000000, 160609239/5000000, 167247239/5000000⟩⟩,
⟨1749009, 2223426, 143745597/10000000, 91341/6250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2223426, 2826528, 146145597/10000000, 74272799/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2826528, 3593222, 29709119/2000000, 94341/6250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3593222, 4567881, 150945597/10000000, 153345601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4567881, 5806914, 76672799/5000000, 97341/6250, ⟨48951344180468, 48951344180468, 157609239/5000000, 315218481/10000000, 157609239/5000000, 164247239/5000000⟩⟩,
⟨5806914, 7382035, 155745597/10000000, 158145601/10000000, ⟨43415946054260, 43415946054260, 157009239/5000000, 314018481/10000000, 157009239/5000000, 163647239/5000000⟩⟩,
⟨7382035, 9384406, 79072799/5000000, 160545601/10000000, ⟨38506489263336, 38506489263336, 312818477/10000000, 3910231/125000, 312818477/10000000, 326094477/10000000⟩⟩,
⟨9384406, 11929918, 80272799/5000000, 162945601/10000000, ⟨34152192493986, 34152192493986, 155809239/5000000, 311618481/10000000, 155809239/5000000, 162447239/5000000⟩⟩,
⟨11929918, 15165899, 81472799/5000000, 165345601/10000000, ⟨30290276603722, 30290276603722, 310418477/10000000, 3880231/125000, 310418477/10000000, 323694477/10000000⟩⟩,
⟨15165899, 19279636, 82672799/5000000, 167745601/10000000, ⟨26865065505270, 26865065505270, 309218477/10000000, 3865231/125000, 309218477/10000000, 322494477/10000000⟩⟩,
⟨19279636, 24509221, 83872799/5000000, 170145601/10000000, ⟨23827175573743, 23827175573743, 308018477/10000000, 3850231/125000, 308018477/10000000, 321294477/10000000⟩⟩,
⟨24509221, 31157327, 85072799/5000000, 172545601/10000000, ⟨21132808752385, 21132808752385, 306818477/10000000, 3835231/125000, 306818477/10000000, 320094477/10000000⟩⟩,
⟨31157327, 39608725, 86272799/5000000, 174945601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨39608725, 59089275, 87472799/5000000, 178945601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨59089275, 112061680, 89472799/5000000, 185345601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨112061680, 343452713, 92672799/5000000, 196545601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨343452713, 2162563152, 98272799/5000000, 214945601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2162563152, 73060960137, 107472799/5000000, 250145601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨73060960137, 130293732712982, 125072799/5000000, 162504063/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨4913641/125000,[]⟩,⟨195364001/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2476 bins2 (restrictWindow PackedActualS8Row220.row (221) (443/2)) (443/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨128810469094761296, 140235427333151, 393971183/10000000, 196985593/5000000, 81435859/2500000, 79547/2000⟩, ⟨318967571, 2520, 97902999/5000000, 195806001/10000000, 3916007/500000, 4093559/312500⟩, 0, 1/20, 694232910575304535660345307745692646612788142721970760516116662957/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2520, 4412, 3916007/500000, 16784167/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4412, 7725, 1311263/156250, 89522173/10000000, ⟨1465554312592892, 140235427333152, 174605049/5000000, 349210101/10000000, 81435859/2500000, 45078583/1250000⟩⟩,
⟨7725, 12484, 8952217/1000000, 94322033/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨12484, 20175, 9432203/1000000, 24780499/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨20175, 32605, 99121993/10000000, 103922211/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨32605, 52693, 3247569/312500, 5436119/500000, ⟨561144485318240, 140235427333152, 169804997/5000000, 339609997/10000000, 81435859/2500000, 351976313/10000000⟩⟩,
⟨52693, 78608, 108722377/10000000, 112722289/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨78608, 117270, 56361143/5000000, 14590293/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨117270, 174947, 116722341/10000000, 24144477/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨174947, 260990, 60361191/5000000, 997779/80000, ⟨252138536745127, 140235427333152, 331609997/10000000, 33161/1000, 81435859/2500000, 172284057/5000000⟩⟩,
⟨260990, 359417, 31180593/2500000, 127922387/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨359417, 494963, 7995149/625000, 8195149/625000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨494963, 681628, 131122381/10000000, 26864479/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨681628, 938689, 16790299/1250000, 34380599/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨938689, 1292695, 137522393/10000000, 140722399/10000000, ⟨113293013107676, 113293013107676, 64721997/2000000, 80902497/2500000, 64721997/2000000, 67377197/2000000⟩⟩,
⟨1292695, 1780206, 35180599/2500000, 71961199/5000000, ⟨96541942206796, 96541942206796, 64401997/2000000, 80502497/2500000, 64401997/2000000, 67057197/2000000⟩⟩,
⟨1780206, 2263086, 28784479/2000000, 146322401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2263086, 2876946, 73161199/5000000, 185903/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2876946, 3657315, 148722397/10000000, 188903/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3657315, 4649359, 151122397/10000000, 153522401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4649359, 5910494, 76761199/5000000, 155922401/10000000, ⟨52983332588241, 52983332588241, 2468828/78125, 316009987/10000000, 2468828/78125, 10290187/312500⟩⟩,
⟨5910494, 7513710, 77961199/5000000, 158322401/10000000, ⟨46992001964758, 46992001964758, 2459453/78125, 314809987/10000000, 2459453/78125, 10252687/312500⟩⟩,
⟨7513710, 9551798, 79161199/5000000, 160722401/10000000, ⟨41678165711981, 41678165711981, 2450078/78125, 313609987/10000000, 2450078/78125, 10215187/312500⟩⟩,
⟨9551798, 12142715, 80361199/5000000, 163122401/10000000, ⟨36965217074177, 36965217074177, 2440703/78125, 312409987/10000000, 2440703/78125, 10177687/312500⟩⟩,
⟨12142715, 15436416, 81561199/5000000, 165522401/10000000, ⟨32785206604945, 32785206604945, 2431328/78125, 311209987/10000000, 2431328/78125, 10140187/312500⟩⟩,
⟨15436416, 19623531, 82761199/5000000, 167922401/10000000, ⟨29077869555440, 29077869555440, 2421953/78125, 310009987/10000000, 2421953/78125, 10102687/312500⟩⟩,
⟨19623531, 24946397, 83961199/5000000, 170322401/10000000, ⟨25789756821803, 25789756821803, 2412578/78125, 308809987/10000000, 2412578/78125, 10065187/312500⟩⟩,
⟨24946397, 31713087, 85161199/5000000, 172722401/10000000, ⟨22873462018924, 22873462018924, 307609983/10000000, 153804993/5000000, 307609983/10000000, 320885983/10000000⟩⟩,
⟨31713087, 40315235, 86361199/5000000, 175122401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨40315235, 60143263, 87561199/5000000, 179122401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨60143263, 114060549, 89561199/5000000, 185522401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨114060549, 349578954, 92761199/5000000, 196722401/10000000, ⟨6889354342604, 6889354342604, 295609983/10000000, 147804993/5000000, 295609983/10000000, 308885983/10000000⟩⟩,
⟨349578954, 2201137259, 98361199/5000000, 215122401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2201137259, 74364164291, 107561199/5000000, 250322401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨74364164291, 140235427333151, 125161199/5000000, 325743439/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨196985593/5000000,[]⟩,⟨195806001/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2520 bins3 (restrictWindow PackedActualS8Row220.row (443/2) (222)) (222) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1)) (.split (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job8 entry :=
  priceJob pe _ _ _ 222 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 31).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row220.row 220 222) 222 entry=true
    exact (windowNode PackedActualS8Row220.row (220) (221) (222) entry (.split (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1)) (.split (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3)) (by decide +kernel) (windowNode PackedActualS8Row220.row (220) (441/2) (221) entry (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row220.row (221) (443/2) (222) entry (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon220J8K18End23MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon220J8K24End29MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨911/3200, 917/3200, 974787037077/500000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨88865164662264064, 139383466153436, 78051793/2000000, 48782371/1250000, 162841249/5000000, 15793467/400000⟩, ⟨279356695, 2390, 97239999/5000000, 194480001/10000000, 15558097/2000000, 130074707/10000000⟩, 0, 1/20, 291725516381044344940524771874882588569685541275779088678215134893/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2390, 4533, 15558097/2000000, 42095697/5000000, ⟨1319892893064264, 139383466153437, 87040817/2500000, 348163271/10000000, 162841249/5000000, 71938121/2000000⟩⟩,
⟨4533, 7936, 84191391/10000000, 2805989/312500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7936, 13893, 17958329/2000000, 19078281/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨13893, 24323, 47695701/5000000, 50495889/5000000, ⟨569800702113166, 139383466153437, 84940769/2500000, 339763079/10000000, 162841249/5000000, 352110899/10000000⟩⟩,
⟨24323, 39308, 4039671/400000, 21158367/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨39308, 63525, 13223979/1250000, 11059189/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨63525, 102662, 110591887/10000000, 4615679/400000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨102662, 165909, 28847993/2500000, 120191949/10000000, ⟨218170776383166, 139383466153437, 330162991/10000000, 165081497/5000000, 162841249/5000000, 13728199/400000⟩⟩,
⟨165909, 247508, 60095973/5000000, 124191983/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨247508, 369239, 6209599/500000, 32047999/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨369239, 550840, 128191993/10000000, 66095999/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨550840, 821756, 26438399/2000000, 136191989/10000000, ⟨98030249523115, 98030249523115, 322162971/10000000, 161081487/5000000, 322162971/10000000, 335438971/10000000⟩⟩,
⟨821756, 1225917, 68095993/5000000, 70095999/5000000, ⟨80260343884906, 80260343884906, 160081483/5000000, 320162969/10000000, 160081483/5000000, 166719483/5000000⟩⟩,
⟨1225917, 1688244, 28038399/2000000, 35847999/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1688244, 2324928, 143391993/10000000, 73295999/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2324928, 3201724, 29318399/2000000, 149792001/10000000, ⟨49663760879928, 49663760879928, 63072593/2000000, 39420371/1250000, 63072593/2000000, 65727793/2000000⟩⟩,
⟨3201724, 4409183, 74895999/5000000, 152992001/10000000, ⟨42320665438397, 42320665438397, 62752593/2000000, 39220371/1250000, 62752593/2000000, 65407793/2000000⟩⟩,
⟨4409183, 6072008, 76495999/5000000, 156192001/10000000, ⟨36063293170322, 36063293170322, 62432593/2000000, 39020371/1250000, 62432593/2000000, 65087793/2000000⟩⟩,
⟨6072008, 8361931, 78095999/5000000, 159392001/10000000, ⟨30731110921049, 30731110921049, 62112593/2000000, 38820371/1250000, 62112593/2000000, 64767793/2000000⟩⟩,
⟨8361931, 11515448, 79695999/5000000, 162592001/10000000, ⟨26187324552999, 26187324552999, 61792593/2000000, 38620371/1250000, 61792593/2000000, 64447793/2000000⟩⟩,
⟨11515448, 14639003, 81295999/5000000, 164992001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨14639003, 18609820, 82495999/5000000, 167392001/10000000, ⟨20599679511173, 20599679511173, 61312593/2000000, 38320371/1250000, 61312593/2000000, 63967793/2000000⟩⟩,
⟨18609820, 23657718, 83695999/5000000, 169792001/10000000, ⟨18270276695241, 18270276695241, 61072593/2000000, 38170371/1250000, 61072593/2000000, 63727793/2000000⟩⟩,
⟨23657718, 32579701, 84895999/5000000, 172992001/10000000, ⟨15568902640961, 15568902640961, 60752593/2000000, 37970371/1250000, 60752593/2000000, 63407793/2000000⟩⟩,
⟨32579701, 48603203, 86495999/5000000, 176992001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨48603203, 92175045, 88495999/5000000, 183392001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨92175045, 282503076, 91695999/5000000, 194592001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨282503076, 1926941754, 97295999/5000000, 213792001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1926941754, 70522666095, 106895999/5000000, 249792001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨70522666095, 139383466153436, 124895999/5000000, 325682501/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨48782371/1250000,[]⟩,⟨194480001/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2390 bins0 (restrictWindow PackedActualS8Row220.row (220) (441/2)) (441/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨97015144206642720, 150091879124022, 391136433/10000000, 97784109/2500000, 163211343/5000000, 197851283/5000000⟩, ⟨291981207, 2432, 97460999/5000000, 194922001/10000000, 77964691/10000000, 6518839/500000⟩, 0, 1/20, 244770147762079564946721866701944060178060713154521696966933930761/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2432, 4614, 77964691/10000000, 42184253/5000000, ⟨1428238508588508, 150091879124023, 348952181/10000000, 43619023/1250000, 163211343/5000000, 22529879/625000⟩⟩,
⟨4614, 8077, 84368503/10000000, 89967759/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨8077, 14141, 22491939/2500000, 47784169/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨14141, 24757, 19113667/2000000, 101168637/10000000, ⟨616581550089054, 150091879124023, 85138029/2500000, 340552119/10000000, 163211343/5000000, 352897819/10000000⟩⟩,
⟨24757, 40009, 50584317/5000000, 105968599/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨40009, 64658, 26492149/2500000, 110768673/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨64658, 104493, 11076867/1000000, 23113751/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨104493, 168869, 7223047/625000, 120368787/10000000, ⟨236082919810442, 150091879124023, 330952041/10000000, 82738011/2500000, 163211343/5000000, 3439917/100000⟩⟩,
⟨168869, 251923, 7523049/625000, 124368789/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨251923, 375825, 62184393/5000000, 12836879/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨375825, 560665, 128368787/10000000, 13236879/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨560665, 836414, 132368787/10000000, 136368791/10000000, ⟨106078870498373, 106078870498373, 161476019/5000000, 322952041/10000000, 161476019/5000000, 168114019/5000000⟩⟩,
⟨836414, 1151850, 34092197/2500000, 139568801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1151850, 1586244, 69784399/5000000, 142768797/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1586244, 2184461, 71384397/5000000, 72984399/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2184461, 3008282, 29193759/2000000, 149168799/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3008282, 4142789, 37292199/2500000, 152368799/10000000, ⟨47664289794551, 47664289794551, 157476017/5000000, 314952037/10000000, 157476017/5000000, 164114017/5000000⟩⟩,
⟨4142789, 5705150, 38092199/2500000, 194461/12500, ⟨40616827627116, 40616827627116, 156676017/5000000, 313352037/10000000, 156676017/5000000, 163314017/5000000⟩⟩,
⟨5705150, 7252668, 155568797/10000000, 157968801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7252668, 9219948, 78984399/5000000, 160368801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9219948, 11720851, 80184399/5000000, 162768801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨11720851, 14900122, 81384399/5000000, 165168801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨14900122, 18941768, 82584399/5000000, 167568801/10000000, ⟨22290985894096, 22290985894096, 307352033/10000000, 76838009/2500000, 307352033/10000000, 320628033/10000000⟩⟩,
⟨18941768, 24079706, 83784399/5000000, 169968801/10000000, ⟨19770331139284, 19770331139284, 153076017/5000000, 306152037/10000000, 153076017/5000000, 159714017/5000000⟩⟩,
⟨24079706, 33160832, 84984399/5000000, 173168801/10000000, ⟨16847164807309, 16847164807309, 304552033/10000000, 76138009/2500000, 304552033/10000000, 317828033/10000000⟩⟩,
⟨33160832, 49470149, 86584399/5000000, 177168801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨49470149, 93819192, 88584399/5000000, 183568801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨93819192, 287542145, 91784399/5000000, 194768801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨287542145, 1961313031, 97384399/5000000, 213968801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1961313031, 71780594149, 106984399/5000000, 249968801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨71780594149, 150091879124022, 124984399/5000000, 326422689/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨97784109/2500000,[]⟩,⟨194922001/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2432 bins1 (restrictWindow PackedActualS8Row220.row (441/2) (221)) (221) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨105912572617247312, 161622987293065, 196006951/5000000, 78402781/2000000, 327162873/10000000, 396568457/10000000⟩, ⟨305176238, 2476, 97681999/5000000, 195364001/10000000, 15628799/2000000, 32672077/2500000⟩, 0, 1/20, 513431478146860189255554408665696352354028100965840082642611168203/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2476, 4696, 15628799/2000000, 16908933/2000000, ⟨1545551471902511, 161622987293066, 34974157/1000000, 349741573/10000000, 327162873/10000000, 180632973/5000000⟩⟩,
⟨4696, 8221, 42272331/5000000, 90144473/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨8221, 14393, 9014447/1000000, 47872487/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨14393, 25199, 95744971/10000000, 101345597/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨25199, 40723, 50672797/5000000, 21229097/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨40723, 65812, 53072741/5000000, 13868197/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨65812, 106357, 110945573/10000000, 3617049/312500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨106357, 171881, 23149113/2000000, 60272789/5000000, ⟨255466278411244, 161622987293066, 165870557/5000000, 331741117/10000000, 327162873/10000000, 6895569/200000⟩⟩,
⟨171881, 256416, 4821823/400000, 62272783/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨256416, 382529, 124545563/10000000, 128545599/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨382529, 570666, 32136399/2500000, 26509119/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨570666, 851334, 16568199/1250000, 85341/6250, ⟨114788274612227, 114788274612227, 323741103/10000000, 161870553/5000000, 323741103/10000000, 337017103/10000000⟩⟩,
⟨851334, 1172395, 136545597/10000000, 69872797/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1172395, 1614538, 139745591/10000000, 35736399/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1614538, 2223426, 142945593/10000000, 91341/6250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2223426, 3061942, 146145597/10000000, 149345601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3061942, 4216685, 74672799/5000000, 95341/6250, ⟨51577695949358, 51577695949358, 315741103/10000000, 157870553/5000000, 315741103/10000000, 329017103/10000000⟩⟩,
⟨4216685, 5806914, 152545597/10000000, 97341/6250, ⟨43951613203081, 43951613203081, 314141103/10000000, 157070553/5000000, 314141103/10000000, 327417103/10000000⟩⟩,
⟨5806914, 7996863, 155745597/10000000, 99341/6250, ⟨37453093022329, 37453093022329, 312541103/10000000, 156270553/5000000, 312541103/10000000, 325817103/10000000⟩⟩,
⟨7996863, 10166006, 158945597/10000000, 161345601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨10166006, 12923526, 80672799/5000000, 163745601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨12923526, 16429022, 81872799/5000000, 166145601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨16429022, 20885381, 83072799/5000000, 168545601/10000000, ⟨23175350766390, 23175350766390, 153870551/5000000, 61548221/2000000, 153870551/5000000, 160508551/5000000⟩⟩,
⟨20885381, 26550522, 84272799/5000000, 170945601/10000000, ⟨20554692551974, 20554692551974, 153270551/5000000, 61308221/2000000, 153270551/5000000, 159908551/5000000⟩⟩,
⟨26550522, 33752329, 85472799/5000000, 173345601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨33752329, 50352558, 86672799/5000000, 177345601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨50352558, 95492665, 88672799/5000000, 183745601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨95492665, 292671096, 91872799/5000000, 194945601/10000000, ⟨6190954329143, 6190954329143, 147270551/5000000, 58908221/2000000, 147270551/5000000, 153908551/5000000⟩⟩,
⟨292671096, 1996297396, 97472799/5000000, 214145601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1996297396, 73060960137, 107072799/5000000, 250145601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨73060960137, 161622987293065, 125072799/5000000, 81790719/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨78402781/2000000,[]⟩,⟨195364001/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2476 bins2 (restrictWindow PackedActualS8Row220.row (221) (443/2)) (443/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨115625999735776656, 174039995861131, 392891371/10000000, 196445687/5000000, 327903061/10000000, 79486869/2000000⟩, ⟨318967571, 2520, 97902999/5000000, 195806001/10000000, 3916007/500000, 4093559/312500⟩, 0, 1/20, 215395451742999882193078656370867434465717337943744261566981944761/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2520, 4780, 3916007/500000, 2118049/250000, ⟨1672405366598959, 174039995861132, 43816299/1250000, 70106079/2000000, 327903061/10000000, 362053323/10000000⟩⟩,
⟨4780, 8368, 84721957/10000000, 90321703/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨8368, 14650, 903217/100000, 47960979/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨14650, 25648, 19184391/2000000, 10152221/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨25648, 41449, 101522207/10000000, 6645137/625000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨41449, 66986, 106322189/10000000, 111122391/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨66986, 108254, 27780597/2500000, 115922357/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨108254, 174947, 57961177/5000000, 24144477/2000000, ⟨276440869950130, 174039995861132, 332530179/10000000, 166265091/5000000, 327903061/10000000, 69113039/2000000⟩⟩,
⟨174947, 260990, 60361191/5000000, 997779/80000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨260990, 389352, 31180593/2500000, 16090299/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨389352, 580845, 128722389/10000000, 66361197/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨580845, 866519, 132722391/10000000, 27344479/2000000, ⟨124212829783093, 124212829783093, 162265087/5000000, 324530177/10000000, 162265087/5000000, 168903087/5000000⟩⟩,
⟨866519, 1193308, 17090299/1250000, 174903/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1193308, 1643337, 139922397/10000000, 35780599/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1643337, 2263086, 143122393/10000000, 146322401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2263086, 3116558, 73161199/5000000, 149522399/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3116558, 4291899, 37380599/2500000, 190903/12500, ⟨55812407203562, 55812407203562, 79132543/2500000, 12661207/400000, 79132543/2500000, 82451543/2500000⟩⟩,
⟨4291899, 5910494, 152722397/10000000, 155922401/10000000, ⟨47560193227320, 47560193227320, 314930171/10000000, 157465087/5000000, 314930171/10000000, 328206171/10000000⟩⟩,
⟨5910494, 8139505, 77961199/5000000, 159122401/10000000, ⟨40528124227505, 40528124227505, 313330171/10000000, 156665087/5000000, 313330171/10000000, 326606171/10000000⟩⟩,
⟨8139505, 10347339, 79561199/5000000, 161522401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨10347339, 13154046, 80761199/5000000, 163922401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨13154046, 16722070, 81961199/5000000, 166322401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨16722070, 21257918, 83161199/5000000, 168722401/10000000, ⟨25078129290561, 25078129290561, 308530171/10000000, 154265087/5000000, 308530171/10000000, 321806171/10000000⟩⟩,
⟨21257918, 27024110, 84361199/5000000, 171122401/10000000, ⟨22242305462724, 22242305462724, 307330171/10000000, 153665087/5000000, 307330171/10000000, 320606171/10000000⟩⟩,
⟨27024110, 37215652, 85561199/5000000, 174322401/10000000, ⟨18953642500088, 18953642500088, 305730171/10000000, 152865087/5000000, 305730171/10000000, 319006171/10000000⟩⟩,
⟨37215652, 55519229, 87161199/5000000, 178322401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨55519229, 105291157, 89161199/5000000, 184722401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨105291157, 322702046, 92361199/5000000, 195922401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨322702046, 2201137259, 97961199/5000000, 215122401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2201137259, 80557737475, 107561199/5000000, 251122401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨80557737475, 174039995861131, 125561199/5000000, 40987883/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨196445687/5000000,[]⟩,⟨195806001/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2520 bins3 (restrictWindow PackedActualS8Row220.row (443/2) (222)) (222) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1)) (.split (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job8 entry :=
  priceJob pe _ _ _ 222 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 31).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row220.row 220 222) 222 entry=true
    exact (windowNode PackedActualS8Row220.row (220) (221) (222) entry (.split (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1)) (.split (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3)) (by decide +kernel) (windowNode PackedActualS8Row220.row (220) (441/2) (221) entry (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row220.row (221) (443/2) (222) entry (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon220J8K24End29MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon220J8K30End35MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨917/3200, 923/3200, 1945691551197/1000000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨79827672470614208, 172729862224760, 77837293/2000000, 97296617/2500000, 163913749/5000000, 394504713/10000000⟩, ⟨279356695, 2390, 97239999/5000000, 194480001/10000000, 15558097/2000000, 130074707/10000000⟩, 0, 1/20, 1807592738312111813033496143045348436954035110551569098968899899193/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2390, 4533, 15558097/2000000, 42095697/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4533, 8597, 84191391/10000000, 90591687/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨8597, 16304, 22647921/2500000, 96991659/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨16304, 28543, 12123957/1250000, 12823959/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨28543, 49971, 102591669/10000000, 108191983/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨49971, 87483, 5409599/500000, 113791999/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨87483, 141379, 28447999/2500000, 118591997/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨141379, 228479, 59295997/5000000, 123391997/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨228479, 369239, 61695997/5000000, 32047999/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨369239, 596718, 128191993/10000000, 132992001/10000000, ⟨103340104765918, 103340104765918, 64538093/2000000, 80672617/2500000, 64538093/2000000, 67193293/2000000⟩⟩,
⟨596718, 890198, 66495999/5000000, 136991993/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨890198, 1328020, 13699199/1000000, 70495999/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1328020, 1981173, 28198399/2000000, 72495999/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1981173, 2955563, 28998399/2000000, 148991999/10000000, ⟨46433706956859, 46433706956859, 157345233/5000000, 314690469/10000000, 157345233/5000000, 163983233/5000000⟩⟩,
⟨2955563, 4409183, 37247999/2500000, 152992001/10000000, ⟨38016699031555, 38016699031555, 62538093/2000000, 78172617/2500000, 62538093/2000000, 65193293/2000000⟩⟩,
⟨4409183, 6072008, 76495999/5000000, 156192001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6072008, 8361931, 78095999/5000000, 159392001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨8361931, 11515448, 79695999/5000000, 162592001/10000000, ⟨23524101657195, 23524101657195, 61578093/2000000, 76972617/2500000, 61578093/2000000, 64233293/2000000⟩⟩,
⟨11515448, 15858243, 81295999/5000000, 165792001/10000000, ⟨20045917219040, 20045917219040, 61258093/2000000, 76572617/2500000, 61258093/2000000, 63913293/2000000⟩⟩,
⟨15858243, 21838827, 82895999/5000000, 168992001/10000000, ⟨17082003746305, 17082003746305, 60938093/2000000, 76172617/2500000, 60938093/2000000, 63593293/2000000⟩⟩,
⟨21838827, 30074855, 84495999/5000000, 172192001/10000000, ⟨14556323396051, 14556323396051, 60618093/2000000, 75772617/2500000, 60618093/2000000, 63273293/2000000⟩⟩,
⟨30074855, 44866411, 86095999/5000000, 176192001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨44866411, 85088291, 88095999/5000000, 182592001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨85088291, 260783208, 91295999/5000000, 193792001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨260783208, 1778791432, 96895999/5000000, 212992001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1778791432, 70522666095, 106495999/5000000, 249792001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨70522666095, 172729862224760, 124895999/5000000, 327827501/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨97296617/2500000,[]⟩,⟨194480001/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2390 bins0 (restrictWindow PackedActualS8Row220.row (220) (441/2)) (441/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨87127567879761456, 186090875819425, 48757687/1250000, 390061499/10000000, 328572561/10000000, 49421181/1250000⟩, ⟨291981207, 2432, 97460999/5000000, 194922001/10000000, 77964691/10000000, 6518839/500000⟩, 0, 1/20, 1517386931169585872571810670977108201484719519837869931700953364063/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2432, 4614, 77964691/10000000, 42184253/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4614, 8750, 84368503/10000000, 90768091/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨8750, 16595, 11346011/1250000, 97168569/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨16595, 29053, 48584283/5000000, 25692193/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨29053, 50862, 102768769/10000000, 21673743/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨50862, 89043, 13546089/1250000, 28492187/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨89043, 143900, 22793749/2000000, 5938437/500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨143900, 232554, 118768737/10000000, 123568779/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨232554, 375825, 15446097/1250000, 12836879/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨375825, 607361, 128368787/10000000, 33292197/2500000, ⟨111797512444534, 111797512444534, 323477103/10000000, 161738553/5000000, 323477103/10000000, 336753103/10000000⟩⟩,
⟨607361, 906077, 26633757/2000000, 137168797/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨906077, 1351708, 68584397/5000000, 141168797/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1351708, 2016512, 70584397/5000000, 181461/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2016512, 3008282, 145168797/10000000, 149168799/10000000, ⟨50233833124712, 50233833124712, 315477097/10000000, 3154771/100000, 315477097/10000000, 328753097/10000000⟩⟩,
⟨3008282, 4487830, 37292199/2500000, 191461/12500, ⟨41127981206474, 41127981206474, 313477097/10000000, 3134771/100000, 313477097/10000000, 326753097/10000000⟩⟩,
⟨4487830, 6180316, 153168797/10000000, 156368801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6180316, 8511085, 78184399/5000000, 159568801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨8511085, 11720851, 79784399/5000000, 162768801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨11720851, 16141110, 81384399/5000000, 165968801/10000000, ⟨21686471334131, 21686471334131, 38384637/1250000, 307077099/10000000, 38384637/1250000, 40044137/1250000⟩⟩,
⟨16141110, 22228370, 82984399/5000000, 169168801/10000000, ⟨18479992154676, 18479992154676, 38184637/1250000, 305477099/10000000, 38184637/1250000, 39844137/1250000⟩⟩,
⟨22228370, 30611306, 84584399/5000000, 172368801/10000000, ⟨15747610401752, 15747610401752, 37984637/1250000, 303877099/10000000, 37984637/1250000, 39644137/1250000⟩⟩,
⟨30611306, 45666703, 86184399/5000000, 176368801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨45666703, 86606029, 88184399/5000000, 182768801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨86606029, 265434854, 91384399/5000000, 193968801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨265434854, 1810520119, 96984399/5000000, 213168801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1810520119, 71780594149, 106584399/5000000, 249968801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨71780594149, 186090875819425, 124984399/5000000, 82143141/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨390061499/10000000,[]⟩,⟨194922001/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2432 bins1 (restrictWindow PackedActualS8Row220.row (441/2) (221)) (221) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨95095007153526640, 200485391565817, 390936527/10000000, 39093653/1000000, 329317623/10000000, 396234181/10000000⟩, ⟨305176238, 2476, 97681999/5000000, 195364001/10000000, 15628799/2000000, 32672077/2500000⟩, 0, 1/20, 318443287871669643537458042791920149990737661885101179453267351009/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2476, 4696, 15628799/2000000, 16908933/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4696, 8906, 42272331/5000000, 45472403/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨8906, 16891, 90944803/10000000, 24336341/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨16891, 29571, 97345361/10000000, 12868187/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨29571, 51769, 102945493/10000000, 108545469/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨51769, 89997, 54272733/5000000, 57037659/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨89997, 146467, 22815063/2000000, 29736389/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨146467, 236702, 118945553/10000000, 61872787/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨236702, 382529, 123745571/10000000, 128545599/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨382529, 618195, 32136399/2500000, 66672797/5000000, ⟨120946964043083, 120946964043083, 324263731/10000000, 162131867/5000000, 324263731/10000000, 337539731/10000000⟩⟩,
⟨618195, 922239, 133345591/10000000, 68672799/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨922239, 1375819, 27469119/2000000, 141345599/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1375819, 2052481, 35336399/2500000, 90841/6250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2052481, 3061942, 145345597/10000000, 149345601/10000000, ⟨54344955249595, 54344955249595, 19766483/625000, 316263731/10000000, 19766483/625000, 20596233/625000⟩⟩,
⟨3061942, 4567881, 74672799/5000000, 153345601/10000000, ⟨44493884668341, 44493884668341, 314263727/10000000, 31426373/1000000, 314263727/10000000, 327539727/10000000⟩⟩,
⟨4567881, 6290555, 76672799/5000000, 97841/6250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6290555, 8662899, 156545597/10000000, 159745601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨8662899, 11929918, 79872799/5000000, 162945601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨11929918, 16429022, 81472799/5000000, 166145601/10000000, ⟨23461288491985, 23461288491985, 307863727/10000000, 30786373/1000000, 307863727/10000000, 321139727/10000000⟩⟩,
⟨16429022, 22624863, 83072799/5000000, 169345601/10000000, ⟨19992390976699, 19992390976699, 306263727/10000000, 30626373/1000000, 306263727/10000000, 319539727/10000000⟩⟩,
⟨22624863, 31157327, 84672799/5000000, 172545601/10000000, ⟨17036391797815, 17036391797815, 304663727/10000000, 30466373/1000000, 304663727/10000000, 317939727/10000000⟩⟩,
⟨31157327, 46481270, 86272799/5000000, 176545601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨46481270, 88150840, 88272799/5000000, 182945601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨88150840, 270169473, 91472799/5000000, 194145601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨270169473, 1996297396, 97072799/5000000, 214145601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1996297396, 79145993269, 107072799/5000000, 250945601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨79145993269, 200485391565817, 125472799/5000000, 164658813/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨39093653/1000000,[]⟩,⟨195364001/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2476 bins2 (restrictWindow PackedActualS8Row220.row (221) (443/2)) (443/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨103791034291339680, 215993353001908, 195905779/5000000, 391811561/10000000, 165031343/5000000, 12409341/312500⟩, ⟨318967571, 2520, 97902999/5000000, 195806001/10000000, 3916007/500000, 4093559/312500⟩, 0, 1/20, 267317782979338820352390214523741181796950675751425753528087220337/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2520, 4780, 3916007/500000, 2118049/250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4780, 9065, 84721957/10000000, 91121763/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9065, 17192, 569511/62500, 24380499/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨17192, 30098, 97521993/10000000, 51561071/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨30098, 52693, 103122139/10000000, 5436119/500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨52693, 89997, 108722377/10000000, 57037659/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨89997, 149080, 22815063/2000000, 23824477/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨149080, 240924, 59561191/5000000, 12392237/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨240924, 389352, 123922367/10000000, 16090299/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨389352, 629222, 128722389/10000000, 33380599/2500000, ⟨130845228624677, 130845228624677, 325050361/10000000, 81262591/2500000, 325050361/10000000, 338326361/10000000⟩⟩,
⟨629222, 938689, 133522393/10000000, 34380599/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨938689, 1400360, 137522393/10000000, 141522401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1400360, 2089091, 70761199/5000000, 72761199/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2089091, 3116558, 29104479/2000000, 149522399/10000000, ⟨58792541304830, 58792541304830, 7926259/250000, 317050363/10000000, 7926259/250000, 8258159/250000⟩⟩,
⟨3116558, 4649359, 37380599/2500000, 153522401/10000000, ⟨48135257456090, 48135257456090, 315050359/10000000, 157525181/5000000, 315050359/10000000, 328326359/10000000⟩⟩,
⟨4649359, 6402761, 76761199/5000000, 195903/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6402761, 8817421, 156722397/10000000, 159922401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨8817421, 12142715, 79961199/5000000, 163122401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨12142715, 16722070, 81561199/5000000, 166322401/10000000, ⟨25381356037892, 25381356037892, 308650359/10000000, 154325181/5000000, 308650359/10000000, 321926359/10000000⟩⟩,
⟨16722070, 23028427, 83161199/5000000, 169522401/10000000, ⟨21628564844139, 21628564844139, 307050359/10000000, 153525181/5000000, 307050359/10000000, 320326359/10000000⟩⟩,
⟨23028427, 31713087, 84761199/5000000, 172722401/10000000, ⟨18430646961011, 18430646961011, 152725179/5000000, 305450361/10000000, 152725179/5000000, 159363179/5000000⟩⟩,
⟨31713087, 47310366, 86361199/5000000, 176722401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨47310366, 97195988, 88361199/5000000, 183922401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨97195988, 297891534, 91961199/5000000, 195122401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨297891534, 2031905785, 97561199/5000000, 214322401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2031905785, 80557737475, 107161199/5000000, 251122401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨80557737475, 215993353001908, 125561199/5000000, 330062689/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨391811561/10000000,[]⟩,⟨195806001/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2520 bins3 (restrictWindow PackedActualS8Row220.row (443/2) (222)) (222) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1)) (.split (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job8 entry :=
  priceJob pe _ _ _ 222 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 31).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row220.row 220 222) 222 entry=true
    exact (windowNode PackedActualS8Row220.row (220) (221) (222) entry (.split (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1)) (.split (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3)) (by decide +kernel) (windowNode PackedActualS8Row220.row (220) (441/2) (221) entry (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row220.row (221) (443/2) (222) entry (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon220J8K30End35MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon220J8K36End41MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨923/3200, 929/3200, 971493330451/500000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨71709283567914944, 214054120819042, 77622793/2000000, 24257123/625000, 164986249/5000000, 98534641/2500000⟩, ⟨254414, 254414, 6223359/500000, 124467183/10000000, 6223359/500000, 6878359/500000⟩, 0, 1/20, 112002252944200110425997436975044730397030797824227744068287110329/500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2390, 3038, 15558097/2000000, 20047387/2500000, ⟨1301012588602390, 214054120819043, 348019191/10000000, 174009597/5000000, 164986249/5000000, 72004109/2000000⟩⟩,
⟨3038, 3863, 16037909/2000000, 16518399/2000000, ⟨1153753494703084, 214054120819043, 21676123/625000, 346817971/10000000, 164986249/5000000, 11216639/312500⟩⟩,
⟨3863, 4910, 10323999/1250000, 42495147/5000000, ⟨1023374609121795, 214054120819043, 345618819/10000000, 172809411/5000000, 164986249/5000000, 178921129/5000000⟩⟩,
⟨4910, 6002, 84990291/10000000, 43499241/5000000, ⟨925608614840941, 214054120819043, 86153681/2500000, 344614727/10000000, 164986249/5000000, 71385267/2000000⟩⟩,
⟨6002, 7326, 86998479/10000000, 88991851/10000000, ⟨837803029455413, 214054120819043, 8590451/250000, 343618043/10000000, 164986249/5000000, 89003601/2500000⟩⟩,
⟨7326, 9313, 11123981/1250000, 91391667/10000000, ⟨743071461581811, 214054120819043, 85604533/2500000, 68483627/2000000, 164986249/5000000, 354912859/10000000⟩⟩,
⟨9313, 11839, 5711979/625000, 46895773/5000000, ⟨659049254797037, 214054120819043, 21326137/625000, 68243639/2000000, 164986249/5000000, 176903631/5000000⟩⟩,
⟨11839, 15051, 93791543/10000000, 96191999/10000000, ⟨584511022986264, 214054120819043, 170008983/5000000, 340017969/10000000, 164986249/5000000, 176348681/5000000⟩⟩,
⟨15051, 19133, 24047999/2500000, 985917/100000, ⟨518422506907579, 214054120819043, 67763623/2000000, 169409059/5000000, 164986249/5000000, 4394797/125000⟩⟩,
⟨19133, 24323, 98591697/10000000, 50495889/5000000, ⟨459797720291413, 214054120819043, 84404519/2500000, 337618079/10000000, 164986249/5000000, 175232959/5000000⟩⟩,
⟨24323, 30921, 4039671/400000, 10339191/1000000, ⟨407801311547219, 214054120819043, 33641801/1000000, 336418013/10000000, 164986249/5000000, 349343973/10000000⟩⟩,
⟨30921, 36286, 103391907/10000000, 52495937/5000000, ⟨376448729249814, 214054120819043, 83904507/2500000, 335618031/10000000, 164986249/5000000, 174296897/5000000⟩⟩,
⟨36286, 42582, 104991871/10000000, 106591871/10000000, ⟨347506038650087, 214054120819043, 33481803/1000000, 334818033/10000000, 164986249/5000000, 347841779/10000000⟩⟩,
⟨42582, 49971, 26647967/2500000, 108191983/10000000, ⟨320786706989315, 214054120819043, 167008987/5000000, 334017977/10000000, 164986249/5000000, 347087881/10000000⟩⟩,
⟨49971, 59874, 5409599/500000, 54999989/5000000, ⟨293059798777640, 214054120819043, 41639247/1250000, 333113979/10000000, 164986249/5000000, 173116917/5000000⟩⟩,
⟨59874, 74548, 4399999/400000, 56095993/5000000, ⟨262637892807571, 214054120819043, 83004493/2500000, 13280719/400000, 164986249/5000000, 172597623/5000000⟩⟩,
⟨74548, 94769, 112191983/10000000, 57295989/5000000, ⟨232939014943806, 214054120819043, 41352247/1250000, 330817979/10000000, 164986249/5000000, 344054149/10000000⟩⟩,
⟨94769, 120475, 4583679/400000, 116991977/10000000, ⟨206598382059940, 206598382059940, 329617977/10000000, 16480899/500000, 329617977/10000000, 342893977/10000000⟩⟩,
⟨120475, 153154, 58495987/5000000, 59695997/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨153154, 194697, 119391991/10000000, 121791999/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨194697, 254414, 30447999/2500000, 124467183/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨254414, 433306, 6223359/500000, 32447999/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨433306, 700255, 129791993/10000000, 8412/625, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨700255, 1131664, 134591997/10000000, 69695999/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1131664, 1828853, 27878399/2000000, 144191997/10000000, ⟨53025647943602, 53025647943602, 316017967/10000000, 31601797/1000000, 316017967/10000000, 329293967/10000000⟩⟩,
⟨1828853, 2728329, 72095997/5000000, 9262/625, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2728329, 4070189, 148191997/10000000, 152192001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4070189, 6072008, 76095999/5000000, 156192001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6072008, 9058372, 78095999/5000000, 160192001/10000000, ⟨23825954475746, 23825954475746, 61603593/2000000, 19251123/625000, 61603593/2000000, 64258793/2000000⟩⟩,
⟨9058372, 12474535, 80095999/5000000, 163392001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨12474535, 17179029, 81695999/5000000, 166592001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨17179029, 23657718, 83295999/5000000, 169792001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨23657718, 38232633, 84895999/5000000, 174592001/10000000, ⟨11597337062530, 11597337062530, 60163593/2000000, 18801123/625000, 60163593/2000000, 62818793/2000000⟩⟩,
⟨38232633, 72507459, 87295999/5000000, 180992001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨72507459, 222224791, 90495999/5000000, 192192001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨222224791, 1642031447, 96095999/5000000, 212192001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1642031447, 70522666095, 106095999/5000000, 249792001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨70522666095, 214054120819042, 124895999/5000000, 329972501/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨24257123/625000,[]⟩,⟨124467183/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2390 bins0 (restrictWindow PackedActualS8Row220.row (220) (441/2)) (441/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨78247712217726352, 230724102232246, 194493279/5000000, 388986561/10000000, 82680609/2500000, 197501033/5000000⟩, ⟨261714, 261714, 62375037/5000000, 124750077/10000000, 62375037/5000000, 68925037/5000000⟩, 0, 1/20, 1881326722180442264066889684679407820658132614594412973910253597721/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2432, 3092, 77964691/10000000, 10045717/1250000, ⟨1407187297071124, 230724102232247, 348803691/10000000, 174401847/5000000, 82680609/2500000, 360804571/10000000⟩⟩,
⟨3092, 3931, 80365733/10000000, 82766493/10000000, ⟨1248015923958088, 230724102232247, 347603313/10000000, 86900829/2500000, 82680609/2500000, 89929277/2500000⟩⟩,
⟨3931, 4998, 8276649/1000000, 85167933/10000000, ⟨1106811142798829, 230724102232247, 346402593/10000000, 86600649/2500000, 82680609/2500000, 71725073/2000000⟩⟩,
⟨4998, 6002, 8516793/1000000, 43499241/5000000, ⟨1010005300802201, 230724102232247, 172743659/5000000, 345487321/10000000, 82680609/2500000, 71558097/2000000⟩⟩,
⟨6002, 7456, 86998479/10000000, 17833549/2000000, ⟨906188818217937, 230724102232247, 344402687/10000000, 34440269/1000000, 82680609/2500000, 356798119/10000000⟩⟩,
⟨7456, 9479, 44583871/5000000, 91568343/10000000, ⟨803693372472404, 230724102232247, 85800597/2500000, 343202391/10000000, 82680609/2500000, 355696113/10000000⟩⟩,
⟨9479, 12050, 4578417/500000, 93968201/10000000, ⟨712817125599732, 230724102232247, 342002459/10000000, 171001231/5000000, 82680609/2500000, 11080951/312500⟩⟩,
⟨12050, 15319, 46984099/5000000, 96368493/10000000, ⟨632202837226927, 230724102232247, 340802313/10000000, 85200579/2500000, 82680609/2500000, 353480523/10000000⟩⟩,
⟨15319, 19474, 9636849/1000000, 98768357/10000000, ⟨560717442101721, 230724102232247, 339602381/10000000, 21225149/625000, 82680609/2500000, 352366769/10000000⟩⟩,
⟨19474, 24757, 49384177/5000000, 101168637/10000000, ⟨497304787666588, 230724102232247, 338402241/10000000, 84600561/2500000, 82680609/2500000, 351248767/10000000⟩⟩,
⟨24757, 31472, 50584317/5000000, 103568537/10000000, ⟨441071988267327, 230724102232247, 337202291/10000000, 168601147/5000000, 82680609/2500000, 43765859/1250000⟩⟩,
⟨31472, 36933, 51784267/5000000, 105168609/10000000, ⟨407159296794042, 230724102232247, 67280451/2000000, 168201129/5000000, 82680609/2500000, 349376609/10000000⟩⟩,
⟨36933, 46951, 52584303/5000000, 107568599/10000000, ⟨361118073877515, 230724102232247, 335202259/10000000, 167601131/5000000, 82680609/2500000, 348247859/10000000⟩⟩,
⟨46951, 59868, 26892149/2500000, 859367/78125, ⟨319796917755694, 230724102232247, 333987071/10000000, 166993537/5000000, 82680609/2500000, 173550317/5000000⟩⟩,
⟨59868, 75877, 109998973/10000000, 11236869/1000000, ⟨284064245055280, 230724102232247, 166401107/5000000, 332802217/10000000, 82680609/2500000, 13839119/400000⟩⟩,
⟨75877, 96459, 112368687/10000000, 22953747/2000000, ⟨251941825041749, 230724102232247, 20725137/625000, 66320439/2000000, 82680609/2500000, 172418419/5000000⟩⟩,
⟨96459, 122624, 28692183/2500000, 58584391/5000000, ⟨223451826670101, 223451826670101, 41300271/1250000, 330402171/10000000, 41300271/1250000, 42959771/1250000⟩⟩,
⟨122624, 155885, 117168779/10000000, 5978437/500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨155885, 198169, 119568737/10000000, 30492189/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨198169, 261714, 121968753/10000000, 124750077/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨261714, 441035, 62375037/5000000, 129968797/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨441035, 712745, 64984397/5000000, 134768791/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨712745, 1151850, 33692197/2500000, 139568801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1151850, 1861475, 69784399/5000000, 144368799/10000000, ⟨57351270688074, 57351270688074, 3960027/125000, 316802163/10000000, 3960027/125000, 4125977/125000⟩⟩,
⟨1861475, 2776995, 36092199/2500000, 148368801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2776995, 4142789, 74184399/5000000, 152368799/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4142789, 6180316, 38092199/2500000, 156368801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6180316, 9219948, 78184399/5000000, 160368801/10000000, ⟨25769584299097, 25769584299097, 308802159/10000000, 154401081/5000000, 308802159/10000000, 322078159/10000000⟩⟩,
⟨9219948, 13754546, 80184399/5000000, 164368801/10000000, ⟨21098351265062, 21098351265062, 306802159/10000000, 153401081/5000000, 306802159/10000000, 320078159/10000000⟩⟩,
⟨13754546, 18941768, 82184399/5000000, 167568801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨18941768, 26085234, 83784399/5000000, 170768801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨26085234, 38914597, 85384399/5000000, 174768801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨38914597, 79947441, 87384399/5000000, 181968801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨79947441, 245027253, 90984399/5000000, 193168801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨245027253, 1810520119, 96584399/5000000, 213168801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1810520119, 77758989352, 106584399/5000000, 250768801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨77758989352, 230724102232246, 125384399/5000000, 330722439/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨388986561/10000000,[]⟩,⟨124750077/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2432 bins1 (restrictWindow PackedActualS8Row220.row (441/2) (221)) (221) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨85382312619388304, 248692298691500, 24366197/625000, 77971831/2000000, 331472373/10000000, 197932783/5000000⟩, ⟨269223, 269223, 15629119/1250000, 25006591/2000000, 15629119/1250000, 17266619/1250000⟩, 0, 1/20, 1580053142928072891448807807680206681219647516948841895937238762921/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2476, 3148, 15628799/2000000, 20136307/2500000, ⟨1521775373868034, 248692298691501, 349586539/10000000, 174793271/5000000, 331472373/10000000, 180793551/5000000⟩⟩,
⟨3148, 4002, 3221809/400000, 82945497/10000000, ⟨1349675522135148, 248692298691501, 69677281/2000000, 43548301/1250000, 331472373/10000000, 180249861/5000000⟩⟩,
⟨4002, 5087, 41472747/5000000, 85344437/10000000, ⟨1197118231339751, 248692298691501, 173593467/5000000, 347186937/10000000, 331472373/10000000, 89852247/2500000⟩⟩,
⟨5087, 6467, 42672217/5000000, 43872339/5000000, ⟨1061735853575102, 248692298691501, 172993407/5000000, 345986817/10000000, 331472373/10000000, 358313693/10000000⟩⟩,
⟨6467, 8221, 3509787/400000, 90144473/10000000, ⟨941684863281640, 248692298691501, 86196729/2500000, 344786919/10000000, 331472373/10000000, 178607309/5000000⟩⟩,
⟨8221, 10452, 9014447/1000000, 5784093/625000, ⟨835157168444325, 248692298691501, 343586409/10000000, 85896603/2500000, 331472373/10000000, 44513873/1250000⟩⟩,
⟨10452, 13287, 18509097/2000000, 18989083/2000000, ⟨740720639764035, 248692298691501, 68477289/2000000, 21399153/625000, 331472373/10000000, 355003839/10000000⟩⟩,
⟨13287, 16891, 23736353/2500000, 24336341/2500000, ⟨656961974148035, 248692298691501, 341186471/10000000, 170593237/5000000, 331472373/10000000, 353892661/10000000⟩⟩,
⟨16891, 21473, 97345361/10000000, 49872759/5000000, ⟨582668515534891, 248692298691501, 169993197/5000000, 339986397/10000000, 331472373/10000000, 352777349/10000000⟩⟩,
⟨21473, 25199, 19949103/2000000, 101345597/10000000, ⟨537868685328471, 248692298691501, 169593177/5000000, 339186357/10000000, 331472373/10000000, 352031569/10000000⟩⟩,
⟨25199, 32034, 50672797/5000000, 103745533/10000000, ⟨477048273119682, 248692298691501, 337986387/10000000, 33798639/1000000, 331472373/10000000, 438637/12500⟩⟩,
⟨32034, 37592, 10374553/1000000, 105345467/10000000, ⟨440372507082924, 248692298691501, 337186419/10000000, 168593211/5000000, 331472373/10000000, 43769921/1250000⟩⟩,
⟨37592, 47789, 13168183/1250000, 107745509/10000000, ⟨390574551075674, 248692298691501, 167993199/5000000, 335986401/10000000, 331472373/10000000, 349030551/10000000⟩⟩,
⟨47789, 60752, 53872753/5000000, 55072777/5000000, ⟨346407769221366, 248692298691501, 41848297/1250000, 334786379/10000000, 331472373/10000000, 86974409/2500000⟩⟩,
⟨60752, 77231, 110145551/10000000, 28136391/2500000, ⟨307235987503266, 248692298691501, 333586371/10000000, 166793187/5000000, 331472373/10000000, 173380313/5000000⟩⟩,
⟨77231, 98180, 112545561/10000000, 5747279/500000, ⟨272493658516840, 248692298691501, 332386363/10000000, 166193183/5000000, 331472373/10000000, 10800609/312500⟩⟩,
⟨98180, 124811, 114945577/10000000, 2933639/250000, ⟨241680428506954, 241680428506954, 331186373/10000000, 41398297/1250000, 331186373/10000000, 344462373/10000000⟩⟩,
⟨124811, 158666, 117345557/10000000, 3742049/312500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨158666, 201704, 23949113/2000000, 122145567/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨201704, 269223, 30536391/2500000, 25006591/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨269223, 448902, 15629119/1250000, 81341/6250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨448902, 725459, 130145597/10000000, 84341/6250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨725459, 1172395, 134945597/10000000, 69872797/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1172395, 1894679, 139745591/10000000, 144545601/10000000, ⟨62029758868184, 62029758868184, 19849147/625000, 63517271/2000000, 19849147/625000, 20678897/625000⟩⟩,
⟨1894679, 2826528, 72272799/5000000, 74272799/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2826528, 4216685, 29709119/2000000, 95341/6250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4216685, 6290555, 152545597/10000000, 97841/6250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6290555, 9384406, 156545597/10000000, 160545601/10000000, ⟨27871768070103, 27871768070103, 19349147/625000, 61917271/2000000, 19349147/625000, 20178897/625000⟩⟩,
⟨9384406, 13999889, 80272799/5000000, 164545601/10000000, ⟨22819473371101, 22819473371101, 19224147/625000, 61517271/2000000, 19224147/625000, 20053897/625000⟩⟩,
⟨13999889, 19279636, 82272799/5000000, 167745601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨19279636, 26550522, 83872799/5000000, 170945601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨26550522, 39608725, 85472799/5000000, 174945601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨39608725, 81373481, 87472799/5000000, 182145601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨81373481, 249397857, 91072799/5000000, 193345601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨249397857, 1842814758, 96672799/5000000, 213345601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1842814758, 79145993269, 106672799/5000000, 250945601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨79145993269, 248692298691500, 125472799/5000000, 41434047/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨77971831/2000000,[]⟩,⟨25006591/2000000,[]⟩)
private theorem ok2 : check rules2 v2 2476 bins2 (restrictWindow PackedActualS8Row220.row (221) (443/2)) (443/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨93167443515152848, 268059811827575, 195365873/5000000, 390731749/10000000, 332222311/10000000, 49591133/1250000⟩, ⟨276947, 276947, 125315813/10000000, 15664477/1250000, 125315813/10000000, 138415813/10000000⟩, 0, 1/20, 663512590620997001813790399907011558918717540371200573311507870347/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2520, 3204, 3916007/500000, 16144311/2000000, ⟨1645954876861045, 268059811827576, 350370969/10000000, 87592743/2500000, 332222311/10000000, 362371061/10000000⟩⟩,
⟨3204, 3760, 5045097/625000, 5145109/625000, ⟨1519393472488704, 268059811827576, 2796567/80000, 174785439/5000000, 332222311/10000000, 45205811/1250000⟩⟩,
⟨3760, 4780, 82321741/10000000, 2118049/250000, ⟨1347566575710538, 268059811827576, 348370767/10000000, 34837077/1000000, 332222311/10000000, 22534773/625000⟩⟩,
⟨4780, 6002, 84721957/10000000, 43499241/5000000, ⟨1202586109491108, 268059811827576, 173616253/5000000, 347232509/10000000, 332222311/10000000, 359518769/10000000⟩⟩,
⟨6002, 7131, 86998479/10000000, 88722069/10000000, ⟨1103288167568458, 268059811827576, 43296339/1250000, 69274143/2000000, 332222311/10000000, 89682703/2500000⟩⟩,
⟨7131, 9065, 44361033/5000000, 91121763/10000000, ⟨978543811077595, 268059811827576, 69034173/2000000, 86292717/2500000, 332222311/10000000, 357630347/10000000⟩⟩,
⟨9065, 11524, 569511/62500, 5845117/625000, ⟨867885742592909, 268059811827576, 34397081/1000000, 343970813/10000000, 332222311/10000000, 178262849/5000000⟩⟩,
⟨11524, 14650, 93521869/10000000, 47960979/5000000, ⟨769742323408884, 268059811827576, 21423173/625000, 342770771/10000000, 332222311/10000000, 71083411/2000000⟩⟩,
⟨14650, 18624, 19184391/2000000, 19664413/2000000, ⟨682696532883323, 268059811827576, 170785357/5000000, 341570717/10000000, 332222311/10000000, 17715219/500000⟩⟩,
⟨18624, 23676, 49161031/5000000, 100722173/10000000, ⟨605494235814117, 268059811827576, 17018533/500000, 340370663/10000000, 332222311/10000000, 44148459/1250000⟩⟩,
⟨23676, 30098, 10072217/1000000, 51561071/5000000, ⟨537026058534956, 268059811827576, 84792669/2500000, 339170679/10000000, 332222311/10000000, 176033491/5000000⟩⟩,
⟨30098, 38263, 103122139/10000000, 26380597/2500000, ⟨476293516618646, 268059811827576, 337970553/10000000, 84492639/2500000, 332222311/10000000, 350942101/10000000⟩⟩,
⟨38263, 48641, 21104477/2000000, 53961111/5000000, ⟨422437954737530, 268059811827576, 67354127/2000000, 168385319/5000000, 332222311/10000000, 349813339/10000000⟩⟩,
⟨48641, 59868, 107922219/10000000, 859367/78125, ⟨380773576975894, 268059811827576, 335732259/10000000, 167866131/5000000, 332222311/10000000, 348833241/10000000⟩⟩,
⟨59868, 72565, 109998973/10000000, 111922381/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨72565, 92248, 55961189/5000000, 2858059/250000, ⟨306750796576860, 268059811827576, 166785283/5000000, 333570569/10000000, 332222311/10000000, 346783011/10000000⟩⟩,
⟨92248, 117270, 114322357/10000000, 14590293/1250000, ⟨272063772738730, 268059811827576, 13294823/400000, 166185289/5000000, 332222311/10000000, 172819561/5000000⟩⟩,
⟨117270, 149080, 116722341/10000000, 23824477/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨149080, 205302, 59561191/5000000, 978579/80000, ⟨205621057635044, 205621057635044, 329570559/10000000, 164785281/5000000, 329570559/10000000, 342846559/10000000⟩⟩,
⟨205302, 276947, 30580593/2500000, 15664477/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨276947, 456909, 125315813/10000000, 130322397/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨456909, 738399, 65161197/5000000, 67561199/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨738399, 1193308, 27024479/2000000, 174903/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1193308, 1928474, 139922397/10000000, 144722397/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1928474, 2876946, 72361197/5000000, 185903/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2876946, 4291899, 148722397/10000000, 190903/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4291899, 6402761, 152722397/10000000, 195903/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6402761, 9551798, 156722397/10000000, 160722401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9551798, 14249608, 80361199/5000000, 164722401/10000000, ⟨24680998186476, 24680998186476, 154185273/5000000, 308370549/10000000, 154185273/5000000, 160823273/5000000⟩⟩,
⟨14249608, 19623531, 82361199/5000000, 167922401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨19623531, 27024110, 83961199/5000000, 171122401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨27024110, 40315235, 85561199/5000000, 175122401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨40315235, 82824958, 87561199/5000000, 182322401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨82824958, 274988544, 91161199/5000000, 194322401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨274988544, 2031905785, 97161199/5000000, 214322401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2031905785, 87267155208, 107161199/5000000, 251922401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨87267155208, 268059811827575, 125961199/5000000, 166111157/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨390731749/10000000,[]⟩,⟨15664477/1250000,[]⟩)
private theorem ok3 : check rules3 v3 2520 bins3 (restrictWindow PackedActualS8Row220.row (443/2) (222)) (222) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1)) (.split (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job8 entry :=
  priceJob pe _ _ _ 222 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 31).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row220.row 220 222) 222 entry=true
    exact (windowNode PackedActualS8Row220.row (220) (221) (222) entry (.split (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1)) (.split (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3)) (by decide +kernel) (windowNode PackedActualS8Row220.row (220) (441/2) (221) entry (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row220.row (221) (443/2) (222) entry (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon220J8K36End41MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon220J8K48End53MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨187/640, 941/3200, 484132421717/250000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨57865434328140544, 328727415841237, 77193793/2000000, 48246121/1250000, 167131249/5000000, 393305119/10000000⟩, ⟨27078212, 27078212, 85571199/5000000, 171142401/10000000, 85571199/5000000, 92209199/5000000⟩, 0, 1/20, 3440084314925990386787894114601112428521256554210340424631730329469/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2390, 3038, 15558097/2000000, 20047387/2500000, ⟨1049845358370595, 328727415841238, 345874191/10000000, 172937097/5000000, 167131249/5000000, 358443989/10000000⟩⟩,
⟨3038, 3863, 16037909/2000000, 16518399/2000000, ⟨931015396568202, 328727415841238, 43084121/1250000, 344672971/10000000, 167131249/5000000, 89333313/2500000⟩⟩,
⟨3863, 4910, 10323999/1250000, 42495147/5000000, ⟨825806831288999, 328727415841238, 343473819/10000000, 171736911/5000000, 167131249/5000000, 89055109/2500000⟩⟩,
⟨4910, 6002, 84990291/10000000, 43499241/5000000, ⟨746915069440253, 328727415841238, 85617431/2500000, 342469727/10000000, 167131249/5000000, 7105711/200000⟩⟩,
⟨6002, 7326, 86998479/10000000, 88991851/10000000, ⟨676060807872318, 328727415841238, 4268413/125000, 341473043/10000000, 167131249/5000000, 354354779/10000000⟩⟩,
⟨7326, 9313, 11123981/1250000, 91391667/10000000, ⟨599617660669482, 328727415841238, 85068283/2500000, 68054627/2000000, 167131249/5000000, 353230531/10000000⟩⟩,
⟨9313, 11839, 5711979/625000, 46895773/5000000, ⟨531816376834248, 328727415841238, 42384149/1250000, 67814639/2000000, 167131249/5000000, 176051103/5000000⟩⟩,
⟨11839, 15051, 93791543/10000000, 96191999/10000000, ⟨471668137398874, 328727415841238, 168936483/5000000, 337872969/10000000, 167131249/5000000, 87742387/2500000⟩⟩,
⟨15051, 19133, 24047999/2500000, 985917/100000, ⟨418338352234118, 328727415841238, 67334623/2000000, 168336559/5000000, 167131249/5000000, 34983317/1000000⟩⟩,
⟨19133, 24323, 98591697/10000000, 50495889/5000000, ⟨371031384835314, 328727415841238, 83868269/2500000, 335473079/10000000, 167131249/5000000, 13947701/400000⟩⟩,
⟨24323, 30921, 4039671/400000, 10339191/1000000, ⟨329073152570495, 328727415841238, 33427301/1000000, 334273013/10000000, 167131249/5000000, 347547751/10000000⟩⟩,
⟨30921, 39308, 103391907/10000000, 21158367/2000000, ⟨291862799289366, 291862799289366, 41634131/1250000, 333073051/10000000, 41634131/1250000, 43293631/1250000⟩⟩,
⟨39308, 49971, 13223979/1250000, 108191983/10000000, ⟨258857168877589, 258857168877589, 165936487/5000000, 331872977/10000000, 165936487/5000000, 172574487/5000000⟩⟩,
⟨49971, 59868, 5409599/500000, 859367/78125, ⟨236494934078620, 236494934078620, 165484739/5000000, 330969481/10000000, 165484739/5000000, 172122739/5000000⟩⟩,
⟨59868, 74548, 109998973/10000000, 56095993/5000000, ⟨211934284965270, 211934284965270, 82468243/2500000, 13194919/400000, 82468243/2500000, 85787243/2500000⟩⟩,
⟨74548, 89997, 112191983/10000000, 57037659/5000000, ⟨192887995920501, 192887995920501, 328931307/10000000, 32893131/1000000, 328931307/10000000, 342207307/10000000⟩⟩,
⟨89997, 111212, 22815063/2000000, 116191937/10000000, ⟨173517543893730, 173517543893730, 327872997/10000000, 327873/10000, 327872997/10000000, 341148997/10000000⟩⟩,
⟨111212, 141379, 58095967/5000000, 118591997/10000000, ⟨153895798897298, 153895798897298, 326672967/10000000, 32667297/1000000, 326672967/10000000, 339948967/10000000⟩⟩,
⟨141379, 179728, 59295997/5000000, 7562/625, ⟨136493303962232, 136493303962232, 65094593/2000000, 40684121/1250000, 65094593/2000000, 67749793/2000000⟩⟩,
⟨179728, 228479, 120991997/10000000, 123391997/10000000, ⟨121058718585546, 121058718585546, 324272967/10000000, 32427297/1000000, 324272967/10000000, 337548967/10000000⟩⟩,
⟨228479, 290453, 61695997/5000000, 31447993/2500000, ⟨107369587336107, 107369587336107, 323072979/10000000, 161536491/5000000, 323072979/10000000, 336348979/10000000⟩⟩,
⟨290453, 340850, 125791969/10000000, 127391979/10000000, ⟨99114585264365, 99114585264365, 20142061/625000, 322272979/10000000, 20142061/625000, 20971811/625000⟩⟩,
⟨340850, 399992, 15923997/1250000, 8062/625, ⟨91494200082474, 91494200082474, 64294593/2000000, 40184121/1250000, 64294593/2000000, 66949793/2000000⟩⟩,
⟨399992, 469395, 128991997/10000000, 130592001/10000000, ⟨84459788124903, 84459788124903, 64134593/2000000, 40084121/1250000, 64134593/2000000, 66789793/2000000⟩⟩,
⟨469395, 550840, 65295999/5000000, 66095999/5000000, ⟨77966220604905, 77966220604905, 159936483/5000000, 319872969/10000000, 159936483/5000000, 166574483/5000000⟩⟩,
⟨550840, 646416, 26438399/2000000, 133791987/10000000, ⟨71971933243947, 71971933243947, 79768243/2500000, 12762919/400000, 79768243/2500000, 83087243/2500000⟩⟩,
⟨646416, 758577, 8361999/625000, 135391997/10000000, ⟨66438433164706, 66438433164706, 318272967/10000000, 31827297/1000000, 318272967/10000000, 331548967/10000000⟩⟩,
⟨758577, 890198, 67695997/5000000, 136991993/10000000, ⟨61330415945469, 61330415945469, 317472969/10000000, 79368243/2500000, 317472969/10000000, 330748969/10000000⟩⟩,
⟨890198, 1044657, 13699199/1000000, 138591993/10000000, ⟨56615110311960, 56615110311960, 316672969/10000000, 79168243/2500000, 316672969/10000000, 329948969/10000000⟩⟩,
⟨1044657, 1225917, 13859199/1000000, 70095999/5000000, ⟨52262319840141, 52262319840141, 157936483/5000000, 315872969/10000000, 157936483/5000000, 164574483/5000000⟩⟩,
⟨1225917, 1438627, 28038399/2000000, 141791999/10000000, ⟨48244200511001, 48244200511001, 157536483/5000000, 315072969/10000000, 157536483/5000000, 164174483/5000000⟩⟩,
⟨1438627, 1688244, 35447999/2500000, 35847999/2500000, ⟨44535015699903, 44535015699903, 314272967/10000000, 31427297/1000000, 314272967/10000000, 327548967/10000000⟩⟩,
⟨1688244, 1981173, 143391993/10000000, 72495999/5000000, ⟨41110997730484, 41110997730484, 156736483/5000000, 313472969/10000000, 156736483/5000000, 163374483/5000000⟩⟩,
⟨1981173, 2324928, 28998399/2000000, 73295999/5000000, ⟨37950234452332, 37950234452332, 156336483/5000000, 312672969/10000000, 156336483/5000000, 162974483/5000000⟩⟩,
⟨2324928, 2728329, 29318399/2000000, 9262/625, ⟨35032477164250, 35032477164250, 62374593/2000000, 38984121/1250000, 62374593/2000000, 65029793/2000000⟩⟩,
⟨2728329, 3201724, 148191997/10000000, 149792001/10000000, ⟨32339051017437, 32339051017437, 62214593/2000000, 38884121/1250000, 62214593/2000000, 64869793/2000000⟩⟩,
⟨3201724, 3757258, 74895999/5000000, 151392001/10000000, ⟨29852706302678, 29852706302678, 62054593/2000000, 38784121/1250000, 62054593/2000000, 64709793/2000000⟩⟩,
⟨3757258, 4409183, 75695999/5000000, 152992001/10000000, ⟨27557521509761, 27557521509761, 61894593/2000000, 38684121/1250000, 61894593/2000000, 64549793/2000000⟩⟩,
⟨4409183, 5174224, 76495999/5000000, 154592001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5174224, 6577728, 77295999/5000000, 156992001/10000000, ⟨22562190502985, 22562190502985, 61494593/2000000, 38434121/1250000, 61494593/2000000, 64149793/2000000⟩⟩,
⟨6577728, 8361931, 78495999/5000000, 159392001/10000000, ⟨20010868011005, 20010868011005, 61254593/2000000, 38284121/1250000, 61254593/2000000, 63909793/2000000⟩⟩,
⟨8361931, 10630098, 79695999/5000000, 161792001/10000000, ⟨17748047527268, 17748047527268, 61014593/2000000, 38134121/1250000, 61014593/2000000, 63669793/2000000⟩⟩,
⟨10630098, 13513503, 80895999/5000000, 164192001/10000000, ⟨15741106093076, 15741106093076, 60774593/2000000, 37984121/1250000, 60774593/2000000, 63429793/2000000⟩⟩,
⟨13513503, 17179029, 82095999/5000000, 166592001/10000000, ⟨13961108774439, 13961108774439, 60534593/2000000, 37834121/1250000, 60534593/2000000, 63189793/2000000⟩⟩,
⟨17179029, 21838827, 83295999/5000000, 168992001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨21838827, 27078212, 84495999/5000000, 171142401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨27078212, 30074855, 85571199/5000000, 172192001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨30074855, 61786781, 86095999/5000000, 179392001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨61786781, 205139337, 89695999/5000000, 191392001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨205139337, 1642031447, 95695999/5000000, 212192001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1642031447, 76396292159, 106095999/5000000, 250592001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨76396292159, 328727415841237, 125295999/5000000, 334262501/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨48246121/1250000,[]⟩,⟨171142401/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2390 bins0 (restrictWindow PackedActualS8Row220.row (220) (441/2)) (441/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨63110811382877392, 354673495072230, 386836683/10000000, 193418343/5000000, 167511093/5000000, 394165929/10000000⟩, ⟨28152198, 28152198, 85765679/5000000, 171531361/10000000, 85765679/5000000, 92403679/5000000⟩, 0, 1/20, 723002839184153637790075919669436882182649590136861002354988997709/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2432, 3092, 77964691/10000000, 10045717/1250000, ⟨1134969056203526, 354673495072231, 43331727/1250000, 346653819/10000000, 167511093/5000000, 71844733/2000000⟩⟩,
⟨3092, 3931, 80365733/10000000, 82766493/10000000, ⟨1006589142959041, 354673495072231, 172726719/5000000, 345453441/10000000, 167511093/5000000, 358113577/10000000⟩⟩,
⟨3931, 4998, 8276649/1000000, 85167933/10000000, ⟨892700211800186, 354673495072231, 172126359/5000000, 344252721/10000000, 167511093/5000000, 178499589/5000000⟩⟩,
⟨4998, 6002, 8516793/1000000, 43499241/5000000, ⟨814621312598507, 354673495072231, 343337443/10000000, 171668723/5000000, 167511093/5000000, 89036753/2500000⟩⟩,
⟨6002, 7456, 86998479/10000000, 17833549/2000000, ⟨730887970560617, 354673495072231, 85563203/2500000, 68450563/2000000, 167511093/5000000, 5548971/156250⟩⟩,
⟨7456, 9479, 44583871/5000000, 91568343/10000000, ⟨648220112795634, 354673495072231, 341052513/10000000, 85263129/2500000, 167511093/5000000, 354009427/10000000⟩⟩,
⟨9479, 12050, 4578417/500000, 93968201/10000000, ⟨574923737566074, 354673495072231, 42481573/1250000, 339852587/10000000, 167511093/5000000, 176440509/5000000⟩⟩,
⟨12050, 15319, 46984099/5000000, 96368493/10000000, ⟨509904160583373, 354673495072231, 169326219/5000000, 338652441/10000000, 167511093/5000000, 351748351/10000000⟩⟩,
⟨15319, 19474, 9636849/1000000, 98768357/10000000, ⟨452247506343767, 354673495072231, 168726253/5000000, 337452509/10000000, 167511093/5000000, 17530591/500000⟩⟩,
⟨19474, 24757, 49384177/5000000, 101168637/10000000, ⟨401101933394522, 354673495072231, 168126183/5000000, 336252369/10000000, 167511093/5000000, 87367753/2500000⟩⟩,
⟨24757, 31472, 50584317/5000000, 103568537/10000000, ⟨355747283452258, 354673495072231, 2617597/78125, 335052419/10000000, 167511093/5000000, 34832629/1000000⟩⟩,
⟨31472, 40009, 51784267/5000000, 105968599/10000000, ⟨315518563072421, 315518563072421, 66770477/2000000, 83463097/2500000, 66770477/2000000, 69425677/2000000⟩⟩,
⟨40009, 50862, 26492149/2500000, 21673743/2000000, ⟨279838231123568, 279838231123568, 332652327/10000000, 33265233/1000000, 332652327/10000000, 345928327/10000000⟩⟩,
⟨50862, 59874, 13546089/1250000, 54999989/5000000, ⟨257919766651178, 257919766651178, 66367339/2000000, 165918349/5000000, 66367339/2000000, 69022539/2000000⟩⟩,
⟨59874, 75877, 4399999/400000, 11236869/1000000, ⟨229112449197486, 229112449197486, 330652339/10000000, 165326171/5000000, 330652339/10000000, 343928339/10000000⟩⟩,
⟨75877, 89997, 112368687/10000000, 57037659/5000000, ⟨210372877520077, 210372877520077, 13191961/400000, 82449757/2500000, 13191961/400000, 13723001/400000⟩⟩,
⟨89997, 113196, 22815063/2000000, 116368763/10000000, ⟨187580730783275, 187580730783275, 328652303/10000000, 164326153/5000000, 328652303/10000000, 341928303/10000000⟩⟩,
⟨113196, 143900, 2909219/250000, 5938437/500000, ⟨166369367966781, 166369367966781, 163726157/5000000, 327452317/10000000, 163726157/5000000, 170364157/5000000⟩⟩,
⟨143900, 182933, 118768737/10000000, 60584377/5000000, ⟨147556292768154, 147556292768154, 326252307/10000000, 32625231/1000000, 326252307/10000000, 339528307/10000000⟩⟩,
⟨182933, 232554, 121168751/10000000, 123568779/10000000, ⟨130870528653069, 130870528653069, 65010459/2000000, 162526149/5000000, 65010459/2000000, 67665659/2000000⟩⟩,
⟨232554, 295634, 15446097/1250000, 15746097/1250000, ⟨116071761130748, 116071761130748, 40481537/1250000, 323852299/10000000, 40481537/1250000, 42141037/1250000⟩⟩,
⟨295634, 346930, 125968773/10000000, 25513757/2000000, ⟨107147695708840, 107147695708840, 80763073/2500000, 64610459/2000000, 80763073/2500000, 84082073/2500000⟩⟩,
⟨346930, 407126, 63784391/5000000, 129168781/10000000, ⟨98909804749592, 98909804749592, 322252293/10000000, 40281537/1250000, 322252293/10000000, 335528293/10000000⟩⟩,
⟨407126, 477767, 64584389/5000000, 65384393/5000000, ⟨91305237216168, 91305237216168, 321452291/10000000, 160726147/5000000, 321452291/10000000, 334728291/10000000⟩⟩,
⟨477767, 560665, 130768783/10000000, 13236879/1000000, ⟨84285339569186, 84285339569186, 320652289/10000000, 80163073/2500000, 320652289/10000000, 333928289/10000000⟩⟩,
⟨560665, 657947, 132368787/10000000, 66984399/5000000, ⟨77805143526532, 77805143526532, 63970457/2000000, 2498846/78125, 63970457/2000000, 66625657/2000000⟩⟩,
⟨657947, 772108, 26793759/2000000, 135568799/10000000, ⟨71823197824017, 71823197824017, 63810457/2000000, 2492596/78125, 63810457/2000000, 66465657/2000000⟩⟩,
⟨772108, 906077, 33892199/2500000, 137168797/10000000, ⟨66301172775211, 66301172775211, 159126143/5000000, 318252289/10000000, 159126143/5000000, 165764143/5000000⟩⟩,
⟨906077, 1063291, 68584397/5000000, 27753759/2000000, ⟨61203702401601, 61203702401601, 317452287/10000000, 31745229/1000000, 317452287/10000000, 330728287/10000000⟩⟩,
⟨1063291, 1247784, 17346099/1250000, 140368799/10000000, ⟨56498127902604, 56498127902604, 63330457/2000000, 2473846/78125, 63330457/2000000, 65985657/2000000⟩⟩,
⟨1247784, 1464288, 35092199/2500000, 70984399/5000000, ⟨52154346985878, 52154346985878, 63170457/2000000, 2467596/78125, 63170457/2000000, 65825657/2000000⟩⟩,
⟨1464288, 1718358, 28393759/2000000, 143568799/10000000, ⟨48144528644455, 48144528644455, 63010457/2000000, 2461346/78125, 63010457/2000000, 65665657/2000000⟩⟩,
⟨1718358, 2016512, 35892199/2500000, 181461/12500, ⟨44442999102501, 44442999102501, 78563071/2500000, 314252287/10000000, 78563071/2500000, 81882071/2500000⟩⟩,
⟨2016512, 2366399, 145168797/10000000, 146768801/10000000, ⟨41026056817064, 41026056817064, 78363071/2500000, 313452287/10000000, 78363071/2500000, 81682071/2500000⟩⟩,
⟨2366399, 2776995, 73384399/5000000, 148368801/10000000, ⟨37871823345615, 37871823345615, 78163071/2500000, 312652287/10000000, 78163071/2500000, 81482071/2500000⟩⟩,
⟨2776995, 3258833, 74184399/5000000, 149968799/10000000, ⟨34960103602583, 34960103602583, 62370457/2000000, 2436346/78125, 62370457/2000000, 65025657/2000000⟩⟩,
⟨3258833, 3824277, 37492199/2500000, 151568801/10000000, ⟨32272238686034, 32272238686034, 311052283/10000000, 155526143/5000000, 311052283/10000000, 324328283/10000000⟩⟩,
⟨3824277, 4487830, 75784399/5000000, 191461/12500, ⟨29791033167164, 29791033167164, 77563071/2500000, 310252287/10000000, 77563071/2500000, 80882071/2500000⟩⟩,
⟨4487830, 5266518, 153168797/10000000, 154768801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5266518, 6695056, 77384399/5000000, 157168801/10000000, ⟨24390834351076, 24390834351076, 77063071/2500000, 308252287/10000000, 77063071/2500000, 80382071/2500000⟩⟩,
⟨6695056, 8511085, 78584399/5000000, 159568801/10000000, ⟨21632728503131, 21632728503131, 307052283/10000000, 153526143/5000000, 307052283/10000000, 320328283/10000000⟩⟩,
⟨8511085, 10819709, 79784399/5000000, 161968801/10000000, ⟨19186509520815, 19186509520815, 76463071/2500000, 305852287/10000000, 76463071/2500000, 79782071/2500000⟩⟩,
⟨10819709, 13754546, 80984399/5000000, 164368801/10000000, ⟨17016907324702, 17016907324702, 76163071/2500000, 304652287/10000000, 76163071/2500000, 79482071/2500000⟩⟩,
⟨13754546, 17485455, 82184399/5000000, 166768801/10000000, ⟨15092642839556, 15092642839556, 75863071/2500000, 303452287/10000000, 75863071/2500000, 79182071/2500000⟩⟩,
⟨17485455, 22228370, 83384399/5000000, 169168801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨22228370, 28152198, 84584399/5000000, 171531361/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨28152198, 30611306, 85765679/5000000, 172368801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨30611306, 62888885, 86184399/5000000, 179568801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨62888885, 208798451, 89784399/5000000, 191568801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨208798451, 1671320718, 95784399/5000000, 212368801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1671320718, 84235307560, 106184399/5000000, 251568801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨84235307560, 354673495072230, 125784399/5000000, 335022189/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨193418343/5000000,[]⟩,⟨171531361/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2432 bins1 (restrictWindow PackedActualS8Row220.row (441/2) (221)) (221) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨68831670575886344, 382667468683246, 193852201/5000000, 77540881/2000000, 335781873/10000000, 395026737/10000000⟩, ⟨29268780, 29268780, 85960159/5000000, 171920321/10000000, 85960159/5000000, 92598159/5000000⟩, 0, 1/20, 1215628589567504718759276120304690975830550415021056163495889983957/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2476, 3148, 15628799/2000000, 20136307/2500000, ⟨1226792037028927, 382667468683247, 347431789/10000000, 21714487/625000, 335781873/10000000, 72000363/2000000⟩⟩,
⟨3148, 4002, 3221809/400000, 82945497/10000000, ⟨1088052291791026, 382667468683247, 69246331/2000000, 173115829/5000000, 335781873/10000000, 358891813/10000000⟩⟩,
⟨4002, 5087, 41472747/5000000, 85344437/10000000, ⟨965066946678772, 382667468683247, 43129023/1250000, 345032187/10000000, 335781873/10000000, 357778447/10000000⟩⟩,
⟨5087, 6467, 42672217/5000000, 43872339/5000000, ⟨855927302387139, 382667468683247, 2686188/78125, 343832067/10000000, 335781873/10000000, 356660483/10000000⟩⟩,
⟨6467, 8221, 3509787/400000, 90144473/10000000, ⟨759147185256509, 382667468683247, 171316083/5000000, 342632169/10000000, 335781873/10000000, 355538719/10000000⟩⟩,
⟨8221, 10452, 9014447/1000000, 5784093/625000, ⟨673268986677649, 382667468683247, 341431659/10000000, 170715831/5000000, 335781873/10000000, 177206181/5000000⟩⟩,
⟨10452, 13287, 18509097/2000000, 18989083/2000000, ⟨597138183551847, 382667468683247, 68046339/2000000, 170115849/5000000, 335781873/10000000, 353282479/10000000⟩⟩,
⟨13287, 16891, 23736353/2500000, 24336341/2500000, ⟨529615429685291, 382667468683247, 339031721/10000000, 84757931/2500000, 335781873/10000000, 176074269/5000000⟩⟩,
⟨16891, 21473, 97345361/10000000, 49872759/5000000, ⟨469723132178677, 382667468683247, 84457911/2500000, 337831647/10000000, 335781873/10000000, 175505219/5000000⟩⟩,
⟨21473, 25199, 19949103/2000000, 101345597/10000000, ⟨433607371665493, 382667468683247, 84257901/2500000, 337031607/10000000, 335781873/10000000, 87562363/2500000⟩⟩,
⟨25199, 32034, 50672797/5000000, 103745533/10000000, ⟨384576484014244, 382667468683247, 335831637/10000000, 8395791/250000, 335781873/10000000, 69820931/2000000⟩⟩,
⟨32034, 37592, 10374553/1000000, 105345467/10000000, ⟨355010006268274, 355010006268274, 335031669/10000000, 41878959/1250000, 335031669/10000000, 348307669/10000000⟩⟩,
⟨37592, 47789, 13168183/1250000, 107745509/10000000, ⟨314864964536702, 314864964536702, 10432239/312500, 333831651/10000000, 10432239/312500, 5423557/156250⟩⟩,
⟨47789, 59868, 53872753/5000000, 859367/78125, ⟨281313733913325, 281313733913325, 66540983/2000000, 166352459/5000000, 66540983/2000000, 69196183/2000000⟩⟩,
⟨59868, 71293, 109998973/10000000, 873012/78125, ⟨257789286880410, 257789286880410, 66366327/2000000, 165915819/5000000, 66366327/2000000, 69021527/2000000⟩⟩,
⟨71293, 89997, 111745533/10000000, 57037659/5000000, ⟨229442725996893, 229442725996893, 41333343/1250000, 330666747/10000000, 41333343/1250000, 42992843/1250000⟩⟩,
⟨89997, 115215, 22815063/2000000, 58272777/5000000, ⟨202784052612142, 202784052612142, 164715813/5000000, 329431629/10000000, 164715813/5000000, 171353813/5000000⟩⟩,
⟨115215, 146467, 116545551/10000000, 29736389/2500000, ⟨179853302607376, 179853302607376, 2625853/80000, 82057907/2500000, 2625853/80000, 2732061/80000⟩⟩,
⟨146467, 186196, 118945553/10000000, 121345553/10000000, ⟨159515590811457, 159515590811457, 163515813/5000000, 327031629/10000000, 163515813/5000000, 170153813/5000000⟩⟩,
⟨186196, 236702, 2426911/200000, 61872787/5000000, ⟨141477490069889, 141477490069889, 5091119/156250, 325831619/10000000, 5091119/156250, 10597113/312500⟩⟩,
⟨236702, 300908, 123745571/10000000, 78841/6250, ⟨125479113892592, 125479113892592, 324631603/10000000, 162315803/5000000, 324631603/10000000, 337907603/10000000⟩⟩,
⟨300908, 353118, 126145597/10000000, 127745577/10000000, ⟨115831953878350, 115831953878350, 161915807/5000000, 323831617/10000000, 161915807/5000000, 168553807/5000000⟩⟩,
⟨353118, 414388, 63872787/5000000, 64672791/5000000, ⟨106926345770597, 106926345770597, 80757903/2500000, 64606323/2000000, 80757903/2500000, 84076903/2500000⟩⟩,
⟨414388, 486289, 129345579/10000000, 26189117/2000000, ⟨98705439657336, 98705439657336, 32223161/1000000, 322231613/10000000, 32223161/1000000, 33550761/1000000⟩⟩,
⟨486289, 570666, 65472791/5000000, 26509119/2000000, ⟨91116559155663, 91116559155663, 64286321/2000000, 40178951/1250000, 64286321/2000000, 66941521/2000000⟩⟩,
⟨570666, 669683, 16568199/1250000, 134145599/10000000, ⟨84111169778779, 84111169778779, 320631603/10000000, 160315803/5000000, 320631603/10000000, 333907603/10000000⟩⟩,
⟨669683, 785880, 33536399/2500000, 27149119/2000000, ⟨77644409598943, 77644409598943, 63966321/2000000, 39978951/1250000, 63966321/2000000, 66621521/2000000⟩⟩,
⟨785880, 922239, 16968199/1250000, 68672799/5000000, ⟨71674812953807, 71674812953807, 79757901/2500000, 319031607/10000000, 79757901/2500000, 83076901/2500000⟩⟩,
⟨922239, 1082257, 27469119/2000000, 69472797/5000000, ⟨66164206505830, 66164206505830, 159115803/5000000, 318231609/10000000, 159115803/5000000, 165753803/5000000⟩⟩,
⟨1082257, 1270041, 138945591/10000000, 140545599/10000000, ⟨61077245054909, 61077245054909, 317431603/10000000, 158715803/5000000, 317431603/10000000, 330707603/10000000⟩⟩,
⟨1270041, 1490407, 35136399/2500000, 142145599/10000000, ⟨56381401791259, 56381401791259, 316631603/10000000, 158315803/5000000, 316631603/10000000, 329907603/10000000⟩⟩,
⟨1490407, 1749009, 35536399/2500000, 89841/6250, ⟨52046590898439, 52046590898439, 315831603/10000000, 157915803/5000000, 315831603/10000000, 329107603/10000000⟩⟩,
⟨1749009, 2052481, 143745597/10000000, 90841/6250, ⟨48045059709419, 48045059709419, 315031603/10000000, 157515803/5000000, 315031603/10000000, 328307603/10000000⟩⟩,
⟨2052481, 2408609, 145345597/10000000, 146945601/10000000, ⟨44351177826533, 44351177826533, 157115801/5000000, 62846321/2000000, 157115801/5000000, 163753801/5000000⟩⟩,
⟨2408609, 2826528, 73472799/5000000, 74272799/5000000, ⟨40941303356336, 40941303356336, 78357901/2500000, 313431607/10000000, 78357901/2500000, 81676901/2500000⟩⟩,
⟨2826528, 3316962, 29709119/2000000, 93841/6250, ⟨37793582583017, 37793582583017, 312631603/10000000, 156315803/5000000, 312631603/10000000, 325907603/10000000⟩⟩,
⟨3316962, 3892491, 150145597/10000000, 94841/6250, ⟨34887873717034, 34887873717034, 311831603/10000000, 155915803/5000000, 311831603/10000000, 325107603/10000000⟩⟩,
⟨3892491, 4567881, 151745597/10000000, 153345601/10000000, ⟨32205564769434, 32205564769434, 155515801/5000000, 62206321/2000000, 155515801/5000000, 162153801/5000000⟩⟩,
⟨4567881, 5360458, 76672799/5000000, 154945601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5360458, 6814477, 77472799/5000000, 98341/6250, ⟨26367687635173, 26367687635173, 309031603/10000000, 154515803/5000000, 309031603/10000000, 322307603/10000000⟩⟩,
⟨6814477, 8662899, 157345597/10000000, 159745601/10000000, ⟨23386039812588, 23386039812588, 153915801/5000000, 61566321/2000000, 153915801/5000000, 160553801/5000000⟩⟩,
⟨8662899, 11012703, 79872799/5000000, 162145601/10000000, ⟨20741556637140, 20741556637140, 153315801/5000000, 61326321/2000000, 153315801/5000000, 159953801/5000000⟩⟩,
⟨11012703, 13999889, 81072799/5000000, 164545601/10000000, ⟨18396110688599, 18396110688599, 152715801/5000000, 61086321/2000000, 152715801/5000000, 159353801/5000000⟩⟩,
⟨13999889, 17797347, 82272799/5000000, 166945601/10000000, ⟨16315886523924, 16315886523924, 152115801/5000000, 60846321/2000000, 152115801/5000000, 158753801/5000000⟩⟩,
⟨17797347, 22624863, 83472799/5000000, 169345601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨22624863, 29268780, 84672799/5000000, 171920321/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨29268780, 31157327, 85960159/5000000, 172545601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨31157327, 64010647, 86272799/5000000, 179745601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨64010647, 212522835, 89872799/5000000, 191745601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨212522835, 1701132427, 95872799/5000000, 212545601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1701132427, 85737830966, 106272799/5000000, 251745601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨85737830966, 382667468683246, 125872799/5000000, 83945469/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨77540881/2000000,[]⟩,⟨171920321/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2476 bins2 (restrictWindow PackedActualS8Row220.row (221) (443/2)) (443/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨75071113339429376, 412870974637170, 388572121/10000000, 97143031/2500000, 336541561/10000000, 49485943/1250000⟩, ⟨30429649, 30429649, 86154639/5000000, 172309281/10000000, 86154639/5000000, 92792639/5000000⟩, 0, 1/20, 2043910186357494361055093460694968738957141191298336090593745855379/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2520, 2957, 3916007/500000, 79919307/10000000, ⟨1380534278025550, 412870974637171, 87153117/2500000, 348612471/10000000, 336541561/10000000, 361151583/10000000⟩⟩,
⟨2957, 3760, 9989913/1250000, 5145109/625000, ⟨1224274867667006, 412870974637171, 277929/8000, 347411253/10000000, 336541561/10000000, 36004177/1000000⟩⟩,
⟨3760, 4780, 82321741/10000000, 2118049/250000, ⟨1085822679261751, 412870974637171, 173105571/5000000, 69242229/2000000, 336541561/10000000, 358929013/10000000⟩⟩,
⟨4780, 6002, 84721957/10000000, 43499241/5000000, ⟨969002418869054, 412870974637171, 345072881/10000000, 86268221/2500000, 336541561/10000000, 357869921/10000000⟩⟩,
⟨6002, 7131, 86998479/10000000, 88722069/10000000, ⟨888991561307691, 412870974637171, 344211087/10000000, 34421109/1000000, 336541561/10000000, 357065677/10000000⟩⟩,
⟨7131, 9065, 44361033/5000000, 91121763/10000000, ⟨788476860342901, 412870974637171, 8575281/250000, 343011243/10000000, 336541561/10000000, 88985629/2500000⟩⟩,
⟨9065, 11524, 569511/62500, 5845117/625000, ⟨699312404523256, 412870974637171, 68362237/2000000, 85452797/2500000, 336541561/10000000, 354815143/10000000⟩⟩,
⟨11524, 14650, 93521869/10000000, 47960979/5000000, ⟨620231821573862, 412870974637171, 340611143/10000000, 170305573/5000000, 336541561/10000000, 44210469/1250000⟩⟩,
⟨14650, 18624, 19184391/2000000, 19664413/2000000, ⟨550093325123633, 412870974637171, 339411089/10000000, 84852773/2500000, 336541561/10000000, 70509661/2000000⟩⟩,
⟨18624, 23676, 49161031/5000000, 100722173/10000000, ⟨487886376272407, 412870974637171, 67642207/2000000, 169105519/5000000, 336541561/10000000, 439261/12500⟩⟩,
⟨23676, 30098, 10072217/1000000, 51561071/5000000, ⟨432717079973835, 412870974637171, 337011051/10000000, 168505527/5000000, 336541561/10000000, 35026529/1000000⟩⟩,
⟨30098, 38263, 103122139/10000000, 26380597/2500000, ⟨383780891906709, 383780891906709, 20988183/625000, 335810931/10000000, 20988183/625000, 21817933/625000⟩⟩,
⟨38263, 48641, 21104477/2000000, 53961111/5000000, ⟨340385937216575, 340385937216575, 33461101/1000000, 334611013/10000000, 33461101/1000000, 34788701/1000000⟩⟩,
⟨48641, 59868, 107922219/10000000, 859367/78125, ⟨306814218307576, 306814218307576, 166786317/5000000, 333572637/10000000, 166786317/5000000, 173424317/5000000⟩⟩,
⟨59868, 72565, 109998973/10000000, 111922381/10000000, ⟨278682217054958, 278682217054958, 332610931/10000000, 166305467/5000000, 332610931/10000000, 345886931/10000000⟩⟩,
⟨72565, 89997, 55961189/5000000, 57037659/5000000, ⟨250241215186409, 250241215186409, 331534463/10000000, 165767233/5000000, 331534463/10000000, 344810463/10000000⟩⟩,
⟨89997, 108254, 22815063/2000000, 115922357/10000000, ⟨228165974578598, 228165974578598, 330610943/10000000, 165305473/5000000, 330610943/10000000, 343886943/10000000⟩⟩,
⟨108254, 137618, 57961177/5000000, 29580593/2500000, ⟨202364922826518, 202364922826518, 41176367/1250000, 329410939/10000000, 41176367/1250000, 42835867/1250000⟩⟩,
⟨137618, 174947, 118322369/10000000, 24144477/2000000, ⟨179481465475755, 179481465475755, 328210929/10000000, 82052733/2500000, 328210929/10000000, 341486929/10000000⟩⟩,
⟨174947, 222401, 60361191/5000000, 984979/80000, ⟨159185860301638, 159185860301638, 163505467/5000000, 327010937/10000000, 163505467/5000000, 170143467/5000000⟩⟩,
⟨222401, 282727, 30780593/2500000, 31380593/2500000, ⟨141185213282134, 141185213282134, 40726367/1250000, 325810939/10000000, 40726367/1250000, 42385867/1250000⟩⟩,
⟨282727, 359417, 125522369/10000000, 127922387/10000000, ⟨125219956697480, 125219956697480, 20288183/625000, 324610931/10000000, 20288183/625000, 21117933/625000⟩⟩,
⟨359417, 421780, 7995149/625000, 129522393/10000000, ⟨115592555584633, 115592555584633, 12952437/400000, 20238183/625000, 12952437/400000, 13483477/400000⟩⟩,
⟨421780, 494963, 12952239/1000000, 8195149/625000, ⟨106705422332139, 106705422332139, 323010929/10000000, 80752733/2500000, 323010929/10000000, 336286929/10000000⟩⟩,
⟨494963, 580845, 131122381/10000000, 66361197/5000000, ⟨98501473920462, 98501473920462, 12888437/400000, 20138183/625000, 12888437/400000, 13419477/400000⟩⟩,
⟨580845, 681628, 132722391/10000000, 26864479/2000000, ⟨90928315507348, 90928315507348, 80352731/2500000, 321410927/10000000, 80352731/2500000, 83671731/2500000⟩⟩,
⟨681628, 799898, 16790299/1250000, 33980599/2500000, ⟨83937407467067, 83937407467067, 320610923/10000000, 160305463/5000000, 320610923/10000000, 333886923/10000000⟩⟩,
⟨799898, 938689, 135922393/10000000, 34380599/2500000, ⟨77483992851876, 77483992851876, 319810923/10000000, 159905463/5000000, 319810923/10000000, 333086923/10000000⟩⟩,
⟨938689, 1101562, 137522393/10000000, 139122399/10000000, ⟨71526732137858, 71526732137858, 159505461/5000000, 12760437/400000, 159505461/5000000, 166143461/5000000⟩⟩,
⟨1101562, 1292695, 34780599/2500000, 140722399/10000000, ⟨66027495182204, 66027495182204, 159105461/5000000, 12728437/400000, 159105461/5000000, 165743461/5000000⟩⟩,
⟨1292695, 1516992, 35180599/2500000, 142322401/10000000, ⟨60951052788578, 60951052788578, 317410921/10000000, 79352731/2500000, 317410921/10000000, 330686921/10000000⟩⟩,
⟨1516992, 1780206, 71161199/5000000, 71961199/5000000, ⟨56264922691053, 56264922691053, 316610923/10000000, 158305463/5000000, 316610923/10000000, 329886923/10000000⟩⟩,
⟨1780206, 2089091, 28784479/2000000, 72761199/5000000, ⟨51939071027895, 51939071027895, 315810923/10000000, 157905463/5000000, 315810923/10000000, 329086923/10000000⟩⟩,
⟨2089091, 2451571, 29104479/2000000, 73561199/5000000, ⟨47945805472121, 47945805472121, 315010923/10000000, 157505463/5000000, 315010923/10000000, 328286923/10000000⟩⟩,
⟨2451571, 2876946, 29424479/2000000, 185903/12500, ⟨44259550768362, 44259550768362, 157105461/5000000, 12568437/400000, 157105461/5000000, 163743461/5000000⟩⟩,
⟨2876946, 3376127, 148722397/10000000, 150322399/10000000, ⟨40856717256191, 40856717256191, 156705461/5000000, 12536437/400000, 156705461/5000000, 163343461/5000000⟩⟩,
⟨3376127, 3961922, 37580599/2500000, 189903/12500, ⟨37715502303974, 37715502303974, 156305461/5000000, 12504437/400000, 156305461/5000000, 162943461/5000000⟩⟩,
⟨3961922, 4649359, 151922397/10000000, 153522401/10000000, ⟨34815794955521, 34815794955521, 311810921/10000000, 77952731/2500000, 311810921/10000000, 325086921/10000000⟩⟩,
⟨4649359, 5910494, 76761199/5000000, 155922401/10000000, ⟨30878839226231, 30878839226231, 310610921/10000000, 77652731/2500000, 310610921/10000000, 323886921/10000000⟩⟩,
⟨5910494, 7513710, 77961199/5000000, 158322401/10000000, ⟨27387074438397, 27387074438397, 309410921/10000000, 77352731/2500000, 309410921/10000000, 322686921/10000000⟩⟩,
⟨7513710, 9551798, 79161199/5000000, 160722401/10000000, ⟨24290155326132, 24290155326132, 308210921/10000000, 77052731/2500000, 308210921/10000000, 321486921/10000000⟩⟩,
⟨9551798, 12142715, 80361199/5000000, 163122401/10000000, ⟨21543435250986, 21543435250986, 307010921/10000000, 76752731/2500000, 307010921/10000000, 320286921/10000000⟩⟩,
⟨12142715, 15436416, 81561199/5000000, 165522401/10000000, ⟨19107313079388, 19107313079388, 305810921/10000000, 76452731/2500000, 305810921/10000000, 319086921/10000000⟩⟩,
⟨15436416, 19623531, 82761199/5000000, 167922401/10000000, ⟨16946666341690, 16946666341690, 304610921/10000000, 76152731/2500000, 304610921/10000000, 317886921/10000000⟩⟩,
⟨19623531, 24946397, 83961199/5000000, 170322401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨24946397, 30429649, 85161199/5000000, 172309281/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨30429649, 34354377, 86154639/5000000, 173522401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨34354377, 70578773, 86761199/5000000, 180722401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨70578773, 234329780, 90361199/5000000, 192722401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨234329780, 1875685444, 96361199/5000000, 213522401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1875685444, 94535380669, 106761199/5000000, 252722401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨94535380669, 412870974637170, 126361199/5000000, 84135391/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨97143031/2500000,[]⟩,⟨172309281/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2520 bins3 (restrictWindow PackedActualS8Row220.row (443/2) (222)) (222) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1)) (.split (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job8 entry :=
  priceJob pe _ _ _ 222 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 31).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row220.row 220 222) 222 entry=true
    exact (windowNode PackedActualS8Row220.row (220) (221) (222) entry (.split (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1)) (.split (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3)) (by decide +kernel) (windowNode PackedActualS8Row220.row (220) (441/2) (221) entry (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row220.row (221) (443/2) (222) entry (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon220J8K48End53MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon220J8K54End59MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨941/3200, 947/3200, 1932077677129/1000000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨51980581552652072, 407372860029557, 76979293/2000000, 96224117/2500000, 168203749/5000000, 39283851/1000000⟩, ⟨27078212, 27078212, 85571199/5000000, 171142401/10000000, 85571199/5000000, 92209199/5000000⟩, 0, 1/20, 852619476551988673577741593064364519756397911338992225530252371227/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2390, 3038, 15558097/2000000, 20047387/2500000, ⟨943077208389970, 407372860029558, 344801691/10000000, 172400847/5000000, 168203749/5000000, 2235049/62500⟩⟩,
⟨3038, 3863, 16037909/2000000, 16518399/2000000, ⟨836332126596573, 407372860029558, 85900117/2500000, 343600471/10000000, 168203749/5000000, 356485841/10000000⟩⟩,
⟨3863, 4910, 10323999/1250000, 42495147/5000000, ⟨741823159870066, 407372860029558, 342401319/10000000, 171200661/5000000, 168203749/5000000, 88840443/2500000⟩⟩,
⟨4910, 6002, 84990291/10000000, 43499241/5000000, ⟨670954605814871, 407372860029558, 42674653/1250000, 341397227/10000000, 168203749/5000000, 354417453/10000000⟩⟩,
⟨6002, 7326, 86998479/10000000, 88991851/10000000, ⟨607306146859230, 407372860029558, 17020027/500000, 340400543/10000000, 168203749/5000000, 353477311/10000000⟩⟩,
⟨7326, 9313, 11123981/1250000, 91391667/10000000, ⟨538637185959614, 407372860029558, 42400079/1250000, 67840127/2000000, 168203749/5000000, 352341769/10000000⟩⟩,
⟨9313, 11839, 5711979/625000, 46895773/5000000, ⟨477731220166872, 407372860029558, 84500173/2500000, 67600139/2000000, 168203749/5000000, 175601069/5000000⟩⟩,
⟨11839, 15051, 93791543/10000000, 96191999/10000000, ⟨423699992344593, 407372860029558, 168400233/5000000, 336800469/10000000, 168203749/5000000, 4375727/125000⟩⟩,
⟨15051, 19133, 24047999/2500000, 985917/100000, ⟨375793789286960, 375793789286960, 67120123/2000000, 167800309/5000000, 67120123/2000000, 69775323/2000000⟩⟩,
⟨19133, 24323, 98591697/10000000, 50495889/5000000, ⟨333297889870780, 333297889870780, 5225009/156250, 334400579/10000000, 5225009/156250, 10864893/312500⟩⟩,
⟨24323, 30921, 4039671/400000, 10339191/1000000, ⟨295606764946727, 295606764946727, 33320051/1000000, 333200513/10000000, 33320051/1000000, 34647651/1000000⟩⟩,
⟨30921, 39308, 103391907/10000000, 21158367/2000000, ⟨262180664792285, 262180664792285, 83000137/2500000, 332000551/10000000, 83000137/2500000, 86319137/2500000⟩⟩,
⟨39308, 49971, 13223979/1250000, 108191983/10000000, ⟨232531671688958, 232531671688958, 165400237/5000000, 330800477/10000000, 165400237/5000000, 172038237/5000000⟩⟩,
⟨49971, 59874, 5409599/500000, 54999989/5000000, ⟨212433007446486, 212433007446486, 82474119/2500000, 329896479/10000000, 82474119/2500000, 85793119/2500000⟩⟩,
⟨59874, 74548, 4399999/400000, 56095993/5000000, ⟨190380794879523, 190380794879523, 41100059/1250000, 13152019/400000, 41100059/1250000, 42759559/1250000⟩⟩,
⟨74548, 89997, 112191983/10000000, 57037659/5000000, ⟨173271493057770, 173271493057770, 327858807/10000000, 32785881/1000000, 327858807/10000000, 341134807/10000000⟩⟩,
⟨89997, 111212, 22815063/2000000, 116191937/10000000, ⟨155870995282543, 155870995282543, 326800497/10000000, 653601/20000, 326800497/10000000, 340076497/10000000⟩⟩,
⟨111212, 141379, 58095967/5000000, 118591997/10000000, ⟨138244760763876, 138244760763876, 325600467/10000000, 32560047/1000000, 325600467/10000000, 338876467/10000000⟩⟩,
⟨141379, 165909, 59295997/5000000, 120191949/10000000, ⟨127616303613358, 127616303613358, 324800491/10000000, 162400247/5000000, 324800491/10000000, 338076491/10000000⟩⟩,
⟨165909, 194697, 60095973/5000000, 121791999/10000000, ⟨117804397963997, 117804397963997, 162000233/5000000, 324000469/10000000, 162000233/5000000, 168638233/5000000⟩⟩,
⟨194697, 228479, 30447999/2500000, 123391997/10000000, ⟨108747176395691, 108747176395691, 323200467/10000000, 32320047/1000000, 323200467/10000000, 336476467/10000000⟩⟩,
⟨228479, 268122, 61695997/5000000, 4999679/400000, ⟨100386406658667, 100386406658667, 161200239/5000000, 322400481/10000000, 161200239/5000000, 167838239/5000000⟩⟩,
⟨268122, 314644, 31247993/2500000, 126591973/10000000, ⟨92668344980360, 92668344980360, 321600479/10000000, 160800241/5000000, 321600479/10000000, 334876479/10000000⟩⟩,
⟨314644, 369239, 12659197/1000000, 32047999/2500000, ⟨85543566102168, 85543566102168, 80200117/2500000, 320800471/10000000, 80200117/2500000, 83519117/2500000⟩⟩,
⟨369239, 433306, 128191993/10000000, 32447999/2500000, ⟨78966662419721, 78966662419721, 320000467/10000000, 32000047/1000000, 320000467/10000000, 333276467/10000000⟩⟩,
⟨433306, 508489, 129791993/10000000, 13139199/1000000, ⟨72895438507853, 72895438507853, 31920047/1000000, 319200473/10000000, 31920047/1000000, 33247647/1000000⟩⟩,
⟨508489, 596718, 131391987/10000000, 132992001/10000000, ⟨67290935300936, 67290935300936, 63680093/2000000, 79600117/2500000, 63680093/2000000, 66335293/2000000⟩⟩,
⟨596718, 700255, 66495999/5000000, 8412/625, ⟨62117364997438, 62117364997438, 63520093/2000000, 79400117/2500000, 63520093/2000000, 66175293/2000000⟩⟩,
⟨700255, 821756, 134591997/10000000, 136191989/10000000, ⟨57341584853068, 57341584853068, 316800471/10000000, 158400237/5000000, 316800471/10000000, 330076471/10000000⟩⟩,
⟨821756, 964340, 68095993/5000000, 68895997/5000000, ⟨52932943308378, 52932943308378, 316000469/10000000, 39500059/1250000, 316000469/10000000, 329276469/10000000⟩⟩,
⟨964340, 1131664, 137791991/10000000, 69695999/5000000, ⟨48863253860024, 48863253860024, 157600233/5000000, 315200469/10000000, 157600233/5000000, 164238233/5000000⟩⟩,
⟨1131664, 1328020, 27878399/2000000, 70495999/5000000, ⟨45106468482990, 45106468482990, 157200233/5000000, 314400469/10000000, 157200233/5000000, 163838233/5000000⟩⟩,
⟨1328020, 1558446, 28198399/2000000, 142591999/10000000, ⟨41638517140627, 41638517140627, 156800233/5000000, 313600469/10000000, 156800233/5000000, 163438233/5000000⟩⟩,
⟨1558446, 1828853, 35647999/2500000, 144191997/10000000, ⟨38437199204538, 38437199204538, 312800467/10000000, 31280047/1000000, 312800467/10000000, 326076467/10000000⟩⟩,
⟨1828853, 2146179, 72095997/5000000, 72895999/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2146179, 2728329, 29158399/2000000, 9262/625, ⟨31469711709087, 31469711709087, 62160093/2000000, 77700117/2500000, 62160093/2000000, 64815293/2000000⟩⟩,
⟨2728329, 3468386, 148191997/10000000, 150592001/10000000, ⟨27911130142756, 27911130142756, 61920093/2000000, 77400117/2500000, 61920093/2000000, 64575293/2000000⟩⟩,
⟨3468386, 4409183, 75295999/5000000, 152992001/10000000, ⟨24754951049084, 24754951049084, 61680093/2000000, 77100117/2500000, 61680093/2000000, 64335293/2000000⟩⟩,
⟨4409183, 5605170, 76495999/5000000, 155392001/10000000, ⟨21955672274183, 21955672274183, 61440093/2000000, 76800117/2500000, 61440093/2000000, 64095293/2000000⟩⟩,
⟨5605170, 7125567, 77695999/5000000, 9862/625, ⟨19472935261558, 19472935261558, 61200093/2000000, 76500117/2500000, 61200093/2000000, 63855293/2000000⟩⟩,
⟨7125567, 9058372, 157791997/10000000, 160192001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9058372, 11515448, 80095999/5000000, 162592001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨11515448, 14639003, 81295999/5000000, 164992001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨14639003, 20159778, 82495999/5000000, 168192001/10000000, ⟨11577059393821, 11577059393821, 60160093/2000000, 75200117/2500000, 60160093/2000000, 62815293/2000000⟩⟩,
⟨20159778, 27078214, 84095999/5000000, 85571201/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨27078214, 57036387, 171142399/10000000, 178592001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨57036387, 189367475, 89295999/5000000, 190592001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨189367475, 1515786070, 95295999/5000000, 211392001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1515786070, 82759115314, 105695999/5000000, 251392001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨82759115314, 407372860029557, 125695999/5000000, 336407501/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨96224117/2500000,[]⟩,⟨171142401/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2390 bins0 (restrictWindow PackedActualS8Row220.row (220) (441/2)) (441/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨56678692256502872, 439740655611287, 192880873/5000000, 385761749/10000000, 337172061/10000000, 393697863/10000000⟩, ⟨28152198, 28152198, 85765679/5000000, 171531361/10000000, 85765679/5000000, 92403679/5000000⟩, 0, 1/20, 3585649865907388754667167345612552647707735416236374092507557767977/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2432, 3092, 77964691/10000000, 10045717/1250000, ⟨1019295433661081, 439740655611288, 345578879/10000000, 172789441/5000000, 337172061/10000000, 71677047/2000000⟩⟩,
⟨3092, 3931, 80365733/10000000, 82766493/10000000, ⟨903999727026031, 439740655611288, 688757/20000, 344378503/10000000, 337172061/10000000, 89315973/2500000⟩⟩,
⟨3931, 4998, 8276649/1000000, 85167933/10000000, ⟨801718112527154, 439740655611288, 17158889/500000, 343177783/10000000, 337172061/10000000, 22258639/625000⟩⟩,
⟨4998, 6002, 8516793/1000000, 43499241/5000000, ⟨731596847998789, 439740655611288, 171131253/5000000, 342262509/10000000, 337172061/10000000, 17763873/500000⟩⟩,
⟨6002, 7456, 86998479/10000000, 17833549/2000000, ⟨656397429373319, 439740655611288, 170588937/5000000, 341177877/10000000, 337172061/10000000, 354254393/10000000⟩⟩,
⟨7456, 9479, 44583871/5000000, 91568343/10000000, ⟨582154903138947, 439740655611288, 13599103/400000, 169988789/5000000, 337172061/10000000, 353118379/10000000⟩⟩,
⟨9479, 12050, 4578417/500000, 93968201/10000000, ⟨516328737952287, 439740655611288, 169388823/5000000, 338777649/10000000, 337172061/10000000, 43997333/1250000⟩⟩,
⟨12050, 15319, 46984099/5000000, 96368493/10000000, ⟨457935817409824, 439740655611288, 135031/4000, 337577503/10000000, 337172061/10000000, 87708669/2500000⟩⟩,
⟨15319, 19474, 9636849/1000000, 98768357/10000000, ⟨406155406247615, 406155406247615, 10511799/312500, 336377571/10000000, 10511799/312500, 5463337/156250⟩⟩,
⟨19474, 24757, 49384177/5000000, 101168637/10000000, ⟨360222480874717, 360222480874717, 83794357/2500000, 335177431/10000000, 83794357/2500000, 87113357/2500000⟩⟩,
⟨24757, 31472, 50584317/5000000, 103568537/10000000, ⟨319490280002135, 319490280002135, 166988739/5000000, 333977481/10000000, 166988739/5000000, 173626739/5000000⟩⟩,
⟨31472, 40009, 51784267/5000000, 105968599/10000000, ⟨283361584897124, 283361584897124, 332777447/10000000, 6655549/200000, 332777447/10000000, 346053447/10000000⟩⟩,
⟨40009, 50862, 26492149/2500000, 21673743/2000000, ⟨251317716187056, 251317716187056, 331577389/10000000, 20723587/625000, 331577389/10000000, 344853389/10000000⟩⟩,
⟨50862, 59874, 13546089/1250000, 54999989/5000000, ⟨231633134807980, 231633134807980, 165380879/5000000, 330761761/10000000, 165380879/5000000, 172018879/5000000⟩⟩,
⟨59874, 75877, 4399999/400000, 11236869/1000000, ⟨205761797632682, 205761797632682, 329577401/10000000, 82394351/2500000, 329577401/10000000, 342853401/10000000⟩⟩,
⟨75877, 89997, 112368687/10000000, 57037659/5000000, ⟨188932123083279, 188932123083279, 41090511/1250000, 328724091/10000000, 41090511/1250000, 42750011/1250000⟩⟩,
⟨89997, 113196, 22815063/2000000, 116368763/10000000, ⟨168462903270479, 168462903270479, 65515473/2000000, 40947171/1250000, 65515473/2000000, 68170673/2000000⟩⟩,
⟨113196, 143900, 2909219/250000, 5938437/500000, ⟨149413357256510, 149413357256510, 10199293/312500, 326377379/10000000, 10199293/312500, 2653542/78125⟩⟩,
⟨143900, 168869, 118768737/10000000, 120368787/10000000, ⟨137925591600950, 137925591600950, 325577353/10000000, 81394339/2500000, 325577353/10000000, 338853353/10000000⟩⟩,
⟨168869, 198169, 7523049/625000, 30492189/2500000, ⟨127321563274959, 127321563274959, 40597171/1250000, 324777371/10000000, 40597171/1250000, 42256671/1250000⟩⟩,
⟨198169, 232554, 121968753/10000000, 123568779/10000000, ⟨117532483839774, 117532483839774, 323977357/10000000, 4049717/125000, 323977357/10000000, 337253357/10000000⟩⟩,
⟨232554, 272905, 15446097/1250000, 15646099/1250000, ⟨108496086912940, 108496086912940, 323177351/10000000, 161588677/5000000, 323177351/10000000, 336453351/10000000⟩⟩,
⟨272905, 320257, 125168789/10000000, 15846099/1250000, ⟨100154508885248, 100154508885248, 6447547/200000, 322377353/10000000, 6447547/200000, 6713067/200000⟩⟩,
⟨320257, 375825, 126768789/10000000, 12836879/1000000, ⟨92454273050803, 92454273050803, 321577351/10000000, 160788677/5000000, 321577351/10000000, 334853351/10000000⟩⟩,
⟨375825, 441035, 128368787/10000000, 129968797/10000000, ⟨85346023953677, 85346023953677, 80194337/2500000, 320777351/10000000, 80194337/2500000, 83513337/2500000⟩⟩,
⟨441035, 517559, 64984397/5000000, 13156879/1000000, ⟨78784337742711, 78784337742711, 39997169/1250000, 63995471/2000000, 39997169/1250000, 41656669/1250000⟩⟩,
⟨517559, 607361, 131568787/10000000, 33292197/2500000, ⟨72727116767804, 72727116767804, 319177353/10000000, 79794339/2500000, 319177353/10000000, 332453353/10000000⟩⟩,
⟨607361, 712745, 26633757/2000000, 134768791/10000000, ⟨67135577885937, 67135577885937, 318377351/10000000, 159188677/5000000, 318377351/10000000, 331653351/10000000⟩⟩,
⟨712745, 836414, 33692197/2500000, 136368791/10000000, ⟨61973949583461, 61973949583461, 317577351/10000000, 158788677/5000000, 317577351/10000000, 330853351/10000000⟩⟩,
⟨836414, 981541, 34092197/2500000, 17246099/1250000, ⟨57209163627310, 57209163627310, 316777351/10000000, 158388677/5000000, 316777351/10000000, 330053351/10000000⟩⟩,
⟨981541, 1151850, 137968789/10000000, 139568801/10000000, ⟨52810691958567, 52810691958567, 157988673/5000000, 315977349/10000000, 157988673/5000000, 164626673/5000000⟩⟩,
⟨1151850, 1351708, 69784399/5000000, 141168797/10000000, ⟨48750421968816, 48750421968816, 78794337/2500000, 315177351/10000000, 78794337/2500000, 82113337/2500000⟩⟩,
⟨1351708, 1586244, 70584397/5000000, 142768797/10000000, ⟨45002311872353, 45002311872353, 78594337/2500000, 314377351/10000000, 78594337/2500000, 81913337/2500000⟩⟩,
⟨1586244, 1861475, 71384397/5000000, 144368799/10000000, ⟨41542365006199, 41542365006199, 313577347/10000000, 6271547/200000, 313577347/10000000, 326853347/10000000⟩⟩,
⟨1861475, 2184461, 36092199/2500000, 72984399/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2184461, 2776995, 29193759/2000000, 148368801/10000000, ⟨34012007983487, 34012007983487, 155788673/5000000, 311577349/10000000, 155788673/5000000, 162426673/5000000⟩⟩,
⟨2776995, 3530252, 74184399/5000000, 188461/12500, ⟨30165947256693, 30165947256693, 310377347/10000000, 6207547/200000, 310377347/10000000, 323653347/10000000⟩⟩,
⟨3530252, 4487830, 150768797/10000000, 191461/12500, ⟨26754794683927, 26754794683927, 309177347/10000000, 6183547/200000, 309177347/10000000, 322453347/10000000⟩⟩,
⟨4487830, 5705150, 153168797/10000000, 194461/12500, ⟨23729374339837, 23729374339837, 307977347/10000000, 6159547/200000, 307977347/10000000, 321253347/10000000⟩⟩,
⟨5705150, 7252668, 155568797/10000000, 157968801/10000000, ⟨21046065732113, 21046065732113, 153388673/5000000, 306777349/10000000, 153388673/5000000, 160026673/5000000⟩⟩,
⟨7252668, 9219948, 78984399/5000000, 160368801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9219948, 11720851, 80184399/5000000, 162768801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨11720851, 14900122, 81384399/5000000, 165168801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨14900122, 20519372, 82584399/5000000, 168368801/10000000, ⟨12512318441743, 12512318441743, 150788673/5000000, 301577349/10000000, 150788673/5000000, 157426673/5000000⟩⟩,
⟨20519372, 28152198, 84184399/5000000, 171531361/10000000, ⟨10682272860430, 10682272860430, 149998033/5000000, 299996069/10000000, 149998033/5000000, 156636033/5000000⟩⟩,
⟨28152198, 58053757, 85765679/5000000, 178768801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨58053757, 192745264, 89384399/5000000, 190768801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨192745264, 1671320718, 95384399/5000000, 212368801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1671320718, 84235307560, 106184399/5000000, 251568801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨84235307560, 439740655611287, 125784399/5000000, 10536627/312500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨385761749/10000000,[]⟩,⟨171531361/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2432 bins1 (restrictWindow PackedActualS8Row220.row (441/2) (221)) (221) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨61801427763045752, 474680233198192, 386627027/10000000, 38662703/1000000, 337936623/10000000, 197278607/5000000⟩, ⟨29268780, 29268780, 85960159/5000000, 171920321/10000000, 85960159/5000000, 92598159/5000000⟩, 0, 1/20, 603171065848750854396231091455362455512096676292463392737779177273/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2476, 3148, 15628799/2000000, 20136307/2500000, ⟨1101491491088181, 474680233198193, 173177207/5000000, 346354417/10000000, 337936623/10000000, 359161087/10000000⟩⟩,
⟨3148, 4002, 3221809/400000, 82945497/10000000, ⟨976922171886049, 474680233198193, 8628857/250000, 345154283/10000000, 337936623/10000000, 358039833/10000000⟩⟩,
⟨4002, 5087, 41472747/5000000, 85344437/10000000, ⟨866498149655053, 474680233198193, 343954809/10000000, 85988703/2500000, 337936623/10000000, 356915209/10000000⟩⟩,
⟨5087, 6467, 42672217/5000000, 43872339/5000000, ⟨768505673425128, 474680233198193, 342754689/10000000, 85688673/2500000, 337936623/10000000, 355785969/10000000⟩⟩,
⟨6467, 8221, 3509787/400000, 90144473/10000000, ⟨681610362477329, 474680233198193, 341554791/10000000, 170777397/5000000, 337936623/10000000, 354652919/10000000⟩⟩,
⟨8221, 10452, 9014447/1000000, 5784093/625000, ⟨604503483601847, 474680233198193, 85088571/2500000, 340354287/10000000, 337936623/10000000, 176757629/5000000⟩⟩,
⟨10452, 13287, 18509097/2000000, 18989083/2000000, ⟨536148432931753, 474680233198193, 4239429/125000, 339154323/10000000, 337936623/10000000, 70474813/2000000⟩⟩,
⟨13287, 16891, 23736353/2500000, 24336341/2500000, ⟨475522233385350, 474680233198193, 168977173/5000000, 337954349/10000000, 337936623/10000000, 351228801/10000000⟩⟩,
⟨16891, 21473, 97345361/10000000, 49872759/5000000, ⟨421747140220394, 421747140220394, 336754269/10000000, 10523571/312500, 336754269/10000000, 350030269/10000000⟩⟩,
⟨21473, 25199, 19949103/2000000, 101345597/10000000, ⟨389320125943554, 389320125943554, 335954229/10000000, 41994279/1250000, 335954229/10000000, 349230229/10000000⟩⟩,
⟨25199, 32034, 50672797/5000000, 103745533/10000000, ⟨345297093580916, 345297093580916, 167377131/5000000, 66950853/2000000, 167377131/5000000, 174015131/5000000⟩⟩,
⟨32034, 37592, 10374553/1000000, 105345467/10000000, ⟨318750439644764, 318750439644764, 166977147/5000000, 333954297/10000000, 166977147/5000000, 173615147/5000000⟩⟩,
⟨37592, 47789, 13168183/1250000, 107745509/10000000, ⟨282705681819470, 282705681819470, 332754273/10000000, 83188569/2500000, 332754273/10000000, 346030273/10000000⟩⟩,
⟨47789, 59868, 53872753/5000000, 859367/78125, ⟨252581264696019, 252581264696019, 16581377/500000, 331627543/10000000, 16581377/500000, 17245177/500000⟩⟩,
⟨59868, 71293, 109998973/10000000, 873012/78125, ⟨231459528120306, 231459528120306, 16537713/500000, 330754263/10000000, 16537713/500000, 17201513/500000⟩⟩,
⟨71293, 89997, 111745533/10000000, 57037659/5000000, ⟨206008192708619, 206008192708619, 329589369/10000000, 82397343/2500000, 329589369/10000000, 342865369/10000000⟩⟩,
⟨89997, 106357, 22815063/2000000, 3617049/312500, ⟨189502729233692, 189502729233692, 82188561/2500000, 328754247/10000000, 82188561/2500000, 85507561/2500000⟩⟩,
⟨106357, 135206, 23149113/2000000, 2362911/200000, ⟨168073996197471, 168073996197471, 327554253/10000000, 20472141/625000, 327554253/10000000, 340830253/10000000⟩⟩,
⟨135206, 171881, 118145547/10000000, 60272789/5000000, ⟨149068050760913, 149068050760913, 326354239/10000000, 163177121/5000000, 326354239/10000000, 339630239/10000000⟩⟩,
⟨171881, 201704, 4821823/400000, 122145567/10000000, ⟨137607230113929, 137607230113929, 81388561/2500000, 325554247/10000000, 81388561/2500000, 84707561/2500000⟩⟩,
⟨201704, 236702, 30536391/2500000, 61872787/5000000, ⟨127027439687254, 127027439687254, 324754241/10000000, 81188561/2500000, 324754241/10000000, 338030241/10000000⟩⟩,
⟨236702, 277773, 123745571/10000000, 125345597/10000000, ⟨117260973077644, 117260973077644, 32395423/1000000, 323954233/10000000, 32395423/1000000, 33723023/1000000⟩⟩,
⟨277773, 325969, 62672797/5000000, 126945577/10000000, ⟨108245626502215, 108245626502215, 323154239/10000000, 161577121/5000000, 323154239/10000000, 336430239/10000000⟩⟩,
⟨325969, 382529, 63472787/5000000, 128545599/10000000, ⟨99923198204538, 99923198204538, 80588557/2500000, 322354231/10000000, 80588557/2500000, 83907557/2500000⟩⟩,
⟨382529, 448902, 32136399/2500000, 81341/6250, ⟨92240731478296, 92240731478296, 80388557/2500000, 321554231/10000000, 80388557/2500000, 83707557/2500000⟩⟩,
⟨448902, 526791, 130145597/10000000, 131745593/10000000, ⟨85148957499653, 85148957499653, 320754231/10000000, 160377117/5000000, 320754231/10000000, 334030231/10000000⟩⟩,
⟨526791, 618195, 13174559/1000000, 66672797/5000000, ⟨78602392335916, 78602392335916, 319954231/10000000, 159977117/5000000, 319954231/10000000, 333230231/10000000⟩⟩,
⟨618195, 725459, 133345591/10000000, 84341/6250, ⟨72559130870931, 72559130870931, 79788557/2500000, 319154231/10000000, 79788557/2500000, 83107557/2500000⟩⟩,
⟨725459, 851334, 134945597/10000000, 85341/6250, ⟨66980520689732, 66980520689732, 79588557/2500000, 318354231/10000000, 79588557/2500000, 82907557/2500000⟩⟩,
⟨851334, 999049, 136545597/10000000, 138145593/10000000, ⟨61830835318542, 61830835318542, 39694279/1250000, 63510847/2000000, 39694279/1250000, 41353779/1250000⟩⟩,
⟨999049, 1172395, 13814559/1000000, 69872797/5000000, ⟨57077051437816, 57077051437816, 316754231/10000000, 158377117/5000000, 316754231/10000000, 330030231/10000000⟩⟩,
⟨1172395, 1375819, 139745591/10000000, 141345599/10000000, ⟨52688745353110, 52688745353110, 78988557/2500000, 315954231/10000000, 78988557/2500000, 82307557/2500000⟩⟩,
⟨1375819, 1614538, 35336399/2500000, 35736399/2500000, ⟨48637850435858, 48637850435858, 31515423/1000000, 315154233/10000000, 31515423/1000000, 32843023/1000000⟩⟩,
⟨1614538, 1894679, 142945593/10000000, 144545601/10000000, ⟨44898381693408, 44898381693408, 314354227/10000000, 31435423/1000000, 314354227/10000000, 327630227/10000000⟩⟩,
⟨1894679, 2408609, 72272799/5000000, 146945601/10000000, ⟨39821292868819, 39821292868819, 313154227/10000000, 31315423/1000000, 313154227/10000000, 326430227/10000000⟩⟩,
⟨2408609, 3061942, 73472799/5000000, 149345601/10000000, ⟨35318319296422, 35318319296422, 77988557/2500000, 311954231/10000000, 77988557/2500000, 81307557/2500000⟩⟩,
⟨3061942, 3892491, 74672799/5000000, 94841/6250, ⟨31324539841765, 31324539841765, 77688557/2500000, 310754231/10000000, 77688557/2500000, 81007557/2500000⟩⟩,
⟨3892491, 4948326, 151745597/10000000, 96341/6250, ⟨27782374209400, 27782374209400, 77388557/2500000, 309554231/10000000, 77388557/2500000, 80707557/2500000⟩⟩,
⟨4948326, 6290555, 154145597/10000000, 97841/6250, ⟨24640755903624, 24640755903624, 77088557/2500000, 308354231/10000000, 77088557/2500000, 80407557/2500000⟩⟩,
⟨6290555, 7996863, 156545597/10000000, 99341/6250, ⟨21854389575512, 21854389575512, 76788557/2500000, 307154231/10000000, 76788557/2500000, 80107557/2500000⟩⟩,
⟨7996863, 10166006, 158945597/10000000, 161345601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨10166006, 12923526, 80672799/5000000, 163745601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨12923526, 16429022, 81872799/5000000, 166145601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨16429022, 22624863, 83072799/5000000, 169345601/10000000, ⟨12992883051812, 12992883051812, 301954227/10000000, 30195423/1000000, 301954227/10000000, 315230227/10000000⟩⟩,
⟨22624863, 29268782, 84672799/5000000, 85960161/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨29268782, 64010647, 171920319/10000000, 179745601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨64010647, 212522835, 89872799/5000000, 191745601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨212522835, 1701132427, 95872799/5000000, 212545601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1701132427, 92878683496, 106272799/5000000, 252545601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨92878683496, 474680233198192, 126272799/5000000, 168968313/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨38662703/1000000,[]⟩,⟨171920321/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2476 bins2 (restrictWindow PackedActualS8Row220.row (221) (443/2)) (443/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨67387166525755184, 512395933634722, 96873077/2500000, 387492311/10000000, 169350593/5000000, 395416563/10000000⟩, ⟨30429649, 30429649, 86154639/5000000, 172309281/10000000, 86154639/5000000, 92792639/5000000⟩, 0, 1/20, 2536606670218277425636746831470274227983474500675240782977493270841/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2520, 2957, 3916007/500000, 79919307/10000000, ⟨1239228901097961, 512395933634723, 21720791/625000, 347532659/10000000, 169350593/5000000, 360312331/10000000⟩⟩,
⟨2957, 3760, 9989913/1250000, 5145109/625000, ⟨1098963512206807, 512395933634723, 346331437/10000000, 4329143/125000, 169350593/5000000, 359191259/10000000⟩⟩,
⟨3760, 4780, 82321741/10000000, 2118049/250000, ⟨974682676864240, 512395933634723, 345131329/10000000, 86282833/2500000, 169350593/5000000, 358067241/10000000⟩⟩,
⟨4780, 6002, 84721957/10000000, 43499241/5000000, ⟨869819621149704, 512395933634723, 85998267/2500000, 343993071/10000000, 169350593/5000000, 178498729/5000000⟩⟩,
⟨6002, 7131, 86998479/10000000, 88722069/10000000, ⟨797998320751808, 512395933634723, 13725251/400000, 171565639/5000000, 169350593/5000000, 178092557/5000000⟩⟩,
⟨7131, 9065, 44361033/5000000, 91121763/10000000, ⟨707771859588568, 512395933634723, 85482857/2500000, 341931431/10000000, 169350593/5000000, 355050663/10000000⟩⟩,
⟨9065, 11524, 569511/62500, 5845117/625000, ⟨627733882726155, 512395933634723, 340731373/10000000, 21295711/625000, 169350593/5000000, 353911987/10000000⟩⟩,
⟨11524, 14650, 93521869/10000000, 47960979/5000000, ⟨556747638149370, 512395933634723, 33953133/1000000, 339531333/10000000, 169350593/5000000, 176384639/5000000⟩⟩,
⟨14650, 18624, 19184391/2000000, 19664413/2000000, ⟨493788207685251, 493788207685251, 338331277/10000000, 4229141/125000, 338331277/10000000, 351607277/10000000⟩⟩,
⟨18624, 23676, 49161031/5000000, 100722173/10000000, ⟨437948486721701, 437948486721701, 337131223/10000000, 168565613/5000000, 337131223/10000000, 350407223/10000000⟩⟩,
⟨23676, 30098, 10072217/1000000, 51561071/5000000, ⟨388426075351947, 388426075351947, 167965619/5000000, 335931241/10000000, 167965619/5000000, 174603619/5000000⟩⟩,
⟨30098, 38263, 103122139/10000000, 26380597/2500000, ⟨344498778849694, 344498778849694, 66946223/2000000, 167365559/5000000, 66946223/2000000, 69601423/2000000⟩⟩,
⟨38263, 48641, 21104477/2000000, 53961111/5000000, ⟨305545539607594, 305545539607594, 166765599/5000000, 333531201/10000000, 166765599/5000000, 173403599/5000000⟩⟩,
⟨48641, 59868, 107922219/10000000, 859367/78125, ⟨275410073220575, 275410073220575, 332492821/10000000, 41561603/1250000, 332492821/10000000, 345768821/10000000⟩⟩,
⟨59868, 72565, 109998973/10000000, 111922381/10000000, ⟨250157539072831, 250157539072831, 165765559/5000000, 331531121/10000000, 165765559/5000000, 172403559/5000000⟩⟩,
⟨72565, 89997, 55961189/5000000, 57037659/5000000, ⟨224627632244227, 224627632244227, 6609093/200000, 330454653/10000000, 6609093/200000, 6874613/200000⟩⟩,
⟨89997, 108254, 22815063/2000000, 115922357/10000000, ⟨204811915535608, 204811915535608, 32953113/1000000, 329531133/10000000, 32953113/1000000, 34280713/1000000⟩⟩,
⟨108254, 137618, 57961177/5000000, 29580593/2500000, ⟨181651745216890, 181651745216890, 328331123/10000000, 164165563/5000000, 328331123/10000000, 341607123/10000000⟩⟩,
⟨137618, 174947, 118322369/10000000, 24144477/2000000, ⟨161110537253067, 161110537253067, 327131117/10000000, 4089139/125000, 327131117/10000000, 340407117/10000000⟩⟩,
⟨174947, 205302, 60361191/5000000, 978579/80000, ⟨148723845253959, 148723845253959, 163165561/5000000, 2610649/80000, 163165561/5000000, 169803561/5000000⟩⟩,
⟨205302, 240924, 30580593/2500000, 12392237/1000000, ⟨137289449359800, 137289449359800, 81382781/2500000, 325531127/10000000, 81382781/2500000, 84701781/2500000⟩⟩,
⟨240924, 282727, 123922367/10000000, 31380593/2500000, ⟨126734119892432, 126734119892432, 324731123/10000000, 162365563/5000000, 324731123/10000000, 338007123/10000000⟩⟩,
⟨282727, 331784, 125522369/10000000, 31780599/2500000, ⟨116990198088044, 116990198088044, 323931111/10000000, 161965557/5000000, 323931111/10000000, 337207111/10000000⟩⟩,
⟨331784, 389352, 127122393/10000000, 16090299/1250000, ⟨107995582365181, 107995582365181, 323131113/10000000, 80782779/2500000, 323131113/10000000, 336407113/10000000⟩⟩,
⟨389352, 456909, 128722389/10000000, 130322397/10000000, ⟨99692466106408, 99692466106408, 322331111/10000000, 161165557/5000000, 322331111/10000000, 335607111/10000000⟩⟩,
⟨456909, 536187, 65161197/5000000, 8245149/625000, ⟨92027803305760, 92027803305760, 321531117/10000000, 4019139/125000, 321531117/10000000, 334807117/10000000⟩⟩,
⟨536187, 629222, 131922381/10000000, 33380599/2500000, ⟨84952320502767, 84952320502767, 320731111/10000000, 160365557/5000000, 320731111/10000000, 334007111/10000000⟩⟩,
⟨629222, 738399, 133522393/10000000, 67561199/5000000, ⟨78420868140189, 78420868140189, 31993111/1000000, 319931113/10000000, 31993111/1000000, 33320711/1000000⟩⟩,
⟨738399, 866519, 27024479/2000000, 27344479/2000000, ⟨72391595872521, 72391595872521, 39891389/1250000, 63826223/2000000, 39891389/1250000, 41550889/1250000⟩⟩,
⟨866519, 1016870, 17090299/1250000, 172903/12500, ⟨66825847958272, 66825847958272, 318331109/10000000, 39791389/1250000, 318331109/10000000, 331607109/10000000⟩⟩,
⟨1016870, 1193308, 138322397/10000000, 174903/12500, ⟨61688032595544, 61688032595544, 317531109/10000000, 39691389/1250000, 317531109/10000000, 330807109/10000000⟩⟩,
⟨1193308, 1400360, 139922397/10000000, 141522401/10000000, ⟨56945229444443, 56945229444443, 316731109/10000000, 39591389/1250000, 316731109/10000000, 330007109/10000000⟩⟩,
⟨1400360, 1643337, 70761199/5000000, 35780599/2500000, ⟨52567083077637, 52567083077637, 315931111/10000000, 157965557/5000000, 315931111/10000000, 329207111/10000000⟩⟩,
⟨1643337, 1928474, 143122393/10000000, 144722397/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1928474, 2451571, 72361197/5000000, 73561199/5000000, ⟨43038285085142, 43038285085142, 31393111/1000000, 313931113/10000000, 31393111/1000000, 32720711/1000000⟩⟩,
⟨2451571, 3116558, 29424479/2000000, 149522399/10000000, ⟨38171531851779, 38171531851779, 31273111/1000000, 312731113/10000000, 31273111/1000000, 32600711/1000000⟩⟩,
⟨3116558, 3961922, 37380599/2500000, 189903/12500, ⟨33855110458653, 33855110458653, 311531109/10000000, 38941389/1250000, 311531109/10000000, 324807109/10000000⟩⟩,
⟨3961922, 5036590, 151922397/10000000, 192903/12500, ⟨30026789281972, 30026789281972, 310331109/10000000, 38791389/1250000, 310331109/10000000, 323607109/10000000⟩⟩,
⟨5036590, 6402761, 154322397/10000000, 195903/12500, ⟨26631372559934, 26631372559934, 309131109/10000000, 38641389/1250000, 309131109/10000000, 322407109/10000000⟩⟩,
⟨6402761, 8139505, 156722397/10000000, 159122401/10000000, ⟨23619907828138, 23619907828138, 307931109/10000000, 38491389/1250000, 307931109/10000000, 321207109/10000000⟩⟩,
⟨8139505, 10347339, 79561199/5000000, 161522401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨10347339, 13154046, 80761199/5000000, 163922401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨13154046, 16722070, 81961199/5000000, 166322401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨16722070, 23028427, 83161199/5000000, 169522401/10000000, ⟨14042520250583, 14042520250583, 302731109/10000000, 37841389/1250000, 302731109/10000000, 316007109/10000000⟩⟩,
⟨23028427, 30429652, 84761199/5000000, 86154641/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨30429652, 65152419, 172309279/10000000, 179922401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨65152419, 216313650, 89961199/5000000, 191922401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨216313650, 1731475894, 95961199/5000000, 212722401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1731475894, 94535380669, 106361199/5000000, 252722401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨94535380669, 512395933634722, 126361199/5000000, 338701189/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨387492311/10000000,[]⟩,⟨172309281/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2520 bins3 (restrictWindow PackedActualS8Row220.row (443/2) (222)) (222) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1)) (.split (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job8 entry :=
  priceJob pe _ _ _ 222 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 31).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row220.row 220 222) 222 entry=true
    exact (windowNode PackedActualS8Row220.row (220) (221) (222) entry (.split (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1)) (.split (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3)) (by decide +kernel) (windowNode PackedActualS8Row220.row (220) (441/2) (221) entry (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row220.row (221) (443/2) (222) entry (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon220J8K54End59MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon220J8K60End65MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨947/3200, 953/3200, 241000349913/125000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨46694212009705984, 504833607090470, 76764793/2000000, 11994499/312500, 169276249/5000000, 39233909/1000000⟩, ⟨27078212, 27078212, 85571199/5000000, 171142401/10000000, 85571199/5000000, 92209199/5000000⟩, 0, 1/20, 2641504921266132686840846274953926148980961740998622540537955276497/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2390, 3038, 15558097/2000000, 20047387/2500000, ⟨847167265057968, 504833607090471, 343729191/10000000, 171864597/5000000, 169276249/5000000, 178370097/5000000⟩⟩,
⟨3038, 3863, 16037909/2000000, 16518399/2000000, ⟨751278043903227, 504833607090471, 10703999/312500, 342527971/10000000, 169276249/5000000, 88901743/2500000⟩⟩,
⟨3863, 4910, 10323999/1250000, 42495147/5000000, ⟨666380538001413, 504833607090471, 341328819/10000000, 170664411/5000000, 169276249/5000000, 177235843/5000000⟩⟩,
⟨4910, 6002, 84990291/10000000, 43499241/5000000, ⟨602719240089183, 504833607090471, 85081181/2500000, 340324727/10000000, 169276249/5000000, 353517967/10000000⟩⟩,
⟨6002, 7326, 86998479/10000000, 88991851/10000000, ⟨545543761327840, 504833607090471, 8483201/250000, 339328043/10000000, 169276249/5000000, 70513697/2000000⟩⟩,
⟨7326, 9313, 11123981/1250000, 91391667/10000000, ⟨483858360300057, 483858360300057, 84532033/2500000, 67625627/2000000, 84532033/2500000, 87851033/2500000⟩⟩,
⟨9313, 11839, 5711979/625000, 46895773/5000000, ⟨429146466080450, 429146466080450, 5264503/156250, 67385639/2000000, 5264503/156250, 10943881/312500⟩⟩,
⟨11839, 15051, 93791543/10000000, 96191999/10000000, ⟨380610156333268, 380610156333268, 167863983/5000000, 335727969/10000000, 167863983/5000000, 174501983/5000000⟩⟩,
⟨15051, 19133, 24047999/2500000, 985917/100000, ⟨337575962883794, 337575962883794, 66905623/2000000, 167264059/5000000, 66905623/2000000, 69560823/2000000⟩⟩,
⟨19133, 24323, 98591697/10000000, 50495889/5000000, ⟨299401850982556, 299401850982556, 83332019/2500000, 333328079/10000000, 83332019/2500000, 86651019/2500000⟩⟩,
⟨24323, 30921, 4039671/400000, 10339191/1000000, ⟨265543873147021, 265543873147021, 33212801/1000000, 332128013/10000000, 33212801/1000000, 34540401/1000000⟩⟩,
⟨30921, 39308, 103391907/10000000, 21158367/2000000, ⟨235517171624102, 235517171624102, 20683003/625000, 330928051/10000000, 20683003/625000, 21512753/625000⟩⟩,
⟨39308, 49971, 13223979/1250000, 108191983/10000000, ⟨208883449405378, 208883449405378, 164863987/5000000, 329727977/10000000, 164863987/5000000, 171501987/5000000⟩⟩,
⟨49971, 59874, 5409599/500000, 54999989/5000000, ⟨190828797817855, 190828797817855, 41102997/1250000, 328823979/10000000, 41102997/1250000, 42762497/1250000⟩⟩,
⟨59874, 74548, 4399999/400000, 56095993/5000000, ⟨171019271680833, 171019271680833, 81931993/2500000, 13109119/400000, 81931993/2500000, 85250993/2500000⟩⟩,
⟨74548, 89997, 112191983/10000000, 57037659/5000000, ⟨155649967553411, 155649967553411, 326786307/10000000, 32678631/1000000, 326786307/10000000, 340062307/10000000⟩⟩,
⟨89997, 111212, 22815063/2000000, 116191937/10000000, ⟨140019081789507, 140019081789507, 325727997/10000000, 20358/625, 325727997/10000000, 339003997/10000000⟩⟩,
⟨111212, 130509, 58095967/5000000, 14723997/1250000, ⟨129253651145649, 129253651145649, 324927977/10000000, 16246399/500000, 324927977/10000000, 338203977/10000000⟩⟩,
⟨130509, 153154, 117791973/10000000, 59695997/5000000, ⟨119316053131718, 119316053131718, 10128999/312500, 324127971/10000000, 10128999/312500, 5271937/156250⟩⟩,
⟨153154, 179728, 119391991/10000000, 7562/625, ⟨110142563468468, 110142563468468, 64665593/2000000, 10103999/312500, 64665593/2000000, 67320793/2000000⟩⟩,
⟨179728, 210912, 120991997/10000000, 30647991/2500000, ⟨101674584396274, 101674584396274, 322527983/10000000, 161263993/5000000, 322527983/10000000, 335803983/10000000⟩⟩,
⟨210912, 247508, 122591961/10000000, 124191983/10000000, ⟨93857380772254, 93857380772254, 160863987/5000000, 321727977/10000000, 160863987/5000000, 167501987/5000000⟩⟩,
⟨247508, 290453, 6209599/500000, 31447993/2500000, ⟨86641331438667, 86641331438667, 320927979/10000000, 160463991/5000000, 320927979/10000000, 334203979/10000000⟩⟩,
⟨290453, 340850, 125791969/10000000, 127391979/10000000, ⟨79980000346038, 79980000346038, 40015997/1250000, 320127979/10000000, 40015997/1250000, 41675497/1250000⟩⟩,
⟨340850, 399992, 15923997/1250000, 8062/625, ⟨73830770060112, 73830770060112, 63865593/2000000, 9978999/312500, 63865593/2000000, 66520793/2000000⟩⟩,
⟨399992, 469395, 128991997/10000000, 130592001/10000000, ⟨68154387827366, 68154387827366, 63705593/2000000, 9953999/312500, 63705593/2000000, 66360793/2000000⟩⟩,
⟨469395, 550840, 65295999/5000000, 66095999/5000000, ⟨62914437207472, 62914437207472, 158863983/5000000, 317727969/10000000, 158863983/5000000, 165501983/5000000⟩⟩,
⟨550840, 646416, 26438399/2000000, 133791987/10000000, ⟨58077378121517, 58077378121517, 79231993/2500000, 12677119/400000, 79231993/2500000, 82550993/2500000⟩⟩,
⟨646416, 758577, 8361999/625000, 135391997/10000000, ⟨53612148941856, 53612148941856, 316127967/10000000, 31612797/1000000, 316127967/10000000, 329403967/10000000⟩⟩,
⟨758577, 890198, 67695997/5000000, 136991993/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨890198, 1131664, 13699199/1000000, 69695999/5000000, ⟨43893913208973, 43893913208973, 157063983/5000000, 314127969/10000000, 157063983/5000000, 163701983/5000000⟩⟩,
⟨1131664, 1438627, 27878399/2000000, 141791999/10000000, ⟨38930407298506, 38930407298506, 156463983/5000000, 312927969/10000000, 156463983/5000000, 163101983/5000000⟩⟩,
⟨1438627, 1828853, 35447999/2500000, 144191997/10000000, ⟨34528177159734, 34528177159734, 311727967/10000000, 31172797/1000000, 311727967/10000000, 325003967/10000000⟩⟩,
⟨1828853, 2324928, 72095997/5000000, 73295999/5000000, ⟨30623744795318, 30623744795318, 155263983/5000000, 310527969/10000000, 155263983/5000000, 161901983/5000000⟩⟩,
⟨2324928, 2955563, 29318399/2000000, 148991999/10000000, ⟨27160823934059, 27160823934059, 154663983/5000000, 309327969/10000000, 154663983/5000000, 161301983/5000000⟩⟩,
⟨2955563, 3757258, 37247999/2500000, 151392001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3757258, 4776411, 75695999/5000000, 153792001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4776411, 6072008, 76895999/5000000, 156192001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6072008, 7719035, 78095999/5000000, 158592001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7719035, 10630098, 79295999/5000000, 161792001/10000000, ⟨14321694870500, 14321694870500, 60585593/2000000, 9466499/312500, 60585593/2000000, 63240793/2000000⟩⟩,
⟨10630098, 14639003, 80895999/5000000, 164992001/10000000, ⟨12204143370303, 12204143370303, 60265593/2000000, 9416499/312500, 60265593/2000000, 62920793/2000000⟩⟩,
⟨14639003, 20159778, 82495999/5000000, 168192001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨20159778, 27078214, 84095999/5000000, 85571201/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨27078214, 52651221, 171142399/10000000, 177792001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨52651221, 174808212, 88895999/5000000, 189792001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨174808212, 1515786070, 94895999/5000000, 211392001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1515786070, 82759115314, 105695999/5000000, 251392001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨82759115314, 504833607090470, 125695999/5000000, 338552501/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨11994499/312500,[]⟩,⟨171142401/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2390 bins0 (restrictWindow PackedActualS8Row220.row (220) (441/2)) (441/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨50902120976041080, 545210868260861, 48085851/1250000, 384686811/10000000, 21207621/625000, 393196913/10000000⟩, ⟨28152198, 28152198, 85765679/5000000, 171531361/10000000, 85765679/5000000, 92403679/5000000⟩, 0, 1/20, 2222827536782145082770794875709719469065558952016896230642251401249/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2432, 3092, 77964691/10000000, 10045717/1250000, ⟨915411019713324, 545210868260862, 344503941/10000000, 43062993/1250000, 21207621/625000, 357515237/10000000⟩⟩,
⟨3092, 3931, 80365733/10000000, 82766493/10000000, ⟨811866005290686, 545210868260862, 343303563/10000000, 171651783/5000000, 21207621/625000, 178191339/5000000⟩⟩,
⟨3931, 4998, 8276649/1000000, 85167933/10000000, ⟨720008714524609, 545210868260862, 342102843/10000000, 171051423/5000000, 21207621/625000, 355245779/10000000⟩⟩,
⟨4998, 6002, 8516793/1000000, 43499241/5000000, ⟨657034059536763, 545210868260862, 21324223/625000, 341187571/10000000, 21207621/625000, 177188223/5000000⟩⟩,
⟨6002, 7456, 86998479/10000000, 17833549/2000000, ⟨589498805073253, 545210868260862, 340102937/10000000, 17005147/500000, 21207621/625000, 70668643/2000000⟩⟩,
⟨7456, 9479, 44583871/5000000, 91568343/10000000, ⟨522822918571741, 522822918571741, 169451319/5000000, 338902641/10000000, 169451319/5000000, 176089319/5000000⟩⟩,
⟨9479, 12050, 4578417/500000, 93968201/10000000, ⟨463705615572641, 463705615572641, 337702709/10000000, 42212839/1250000, 337702709/10000000, 350978709/10000000⟩⟩,
⟨12050, 15319, 46984099/5000000, 96368493/10000000, ⟨411263976796905, 411263976796905, 336502563/10000000, 168251283/5000000, 336502563/10000000, 349778563/10000000⟩⟩,
⟨15319, 19474, 9636849/1000000, 98768357/10000000, ⟨364760914566042, 364760914566042, 335302631/10000000, 167651317/5000000, 335302631/10000000, 348578631/10000000⟩⟩,
⟨19474, 24757, 49384177/5000000, 101168637/10000000, ⟨323509374859839, 323509374859839, 334102491/10000000, 167051247/5000000, 334102491/10000000, 347378491/10000000⟩⟩,
⟨24757, 31472, 50584317/5000000, 103568537/10000000, ⟨286928512918751, 286928512918751, 332902541/10000000, 20806409/625000, 332902541/10000000, 346178541/10000000⟩⟩,
⟨31472, 40009, 51784267/5000000, 105968599/10000000, ⟨254481977267945, 254481977267945, 33170251/1000000, 331702513/10000000, 33170251/1000000, 34497851/1000000⟩⟩,
⟨40009, 50862, 26492149/2500000, 21673743/2000000, ⟨225703951228837, 225703951228837, 82625613/2500000, 66100491/2000000, 82625613/2500000, 85944613/2500000⟩⟩,
⟨50862, 59874, 13546089/1250000, 54999989/5000000, ⟨208025580348544, 208025580348544, 16484341/500000, 329686823/10000000, 16484341/500000, 17148141/500000⟩⟩,
⟨59874, 75877, 4399999/400000, 11236869/1000000, ⟨184790994611291, 184790994611291, 5132851/156250, 328502467/10000000, 5132851/156250, 10680577/312500⟩⟩,
⟨75877, 89997, 112368687/10000000, 57037659/5000000, ⟨169676564553092, 169676564553092, 6552983/200000, 327649153/10000000, 6552983/200000, 6818503/200000⟩⟩,
⟨89997, 113196, 22815063/2000000, 116368763/10000000, ⟨151293523912687, 151293523912687, 81625607/2500000, 326502431/10000000, 81625607/2500000, 84944607/2500000⟩⟩,
⟨113196, 132837, 2909219/250000, 58984391/5000000, ⟨139661386535241, 139661386535241, 162851209/5000000, 325702421/10000000, 162851209/5000000, 169489209/5000000⟩⟩,
⟨132837, 155885, 117968779/10000000, 5978437/500000, ⟨128923983270084, 128923983270084, 324902439/10000000, 162451221/5000000, 324902439/10000000, 338178439/10000000⟩⟩,
⟨155885, 182933, 119568737/10000000, 60584377/5000000, ⟨119011752514063, 119011752514063, 10128201/312500, 64820487/2000000, 10128201/312500, 2635769/78125⟩⟩,
⟨182933, 214674, 121168751/10000000, 3069219/250000, ⟨109861659399872, 109861659399872, 323302429/10000000, 10103201/312500, 323302429/10000000, 336578429/10000000⟩⟩,
⟨214674, 251923, 122768757/10000000, 124368789/10000000, ⟨101414947244615, 101414947244615, 64500483/2000000, 161251209/5000000, 64500483/2000000, 67155683/2000000⟩⟩,
⟨251923, 295634, 62184393/5000000, 15746097/1250000, ⟨93617855602194, 93617855602194, 321702421/10000000, 40212803/1250000, 321702421/10000000, 334978421/10000000⟩⟩,
⟨295634, 346930, 125968773/10000000, 25513757/2000000, ⟨86420137053652, 86420137053652, 320902417/10000000, 16045121/500000, 320902417/10000000, 334178417/10000000⟩⟩,
⟨346930, 407126, 63784391/5000000, 129168781/10000000, ⟨79775853562332, 79775853562332, 160051209/5000000, 320102421/10000000, 160051209/5000000, 166689209/5000000⟩⟩,
⟨407126, 477767, 64584389/5000000, 65384393/5000000, ⟨73642378044033, 73642378044033, 19956401/625000, 319302419/10000000, 19956401/625000, 20786151/625000⟩⟩,
⟨477767, 560665, 130768783/10000000, 13236879/1000000, ⟨67980468912517, 67980468912517, 159251207/5000000, 318502417/10000000, 159251207/5000000, 165889207/5000000⟩⟩,
⟨560665, 657947, 132368787/10000000, 66984399/5000000, ⟨62753856931401, 62753856931401, 31770241/1000000, 317702413/10000000, 31770241/1000000, 33097841/1000000⟩⟩,
⟨657947, 772108, 26793759/2000000, 135568799/10000000, ⟨57929109520467, 57929109520467, 31690241/1000000, 316902413/10000000, 31690241/1000000, 33017841/1000000⟩⟩,
⟨772108, 906077, 33892199/2500000, 137168797/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨906077, 1151850, 68584397/5000000, 139568801/10000000, ⟨47428339008563, 47428339008563, 314902409/10000000, 78725603/2500000, 314902409/10000000, 328178409/10000000⟩⟩,
⟨1151850, 1464288, 69784399/5000000, 70984399/5000000, ⟨42065167940811, 42065167940811, 31370241/1000000, 313702413/10000000, 31370241/1000000, 32697841/1000000⟩⟩,
⟨1464288, 1861475, 28393759/2000000, 144368799/10000000, ⟨37308455876269, 37308455876269, 31250241/1000000, 312502413/10000000, 31250241/1000000, 32577841/1000000⟩⟩,
⟨1861475, 2366399, 36092199/2500000, 146768801/10000000, ⟨33089628567804, 33089628567804, 311302409/10000000, 77825603/2500000, 311302409/10000000, 324578409/10000000⟩⟩,
⟨2366399, 3008282, 73384399/5000000, 149168799/10000000, ⟨29347871322806, 29347871322806, 31010241/1000000, 310102413/10000000, 31010241/1000000, 32337841/1000000⟩⟩,
⟨3008282, 3824277, 37292199/2500000, 151568801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3824277, 4861608, 75784399/5000000, 192461/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4861608, 6180316, 153968797/10000000, 156368801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6180316, 7856721, 78184399/5000000, 158768801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7856721, 10819709, 79384399/5000000, 161968801/10000000, ⟨15474908456041, 15474908456041, 303702409/10000000, 75925603/2500000, 303702409/10000000, 316978409/10000000⟩⟩,
⟨10819709, 14900122, 80984399/5000000, 165168801/10000000, ⟨13186846977810, 13186846977810, 302102409/10000000, 75525603/2500000, 302102409/10000000, 315378409/10000000⟩⟩,
⟨14900122, 20519372, 82584399/5000000, 168368801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨20519372, 28152200, 84184399/5000000, 85765681/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨28152200, 53590372, 171531359/10000000, 177968801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨53590372, 177926303, 88984399/5000000, 189968801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨177926303, 1542823474, 94984399/5000000, 211568801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1542823474, 91251019322, 105784399/5000000, 252368801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨91251019322, 545210868260861, 126184399/5000000, 339321939/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨384686811/10000000,[]⟩,⟨171531361/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2432 bins1 (restrictWindow PackedActualS8Row220.row (441/2) (221)) (221) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨55489231070457816, 588817556309190, 96387413/2500000, 77109931/2000000, 340091373/10000000, 78810947/2000000⟩, ⟨29268780, 29268780, 85960159/5000000, 171920321/10000000, 85960159/5000000, 92598159/5000000⟩, 0, 1/20, 3741020672343640086321537258525978945370788372337474020658695788051/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2476, 3148, 15628799/2000000, 20136307/2500000, ⟨988988735106255, 588817556309191, 345277039/10000000, 172638521/5000000, 340091373/10000000, 358288721/10000000⟩⟩,
⟨3148, 4002, 3221809/400000, 82945497/10000000, ⟨877142520743713, 588817556309191, 68815381/2000000, 86019227/2500000, 340091373/10000000, 178578127/5000000⟩⟩,
⟨4002, 5087, 41472747/5000000, 85344437/10000000, ⟨777996848757007, 588817556309191, 171438717/5000000, 342877437/10000000, 340091373/10000000, 356020409/10000000⟩⟩,
⟨5087, 6467, 42672217/5000000, 43872339/5000000, ⟨690013005122572, 588817556309191, 170838657/5000000, 341677317/10000000, 340091373/10000000, 88719983/2500000⟩⟩,
⟨6467, 8221, 3509787/400000, 90144473/10000000, ⟨611992898425217, 588817556309191, 42559677/1250000, 340477419/10000000, 340091373/10000000, 176867817/5000000⟩⟩,
⟨8221, 10452, 9014447/1000000, 5784093/625000, ⟨542761465205775, 542761465205775, 339276909/10000000, 21204807/625000, 339276909/10000000, 352552909/10000000⟩⟩,
⟨10452, 13287, 18509097/2000000, 18989083/2000000, ⟨481387976942552, 481387976942552, 67615389/2000000, 84519237/2500000, 67615389/2000000, 70270589/2000000⟩⟩,
⟨13287, 16891, 23736353/2500000, 24336341/2500000, ⟨426953940103591, 426953940103591, 336876971/10000000, 168438487/5000000, 336876971/10000000, 350152971/10000000⟩⟩,
⟨16891, 21473, 97345361/10000000, 49872759/5000000, ⟨378671259937909, 378671259937909, 167838447/5000000, 335676897/10000000, 167838447/5000000, 174476447/5000000⟩⟩,
⟨21473, 25199, 19949103/2000000, 101345597/10000000, ⟨349556235362238, 349556235362238, 167438427/5000000, 334876857/10000000, 167438427/5000000, 174076427/5000000⟩⟩,
⟨25199, 32034, 50672797/5000000, 103745533/10000000, ⟨310029572247614, 310029572247614, 333676887/10000000, 33367689/1000000, 333676887/10000000, 346952887/10000000⟩⟩,
⟨32034, 37592, 10374553/1000000, 105345467/10000000, ⟨286194307145674, 286194307145674, 332876919/10000000, 166438461/5000000, 332876919/10000000, 346152919/10000000⟩⟩,
⟨37592, 47789, 13168183/1250000, 107745509/10000000, ⟨253831043573269, 253831043573269, 165838449/5000000, 331676901/10000000, 165838449/5000000, 172476449/5000000⟩⟩,
⟨47789, 59868, 53872753/5000000, 859367/78125, ⟨226783436371781, 226783436371781, 66110033/2000000, 41318771/1250000, 66110033/2000000, 68765233/2000000⟩⟩,
⟨59868, 71293, 109998973/10000000, 873012/78125, ⟨207819005227037, 207819005227037, 65935377/2000000, 41209611/1250000, 65935377/2000000, 68590577/2000000⟩⟩,
⟨71293, 89997, 111745533/10000000, 57037659/5000000, ⟨184967186380301, 184967186380301, 164255997/5000000, 328511997/10000000, 164255997/5000000, 170893997/5000000⟩⟩,
⟨89997, 106357, 22815063/2000000, 3617049/312500, ⟨170147537225967, 170147537225967, 327676869/10000000, 40959609/1250000, 327676869/10000000, 340952869/10000000⟩⟩,
⟨106357, 124811, 23149113/2000000, 2933639/250000, ⟨157066033130431, 157066033130431, 326876873/10000000, 81719219/2500000, 326876873/10000000, 340152873/10000000⟩⟩,
⟨124811, 146467, 117345557/10000000, 29736389/2500000, ⟨144990254975185, 144990254975185, 521723/16000, 163038439/5000000, 521723/16000, 2714823/80000⟩⟩,
⟨146467, 171881, 118945553/10000000, 60272789/5000000, ⟨133842725213561, 133842725213561, 5082451/156250, 325276867/10000000, 5082451/156250, 10579777/312500⟩⟩,
⟨171881, 201704, 4821823/400000, 122145567/10000000, ⟨123552475487035, 123552475487035, 324476869/10000000, 40559609/1250000, 324476869/10000000, 337752869/10000000⟩⟩,
⟨201704, 236702, 30536391/2500000, 61872787/5000000, ⟨114053270421519, 114053270421519, 161838433/5000000, 323676869/10000000, 161838433/5000000, 168476433/5000000⟩⟩,
⟨236702, 277773, 123745571/10000000, 125345597/10000000, ⟨105284318925441, 105284318925441, 64575371/2000000, 161438429/5000000, 64575371/2000000, 67230571/2000000⟩⟩,
⟨277773, 325969, 62672797/5000000, 126945577/10000000, ⟨97189770507850, 97189770507850, 5032451/156250, 322076867/10000000, 5032451/156250, 10479777/312500⟩⟩,
⟨325969, 382529, 63472787/5000000, 128545599/10000000, ⟨89717367950295, 89717367950295, 321276853/10000000, 40159607/1250000, 321276853/10000000, 334552853/10000000⟩⟩,
⟨382529, 448902, 32136399/2500000, 81341/6250, ⟨82819563372090, 82819563372090, 320476853/10000000, 40059607/1250000, 320476853/10000000, 333752853/10000000⟩⟩,
⟨448902, 526791, 130145597/10000000, 131745593/10000000, ⟨76452120106715, 76452120106715, 39959607/1250000, 319676859/10000000, 39959607/1250000, 41619107/1250000⟩⟩,
⟨526791, 618195, 13174559/1000000, 66672797/5000000, ⟨70574199802329, 70574199802329, 39859607/1250000, 318876859/10000000, 39859607/1250000, 41519107/1250000⟩⟩,
⟨618195, 725459, 133345591/10000000, 84341/6250, ⟨65148177394960, 65148177394960, 318076853/10000000, 39759607/1250000, 318076853/10000000, 331352853/10000000⟩⟩,
⟨725459, 851334, 134945597/10000000, 85341/6250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨851334, 1082257, 136545597/10000000, 69472797/5000000, ⟨53338832439754, 53338832439754, 39509607/1250000, 316076859/10000000, 39509607/1250000, 41169107/1250000⟩⟩,
⟨1082257, 1375819, 138945591/10000000, 141345599/10000000, ⟨47307288383707, 47307288383707, 314876853/10000000, 39359607/1250000, 314876853/10000000, 328152853/10000000⟩⟩,
⟨1375819, 1749009, 35336399/2500000, 89841/6250, ⟨41957797691530, 41957797691530, 313676853/10000000, 39209607/1250000, 313676853/10000000, 326952853/10000000⟩⟩,
⟨1749009, 2223426, 143745597/10000000, 91341/6250, ⟨37213229969086, 37213229969086, 312476853/10000000, 39059607/1250000, 312476853/10000000, 325752853/10000000⟩⟩,
⟨2223426, 2826528, 146145597/10000000, 74272799/5000000, ⟨33005176588890, 33005176588890, 155638427/5000000, 311276857/10000000, 155638427/5000000, 162276427/5000000⟩⟩,
⟨2826528, 3593222, 29709119/2000000, 94341/6250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3593222, 4567881, 150945597/10000000, 153345601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4567881, 5806914, 76672799/5000000, 97341/6250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5806914, 7996863, 155745597/10000000, 99341/6250, ⟨19622253351638, 19622253351638, 306076853/10000000, 38259607/1250000, 306076853/10000000, 319352853/10000000⟩⟩,
⟨7996863, 11012703, 158945597/10000000, 162145601/10000000, ⟨16720980609215, 16720980609215, 76119213/2500000, 60895371/2000000, 76119213/2500000, 79438213/2500000⟩⟩,
⟨11012703, 15165899, 81072799/5000000, 165345601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨15165899, 20885381, 82672799/5000000, 168545601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨20885381, 29268782, 84272799/5000000, 85960161/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨29268782, 54546275, 171920319/10000000, 178145601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨54546275, 196183303, 89072799/5000000, 190945601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨196183303, 1701132427, 95472799/5000000, 212545601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1701132427, 92878683496, 106272799/5000000, 252545601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨92878683496, 588817556309190, 126272799/5000000, 21255711/625000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨77109931/2000000,[]⟩,⟨171920321/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2476 bins2 (restrictWindow PackedActualS8Row220.row (221) (443/2)) (443/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨60489714490285216, 635911965078506, 24150781/625000, 386412499/10000000, 340860811/10000000, 197456277/5000000⟩, ⟨30429649, 30429649, 86154639/5000000, 172309281/10000000, 86154639/5000000, 92792639/5000000⟩, 0, 1/20, 314807051813892196361498868907809248552265120734996428380046436471/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2520, 2957, 3916007/500000, 79919307/10000000, ⟨1112386916978856, 635911965078507, 346452843/10000000, 173226423/5000000, 340860811/10000000, 179720679/5000000⟩⟩,
⟨2957, 3760, 9989913/1250000, 5145109/625000, ⟨986478472324896, 635911965078507, 2762013/80000, 86312907/2500000, 340860811/10000000, 179154533/5000000⟩⟩,
⟨3760, 4780, 82321741/10000000, 2118049/250000, ⟨874918473083612, 635911965078507, 344051517/10000000, 1075161/31250, 340860811/10000000, 178586913/5000000⟩⟩,
⟨4780, 6002, 84721957/10000000, 43499241/5000000, ⟨780788735512189, 635911965078507, 42864157/1250000, 342913259/10000000, 340860811/10000000, 356093389/10000000⟩⟩,
⟨6002, 7131, 86998479/10000000, 88722069/10000000, ⟨716318745462530, 635911965078507, 171025731/5000000, 68410293/2000000, 340860811/10000000, 355272969/10000000⟩⟩,
⟨7131, 9065, 44361033/5000000, 91121763/10000000, ⟨635327465421887, 635327465421887, 68170323/2000000, 170425809/5000000, 68170323/2000000, 70825523/2000000⟩⟩,
⟨9065, 11524, 569511/62500, 5845117/625000, ⟨563481821534531, 563481821534531, 8491289/250000, 339651563/10000000, 8491289/250000, 8823189/250000⟩⟩,
⟨11524, 14650, 93521869/10000000, 47960979/5000000, ⟨499761414689016, 499761414689016, 169225759/5000000, 338451521/10000000, 169225759/5000000, 175863759/5000000⟩⟩,
⟨14650, 18624, 19184391/2000000, 19664413/2000000, ⟨443246232799155, 443246232799155, 42156433/1250000, 337251467/10000000, 42156433/1250000, 43815933/1250000⟩⟩,
⟨18624, 23676, 49161031/5000000, 100722173/10000000, ⟨393122018465089, 393122018465089, 33605141/1000000, 336051413/10000000, 33605141/1000000, 34932741/1000000⟩⟩,
⟨23676, 30098, 10072217/1000000, 51561071/5000000, ⟨348668501882196, 348668501882196, 167425713/5000000, 334851429/10000000, 167425713/5000000, 174063713/5000000⟩⟩,
⟨30098, 38263, 103122139/10000000, 26380597/2500000, ⟨309237408979133, 309237408979133, 333651303/10000000, 166825653/5000000, 333651303/10000000, 346927303/10000000⟩⟩,
⟨38263, 48641, 21104477/2000000, 53961111/5000000, ⟨274271250855748, 274271250855748, 66490277/2000000, 83112847/2500000, 66490277/2000000, 69145477/2000000⟩⟩,
⟨48641, 59868, 107922219/10000000, 859367/78125, ⟨247220317395209, 247220317395209, 331413009/10000000, 82853253/2500000, 331413009/10000000, 344689009/10000000⟩⟩,
⟨59868, 72565, 109998973/10000000, 111922381/10000000, ⟨224552520847193, 224552520847193, 165225653/5000000, 330451309/10000000, 165225653/5000000, 171863653/5000000⟩⟩,
⟨72565, 89997, 55961189/5000000, 57037659/5000000, ⟨201635742257970, 201635742257970, 164687419/5000000, 329374841/10000000, 164687419/5000000, 171325419/5000000⟩⟩,
⟨89997, 108254, 22815063/2000000, 115922357/10000000, ⟨183848274585374, 183848274585374, 164225659/5000000, 328451321/10000000, 164225659/5000000, 170863659/5000000⟩⟩,
⟨108254, 127037, 57961177/5000000, 58761169/5000000, ⟨169713511730172, 169713511730172, 2559776/78125, 327651331/10000000, 2559776/78125, 10653979/312500⟩⟩,
⟨127037, 149080, 23504467/2000000, 23824477/2000000, ⟨156664949344349, 156664949344349, 40856413/1250000, 326851307/10000000, 40856413/1250000, 42515913/1250000⟩⟩,
⟨149080, 174947, 59561191/5000000, 24144477/2000000, ⟨144619975913215, 144619975913215, 40756413/1250000, 326051307/10000000, 40756413/1250000, 42415913/1250000⟩⟩,
⟨174947, 205302, 60361191/5000000, 978579/80000, ⟨133501130869941, 133501130869941, 325251309/10000000, 20328207/625000, 325251309/10000000, 338527309/10000000⟩⟩,
⟨205302, 240924, 30580593/2500000, 12392237/1000000, ⟨123237109118228, 123237109118228, 20278207/625000, 64890263/2000000, 20278207/625000, 21107957/625000⟩⟩,
⟨240924, 282727, 123922367/10000000, 31380593/2500000, ⟨113762176445581, 113762176445581, 323651311/10000000, 161825657/5000000, 323651311/10000000, 336927311/10000000⟩⟩,
⟨282727, 331784, 125522369/10000000, 31780599/2500000, ⟨105015599339719, 105015599339719, 322851299/10000000, 161425651/5000000, 322851299/10000000, 336127299/10000000⟩⟩,
⟨331784, 389352, 127122393/10000000, 16090299/1250000, ⟨96941632662135, 96941632662135, 3220513/100000, 322051303/10000000, 3220513/100000, 3353273/100000⟩⟩,
⟨389352, 456909, 128722389/10000000, 130322397/10000000, ⟨89488386624837, 89488386624837, 160625649/5000000, 321251301/10000000, 160625649/5000000, 167263649/5000000⟩⟩,
⟨456909, 536187, 65161197/5000000, 8245149/625000, ⟨82608244776191, 82608244776191, 64090261/2000000, 80112827/2500000, 64090261/2000000, 66745461/2000000⟩⟩,
⟨536187, 629222, 131922381/10000000, 33380599/2500000, ⟨76256977069003, 76256977069003, 319651299/10000000, 159825651/5000000, 319651299/10000000, 332927299/10000000⟩⟩,
⟨629222, 738399, 133522393/10000000, 67561199/5000000, ⟨70394055254828, 70394055254828, 159425649/5000000, 318851301/10000000, 159425649/5000000, 166063649/5000000⟩⟩,
⟨738399, 866519, 27024479/2000000, 27344479/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨866519, 1101562, 17090299/1250000, 139122399/10000000, ⟨57633774337135, 57633774337135, 316851297/10000000, 3168513/100000, 316851297/10000000, 330127297/10000000⟩⟩,
⟨1101562, 1400360, 34780599/2500000, 141522401/10000000, ⟨51116567861057, 51116567861057, 9864103/312500, 315651299/10000000, 9864103/312500, 5139489/156250⟩⟩,
⟨1400360, 1780206, 70761199/5000000, 71961199/5000000, ⟨45336334550032, 45336334550032, 157225649/5000000, 314451301/10000000, 157225649/5000000, 163863649/5000000⟩⟩,
⟨1780206, 2263086, 28784479/2000000, 146322401/10000000, ⟨40209715996126, 40209715996126, 9789103/312500, 313251299/10000000, 9789103/312500, 5101989/156250⟩⟩,
⟨2263086, 2876946, 73161199/5000000, 185903/12500, ⟨35662819829799, 35662819829799, 312051297/10000000, 3120513/100000, 312051297/10000000, 325327297/10000000⟩⟩,
⟨2876946, 3657315, 148722397/10000000, 188903/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3657315, 4649359, 151122397/10000000, 153522401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4649359, 5910494, 76761199/5000000, 155922401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5910494, 8139505, 77961199/5000000, 159122401/10000000, ⟨21202278630677, 21202278630677, 9589103/312500, 306851299/10000000, 9589103/312500, 5001989/156250⟩⟩,
⟨8139505, 11209139, 79561199/5000000, 162322401/10000000, ⟨18067389501817, 18067389501817, 9539103/312500, 305251299/10000000, 9539103/312500, 4976989/156250⟩⟩,
⟨11209139, 15436416, 81161199/5000000, 165522401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨15436416, 21257918, 82761199/5000000, 168722401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨21257918, 30429652, 84361199/5000000, 86154641/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨30429652, 55519229, 172309279/10000000, 178322401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨55519229, 199682667, 89161199/5000000, 191122401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨199682667, 1731475894, 95561199/5000000, 212722401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1731475894, 102408955317, 106361199/5000000, 253522401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨102408955317, 635911965078506, 126761199/5000000, 170430407/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨386412499/10000000,[]⟩,⟨172309281/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2520 bins3 (restrictWindow PackedActualS8Row220.row (443/2) (222)) (222) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1)) (.split (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job8 entry :=
  priceJob pe _ _ _ 222 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 31).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row220.row 220 222) 222 entry=true
    exact (windowNode PackedActualS8Row220.row (220) (221) (222) entry (.split (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1)) (.split (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3)) (by decide +kernel) (windowNode PackedActualS8Row220.row (220) (441/2) (221) entry (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row220.row (221) (443/2) (222) entry (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon220J8K60End65MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon220J8K66End71MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨953/3200, 959/3200, 76973424723/40000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨41945460594719784, 625611069990000, 76550293/2000000, 95687867/2500000, 170348749/5000000, 391807189/10000000⟩, ⟨27078212, 27078212, 85571199/5000000, 171142401/10000000, 85571199/5000000, 92209199/5000000⟩, 0, 1/20, 3273464161194381650150189591740844720055008148143691438103919410917/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2390, 3038, 15558097/2000000, 20047387/2500000, ⟨761011260372890, 625611069990001, 342656691/10000000, 171328347/5000000, 170348749/5000000, 88960339/2500000⟩⟩,
⟨3038, 3863, 16037909/2000000, 16518399/2000000, ⟨674873870441811, 625611069990001, 85363867/2500000, 341455471/10000000, 170348749/5000000, 88674237/2500000⟩⟩,
⟨3863, 4910, 10323999/1250000, 42495147/5000000, ⟨598610350079713, 598610350079713, 340256319/10000000, 170128161/5000000, 340256319/10000000, 353532319/10000000⟩⟩,
⟨4910, 6002, 84990291/10000000, 43499241/5000000, ⟨541423338069932, 541423338069932, 2650408/78125, 339252227/10000000, 2650408/78125, 11016507/312500⟩⟩,
⟨6002, 7326, 86998479/10000000, 88991851/10000000, ⟨490062544340947, 490062544340947, 16912777/500000, 338255543/10000000, 16912777/500000, 17576577/500000⟩⟩,
⟨7326, 9313, 11123981/1250000, 91391667/10000000, ⟨434650482615981, 434650482615981, 21065977/625000, 67411127/2000000, 21065977/625000, 21895727/625000⟩⟩,
⟨9313, 11839, 5711979/625000, 46895773/5000000, ⟨385502729516007, 385502729516007, 83963923/2500000, 67171139/2000000, 83963923/2500000, 87282923/2500000⟩⟩,
⟨11839, 15051, 93791543/10000000, 96191999/10000000, ⟨341902510553315, 341902510553315, 167327733/5000000, 334655469/10000000, 167327733/5000000, 173965733/5000000⟩⟩,
⟨15051, 19133, 24047999/2500000, 985917/100000, ⟨303244848546183, 303244848546183, 66691123/2000000, 166727809/5000000, 66691123/2000000, 69346323/2000000⟩⟩,
⟨19133, 24323, 98591697/10000000, 50495889/5000000, ⟨268953002992416, 268953002992416, 41531947/1250000, 332255579/10000000, 41531947/1250000, 43191447/1250000⟩⟩,
⟨24323, 30921, 4039671/400000, 10339191/1000000, ⟨238538345286613, 238538345286613, 33105551/1000000, 331055513/10000000, 33105551/1000000, 34433151/1000000⟩⟩,
⟨30921, 39308, 103391907/10000000, 21158367/2000000, ⟨211565327190555, 211565327190555, 82463887/2500000, 329855551/10000000, 82463887/2500000, 85782887/2500000⟩⟩,
⟨39308, 49971, 13223979/1250000, 108191983/10000000, ⟨187640226032750, 187640226032750, 164327737/5000000, 328655477/10000000, 164327737/5000000, 170965737/5000000⟩⟩,
⟨49971, 59874, 5409599/500000, 54999989/5000000, ⟨171421713199546, 171421713199546, 81937869/2500000, 327751479/10000000, 81937869/2500000, 85256869/2500000⟩⟩,
⟨59874, 74548, 4399999/400000, 56095993/5000000, ⟨153626794681426, 153626794681426, 20415967/625000, 13066219/400000, 20415967/625000, 21245717/625000⟩⟩,
⟨74548, 89997, 112191983/10000000, 57037659/5000000, ⟨139820532344007, 139820532344007, 325713807/10000000, 32571381/1000000, 325713807/10000000, 338989807/10000000⟩⟩,
⟨89997, 111212, 22815063/2000000, 116191937/10000000, ⟨125779290942736, 125779290942736, 324655497/10000000, 649311/20000, 324655497/10000000, 337931497/10000000⟩⟩,
⟨111212, 130509, 58095967/5000000, 14723997/1250000, ⟨116108693080130, 116108693080130, 323855477/10000000, 8096387/250000, 323855477/10000000, 337131477/10000000⟩⟩,
⟨130509, 153154, 117791973/10000000, 59695997/5000000, ⟨107181738154477, 107181738154477, 80763867/2500000, 323055471/10000000, 80763867/2500000, 84082867/2500000⟩⟩,
⟨153154, 179728, 119391991/10000000, 7562/625, ⟨98941182577569, 98941182577569, 64451093/2000000, 80563867/2500000, 64451093/2000000, 67106293/2000000⟩⟩,
⟨179728, 210912, 120991997/10000000, 30647991/2500000, ⟨91334387919254, 91334387919254, 321455483/10000000, 160727743/5000000, 321455483/10000000, 334731483/10000000⟩⟩,
⟨210912, 247508, 122591961/10000000, 124191983/10000000, ⟨84312185542137, 84312185542137, 160327737/5000000, 320655477/10000000, 160327737/5000000, 166965737/5000000⟩⟩,
⟨247508, 290453, 6209599/500000, 31447993/2500000, ⟨77830000707137, 77830000707137, 319855479/10000000, 159927741/5000000, 319855479/10000000, 333131479/10000000⟩⟩,
⟨290453, 340850, 125791969/10000000, 127391979/10000000, ⟨71846119861345, 71846119861345, 79763869/2500000, 319055479/10000000, 79763869/2500000, 83082869/2500000⟩⟩,
⟨340850, 399992, 15923997/1250000, 8062/625, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨399992, 508489, 128991997/10000000, 13139199/1000000, ⟨58822595902834, 58822595902834, 31705547/1000000, 317055473/10000000, 31705547/1000000, 33033147/1000000⟩⟩,
⟨508489, 646416, 131391987/10000000, 133791987/10000000, ⟨52170970888948, 52170970888948, 19740967/625000, 12634219/400000, 19740967/625000, 20570717/625000⟩⟩,
⟨646416, 821756, 8361999/625000, 136191989/10000000, ⟨46271494393668, 46271494393668, 314655471/10000000, 157327737/5000000, 314655471/10000000, 327931471/10000000⟩⟩,
⟨821756, 1044657, 68095993/5000000, 138591993/10000000, ⟨41039126487661, 41039126487661, 313455469/10000000, 19590967/625000, 313455469/10000000, 326731469/10000000⟩⟩,
⟨1044657, 1328020, 13859199/1000000, 70495999/5000000, ⟨36398430717897, 36398430717897, 156127733/5000000, 312255469/10000000, 156127733/5000000, 162765733/5000000⟩⟩,
⟨1328020, 1688244, 28198399/2000000, 35847999/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1688244, 2146179, 143391993/10000000, 72895999/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2146179, 2728329, 29158399/2000000, 9262/625, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2728329, 3468386, 148191997/10000000, 150592001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3468386, 4776411, 75295999/5000000, 153792001/10000000, ⟨19192613727541, 19192613727541, 61171093/2000000, 76463867/2500000, 61171093/2000000, 63826293/2000000⟩⟩,
⟨4776411, 6577728, 76895999/5000000, 156992001/10000000, ⟨16354866833053, 16354866833053, 60851093/2000000, 76063867/2500000, 60851093/2000000, 63506293/2000000⟩⟩,
⟨6577728, 9058372, 78495999/5000000, 160192001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9058372, 12474535, 80095999/5000000, 163392001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨12474535, 17179029, 81695999/5000000, 166592001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨17179029, 25628100, 83295999/5000000, 170592001/10000000, ⟨8285653409069, 8285653409069, 59491093/2000000, 74363867/2500000, 59491093/2000000, 62146293/2000000⟩⟩,
⟨25628100, 48603203, 85295999/5000000, 176992001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨48603203, 174808212, 88495999/5000000, 189792001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨174808212, 1515786070, 94895999/5000000, 211392001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1515786070, 89651879352, 105695999/5000000, 252192001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨89651879352, 625611069990000, 126095999/5000000, 340697501/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨95687867/2500000,[]⟩,⟨171142401/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2390 bins0 (restrictWindow PackedActualS8Row220.row (220) (441/2)) (441/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨45714285504924752, 675977731593973, 383611871/10000000, 191805937/5000000, 341471811/10000000, 39266341/1000000⟩, ⟨28152198, 28152198, 85765679/5000000, 171531361/10000000, 85765679/5000000, 92403679/5000000⟩, 0, 1/20, 5511929433217724150660266062473511314391502566040373997605291651393/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2432, 3092, 77964691/10000000, 10045717/1250000, ⟨822114283395497, 675977731593974, 85857251/2500000, 343429007/10000000, 341471811/10000000, 356613977/10000000⟩⟩,
⟨3092, 3931, 80365733/10000000, 82766493/10000000, ⟨729122355727965, 675977731593974, 2737829/80000, 85557157/2500000, 341471811/10000000, 2221689/62500⟩⟩,
⟨3931, 4998, 8276649/1000000, 85167933/10000000, ⟨646626963880426, 646626963880426, 68205581/2000000, 85256977/2500000, 68205581/2000000, 70860781/2000000⟩⟩,
⟨4998, 6002, 8516793/1000000, 43499241/5000000, ⟨590070551249928, 590070551249928, 340112631/10000000, 170056317/5000000, 340112631/10000000, 353388631/10000000⟩⟩,
⟨6002, 7456, 86998479/10000000, 17833549/2000000, ⟨529418345703409, 529418345703409, 339027999/10000000, 169514001/5000000, 339027999/10000000, 352303999/10000000⟩⟩,
⟨7456, 9479, 44583871/5000000, 91568343/10000000, ⟨469537923171336, 469537923171336, 3378277/100000, 337827703/10000000, 3378277/100000, 3511037/100000⟩⟩,
⟨9479, 12050, 4578417/500000, 93968201/10000000, ⟨416445729452060, 416445729452060, 336627771/10000000, 168313887/5000000, 336627771/10000000, 349903771/10000000⟩⟩,
⟨12050, 14141, 46984099/5000000, 47784169/5000000, ⟨384425223191475, 384425223191475, 335827703/10000000, 167913853/5000000, 335827703/10000000, 349103703/10000000⟩⟩,
⟨14141, 16595, 19113667/2000000, 97168569/10000000, ⟨354865114835683, 354865114835683, 335027587/10000000, 33502759/1000000, 335027587/10000000, 348303587/10000000⟩⟩,
⟨16595, 21096, 48584283/5000000, 99568389/10000000, ⟨314739954662152, 314739954662152, 333827677/10000000, 2086423/62500, 333827677/10000000, 347103677/10000000⟩⟩,
⟨21096, 26819, 49784193/5000000, 5098433/500000, ⟨279145509662138, 279145509662138, 166313771/5000000, 66525509/2000000, 166313771/5000000, 172951771/5000000⟩⟩,
⟨26819, 34094, 101968657/10000000, 815381/78125, ⟨247578517416570, 247578517416570, 331427487/10000000, 33142749/1000000, 331427487/10000000, 344703487/10000000⟩⟩,
⟨34094, 43342, 20873753/2000000, 13346097/1250000, ⟨219582367073734, 219582367073734, 82556871/2500000, 330227487/10000000, 82556871/2500000, 85875871/2500000⟩⟩,
⟨43342, 55098, 106768773/10000000, 6823043/625000, ⟨194752938404141, 194752938404141, 329027527/10000000, 32902753/1000000, 329027527/10000000, 342303527/10000000⟩⟩,
⟨55098, 64658, 21833737/2000000, 110768673/10000000, ⟨179779762709763, 179779762709763, 65645507/2000000, 164113769/5000000, 65645507/2000000, 68300707/2000000⟩⟩,
⟨64658, 75877, 11076867/1000000, 11236869/1000000, ⟨165957491051810, 165957491051810, 163713763/5000000, 327427529/10000000, 163713763/5000000, 170351763/5000000⟩⟩,
⟨75877, 89997, 112368687/10000000, 57037659/5000000, ⟨152383491429085, 152383491429085, 326574213/10000000, 40821777/1250000, 326574213/10000000, 339850213/10000000⟩⟩,
⟨89997, 113196, 22815063/2000000, 116368763/10000000, ⟨135874011034748, 135874011034748, 32542749/1000000, 325427493/10000000, 32542749/1000000, 33870349/1000000⟩⟩,
⟨113196, 132837, 2909219/250000, 58984391/5000000, ⟨125427396259003, 125427396259003, 8115687/250000, 324627483/10000000, 8115687/250000, 8447587/250000⟩⟩,
⟨132837, 155885, 117968779/10000000, 5978437/500000, ⟨115784326205478, 115784326205478, 161913751/5000000, 64765501/2000000, 161913751/5000000, 168551751/5000000⟩⟩,
⟨155885, 182933, 119568737/10000000, 60584377/5000000, ⟨106882328841072, 106882328841072, 64605499/2000000, 161513749/5000000, 64605499/2000000, 67260699/2000000⟩⟩,
⟨182933, 214674, 121168751/10000000, 3069219/250000, ⟨98664793677544, 98664793677544, 322227491/10000000, 161113747/5000000, 322227491/10000000, 335503491/10000000⟩⟩,
⟨214674, 251923, 122768757/10000000, 124368789/10000000, ⟨91078952387649, 91078952387649, 321427477/10000000, 8035687/250000, 321427477/10000000, 334703477/10000000⟩⟩,
⟨251923, 295634, 62184393/5000000, 15746097/1250000, ⟨84076523675150, 84076523675150, 320627483/10000000, 160313743/5000000, 320627483/10000000, 333903483/10000000⟩⟩,
⟨295634, 375825, 125968773/10000000, 12836879/1000000, ⟨74569134645299, 74569134645299, 79856869/2500000, 319427479/10000000, 79856869/2500000, 83175869/2500000⟩⟩,
⟨375825, 477767, 128368787/10000000, 65384393/5000000, ⟨66136904133151, 66136904133151, 318227479/10000000, 159113741/5000000, 318227479/10000000, 331503479/10000000⟩⟩,
⟨477767, 607361, 130768783/10000000, 33292197/2500000, ⟨58658166720351, 58658166720351, 158513739/5000000, 317027481/10000000, 158513739/5000000, 165151739/5000000⟩⟩,
⟨607361, 772108, 26633757/2000000, 135568799/10000000, ⟨52025098382661, 52025098382661, 19739217/625000, 12633099/400000, 19739217/625000, 20568967/625000⟩⟩,
⟨772108, 981541, 33892199/2500000, 17246099/1250000, ⟨46142137996431, 46142137996431, 78656869/2500000, 314627479/10000000, 78656869/2500000, 81975869/2500000⟩⟩,
⟨981541, 1247784, 137968789/10000000, 140368799/10000000, ⟨40924391444825, 40924391444825, 19589217/625000, 12537099/400000, 19589217/625000, 20418967/625000⟩⟩,
⟨1247784, 1586244, 35092199/2500000, 142768797/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1586244, 2016512, 71384397/5000000, 181461/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2016512, 2563489, 145168797/10000000, 147568799/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2563489, 3530252, 36892199/2500000, 188461/12500, ⟨24330390672709, 24330390672709, 19264217/625000, 12329099/400000, 19264217/625000, 20093967/625000⟩⟩,
⟨3530252, 4861608, 150768797/10000000, 192461/12500, ⟨20732991389337, 20732991389337, 19164217/625000, 12265099/400000, 19164217/625000, 19993967/625000⟩⟩,
⟨4861608, 6695056, 153968797/10000000, 157168801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6695056, 9219948, 78584399/5000000, 160368801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9219948, 12697046, 80184399/5000000, 163568801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨12697046, 17485455, 81784399/5000000, 166768801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨17485455, 26085234, 83384399/5000000, 170768801/10000000, ⟨8950649850140, 8950649850140, 298227471/10000000, 149113737/5000000, 298227471/10000000, 311503471/10000000⟩⟩,
⟨26085234, 49470149, 85384399/5000000, 177168801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨49470149, 177926303, 88584399/5000000, 189968801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨177926303, 1542823474, 94984399/5000000, 211568801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1542823474, 91251019322, 105784399/5000000, 252368801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨91251019322, 675977731593973, 126184399/5000000, 170735907/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨191805937/5000000,[]⟩,⟨171531361/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2432 bins1 (restrictWindow PackedActualS8Row220.row (441/2) (221)) (221) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨49821741604355104, 730399309619373, 384472277/10000000, 9611807/250000, 342246123/10000000, 98379907/2500000⟩, ⟨29268780, 29268780, 85960159/5000000, 171920321/10000000, 85960159/5000000, 92598159/5000000⟩, 0, 1/20, 46405527265168455746901894502689093365145658887424592985764396647/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2476, 3148, 15628799/2000000, 20136307/2500000, ⟨887976644468484, 730399309619374, 21512479/625000, 344199667/10000000, 342246123/10000000, 5584141/156250⟩⟩,
⟨3148, 4002, 3221809/400000, 82945497/10000000, ⟨787554038425876, 730399309619374, 34299953/1000000, 342999533/10000000, 342246123/10000000, 17812069/500000⟩⟩,
⟨4002, 5087, 41472747/5000000, 85344437/10000000, ⟨698534782696062, 698534782696062, 341800059/10000000, 170900031/5000000, 341800059/10000000, 355076059/10000000⟩⟩,
⟨5087, 6467, 42672217/5000000, 43872339/5000000, ⟨619537322497943, 619537322497943, 340599939/10000000, 170299971/5000000, 340599939/10000000, 353875939/10000000⟩⟩,
⟨6467, 8221, 3509787/400000, 90144473/10000000, ⟨549485935574160, 549485935574160, 339400041/10000000, 84850011/2500000, 339400041/10000000, 352676041/10000000⟩⟩,
⟨8221, 10452, 9014447/1000000, 5784093/625000, ⟨487325575622903, 487325575622903, 169099767/5000000, 338199537/10000000, 169099767/5000000, 175737767/5000000⟩⟩,
⟨10452, 13287, 18509097/2000000, 18989083/2000000, ⟨432220575704532, 432220575704532, 33699957/1000000, 336999573/10000000, 33699957/1000000, 35027557/1000000⟩⟩,
⟨13287, 16891, 23736353/2500000, 24336341/2500000, ⟨383346254227105, 383346254227105, 83949899/2500000, 335799599/10000000, 83949899/2500000, 87268899/2500000⟩⟩,
⟨16891, 21473, 97345361/10000000, 49872759/5000000, ⟨339995009872576, 339995009872576, 334599519/10000000, 167299761/5000000, 334599519/10000000, 347875519/10000000⟩⟩,
⟨21473, 25199, 19949103/2000000, 101345597/10000000, ⟨313853699149210, 313853699149210, 333799479/10000000, 166899741/5000000, 333799479/10000000, 347075479/10000000⟩⟩,
⟨25199, 32034, 50672797/5000000, 103745533/10000000, ⟨278364160761506, 278364160761506, 41574939/1250000, 66519903/2000000, 41574939/1250000, 43234439/1250000⟩⟩,
⟨32034, 37592, 10374553/1000000, 105345467/10000000, ⟨256963352062746, 256963352062746, 41474943/1250000, 331799547/10000000, 41474943/1250000, 43134443/1250000⟩⟩,
⟨37592, 47789, 13168183/1250000, 107745509/10000000, ⟨227905566902042, 227905566902042, 330599523/10000000, 165299763/5000000, 330599523/10000000, 343875523/10000000⟩⟩,
⟨47789, 59868, 53872753/5000000, 859367/78125, ⟨203620514270883, 203620514270883, 32947279/1000000, 329472793/10000000, 32947279/1000000, 34274879/1000000⟩⟩,
⟨59868, 71293, 109998973/10000000, 873012/78125, ⟨186593048401564, 186593048401564, 32859951/1000000, 328599513/10000000, 32859951/1000000, 34187551/1000000⟩⟩,
⟨71293, 89997, 111745533/10000000, 57037659/5000000, ⟨166075239958228, 166075239958228, 327434619/10000000, 163717311/5000000, 327434619/10000000, 340710619/10000000⟩⟩,
⟨89997, 106357, 22815063/2000000, 3617049/312500, ⟨152769221536440, 152769221536440, 163299747/5000000, 326599497/10000000, 163299747/5000000, 169937747/5000000⟩⟩,
⟨106357, 124811, 23149113/2000000, 2933639/250000, ⟨141023819694115, 141023819694115, 162899749/5000000, 325799501/10000000, 162899749/5000000, 169537749/5000000⟩⟩,
⟨124811, 146467, 117345557/10000000, 29736389/2500000, ⟨130181422217779, 130181422217779, 649999/20000, 324999503/10000000, 649999/20000, 676551/20000⟩⟩,
⟨146467, 171881, 118945553/10000000, 60272789/5000000, ⟨120172464865220, 120172464865220, 324199489/10000000, 81049873/2500000, 324199489/10000000, 337475489/10000000⟩⟩,
⟨171881, 201704, 4821823/400000, 122145567/10000000, ⟨110933227755081, 110933227755081, 161699747/5000000, 323399497/10000000, 161699747/5000000, 168337747/5000000⟩⟩,
⟨201704, 236702, 30536391/2500000, 61872787/5000000, ⟨102404240578813, 102404240578813, 322599491/10000000, 161299747/5000000, 322599491/10000000, 335875491/10000000⟩⟩,
⟨236702, 277773, 123745571/10000000, 125345597/10000000, ⟨94530921249087, 94530921249087, 8044987/250000, 321799483/10000000, 8044987/250000, 8376887/250000⟩⟩,
⟨277773, 325969, 62672797/5000000, 126945577/10000000, ⟨87263123662324, 87263123662324, 320999489/10000000, 80249873/2500000, 320999489/10000000, 334275489/10000000⟩⟩,
⟨325969, 382529, 63472787/5000000, 128545599/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨382529, 486289, 32136399/2500000, 26189117/2000000, ⟨71444973925634, 71444973925634, 63799897/2000000, 4984367/156250, 63799897/2000000, 66455097/2000000⟩⟩,
⟨486289, 618195, 65472791/5000000, 66672797/5000000, ⟨63365980725541, 63365980725541, 317799481/10000000, 79449871/2500000, 317799481/10000000, 331075481/10000000⟩⟩,
⟨618195, 785880, 133345591/10000000, 27149119/2000000, ⟨56200578595523, 56200578595523, 7914987/250000, 316599483/10000000, 7914987/250000, 8246887/250000⟩⟩,
⟨785880, 999049, 16968199/1250000, 138145593/10000000, ⟨49845448752946, 49845448752946, 157699741/5000000, 63079897/2000000, 157699741/5000000, 164337741/5000000⟩⟩,
⟨999049, 1270041, 13814559/1000000, 140545599/10000000, ⟨44208933120063, 44208933120063, 157099739/5000000, 314199481/10000000, 157099739/5000000, 163737739/5000000⟩⟩,
⟨1270041, 1614538, 35136399/2500000, 35736399/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1614538, 2052481, 142945593/10000000, 90841/6250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2052481, 2609215, 145345597/10000000, 147745601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2609215, 3593222, 73872799/5000000, 94341/6250, ⟨26283117703187, 26283117703187, 154499739/5000000, 308999481/10000000, 154499739/5000000, 161137739/5000000⟩⟩,
⟨3593222, 4948326, 150945597/10000000, 96341/6250, ⟨22396995006706, 22396995006706, 153699739/5000000, 307399481/10000000, 153699739/5000000, 160337739/5000000⟩⟩,
⟨4948326, 6814477, 154145597/10000000, 98341/6250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6814477, 9384406, 157345597/10000000, 160545601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9384406, 12923526, 80272799/5000000, 163745601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨12923526, 17797347, 81872799/5000000, 166945601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨17797347, 26550522, 83472799/5000000, 170945601/10000000, ⟨9669018094596, 9669018094596, 298999477/10000000, 7474987/250000, 298999477/10000000, 312275477/10000000⟩⟩,
⟨26550522, 29268780, 85472799/5000000, 171920321/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨29268780, 50352558, 85960159/5000000, 177345601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨50352558, 181100013, 88672799/5000000, 190145601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨181100013, 1570343151, 95072799/5000000, 211745601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1570343151, 100614276694, 105872799/5000000, 253345601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨100614276694, 730399309619373, 126672799/5000000, 171123063/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨9611807/250000,[]⟩,⟨171920321/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2476 bins2 (restrictWindow PackedActualS8Row220.row (221) (443/2)) (443/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨54298255109417000, 789202257054371, 385332683/10000000, 192666343/5000000, 85755109/2500000, 78875169/2000000⟩, ⟨30429649, 30429649, 86154639/5000000, 172309281/10000000, 86154639/5000000, 92792639/5000000⟩, 0, 1/20, 3906931296653362162437740761474855540099074156762514304289816717991/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2520, 2957, 3916007/500000, 79919307/10000000, ⟨998527916811309, 789202257054372, 345373031/10000000, 172686517/5000000, 85755109/2500000, 89634743/2500000⟩⟩,
⟨2957, 3760, 9989913/1250000, 5145109/625000, ⟨885506903142142, 789202257054372, 86042953/2500000, 68834363/2000000, 85755109/2500000, 357395497/10000000⟩⟩,
⟨3760, 4780, 82321741/10000000, 2118049/250000, ⟨785365691535292, 785365691535292, 42871463/1250000, 342971707/10000000, 42871463/1250000, 44530963/1250000⟩⟩,
⟨4780, 6002, 84721957/10000000, 43499241/5000000, ⟨700870657179386, 700870657179386, 341833443/10000000, 170916723/5000000, 341833443/10000000, 355109443/10000000⟩⟩,
⟨6002, 7131, 86998479/10000000, 88722069/10000000, ⟨642999529895758, 642999529895758, 6819433/200000, 340971653/10000000, 6819433/200000, 7084953/200000⟩⟩,
⟨7131, 9065, 44361033/5000000, 91121763/10000000, ⟨570298158723117, 570298158723117, 339771803/10000000, 169885903/5000000, 339771803/10000000, 353047803/10000000⟩⟩,
⟨9065, 11524, 569511/62500, 5845117/625000, ⟨505806316875814, 505806316875814, 84642937/2500000, 338571751/10000000, 84642937/2500000, 87961937/2500000⟩⟩,
⟨11524, 14650, 93521869/10000000, 47960979/5000000, ⟨448608048778036, 448608048778036, 67474341/2000000, 84342927/2500000, 67474341/2000000, 70129541/2000000⟩⟩,
⟨14650, 18624, 19184391/2000000, 19664413/2000000, ⟨397877510707739, 397877510707739, 84042913/2500000, 67234331/2000000, 84042913/2500000, 87361913/2500000⟩⟩,
⟨18624, 23676, 49161031/5000000, 100722173/10000000, ⟨352883789047716, 352883789047716, 167485799/5000000, 334971601/10000000, 167485799/5000000, 174123799/5000000⟩⟩,
⟨23676, 30098, 10072217/1000000, 51561071/5000000, ⟨312980337621832, 312980337621832, 333771613/10000000, 10430363/312500, 333771613/10000000, 347047613/10000000⟩⟩,
⟨30098, 38263, 103122139/10000000, 26380597/2500000, ⟨277585236822711, 277585236822711, 33257149/1000000, 332571493/10000000, 33257149/1000000, 34584749/1000000⟩⟩,
⟨38263, 48641, 21104477/2000000, 53961111/5000000, ⟨246198059845959, 246198059845959, 331371573/10000000, 41421447/1250000, 331371573/10000000, 344647573/10000000⟩⟩,
⟨48641, 59868, 107922219/10000000, 859367/78125, ⟨221915940177100, 221915940177100, 82583299/2500000, 330333199/10000000, 82583299/2500000, 85902299/2500000⟩⟩,
⟨59868, 72565, 109998973/10000000, 111922381/10000000, ⟨201568318931009, 201568318931009, 329371493/10000000, 41171437/1250000, 329371493/10000000, 342647493/10000000⟩⟩,
⟨72565, 89997, 55961189/5000000, 57037659/5000000, ⟨180997200343178, 180997200343178, 13131801/400000, 82073757/2500000, 13131801/400000, 13662841/400000⟩⟩,
⟨89997, 108254, 22815063/2000000, 115922357/10000000, ⟨165030379114551, 165030379114551, 65474301/2000000, 81842877/2500000, 65474301/2000000, 68129501/2000000⟩⟩,
⟨108254, 127037, 57961177/5000000, 58761169/5000000, ⟨152342388009119, 152342388009119, 65314303/2000000, 163285759/5000000, 65314303/2000000, 67969503/2000000⟩⟩,
⟨127037, 149080, 23504467/2000000, 23824477/2000000, ⟨140629418701746, 140629418701746, 81442873/2500000, 65154299/2000000, 81442873/2500000, 84761873/2500000⟩⟩,
⟨149080, 174947, 59561191/5000000, 24144477/2000000, ⟨129817315426651, 129817315426651, 81242873/2500000, 64994299/2000000, 81242873/2500000, 84561873/2500000⟩⟩,
⟨174947, 205302, 60361191/5000000, 978579/80000, ⟨119836546137705, 119836546137705, 324171497/10000000, 648343/20000, 324171497/10000000, 337447497/10000000⟩⟩,
⟨205302, 240924, 30580593/2500000, 12392237/1000000, ⟨110623104212589, 110623104212589, 323371499/10000000, 161685751/5000000, 323371499/10000000, 336647499/10000000⟩⟩,
⟨240924, 282727, 123922367/10000000, 31380593/2500000, ⟨102117983701787, 102117983701787, 161285749/5000000, 322571501/10000000, 161285749/5000000, 167923749/5000000⟩⟩,
⟨282727, 331784, 125522369/10000000, 31780599/2500000, ⟨94266667506460, 94266667506460, 160885743/5000000, 321771489/10000000, 160885743/5000000, 167523743/5000000⟩⟩,
⟨331784, 389352, 127122393/10000000, 16090299/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨389352, 494963, 128722389/10000000, 8195149/625000, ⟨77179063765203, 77179063765203, 79942873/2500000, 63954299/2000000, 79942873/2500000, 83261873/2500000⟩⟩,
⟨494963, 629222, 131122381/10000000, 33380599/2500000, ⟨68451650493914, 68451650493914, 159285743/5000000, 318571489/10000000, 159285743/5000000, 165923743/5000000⟩⟩,
⟨629222, 799898, 133522393/10000000, 33980599/2500000, ⟨60711165202289, 60711165202289, 158685743/5000000, 317371489/10000000, 158685743/5000000, 165323743/5000000⟩⟩,
⟨799898, 1016870, 135922393/10000000, 172903/12500, ⟨53845963963398, 53845963963398, 79042871/2500000, 316171487/10000000, 79042871/2500000, 82361871/2500000⟩⟩,
⟨1016870, 1292695, 138322397/10000000, 140722399/10000000, ⟨47757088154920, 47757088154920, 62994297/2000000, 9842859/312500, 62994297/2000000, 65649497/2000000⟩⟩,
⟨1292695, 1643337, 35180599/2500000, 35780599/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1643337, 2089091, 143122393/10000000, 72761199/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2089091, 2655756, 29104479/2000000, 147922401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2655756, 3657315, 73961199/5000000, 188903/12500, ⟨28392569009685, 28392569009685, 77442871/2500000, 309771487/10000000, 77442871/2500000, 80761871/2500000⟩⟩,
⟨3657315, 5036590, 151122397/10000000, 192903/12500, ⟨24194551405067, 24194551405067, 77042871/2500000, 308171487/10000000, 77042871/2500000, 80361871/2500000⟩⟩,
⟨5036590, 6936029, 154322397/10000000, 157522401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6936029, 9551798, 78761199/5000000, 160722401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9551798, 13154046, 80361199/5000000, 163922401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨13154046, 18114802, 81961199/5000000, 167122401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨18114802, 27024110, 83561199/5000000, 171122401/10000000, ⟨10445041590960, 10445041590960, 299771483/10000000, 149885743/5000000, 299771483/10000000, 313047483/10000000⟩⟩,
⟨27024110, 30429649, 85561199/5000000, 172309281/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨30429649, 51250708, 86154639/5000000, 177522401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨51250708, 184330334, 88761199/5000000, 190322401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨184330334, 1598353701, 95161199/5000000, 211922401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1598353701, 102408955317, 105961199/5000000, 253522401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨102408955317, 789202257054371, 126761199/5000000, 343020439/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨192666343/5000000,[]⟩,⟨172309281/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2520 bins3 (restrictWindow PackedActualS8Row220.row (443/2) (222)) (222) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1)) (.split (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job8 entry :=
  priceJob pe _ _ _ 222 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 31).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row220.row 220 222) 222 entry=true
    exact (windowNode PackedActualS8Row220.row (220) (221) (222) entry (.split (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1)) (.split (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3)) (by decide +kernel) (windowNode PackedActualS8Row220.row (220) (441/2) (221) entry (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row220.row (221) (443/2) (222) entry (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon220J8K66End71MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon220J8K6End11MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨893/3200, 899/3200, 1963770521107/1000000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨122593035740104720, 73239059916803, 78695293/2000000, 98369117/2500000, 159623749/5000000, 24726487/625000⟩, ⟨279356695, 2390, 97239999/5000000, 194480001/10000000, 15558097/2000000, 130074707/10000000⟩, 0, 1/20, 383218023685327191281800114898615146967537083964231165728662731613/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2390, 3566, 15558097/2000000, 81791999/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3566, 5319, 20447999/2500000, 85790407/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5319, 7936, 21447601/2500000, 2805989/312500, ⟨1376147450654876, 73239059916804, 348580641/10000000, 87145161/2500000, 159623749/5000000, 359244843/10000000⟩⟩,
⟨7936, 10929, 17958329/2000000, 11623969/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨10929, 15051, 92991749/10000000, 96191999/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨15051, 20727, 24047999/2500000, 49695963/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨20727, 28543, 99391923/10000000, 12823959/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨28543, 39308, 102591669/10000000, 21158367/2000000, ⟨618337129927804, 73239059916804, 85145137/2500000, 340580551/10000000, 159623749/5000000, 176099793/5000000⟩⟩,
⟨39308, 54133, 13223979/1250000, 54495997/5000000, ⟨526907950312802, 73239059916804, 84745117/2500000, 338980471/10000000, 159623749/5000000, 350769037/10000000⟩⟩,
⟨54133, 68816, 108991991/10000000, 111391917/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨68816, 89997, 55695957/5000000, 57037659/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨89997, 120475, 22815063/2000000, 116991977/10000000, ⟨353197265061708, 73239059916804, 334980477/10000000, 523407/15625, 159623749/5000000, 347161181/10000000⟩⟩,
⟨120475, 153154, 58495987/5000000, 59695997/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨153154, 194697, 119391991/10000000, 121791999/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨194697, 247508, 30447999/2500000, 124191983/10000000, ⟨246417291142934, 73239059916804, 165690237/5000000, 331380477/10000000, 159623749/5000000, 8596877/250000⟩⟩,
⟨247508, 314644, 6209599/500000, 126591973/10000000, ⟨218552647716078, 73239059916804, 330180479/10000000, 165090241/5000000, 159623749/5000000, 68554287/2000000⟩⟩,
⟨314644, 399992, 12659197/1000000, 8062/625, ⟨193838547501721, 73239059916804, 65796093/2000000, 82245117/2500000, 159623749/5000000, 341663607/10000000⟩⟩,
⟨399992, 508489, 128991997/10000000, 13139199/1000000, ⟨171919452059842, 73239059916804, 32778047/1000000, 327780473/10000000, 159623749/5000000, 68110323/2000000⟩⟩,
⟨508489, 646416, 131391987/10000000, 133791987/10000000, ⟨152478900174240, 73239059916804, 40822559/1250000, 13063219/400000, 159623749/5000000, 339435427/10000000⟩⟩,
⟨646416, 821756, 8361999/625000, 136191989/10000000, ⟨135236635514860, 73239059916804, 325380471/10000000, 162690237/5000000, 159623749/5000000, 169157513/5000000⟩⟩,
⟨821756, 1044657, 68095993/5000000, 138591993/10000000, ⟨119944113830470, 73239059916804, 324180469/10000000, 40522559/1250000, 159623749/5000000, 105372/3125⟩⟩,
⟨1044657, 1225917, 13859199/1000000, 70095999/5000000, ⟨110722342593865, 73239059916804, 161690233/5000000, 323380469/10000000, 159623749/5000000, 336438293/10000000⟩⟩,
⟨1225917, 1558446, 28038399/2000000, 142591999/10000000, ⟨98201906702704, 73239059916804, 161090233/5000000, 322180469/10000000, 159623749/5000000, 67061319/2000000⟩⟩,
⟨1558446, 1981173, 35647999/2500000, 72495999/5000000, ⟨87097281349423, 73239059916804, 160490233/5000000, 320980469/10000000, 159623749/5000000, 334170633/10000000⟩⟩,
⟨1981173, 2518565, 28998399/2000000, 9212/625, ⟨77248351034371, 73239059916804, 63956093/2000000, 79945117/2500000, 159623749/5000000, 33303039/1000000⟩⟩,
⟨2518565, 3201724, 147391997/10000000, 149792001/10000000, ⟨68513137129497, 68513137129497, 63716093/2000000, 79645117/2500000, 63716093/2000000, 66371293/2000000⟩⟩,
⟨3201724, 4070189, 74895999/5000000, 152192001/10000000, ⟨60765700865997, 60765700865997, 63476093/2000000, 79345117/2500000, 63476093/2000000, 66131293/2000000⟩⟩,
⟨4070189, 5174224, 76095999/5000000, 154592001/10000000, ⟨53894343553013, 53894343553013, 63236093/2000000, 79045117/2500000, 63236093/2000000, 65891293/2000000⟩⟩,
⟨5174224, 6577728, 77295999/5000000, 156992001/10000000, ⟨47799994224918, 47799994224918, 62996093/2000000, 78745117/2500000, 62996093/2000000, 65651293/2000000⟩⟩,
⟨6577728, 8361931, 78495999/5000000, 159392001/10000000, ⟨42394792085240, 42394792085240, 62756093/2000000, 78445117/2500000, 62756093/2000000, 65411293/2000000⟩⟩,
⟨8361931, 10630098, 79695999/5000000, 161792001/10000000, ⟨37600806942693, 37600806942693, 62516093/2000000, 78145117/2500000, 62516093/2000000, 65171293/2000000⟩⟩,
⟨10630098, 12474535, 80895999/5000000, 163392001/10000000, ⟨34709920308985, 34709920308985, 62356093/2000000, 77945117/2500000, 62356093/2000000, 65011293/2000000⟩⟩,
⟨12474535, 14639003, 81695999/5000000, 164992001/10000000, ⟨32041294198562, 32041294198562, 62196093/2000000, 77745117/2500000, 62196093/2000000, 64851293/2000000⟩⟩,
⟨14639003, 17179029, 82495999/5000000, 166592001/10000000, ⟨29577842572660, 29577842572660, 62036093/2000000, 77545117/2500000, 62036093/2000000, 64691293/2000000⟩⟩,
⟨17179029, 20159778, 83295999/5000000, 168192001/10000000, ⟨27303789485204, 27303789485204, 61876093/2000000, 77345117/2500000, 61876093/2000000, 64531293/2000000⟩⟩,
⟨20159778, 23657718, 84095999/5000000, 169792001/10000000, ⟨25204574732898, 25204574732898, 61716093/2000000, 77145117/2500000, 61716093/2000000, 64371293/2000000⟩⟩,
⟨23657718, 30074855, 84895999/5000000, 172192001/10000000, ⟨22354452022806, 22354452022806, 61476093/2000000, 76845117/2500000, 61476093/2000000, 64131293/2000000⟩⟩,
⟨30074855, 38232633, 86095999/5000000, 174592001/10000000, ⟨19826620574871, 19826620574871, 61236093/2000000, 76545117/2500000, 61236093/2000000, 63891293/2000000⟩⟩,
⟨38232633, 48603203, 87295999/5000000, 176992001/10000000, ⟨17584634837028, 17584634837028, 60996093/2000000, 76245117/2500000, 60996093/2000000, 63651293/2000000⟩⟩,
⟨48603203, 72507459, 88495999/5000000, 180992001/10000000, ⟨14397081284982, 14397081284982, 60596093/2000000, 75745117/2500000, 60596093/2000000, 63251293/2000000⟩⟩,
⟨72507459, 137509009, 90495999/5000000, 187392001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨137509009, 359131796, 93695999/5000000, 196992001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨359131796, 2087431082, 98495999/5000000, 214592001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2087431082, 60095451894, 107295999/5000000, 248192001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨60095451894, 73239059916803, 124095999/5000000, 319247501/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨98369117/2500000,[]⟩,⟨194480001/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2390 bins0 (restrictWindow PackedActualS8Row220.row (220) (441/2)) (441/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨133934160835752016, 78750539940641, 197180623/5000000, 394361249/10000000, 319973061/10000000, 396492691/10000000⟩, ⟨291981207, 2432, 97460999/5000000, 194922001/10000000, 77964691/10000000, 6518839/500000⟩, 0, 1/20, 642132719308774349527005529663894706950889710330970579743660793211/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2432, 3629, 77964691/10000000, 40983563/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3629, 5414, 81967123/10000000, 21491859/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5414, 8077, 85967433/10000000, 89967759/10000000, ⟨1490274668788590, 78750539940642, 349377367/10000000, 34937737/1000000, 319973061/10000000, 14401521/400000⟩⟩,
⟨8077, 12050, 22491939/2500000, 93968201/10000000, ⟨1220106771695820, 78750539940642, 173688573/5000000, 347377149/10000000, 319973061/10000000, 71658603/2000000⟩⟩,
⟨12050, 16595, 46984099/5000000, 97168569/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨16595, 22853, 48584283/5000000, 50184189/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨22853, 31472, 802947/80000, 103568537/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨31472, 43342, 51784267/5000000, 13346097/1250000, ⟨643334566941458, 78750539940642, 340976859/10000000, 170488431/5000000, 319973061/10000000, 352634959/10000000⟩⟩,
⟨43342, 59874, 106768773/10000000, 54999989/5000000, ⟨547358950906322, 78750539940642, 169680629/5000000, 339361261/10000000, 319973061/10000000, 35118863/1000000⟩⟩,
⟨59874, 82197, 4399999/400000, 56584371/5000000, ⟨467157555692781, 78750539940642, 540443/16000, 168888439/5000000, 319973061/10000000, 69952621/2000000⟩⟩,
⟨82197, 104493, 113168739/10000000, 23113751/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨104493, 132837, 7223047/625000, 58984391/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨132837, 168869, 117968779/10000000, 120368787/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨168869, 214674, 7523049/625000, 3069219/250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨214674, 272905, 122768757/10000000, 15646099/1250000, ⟨256380868649634, 78750539940642, 331776851/10000000, 165888427/5000000, 319973061/10000000, 344299993/10000000⟩⟩,
⟨272905, 346930, 125168789/10000000, 25513757/2000000, ⟨227389513710825, 78750539940642, 165288427/5000000, 330576857/10000000, 319973061/10000000, 171597497/5000000⟩⟩,
⟨346930, 441035, 63784391/5000000, 129968797/10000000, ⟨201676285105048, 78750539940642, 20586053/625000, 329376851/10000000, 319973061/10000000, 171042913/5000000⟩⟩,
⟨441035, 560665, 64984397/5000000, 13236879/1000000, ⟨178870877724416, 78750539940642, 82044213/2500000, 65635371/2000000, 319973061/10000000, 340972491/10000000⟩⟩,
⟨560665, 712745, 132368787/10000000, 134768791/10000000, ⟨158644226399642, 78750539940642, 326976851/10000000, 163488427/5000000, 319973061/10000000, 169927481/5000000⟩⟩,
⟨712745, 906077, 33692197/2500000, 137168797/10000000, ⟨140704765847510, 78750539940642, 20361053/625000, 325776851/10000000, 319973061/10000000, 338733227/10000000⟩⟩,
⟨906077, 1151850, 68584397/5000000, 139568801/10000000, ⟨124793911592315, 78750539940642, 162288423/5000000, 324576849/10000000, 319973061/10000000, 337607273/10000000⟩⟩,
⟨1151850, 1464288, 69784399/5000000, 70984399/5000000, ⟨110682283184611, 78750539940642, 323376847/10000000, 6467537/200000, 319973061/10000000, 10514909/312500⟩⟩,
⟨1464288, 1861475, 28393759/2000000, 144368799/10000000, ⟨98166375664735, 78750539940642, 322176847/10000000, 6443537/200000, 319973061/10000000, 83835663/2500000⟩⟩,
⟨1861475, 2366399, 36092199/2500000, 146768801/10000000, ⟨87065755799873, 78750539940642, 160488423/5000000, 320976849/10000000, 319973061/10000000, 334203951/10000000⟩⟩,
⟨2366399, 3008282, 73384399/5000000, 149168799/10000000, ⟨77220407373316, 77220407373316, 319776847/10000000, 6395537/200000, 319776847/10000000, 333052847/10000000⟩⟩,
⟨3008282, 3824277, 37292199/2500000, 151568801/10000000, ⟨68488347907341, 68488347907341, 159288423/5000000, 318576849/10000000, 159288423/5000000, 165926423/5000000⟩⟩,
⟨3824277, 4861608, 75784399/5000000, 192461/12500, ⟨60743720976382, 60743720976382, 317376847/10000000, 6347537/200000, 317376847/10000000, 330652847/10000000⟩⟩,
⟨4861608, 6180316, 153968797/10000000, 156368801/10000000, ⟨53874843348452, 53874843348452, 158088423/5000000, 316176849/10000000, 158088423/5000000, 164726423/5000000⟩⟩,
⟨6180316, 7856721, 78184399/5000000, 158768801/10000000, ⟨47782701000787, 47782701000787, 157488423/5000000, 314976849/10000000, 157488423/5000000, 164126423/5000000⟩⟩,
⟨7856721, 9987850, 79384399/5000000, 161168801/10000000, ⟨42379453817574, 42379453817574, 156888423/5000000, 313776849/10000000, 156888423/5000000, 163526423/5000000⟩⟩,
⟨9987850, 12697046, 80584399/5000000, 163568801/10000000, ⟨37587203430226, 37587203430226, 156288423/5000000, 312576849/10000000, 156288423/5000000, 162926423/5000000⟩⟩,
⟨12697046, 16141110, 81784399/5000000, 165968801/10000000, ⟨33336857785745, 33336857785745, 155688423/5000000, 311376849/10000000, 155688423/5000000, 162326423/5000000⟩⟩,
⟨16141110, 20519372, 82984399/5000000, 168368801/10000000, ⟨29567140734661, 29567140734661, 155088423/5000000, 310176849/10000000, 155088423/5000000, 161726423/5000000⟩⟩,
⟨20519372, 24079706, 84184399/5000000, 169968801/10000000, ⟨27293910989246, 27293910989246, 154688423/5000000, 309376849/10000000, 154688423/5000000, 161326423/5000000⟩⟩,
⟨24079706, 30611306, 84984399/5000000, 172368801/10000000, ⟨24207527372251, 24207527372251, 154088423/5000000, 308176849/10000000, 154088423/5000000, 160726423/5000000⟩⟩,
⟨30611306, 38914597, 86184399/5000000, 174768801/10000000, ⟨21470150677868, 21470150677868, 153488423/5000000, 306976849/10000000, 153488423/5000000, 160126423/5000000⟩⟩,
⟨38914597, 49470149, 87384399/5000000, 177168801/10000000, ⟨19042315294606, 19042315294606, 152888423/5000000, 305776849/10000000, 152888423/5000000, 159526423/5000000⟩⟩,
⟨49470149, 73800790, 88584399/5000000, 181168801/10000000, ⟨15590529149338, 15590529149338, 151888423/5000000, 303776849/10000000, 151888423/5000000, 158526423/5000000⟩⟩,
⟨73800790, 139961787, 90584399/5000000, 187568801/10000000, ⟨11321047733815, 11321047733815, 150288423/5000000, 300576849/10000000, 150288423/5000000, 156926423/5000000⟩⟩,
⟨139961787, 395982271, 93784399/5000000, 197968801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨395982271, 2301622164, 98984399/5000000, 215568801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2301622164, 66261839812, 107784399/5000000, 249168801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨66261839812, 78750539940641, 124584399/5000000, 39996633/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨394361249/10000000,[]⟩,⟨194922001/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2432 bins1 (restrictWindow PackedActualS8Row220.row (441/2) (221)) (221) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨146324457425184640, 84676776954638, 395246027/10000000, 39524603/1000000, 320698623/10000000, 397361587/10000000⟩, ⟨305176238, 2476, 97681999/5000000, 195364001/10000000, 15628799/2000000, 32672077/2500000⟩, 0, 1/20, 134497336934192167639854914203198288861457556816735337602856708993/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2476, 3694, 15628799/2000000, 82144653/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3694, 5511, 1642893/200000, 17229003/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5511, 8221, 21536253/2500000, 90144473/10000000, ⟨1613818160436018, 84676776954639, 350173791/10000000, 175086897/5000000, 320698623/10000000, 11275967/312500⟩⟩,
⟨8221, 12265, 9014447/1000000, 94145051/10000000, ⟨1321244359080448, 84676776954639, 174086751/5000000, 69634701/2000000, 320698623/10000000, 359085717/10000000⟩⟩,
⟨12265, 16891, 11768131/1250000, 24336341/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨16891, 23261, 97345361/10000000, 12568167/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨23261, 32034, 100545333/10000000, 103745533/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨32034, 44115, 10374553/1000000, 106945553/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨44115, 59868, 2138911/200000, 859367/78125, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨59868, 77231, 109998973/10000000, 28136391/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨77231, 106357, 112545561/10000000, 3617049/312500, ⟨448677078174107, 84676776954639, 84343311/2500000, 337373247/10000000, 320698623/10000000, 349470979/10000000⟩⟩,
⟨106357, 135206, 23149113/2000000, 2362911/200000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨135206, 171881, 118145547/10000000, 60272789/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨171881, 218504, 4821823/400000, 122945597/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨218504, 277773, 61472797/5000000, 125345597/10000000, ⟨277633525369703, 84676776954639, 33257323/1000000, 332573233/10000000, 320698623/10000000, 345092331/10000000⟩⟩,
⟨277773, 353118, 62672797/5000000, 127745577/10000000, ⟨246239088227017, 84676776954639, 331373239/10000000, 165686621/5000000, 320698623/10000000, 343987373/10000000⟩⟩,
⟨353118, 448902, 63872787/5000000, 81341/6250, ⟨218394226065669, 84676776954639, 82543307/2500000, 330173231/10000000, 320698623/10000000, 68575649/2000000⟩⟩,
⟨448902, 570666, 130145597/10000000, 26509119/2000000, ⟨193698350909603, 84676776954639, 32897323/1000000, 328973233/10000000, 320698623/10000000, 341764963/10000000⟩⟩,
⟨570666, 725459, 16568199/1250000, 84341/6250, ⟨171794986624572, 84676776954639, 81943307/2500000, 327773231/10000000, 320698623/10000000, 340647497/10000000⟩⟩,
⟨725459, 922239, 134945597/10000000, 68672799/5000000, ⟨152368495908503, 84676776954639, 326573229/10000000, 20410827/625000, 320698623/10000000, 339525839/10000000⟩⟩,
⟨922239, 1172395, 27469119/2000000, 69872797/5000000, ⟨135138764351681, 84676776954639, 325373231/10000000, 162686617/5000000, 320698623/10000000, 84599993/2500000⟩⟩,
⟨1172395, 1490407, 139745591/10000000, 142145599/10000000, ⟨119857297621185, 84676776954639, 81043307/2500000, 324173231/10000000, 320698623/10000000, 84317469/2500000⟩⟩,
⟨1490407, 1894679, 35536399/2500000, 144545601/10000000, ⟨106303876437062, 84676776954639, 322973227/10000000, 32297323/1000000, 320698623/10000000, 336135543/10000000⟩⟩,
⟨1894679, 2408609, 72272799/5000000, 146945601/10000000, ⟨94283081862447, 84676776954639, 321773227/10000000, 32177323/1000000, 320698623/10000000, 83749239/2500000⟩⟩,
⟨2408609, 3061942, 73472799/5000000, 149345601/10000000, ⟨83621594116448, 83621594116448, 80143307/2500000, 320573231/10000000, 80143307/2500000, 83462307/2500000⟩⟩,
⟨3061942, 3892491, 74672799/5000000, 94841/6250, ⟨74165702352601, 74165702352601, 79843307/2500000, 319373231/10000000, 79843307/2500000, 83162307/2500000⟩⟩,
⟨3892491, 4948326, 151745597/10000000, 96341/6250, ⟨65779076298375, 65779076298375, 79543307/2500000, 318173231/10000000, 79543307/2500000, 82862307/2500000⟩⟩,
⟨4948326, 6290555, 154145597/10000000, 97841/6250, ⟨58340808111558, 58340808111558, 79243307/2500000, 316973231/10000000, 79243307/2500000, 82562307/2500000⟩⟩,
⟨6290555, 7996863, 156545597/10000000, 99341/6250, ⟨51743654034279, 51743654034279, 78943307/2500000, 315773231/10000000, 78943307/2500000, 82262307/2500000⟩⟩,
⟨7996863, 10166006, 158945597/10000000, 161345601/10000000, ⟨45892502639842, 45892502639842, 314573227/10000000, 31457323/1000000, 314573227/10000000, 327849227/10000000⟩⟩,
⟨10166006, 12923526, 80672799/5000000, 163745601/10000000, ⟨40702999254475, 40702999254475, 313373227/10000000, 31337323/1000000, 313373227/10000000, 326649227/10000000⟩⟩,
⟨12923526, 16429022, 81872799/5000000, 166145601/10000000, ⟨36100321266532, 36100321266532, 312173227/10000000, 31217323/1000000, 312173227/10000000, 325449227/10000000⟩⟩,
⟨16429022, 20885381, 83072799/5000000, 168545601/10000000, ⟨32018112134670, 32018112134670, 310973227/10000000, 31097323/1000000, 310973227/10000000, 324249227/10000000⟩⟩,
⟨20885381, 26550522, 84272799/5000000, 170945601/10000000, ⟨28397518452114, 28397518452114, 309773227/10000000, 30977323/1000000, 309773227/10000000, 323049227/10000000⟩⟩,
⟨26550522, 33752329, 85472799/5000000, 173345601/10000000, ⟨25186339293025, 25186339293025, 308573227/10000000, 30857323/1000000, 308573227/10000000, 321849227/10000000⟩⟩,
⟨33752329, 42907620, 86672799/5000000, 175745601/10000000, ⟨22338278931223, 22338278931223, 307373227/10000000, 30737323/1000000, 307373227/10000000, 320649227/10000000⟩⟩,
⟨42907620, 54546275, 87872799/5000000, 178145601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨54546275, 81373481, 89072799/5000000, 182145601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨81373481, 142458316, 91072799/5000000, 187745601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨142458316, 403045493, 93872799/5000000, 198145601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨403045493, 2342676696, 99072799/5000000, 215745601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2342676696, 67443766586, 107872799/5000000, 249345601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨67443766586, 84676776954638, 124672799/5000000, 160349313/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨39524603/1000000,[]⟩,⟨195364001/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2476 bins2 (restrictWindow PackedActualS8Row220.row (221) (443/2)) (443/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨159860984734367808, 91048982785770, 49516351/1250000, 396130811/10000000, 160712093/5000000, 199115241/5000000⟩, ⟨318967571, 2520, 97902999/5000000, 195806001/10000000, 3916007/500000, 4093559/312500⟩, 0, 1/20, 450736319105175536612375488101664693064574919314785336294785260449/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2520, 3760, 3916007/500000, 5145109/625000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3760, 5609, 82321741/10000000, 86321279/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5609, 8368, 21580319/2500000, 90321703/10000000, ⟨1747558199500100, 91048982785771, 350969957/10000000, 8774249/250000, 160712093/5000000, 361623639/10000000⟩⟩,
⟨8368, 12484, 903217/100000, 94322033/10000000, ⟨1430756092369889, 91048982785771, 348969793/10000000, 87242449/2500000, 160712093/5000000, 89969591/2500000⟩⟩,
⟨12484, 18624, 9432203/1000000, 19664413/2000000, ⟨1171402111121754, 91048982785771, 346969777/10000000, 17348489/500000, 160712093/5000000, 559566/15625⟩⟩,
⟨18624, 25648, 49161031/5000000, 10152221/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨25648, 35321, 101522207/10000000, 104722331/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨35321, 48641, 13090291/1250000, 53961111/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨48641, 66986, 107922219/10000000, 111122391/10000000, ⟨617661399762648, 91048982785771, 170284807/5000000, 340569617/10000000, 160712093/5000000, 14097123/400000⟩⟩,
⟨66986, 89997, 27780597/2500000, 57037659/5000000, ⟨532878830502350, 91048982785771, 6781863/200000, 339093153/10000000, 160712093/5000000, 175549111/5000000⟩⟩,
⟨89997, 117270, 22815063/2000000, 14590293/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨117270, 149080, 116722341/10000000, 23824477/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨149080, 189518, 59561191/5000000, 60761197/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨189518, 240924, 121522391/10000000, 12392237/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨240924, 306275, 123922367/10000000, 31580597/2500000, ⟨288859536202855, 91048982785771, 66593923/2000000, 166484809/5000000, 160712093/5000000, 86379207/2500000⟩⟩,
⟨306275, 389352, 25264477/2000000, 16090299/1250000, ⟨256195371224891, 91048982785771, 331769613/10000000, 20735601/625000, 160712093/5000000, 68882103/2000000⟩⟩,
⟨389352, 494963, 128722389/10000000, 8195149/625000, ⟨227225002157431, 91048982785771, 330569617/10000000, 16528481/500000, 160712093/5000000, 171650031/5000000⟩⟩,
⟨494963, 629222, 131122381/10000000, 33380599/2500000, ⟨201530384956186, 91048982785771, 329369611/10000000, 164684807/5000000, 160712093/5000000, 342185437/10000000⟩⟩,
⟨629222, 799898, 133522393/10000000, 33980599/2500000, ⟨178741409536119, 91048982785771, 328169611/10000000, 164084807/5000000, 160712093/5000000, 341066643/10000000⟩⟩,
⟨799898, 1016870, 135922393/10000000, 172903/12500, ⟨158529381944493, 91048982785771, 326969609/10000000, 81742403/2500000, 160712093/5000000, 339943657/10000000⟩⟩,
⟨1016870, 1292695, 138322397/10000000, 140722399/10000000, ⟨140602955382402, 91048982785771, 32576961/1000000, 325769613/10000000, 160712093/5000000, 338816469/10000000⟩⟩,
⟨1292695, 1643337, 35180599/2500000, 35780599/2500000, ⟨124703650541423, 91048982785771, 324569611/10000000, 162284807/5000000, 160712093/5000000, 168842531/5000000⟩⟩,
⟨1643337, 2089091, 143122393/10000000, 72761199/5000000, ⟨110602209976107, 91048982785771, 32336961/1000000, 323369613/10000000, 160712093/5000000, 168274709/5000000⟩⟩,
⟨2089091, 2655756, 29104479/2000000, 147922401/10000000, ⟨98095344836280, 91048982785771, 322169609/10000000, 80542403/2500000, 160712093/5000000, 13416381/400000⟩⟩,
⟨2655756, 3376127, 73961199/5000000, 150322399/10000000, ⟨87002773277881, 87002773277881, 32096961/1000000, 320969613/10000000, 32096961/1000000, 33424561/1000000⟩⟩,
⟨3376127, 4291899, 37580599/2500000, 190903/12500, ⟨77164533896750, 77164533896750, 319769609/10000000, 79942403/2500000, 319769609/10000000, 333045609/10000000⟩⟩,
⟨4291899, 5456073, 152722397/10000000, 193903/12500, ⟨68438801833190, 68438801833190, 318569609/10000000, 79642403/2500000, 318569609/10000000, 331845609/10000000⟩⟩,
⟨5456073, 6936029, 155122397/10000000, 157522401/10000000, ⟨60699768358089, 60699768358089, 39671201/1250000, 317369611/10000000, 39671201/1250000, 41330701/1250000⟩⟩,
⟨6936029, 8817421, 78761199/5000000, 159922401/10000000, ⟨53835864977916, 53835864977916, 39521201/1250000, 316169611/10000000, 39521201/1250000, 41180701/1250000⟩⟩,
⟨8817421, 11209139, 79961199/5000000, 162322401/10000000, ⟨47748128779873, 47748128779873, 39371201/1250000, 314969611/10000000, 39371201/1250000, 41030701/1250000⟩⟩,
⟨11209139, 14249608, 81161199/5000000, 164722401/10000000, ⟨42348791868219, 42348791868219, 313769609/10000000, 78442403/2500000, 313769609/10000000, 327045609/10000000⟩⟩,
⟨14249608, 18114802, 82361199/5000000, 167122401/10000000, ⟨37560009042910, 37560009042910, 312569609/10000000, 78142403/2500000, 312569609/10000000, 325845609/10000000⟩⟩,
⟨18114802, 23028427, 83561199/5000000, 169522401/10000000, ⟨33312739370820, 33312739370820, 311369609/10000000, 77842403/2500000, 311369609/10000000, 324645609/10000000⟩⟩,
⟨23028427, 27024110, 84761199/5000000, 171122401/10000000, ⟨30751533929730, 30751533929730, 38821201/1250000, 310569611/10000000, 38821201/1250000, 40480701/1250000⟩⟩,
⟨27024110, 34354377, 85561199/5000000, 173522401/10000000, ⟨27274163853334, 27274163853334, 38671201/1250000, 309369611/10000000, 38671201/1250000, 40330701/1250000⟩⟩,
⟨34354377, 43672972, 86761199/5000000, 175922401/10000000, ⟨24190013474050, 24190013474050, 38521201/1250000, 308169611/10000000, 38521201/1250000, 40180701/1250000⟩⟩,
⟨43672972, 55519229, 87961199/5000000, 178322401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨55519229, 82824958, 89161199/5000000, 182322401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨82824958, 144999376, 91161199/5000000, 187922401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨144999376, 410234702, 93961199/5000000, 198322401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨410234702, 2583058502, 99161199/5000000, 216722401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2583058502, 74364164291, 108361199/5000000, 250322401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨74364164291, 91048982785770, 125161199/5000000, 321424189/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨396130811/10000000,[]⟩,⟨195806001/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2520 bins3 (restrictWindow PackedActualS8Row220.row (443/2) (222)) (222) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1)) (.split (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job8 entry :=
  priceJob pe _ _ _ 222 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 31).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row220.row 220 222) 222 entry=true
    exact (windowNode PackedActualS8Row220.row (220) (221) (222) entry (.split (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1)) (.split (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3)) (by decide +kernel) (windowNode PackedActualS8Row220.row (220) (441/2) (221) entry (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row220.row (221) (443/2) (222) entry (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon220J8K6End11MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon220J8K72End77MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨959/3200, 193/640, 1921067496953/1000000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨37679652119141608, 775283589279526, 76335793/2000000, 47709871/1250000, 171421249/5000000, 391243127/10000000⟩, ⟨27078212, 27078212, 85571199/5000000, 171142401/10000000, 85571199/5000000, 92209199/5000000⟩, 0, 1/20, 2028307335026244406457804196646675331968329596773341988380804161919/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2390, 3038, 15558097/2000000, 20047387/2500000, ⟨683617229207631, 683617229207631, 341584191/10000000, 170792097/5000000, 341584191/10000000, 354860191/10000000⟩⟩,
⟨3038, 3863, 16037909/2000000, 16518399/2000000, ⟨606239919695800, 606239919695800, 42547871/1250000, 340382971/10000000, 42547871/1250000, 44207371/1250000⟩⟩,
⟨3863, 4910, 10323999/1250000, 42495147/5000000, ⟨537732317779356, 537732317779356, 339183819/10000000, 169591911/5000000, 339183819/10000000, 352459819/10000000⟩⟩,
⟨4910, 6002, 84990291/10000000, 43499241/5000000, ⟨486361163720960, 486361163720960, 84544931/2500000, 338179727/10000000, 84544931/2500000, 87863931/2500000⟩⟩,
⟨6002, 7326, 86998479/10000000, 88991851/10000000, ⟨440223707776209, 440223707776209, 1053697/31250, 337183043/10000000, 1053697/31250, 2190369/62500⟩⟩,
⟨7326, 9313, 11123981/1250000, 91391667/10000000, ⟨390446993457238, 390446993457238, 83995783/2500000, 67196627/2000000, 83995783/2500000, 87314783/2500000⟩⟩,
⟨9313, 11839, 5711979/625000, 46895773/5000000, ⟨346297514276701, 346297514276701, 41847899/1250000, 66956639/2000000, 41847899/1250000, 43507399/1250000⟩⟩,
⟨11839, 15051, 93791543/10000000, 96191999/10000000, ⟨307131390945600, 307131390945600, 166791483/5000000, 333582969/10000000, 166791483/5000000, 173429483/5000000⟩⟩,
⟨15051, 19133, 24047999/2500000, 985917/100000, ⟨272405171814478, 272405171814478, 66476623/2000000, 166191559/5000000, 66476623/2000000, 69131823/2000000⟩⟩,
⟨19133, 24323, 98591697/10000000, 50495889/5000000, ⟨241600770273303, 241600770273303, 82795769/2500000, 331183079/10000000, 82795769/2500000, 86114769/2500000⟩⟩,
⟨24323, 30921, 4039671/400000, 10339191/1000000, ⟨214279250723182, 214279250723182, 32998301/1000000, 329983013/10000000, 32998301/1000000, 34325901/1000000⟩⟩,
⟨30921, 36286, 103391907/10000000, 52495937/5000000, ⟨197805032390151, 197805032390151, 82295757/2500000, 329183031/10000000, 82295757/2500000, 85614757/2500000⟩⟩,
⟨36286, 42582, 104991871/10000000, 106591871/10000000, ⟨182597091954423, 182597091954423, 32838303/1000000, 328383033/10000000, 32838303/1000000, 34165903/1000000⟩⟩,
⟨42582, 49971, 26647967/2500000, 108191983/10000000, ⟨168557415754333, 168557415754333, 163791487/5000000, 327582977/10000000, 163791487/5000000, 170429487/5000000⟩⟩,
⟨49971, 59874, 5409599/500000, 54999989/5000000, ⟨153988308328155, 153988308328155, 5104359/156250, 326678979/10000000, 5104359/156250, 10623593/312500⟩⟩,
⟨59874, 74548, 4399999/400000, 56095993/5000000, ⟨138003113989018, 138003113989018, 81395743/2500000, 13023319/400000, 81395743/2500000, 84714743/2500000⟩⟩,
⟨74548, 89997, 112191983/10000000, 57037659/5000000, ⟨125600933763464, 125600933763464, 324641307/10000000, 32464131/1000000, 324641307/10000000, 337917307/10000000⟩⟩,
⟨89997, 111212, 22815063/2000000, 116191937/10000000, ⟨112987671593508, 112987671593508, 323582997/10000000, 323583/10000, 323582997/10000000, 336858997/10000000⟩⟩,
⟨111212, 130509, 58095967/5000000, 14723997/1250000, ⟨104300563189387, 104300563189387, 322782977/10000000, 16139149/500000, 322782977/10000000, 336058977/10000000⟩⟩,
⟨130509, 165909, 117791973/10000000, 120191949/10000000, ⟨92506428001607, 92506428001607, 321582991/10000000, 160791497/5000000, 321582991/10000000, 334858991/10000000⟩⟩,
⟨165909, 210912, 60095973/5000000, 30647991/2500000, ⟨82045778363571, 82045778363571, 320382983/10000000, 160191493/5000000, 320382983/10000000, 333658983/10000000⟩⟩,
⟨210912, 268122, 122591961/10000000, 4999679/400000, ⟨72768036974690, 72768036974690, 159591489/5000000, 319182981/10000000, 159591489/5000000, 166229489/5000000⟩⟩,
⟨268122, 340850, 31247993/2500000, 127391979/10000000, ⟨64539446321551, 64539446321551, 2484242/78125, 317982979/10000000, 2484242/78125, 10351843/312500⟩⟩,
⟨340850, 433306, 15923997/1250000, 32447999/2500000, ⟨57241305889794, 57241305889794, 316782967/10000000, 31678297/1000000, 316782967/10000000, 330058967/10000000⟩⟩,
⟨433306, 550840, 129791993/10000000, 66095999/5000000, ⟨50768478687602, 50768478687602, 157791483/5000000, 315582969/10000000, 157791483/5000000, 164429483/5000000⟩⟩,
⟨550840, 700255, 26438399/2000000, 8412/625, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨700255, 890198, 134591997/10000000, 136991993/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨890198, 1131664, 13699199/1000000, 69695999/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1131664, 1438627, 27878399/2000000, 141791999/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1438627, 1981173, 35447999/2500000, 72495999/5000000, ⟨26769834370743, 26769834370743, 154591483/5000000, 309182969/10000000, 154591483/5000000, 161229483/5000000⟩⟩,
⟨1981173, 2728329, 28998399/2000000, 9262/625, ⟨22811745349309, 22811745349309, 61516593/2000000, 38447871/1250000, 61516593/2000000, 64171793/2000000⟩⟩,
⟨2728329, 3757258, 148191997/10000000, 151392001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3757258, 5174224, 75695999/5000000, 154592001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5174224, 7125567, 77295999/5000000, 9862/625, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7125567, 10630098, 157791997/10000000, 161792001/10000000, ⟨11556817370957, 11556817370957, 60156593/2000000, 37597871/1250000, 60156593/2000000, 62811793/2000000⟩⟩,
⟨10630098, 15858243, 80895999/5000000, 165792001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨15858243, 23657718, 82895999/5000000, 169792001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨23657718, 44866411, 84895999/5000000, 176192001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨44866411, 161368318, 88095999/5000000, 188992001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨161368318, 1515786070, 94495999/5000000, 211392001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1515786070, 97118721495, 105695999/5000000, 252992001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨97118721495, 775283589279526, 126495999/5000000, 342842501/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨47709871/1250000,[]⟩,⟨171142401/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2390 bins0 (restrictWindow PackedActualS8Row220.row (220) (441/2)) (441/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨41055183146678632, 838108556178488, 382536933/10000000, 47817117/1250000, 171810843/5000000, 392097673/10000000⟩, ⟨28152198, 28152198, 85765679/5000000, 171531361/10000000, 85765679/5000000, 92403679/5000000⟩, 0, 1/20, 6833945858155244785533219974270339759378394811922483095096890145371/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2432, 3092, 77964691/10000000, 10045717/1250000, ⟨738326151212989, 738326151212989, 171177033/5000000, 342354069/10000000, 171177033/5000000, 177815033/5000000⟩⟩,
⟨3092, 3931, 80365733/10000000, 82766493/10000000, ⟨654811762234035, 654811762234035, 42644211/1250000, 341153691/10000000, 42644211/1250000, 44303711/1250000⟩⟩,
⟨3931, 4998, 8276649/1000000, 85167933/10000000, ⟨580724124559092, 580724124559092, 42494121/1250000, 339952971/10000000, 42494121/1250000, 44153621/1250000⟩⟩,
⟨4998, 6002, 8516793/1000000, 43499241/5000000, ⟨529931820730691, 529931820730691, 339037693/10000000, 2648732/78125, 339037693/10000000, 352313693/10000000⟩⟩,
⟨6002, 7456, 86998479/10000000, 17833549/2000000, ⟨475461158453930, 475461158453930, 168976531/5000000, 67590613/2000000, 168976531/5000000, 175614531/5000000⟩⟩,
⟨7456, 9479, 44583871/5000000, 91568343/10000000, ⟨421683620714877, 421683620714877, 336752763/10000000, 168376383/5000000, 336752763/10000000, 350028763/10000000⟩⟩,
⟨9479, 12050, 4578417/500000, 93968201/10000000, ⟨374002470003928, 374002470003928, 167776417/5000000, 335552837/10000000, 167776417/5000000, 174414417/5000000⟩⟩,
⟨12050, 14141, 46984099/5000000, 47784169/5000000, ⟨345245425363340, 345245425363340, 66950553/2000000, 2615256/78125, 66950553/2000000, 69605753/2000000⟩⟩,
⟨14141, 16595, 19113667/2000000, 97168569/10000000, ⟨318698020127137, 318698020127137, 6679053/200000, 333952653/10000000, 6679053/200000, 6944573/200000⟩⟩,
⟨16595, 21096, 48584283/5000000, 99568389/10000000, ⟨282662330593356, 282662330593356, 16637637/500000, 332752743/10000000, 16637637/500000, 17301437/500000⟩⟩,
⟨21096, 26819, 49784193/5000000, 5098433/500000, ⟨250695595417704, 250695595417704, 82888151/2500000, 331552607/10000000, 82888151/2500000, 86207151/2500000⟩⟩,
⟨26819, 34094, 101968657/10000000, 815381/78125, ⟨222345843612179, 222345843612179, 6607051/200000, 330352553/10000000, 6607051/200000, 6872571/200000⟩⟩,
⟨34094, 43342, 20873753/2000000, 13346097/1250000, ⟨197203001128001, 197203001128001, 164576273/5000000, 329152549/10000000, 164576273/5000000, 171214273/5000000⟩⟩,
⟨43342, 55098, 106768773/10000000, 6823043/625000, ⟨174904134806492, 174904134806492, 32795259/1000000, 327952593/10000000, 32795259/1000000, 34122859/1000000⟩⟩,
⟨55098, 64658, 21833737/2000000, 110768673/10000000, ⟨161456993204468, 161456993204468, 163576299/5000000, 327152601/10000000, 163576299/5000000, 170214299/5000000⟩⟩,
⟨64658, 75877, 11076867/1000000, 11236869/1000000, ⟨149043457957172, 149043457957172, 326352589/10000000, 20397037/625000, 326352589/10000000, 339628589/10000000⟩⟩,
⟨75877, 89997, 112368687/10000000, 57037659/5000000, ⟨136852891389443, 136852891389443, 13019971/400000, 162749639/5000000, 13019971/400000, 13551011/400000⟩⟩,
⟨89997, 113196, 22815063/2000000, 116368763/10000000, ⟨122026021981783, 122026021981783, 324352553/10000000, 81088139/2500000, 324352553/10000000, 337628553/10000000⟩⟩,
⟨113196, 132837, 2909219/250000, 58984391/5000000, ⟨112644103875793, 112644103875793, 323552543/10000000, 161776273/5000000, 323552543/10000000, 336828543/10000000⟩⟩,
⟨132837, 155885, 117968779/10000000, 5978437/500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨155885, 198169, 119568737/10000000, 30492189/2500000, ⟨92225312382276, 92225312382276, 80388139/2500000, 321552559/10000000, 80388139/2500000, 83707139/2500000⟩⟩,
⟨198169, 251923, 121968753/10000000, 124368789/10000000, ⟨81796380054540, 81796380054540, 16017627/500000, 320352543/10000000, 16017627/500000, 16681427/500000⟩⟩,
⟨251923, 320257, 62184393/5000000, 15846099/1250000, ⟨72546869759116, 72546869759116, 159576269/5000000, 319152541/10000000, 159576269/5000000, 166214269/5000000⟩⟩,
⟨320257, 407126, 126768789/10000000, 129168781/10000000, ⟨64343336110213, 64343336110213, 317952543/10000000, 158976273/5000000, 317952543/10000000, 331228543/10000000⟩⟩,
⟨407126, 517559, 64584389/5000000, 13156879/1000000, ⟨57067396694314, 57067396694314, 316752539/10000000, 158376271/5000000, 316752539/10000000, 330028539/10000000⟩⟩,
⟨517559, 657947, 131568787/10000000, 66984399/5000000, ⟨50614218819915, 50614218819915, 63110507/2000000, 157776269/5000000, 63110507/2000000, 65765707/2000000⟩⟩,
⟨657947, 836414, 26793759/2000000, 136368791/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨836414, 1063291, 34092197/2500000, 27753759/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1063291, 1464288, 17346099/1250000, 70984399/5000000, ⟨33927725226197, 33927725226197, 62310507/2000000, 155776269/5000000, 62310507/2000000, 64965707/2000000⟩⟩,
⟨1464288, 2016512, 28393759/2000000, 181461/12500, ⟨28911297886370, 28911297886370, 154976267/5000000, 309952537/10000000, 154976267/5000000, 161614267/5000000⟩⟩,
⟨2016512, 2776995, 145168797/10000000, 148368801/10000000, ⟨24636581426914, 24636581426914, 154176267/5000000, 308352537/10000000, 154176267/5000000, 160814267/5000000⟩⟩,
⟨2776995, 3824277, 74184399/5000000, 151568801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3824277, 5266518, 75784399/5000000, 154768801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5266518, 7252668, 77384399/5000000, 157968801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7252668, 10819709, 78984399/5000000, 161968801/10000000, ⟨12481310968159, 12481310968159, 150776267/5000000, 301552537/10000000, 150776267/5000000, 157414267/5000000⟩⟩,
⟨10819709, 16141110, 80984399/5000000, 165968801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨16141110, 24079706, 82984399/5000000, 169968801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨24079706, 45666703, 84984399/5000000, 176368801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨45666703, 164246679, 88184399/5000000, 189168801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨164246679, 1542823474, 94584399/5000000, 211568801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1542823474, 98851049143, 105784399/5000000, 253168801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨98851049143, 838108556178488, 126584399/5000000, 343621689/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨47817117/1250000,[]⟩,⟨171531361/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2432 bins1 (restrictWindow PackedActualS8Row220.row (441/2) (221)) (221) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨44733111066889640, 906024533025853, 191697451/5000000, 76678981/2000000, 344400873/10000000, 196476109/5000000⟩, ⟨29268780, 29268780, 85960159/5000000, 171920321/10000000, 85960159/5000000, 92598159/5000000⟩, 0, 1/20, 1439094534199157086306941756656654720403232315176662871484563158317/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2476, 3148, 15628799/2000000, 20136307/2500000, ⟨797281600014173, 797281600014173, 343122289/10000000, 85780573/2500000, 343122289/10000000, 356398289/10000000⟩⟩,
⟨3148, 4002, 3221809/400000, 82945497/10000000, ⟨707115832117014, 707115832117014, 68384431/2000000, 170961079/5000000, 68384431/2000000, 71039631/2000000⟩⟩,
⟨4002, 5087, 41472747/5000000, 85344437/10000000, ⟨627188713445078, 627188713445078, 85180671/2500000, 340722687/10000000, 85180671/2500000, 88499671/2500000⟩⟩,
⟨5087, 6467, 42672217/5000000, 43872339/5000000, ⟨556259796726201, 556259796726201, 84880641/2500000, 339522567/10000000, 84880641/2500000, 88199641/2500000⟩⟩,
⟨6467, 8221, 3509787/400000, 90144473/10000000, ⟨493363230473344, 493363230473344, 169161333/5000000, 338322669/10000000, 169161333/5000000, 175799333/5000000⟩⟩,
⟨8221, 10452, 9014447/1000000, 5784093/625000, ⟨437551727380193, 437551727380193, 337122159/10000000, 168561081/5000000, 337122159/10000000, 350398159/10000000⟩⟩,
⟨10452, 13287, 18509097/2000000, 18989083/2000000, ⟨388074972808572, 388074972808572, 67184439/2000000, 167961099/5000000, 67184439/2000000, 69839639/2000000⟩⟩,
⟨13287, 16891, 23736353/2500000, 24336341/2500000, ⟨344192515460322, 344192515460322, 334722221/10000000, 20920139/625000, 334722221/10000000, 347998221/10000000⟩⟩,
⟨16891, 21473, 97345361/10000000, 49872759/5000000, ⟨305269026113065, 305269026113065, 10422567/312500, 333522147/10000000, 10422567/312500, 5418721/156250⟩⟩,
⟨21473, 25199, 19949103/2000000, 101345597/10000000, ⟨281797703787386, 281797703787386, 41590263/1250000, 332722107/10000000, 41590263/1250000, 43249763/1250000⟩⟩,
⟨25199, 32034, 50672797/5000000, 103745533/10000000, ⟨249932951346235, 249932951346235, 331522137/10000000, 16576107/500000, 331522137/10000000, 344798137/10000000⟩⟩,
⟨32034, 37592, 10374553/1000000, 105345467/10000000, ⟨230717951596826, 230717951596826, 330722169/10000000, 82680543/2500000, 330722169/10000000, 343998169/10000000⟩⟩,
⟨37592, 47789, 13168183/1250000, 107745509/10000000, ⟨204628034040872, 204628034040872, 82380537/2500000, 329522151/10000000, 82380537/2500000, 85699537/2500000⟩⟩,
⟨47789, 59868, 53872753/5000000, 859367/78125, ⟨182823377647247, 182823377647247, 65679083/2000000, 164197709/5000000, 65679083/2000000, 68334283/2000000⟩⟩,
⟨59868, 71293, 109998973/10000000, 873012/78125, ⟨167535041724174, 167535041724174, 65504427/2000000, 163761069/5000000, 65504427/2000000, 68159627/2000000⟩⟩,
⟨71293, 89997, 111745533/10000000, 57037659/5000000, ⟨149112855457916, 149112855457916, 81589311/2500000, 326357247/10000000, 81589311/2500000, 84908311/2500000⟩⟩,
⟨89997, 106357, 22815063/2000000, 3617049/312500, ⟨137165870451916, 137165870451916, 325522119/10000000, 162761061/5000000, 325522119/10000000, 338798119/10000000⟩⟩,
⟨106357, 124811, 23149113/2000000, 2933639/250000, ⟨126620105727144, 126620105727144, 324722123/10000000, 162361063/5000000, 324722123/10000000, 337998123/10000000⟩⟩,
⟨124811, 146467, 117345557/10000000, 29736389/2500000, ⟨116885115441338, 116885115441338, 2591377/80000, 20245133/625000, 2591377/80000, 539517/16000⟩⟩,
⟨146467, 171881, 118945553/10000000, 60272789/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨171881, 218504, 4821823/400000, 122945597/10000000, ⟨95697238873632, 95697238873632, 40240263/1250000, 321922107/10000000, 40240263/1250000, 41899763/1250000⟩⟩,
⟨218504, 277773, 61472797/5000000, 125345597/10000000, ⟨84875840613351, 84875840613351, 64144421/2000000, 80180527/2500000, 64144421/2000000, 66799621/2000000⟩⟩,
⟨277773, 353118, 62672797/5000000, 127745577/10000000, ⟨75278191195759, 75278191195759, 159761057/5000000, 319522117/10000000, 159761057/5000000, 166399057/5000000⟩⟩,
⟨353118, 448902, 63872787/5000000, 81341/6250, ⟨66765688681662, 66765688681662, 318322103/10000000, 159161053/5000000, 318322103/10000000, 331598103/10000000⟩⟩,
⟨448902, 570666, 130145597/10000000, 26509119/2000000, ⟨59215868605854, 59215868605854, 63424421/2000000, 79280527/2500000, 63424421/2000000, 66079621/2000000⟩⟩,
⟨570666, 725459, 16568199/1250000, 84341/6250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨725459, 922239, 134945597/10000000, 68672799/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨922239, 1172395, 27469119/2000000, 69872797/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1172395, 1490407, 139745591/10000000, 142145599/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1490407, 2052481, 35536399/2500000, 90841/6250, ⟨31224071335408, 31224071335408, 310722103/10000000, 155361053/5000000, 310722103/10000000, 323998103/10000000⟩⟩,
⟨2052481, 2826528, 145345597/10000000, 74272799/5000000, ⟨26607401141645, 26607401141645, 38640263/1250000, 309122107/10000000, 38640263/1250000, 40299763/1250000⟩⟩,
⟨2826528, 3892491, 29709119/2000000, 94841/6250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3892491, 5360458, 151745597/10000000, 154945601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5360458, 7382035, 77472799/5000000, 158145601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7382035, 11012703, 79072799/5000000, 162145601/10000000, ⟨13479759375104, 13479759375104, 151161051/5000000, 60464421/2000000, 151161051/5000000, 157799051/5000000⟩⟩,
⟨11012703, 16429022, 81072799/5000000, 166145601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨16429022, 24509221, 83072799/5000000, 170145601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨24509221, 46481270, 85072799/5000000, 176545601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨46481270, 167176383, 88272799/5000000, 189345601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨167176383, 1570343151, 94672799/5000000, 211745601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1570343151, 100614276694, 105872799/5000000, 253345601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨100614276694, 906024533025853, 126672799/5000000, 86100219/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨76678981/2000000,[]⟩,⟨171920321/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2476 bins2 (restrictWindow PackedActualS8Row220.row (221) (443/2)) (443/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨48740526100528904, 979444068901613, 384252871/10000000, 192126437/5000000, 345180061/10000000, 196903381/5000000⟩, ⟨30429649, 30429649, 86154639/5000000, 172309281/10000000, 86154639/5000000, 92792639/5000000⟩, 0, 1/20, 2424359948231618715527620445404896713814991914530775678681871247803/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2520, 2957, 3916007/500000, 79919307/10000000, ⟨896323019835096, 896323019835096, 172146609/5000000, 344293221/10000000, 172146609/5000000, 178784609/5000000⟩⟩,
⟨2957, 3760, 9989913/1250000, 5145109/625000, ⟨794870336769135, 794870336769135, 85773/2500, 343092003/10000000, 85773/2500, 22273/625⟩⟩,
⟨3760, 4780, 82321741/10000000, 2118049/250000, ⟨704979136246637, 704979136246637, 85472973/2500000, 68378379/2000000, 85472973/2500000, 88791973/2500000⟩⟩,
⟨4780, 6002, 84721957/10000000, 43499241/5000000, ⟨629132639538957, 629132639538957, 340753631/10000000, 170376817/5000000, 340753631/10000000, 354029631/10000000⟩⟩,
⟨6002, 7131, 86998479/10000000, 88722069/10000000, ⟨577184944642482, 577184944642482, 339891837/10000000, 531081/15625, 339891837/10000000, 353167837/10000000⟩⟩,
⟨7131, 9065, 44361033/5000000, 91121763/10000000, ⟨511924963966421, 511924963966421, 33869199/1000000, 338691993/10000000, 33869199/1000000, 35196799/1000000⟩⟩,
⟨9065, 11524, 569511/62500, 5845117/625000, ⟨454034221538414, 454034221538414, 67498387/2000000, 168745969/5000000, 67498387/2000000, 70153587/2000000⟩⟩,
⟨11524, 14650, 93521869/10000000, 47960979/5000000, ⟨402690514940345, 402690514940345, 336291893/10000000, 42036487/1250000, 336291893/10000000, 349567893/10000000⟩⟩,
⟨14650, 18624, 19184391/2000000, 19664413/2000000, ⟨357152530157472, 357152530157472, 335091839/10000000, 167545921/5000000, 335091839/10000000, 348367839/10000000⟩⟩,
⟨18624, 23676, 49161031/5000000, 100722173/10000000, ⟨316764166654609, 316764166654609, 66778357/2000000, 83472947/2500000, 66778357/2000000, 69433557/2000000⟩⟩,
⟨23676, 30098, 10072217/1000000, 51561071/5000000, ⟨280945055859884, 280945055859884, 332691801/10000000, 83172951/2500000, 332691801/10000000, 345967801/10000000⟩⟩,
⟨30098, 38263, 103122139/10000000, 26380597/2500000, ⟨249172840880711, 249172840880711, 165745839/5000000, 331491681/10000000, 165745839/5000000, 172383839/5000000⟩⟩,
⟨38263, 48641, 21104477/2000000, 53961111/5000000, ⟨220998316384949, 220998316384949, 4128647/125000, 330291763/10000000, 4128647/125000, 4294597/125000⟩⟩,
⟨48641, 59868, 107922219/10000000, 859367/78125, ⟨199201606985887, 199201606985887, 41156673/1250000, 329253387/10000000, 41156673/1250000, 42816173/1250000⟩⟩,
⟨59868, 72565, 109998973/10000000, 111922381/10000000, ⟨180936678169476, 180936678169476, 328291681/10000000, 82072921/2500000, 328291681/10000000, 341567681/10000000⟩⟩,
⟨72565, 89997, 55961189/5000000, 57037659/5000000, ⟨162471128209779, 162471128209779, 327215213/10000000, 20450951/625000, 327215213/10000000, 340491213/10000000⟩⟩,
⟨89997, 108254, 22815063/2000000, 115922357/10000000, ⟨148138600115310, 148138600115310, 326291693/10000000, 20393231/625000, 326291693/10000000, 339567693/10000000⟩⟩,
⟨108254, 127037, 57961177/5000000, 58761169/5000000, ⟨136749295608353, 136749295608353, 325491703/10000000, 162745853/5000000, 325491703/10000000, 338767703/10000000⟩⟩,
⟨127037, 161496, 23504467/2000000, 59961179/5000000, ⟨121285624184596, 121285624184596, 324291693/10000000, 20268231/625000, 324291693/10000000, 337567693/10000000⟩⟩,
⟨161496, 205302, 23984471/2000000, 978579/80000, ⟨107570607804101, 107570607804101, 80772921/2500000, 323091687/10000000, 80772921/2500000, 84091921/2500000⟩⟩,
⟨205302, 260990, 30580593/2500000, 997779/80000, ⟨95406569182931, 95406569182931, 80472921/2500000, 321891687/10000000, 80472921/2500000, 83791921/2500000⟩⟩,
⟨260990, 331784, 31180593/2500000, 31780599/2500000, ⟨84617948748995, 84617948748995, 160345837/5000000, 320691677/10000000, 160345837/5000000, 166983837/5000000⟩⟩,
⟨331784, 421780, 127122393/10000000, 129522393/10000000, ⟨75049399454431, 75049399454431, 12779667/400000, 159745839/5000000, 12779667/400000, 13310707/400000⟩⟩,
⟨421780, 536187, 12952239/1000000, 8245149/625000, ⟨66562875102998, 66562875102998, 1989323/62500, 318291683/10000000, 1989323/62500, 1036149/31250⟩⟩,
⟨536187, 681628, 131922381/10000000, 26864479/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨681628, 866519, 16790299/1250000, 27344479/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨866519, 1101562, 17090299/1250000, 139122399/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1101562, 1516992, 34780599/2500000, 142322401/10000000, ⟨39572962850094, 39572962850094, 313091671/10000000, 156545837/5000000, 313091671/10000000, 326367671/10000000⟩⟩,
⟨1516992, 2089091, 71161199/5000000, 72761199/5000000, ⟨33721860972358, 33721860972358, 311491673/10000000, 77872919/2500000, 311491673/10000000, 324767673/10000000⟩⟩,
⟨2089091, 2876946, 29104479/2000000, 185903/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2876946, 3961922, 148722397/10000000, 189903/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3961922, 5456073, 151922397/10000000, 193903/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5456073, 7513710, 155122397/10000000, 158322401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7513710, 11209139, 79161199/5000000, 162322401/10000000, ⟨14558079452056, 14558079452056, 303091671/10000000, 151545837/5000000, 303091671/10000000, 316367671/10000000⟩⟩,
⟨11209139, 16722070, 81161199/5000000, 166322401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨16722070, 24946397, 83161199/5000000, 170322401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨24946397, 30429649, 85161199/5000000, 172309281/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨30429649, 47310366, 86154639/5000000, 176722401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨47310366, 170158344, 88361199/5000000, 189522401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨170158344, 1598353701, 94761199/5000000, 211922401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1598353701, 110938296909, 105961199/5000000, 254322401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨110938296909, 979444068901613, 127161199/5000000, 10786877/312500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨192126437/5000000,[]⟩,⟨172309281/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2520 bins3 (restrictWindow PackedActualS8Row220.row (443/2) (222)) (222) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1)) (.split (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job8 entry :=
  priceJob pe _ _ _ 222 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 31).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row220.row 220 222) 222 entry=true
    exact (windowNode PackedActualS8Row220.row (220) (221) (222) entry (.split (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1)) (.split (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3)) (by decide +kernel) (windowNode PackedActualS8Row220.row (220) (441/2) (221) entry (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row220.row (221) (443/2) (222) entry (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon220J8K72End77MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon220J8K78End83MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨193/640, 971/3200, 1917846567847/1000000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨33847671802613740, 960764079535472, 76121293/2000000, 95151617/2500000, 172493749/5000000, 19532361/500000⟩, ⟨27078212, 27078212, 85571199/5000000, 171142401/10000000, 85571199/5000000, 92209199/5000000⟩, 0, 1/20, 10054255535384114873862252201490004343323821458230182134192438876813/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2390, 3038, 15558097/2000000, 20047387/2500000, ⟨614094088227457, 614094088227457, 340511691/10000000, 170255847/5000000, 340511691/10000000, 353787691/10000000⟩⟩,
⟨3038, 3863, 16037909/2000000, 16518399/2000000, ⟨544585968326449, 544585968326449, 84827617/2500000, 339310471/10000000, 84827617/2500000, 88146617/2500000⟩⟩,
⟨3863, 4910, 10323999/1250000, 42495147/5000000, ⟨483045516245841, 483045516245841, 338111319/10000000, 169055661/5000000, 338111319/10000000, 351387319/10000000⟩⟩,
⟨4910, 6002, 84990291/10000000, 43499241/5000000, ⟨436898753606101, 436898753606101, 42138403/1250000, 337107227/10000000, 42138403/1250000, 43797903/1250000⟩⟩,
⟨6002, 7326, 86998479/10000000, 88991851/10000000, ⟨395453427580061, 395453427580061, 16805527/500000, 336110543/10000000, 16805527/500000, 17469327/500000⟩⟩,
⟨7326, 9313, 11123981/1250000, 91391667/10000000, ⟨350738951863735, 350738951863735, 41863829/1250000, 66982127/2000000, 41863829/1250000, 43523329/1250000⟩⟩,
⟨9313, 11839, 5711979/625000, 46895773/5000000, ⟨311079427491428, 311079427491428, 83427673/2500000, 66742139/2000000, 83427673/2500000, 86746673/2500000⟩⟩,
⟨11839, 15051, 93791543/10000000, 96191999/10000000, ⟨275896457009108, 275896457009108, 166255233/5000000, 332510469/10000000, 166255233/5000000, 172893233/5000000⟩⟩,
⟨15051, 19133, 24047999/2500000, 985917/100000, ⟨244701857218770, 244701857218770, 66262123/2000000, 165655309/5000000, 66262123/2000000, 68917323/2000000⟩⟩,
⟨19133, 24323, 98591697/10000000, 50495889/5000000, ⟨217030230364444, 217030230364444, 20631911/625000, 330110579/10000000, 20631911/625000, 21461661/625000⟩⟩,
⟨24323, 30921, 4039671/400000, 10339191/1000000, ⟨192487280128146, 192487280128146, 32891051/1000000, 328910513/10000000, 32891051/1000000, 34218651/1000000⟩⟩,
⟨30921, 36286, 103391907/10000000, 52495937/5000000, ⟨177688472177958, 177688472177958, 5126727/156250, 328110531/10000000, 5126727/156250, 10668329/312500⟩⟩,
⟨36286, 42582, 104991871/10000000, 106591871/10000000, ⟨164027163017390, 164027163017390, 32731053/1000000, 327310533/10000000, 32731053/1000000, 34058653/1000000⟩⟩,
⟨42582, 49971, 26647967/2500000, 108191983/10000000, ⟨151415306869330, 151415306869330, 163255237/5000000, 326510477/10000000, 163255237/5000000, 169893237/5000000⟩⟩,
⟨49971, 59874, 5409599/500000, 54999989/5000000, ⟨138327862084567, 138327862084567, 81401619/2500000, 325606479/10000000, 81401619/2500000, 84720619/2500000⟩⟩,
⟨59874, 74548, 4399999/400000, 56095993/5000000, ⟨123968344911178, 123968344911178, 40563809/1250000, 12980419/400000, 40563809/1250000, 42223309/1250000⟩⟩,
⟨74548, 89997, 112191983/10000000, 57037659/5000000, ⟨112827453148589, 112827453148589, 323568807/10000000, 32356881/1000000, 323568807/10000000, 336844807/10000000⟩⟩,
⟨89997, 111212, 22815063/2000000, 116191937/10000000, ⟨101496946249558, 101496946249558, 322510497/10000000, 645021/20000, 322510497/10000000, 335786497/10000000⟩⟩,
⟨111212, 141379, 58095967/5000000, 118591997/10000000, ⟨90019448628654, 90019448628654, 321310467/10000000, 32131047/1000000, 321310467/10000000, 334586467/10000000⟩⟩,
⟨141379, 179728, 59295997/5000000, 7562/625, ⟨79840073947588, 79840073947588, 64022093/2000000, 80027617/2500000, 64022093/2000000, 66677293/2000000⟩⟩,
⟨179728, 228479, 120991997/10000000, 123391997/10000000, ⟨70811803680455, 70811803680455, 318910467/10000000, 31891047/1000000, 318910467/10000000, 332186467/10000000⟩⟩,
⟨228479, 290453, 61695997/5000000, 31447993/2500000, ⟨62804515267714, 62804515267714, 317710479/10000000, 158855241/5000000, 317710479/10000000, 330986479/10000000⟩⟩,
⟨290453, 369239, 125791969/10000000, 32047999/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨369239, 469395, 128191993/10000000, 130592001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨469395, 596718, 65295999/5000000, 132992001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨596718, 821756, 66495999/5000000, 136191989/10000000, ⟨37338542332052, 37338542332052, 312510471/10000000, 156255237/5000000, 312510471/10000000, 325786471/10000000⟩⟩,
⟨821756, 1131664, 68095993/5000000, 69695999/5000000, ⟨31817792923048, 31817792923048, 155455233/5000000, 310910469/10000000, 155455233/5000000, 162093233/5000000⟩⟩,
⟨1131664, 1558446, 27878399/2000000, 142591999/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1558446, 2146179, 35647999/2500000, 72895999/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2146179, 2955563, 29158399/2000000, 148991999/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2955563, 4070189, 37247999/2500000, 152192001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4070189, 6072008, 76095999/5000000, 156192001/10000000, ⟨13736074377284, 13736074377284, 60502093/2000000, 75627617/2500000, 60502093/2000000, 63157293/2000000⟩⟩,
⟨6072008, 9058372, 78095999/5000000, 160192001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9058372, 13513503, 80095999/5000000, 164192001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨13513503, 21838827, 82095999/5000000, 168992001/10000000, ⟨7242927654552, 7242927654552, 59222093/2000000, 74027617/2500000, 59222093/2000000, 61877293/2000000⟩⟩,
⟨21838827, 41416917, 84495999/5000000, 175392001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨41416917, 148961732, 87695999/5000000, 188192001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨148961732, 1399246899, 94095999/5000000, 210592001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1399246899, 97118721495, 105295999/5000000, 252992001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨97118721495, 960764079535472, 126495999/5000000, 344987501/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨95151617/2500000,[]⟩,⟨171142401/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2390 bins0 (restrictWindow PackedActualS8Row220.row (220) (441/2)) (441/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨36870926551520632, 1039125875172323, 95365499/2500000, 381461999/10000000, 345771561/10000000, 195750011/5000000⟩, ⟨28152198, 28152198, 85765679/5000000, 171531361/10000000, 85765679/5000000, 92403679/5000000⟩, 0, 1/20, 1694608632350843308408417282180336804530779300908148002586904444941/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2432, 3092, 77964691/10000000, 10045717/1250000, ⟨663077526537434, 663077526537434, 341279129/10000000, 85319783/2500000, 341279129/10000000, 354555129/10000000⟩⟩,
⟨3092, 3931, 80365733/10000000, 82766493/10000000, ⟨588074745742701, 588074745742701, 272063/8000, 340078753/10000000, 272063/8000, 1413419/40000⟩⟩,
⟨3931, 4998, 8276649/1000000, 85167933/10000000, ⟨521537961889393, 521537961889393, 33887803/1000000, 338878033/10000000, 33887803/1000000, 35215403/1000000⟩⟩,
⟨4998, 6002, 8516793/1000000, 43499241/5000000, ⟨475922301202930, 475922301202930, 84490689/2500000, 337962759/10000000, 84490689/2500000, 87809689/2500000⟩⟩,
⟨6002, 7456, 86998479/10000000, 17833549/2000000, ⟨427003172506225, 427003172506225, 84219531/2500000, 336878127/10000000, 84219531/2500000, 87538531/2500000⟩⟩,
⟨7456, 9479, 44583871/5000000, 91568343/10000000, ⟨378706526574476, 378706526574476, 13427113/400000, 83919457/2500000, 13427113/400000, 13958153/400000⟩⟩,
⟨9479, 12050, 4578417/500000, 93968201/10000000, ⟨335884936923435, 335884936923435, 41809737/1250000, 334477899/10000000, 41809737/1250000, 43469237/1250000⟩⟩,
⟨12050, 14141, 46984099/5000000, 47784169/5000000, ⟨310058748863480, 310058748863480, 83419457/2500000, 333677831/10000000, 83419457/2500000, 86738457/2500000⟩⟩,
⟨14141, 16595, 19113667/2000000, 97168569/10000000, ⟨286216998478386, 286216998478386, 20804857/625000, 66575543/2000000, 20804857/625000, 21634607/625000⟩⟩,
⟨16595, 21096, 48584283/5000000, 99568389/10000000, ⟨253853989469597, 253853989469597, 165838901/5000000, 66335561/2000000, 165838901/5000000, 172476901/5000000⟩⟩,
⟨21096, 24757, 49784193/5000000, 101168637/10000000, ⟨234333858206026, 234333858206026, 165438839/5000000, 330877681/10000000, 165438839/5000000, 172076839/5000000⟩⟩,
⟨24757, 31472, 50584317/5000000, 103568537/10000000, ⟨207836528665356, 207836528665356, 10302429/312500, 329677731/10000000, 10302429/312500, 2679326/78125⟩⟩,
⟨31472, 36933, 51784267/5000000, 105168609/10000000, ⟨191856606428184, 191856606428184, 82219423/2500000, 65775539/2000000, 82219423/2500000, 85538423/2500000⟩⟩,
⟨36933, 43342, 52584303/5000000, 13346097/1250000, ⟨177104492369516, 177104492369516, 328077609/10000000, 82019403/2500000, 328077609/10000000, 341353609/10000000⟩⟩,
⟨43342, 50862, 106768773/10000000, 21673743/2000000, ⟨163488547207364, 163488547207364, 327277639/10000000, 163638821/5000000, 327277639/10000000, 340553639/10000000⟩⟩,
⟨50862, 59874, 13546089/1250000, 54999989/5000000, ⟨150683227865472, 150683227865472, 40807751/1250000, 326462011/10000000, 40807751/1250000, 42467251/1250000⟩⟩,
⟨59874, 75877, 4399999/400000, 11236869/1000000, ⟨133853266996524, 133853266996524, 325277651/10000000, 162638827/5000000, 325277651/10000000, 338553651/10000000⟩⟩,
⟨75877, 89997, 112368687/10000000, 57037659/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨89997, 113196, 22815063/2000000, 116368763/10000000, ⟨109589390401455, 109589390401455, 64655523/2000000, 161638809/5000000, 64655523/2000000, 67310723/2000000⟩⟩,
⟨113196, 143900, 2909219/250000, 5938437/500000, ⟨97197177667572, 97197177667572, 161038813/5000000, 322077629/10000000, 161038813/5000000, 167676813/5000000⟩⟩,
⟨143900, 182933, 118768737/10000000, 60584377/5000000, ⟨86206105002563, 86206105002563, 16043881/500000, 320877623/10000000, 16043881/500000, 16707681/500000⟩⟩,
⟨182933, 232554, 121168751/10000000, 123568779/10000000, ⟨76457861085829, 76457861085829, 319677607/10000000, 31967761/1000000, 319677607/10000000, 332953607/10000000⟩⟩,
⟨232554, 295634, 15446097/1250000, 15746097/1250000, ⟨67812048135363, 67812048135363, 39809701/1250000, 318477611/10000000, 39809701/1250000, 41469201/1250000⟩⟩,
⟨295634, 375825, 125968773/10000000, 12836879/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨375825, 477767, 128368787/10000000, 65384393/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨477767, 607361, 130768783/10000000, 33292197/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨607361, 836414, 26633757/2000000, 136368791/10000000, ⟨40315625718010, 40315625718010, 313277601/10000000, 78319401/2500000, 313277601/10000000, 326553601/10000000⟩⟩,
⟨836414, 1151850, 34092197/2500000, 139568801/10000000, ⟨34354694274300, 34354694274300, 77919399/2500000, 311677599/10000000, 77919399/2500000, 81238399/2500000⟩⟩,
⟨1151850, 1586244, 69784399/5000000, 142768797/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1586244, 2184461, 71384397/5000000, 72984399/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2184461, 3008282, 29193759/2000000, 149168799/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3008282, 4142789, 37292199/2500000, 152368799/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4142789, 6180316, 38092199/2500000, 156368801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6180316, 9219948, 78184399/5000000, 160368801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9219948, 13754546, 80184399/5000000, 164368801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨13754546, 22228370, 82184399/5000000, 169168801/10000000, ⟨7820422972761, 7820422972761, 74219399/2500000, 296877599/10000000, 74219399/2500000, 77538399/2500000⟩⟩,
⟨22228370, 42155680, 84584399/5000000, 175568801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨42155680, 151618794, 87784399/5000000, 188368801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨151618794, 1542823474, 94184399/5000000, 211568801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1542823474, 107084063163, 105784399/5000000, 253968801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨107084063163, 1039125875172323, 126984399/5000000, 86442891/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨381461999/10000000,[]⟩,⟨171531361/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2432 bins1 (restrictWindow PackedActualS8Row220.row (441/2) (221)) (221) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨40164216691047568, 1123879011978382, 382317527/10000000, 38231753/1000000, 346555623/10000000, 196176411/5000000⟩, ⟨29268780, 29268780, 85960159/5000000, 171920321/10000000, 85960159/5000000, 92598159/5000000⟩, 0, 1/20, 7140504850736034439575595815846400924603179789063688330662926031803/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2476, 3148, 15628799/2000000, 20136307/2500000, ⟨715849852224037, 715849852224037, 171022457/5000000, 342044917/10000000, 171022457/5000000, 177660457/5000000⟩⟩,
⟨3148, 4002, 3221809/400000, 82945497/10000000, ⟨634893322406090, 634893322406090, 17042239/500000, 340844783/10000000, 17042239/500000, 17706039/500000⟩⟩,
⟨4002, 5087, 41472747/5000000, 85344437/10000000, ⟨563129699504242, 563129699504242, 339645309/10000000, 2653479/78125, 339645309/10000000, 352921309/10000000⟩⟩,
⟨5087, 6467, 42672217/5000000, 43872339/5000000, ⟨499445231493546, 499445231493546, 338445189/10000000, 42305649/1250000, 338445189/10000000, 351721189/10000000⟩⟩,
⟨6467, 8221, 3509787/400000, 90144473/10000000, ⟨442972715814385, 442972715814385, 337245291/10000000, 168622647/5000000, 337245291/10000000, 350521291/10000000⟩⟩,
⟨8221, 10452, 9014447/1000000, 5784093/625000, ⟨392861618002868, 392861618002868, 21002799/625000, 336044787/10000000, 21002799/625000, 21832549/625000⟩⟩,
⟨10452, 13287, 18509097/2000000, 18989083/2000000, ⟨348438258115984, 348438258115984, 16742241/500000, 334844823/10000000, 16742241/500000, 17406041/500000⟩⟩,
⟨13287, 16891, 23736353/2500000, 24336341/2500000, ⟨309037812141295, 309037812141295, 166822423/5000000, 333644849/10000000, 166822423/5000000, 173460423/5000000⟩⟩,
⟨16891, 21473, 97345361/10000000, 49872759/5000000, ⟨274089841315451, 274089841315451, 332444769/10000000, 83111193/2500000, 332444769/10000000, 345720769/10000000⟩⟩,
⟨21473, 25199, 19949103/2000000, 101345597/10000000, ⟨253015803462274, 253015803462274, 331644729/10000000, 82911183/2500000, 331644729/10000000, 344920729/10000000⟩⟩,
⟨25199, 32034, 50672797/5000000, 103745533/10000000, ⟨224405613128334, 224405613128334, 165222381/5000000, 66088953/2000000, 165222381/5000000, 171860381/5000000⟩⟩,
⟨32034, 37592, 10374553/1000000, 105345467/10000000, ⟨207153170916128, 207153170916128, 164822397/5000000, 329644797/10000000, 164822397/5000000, 171460397/5000000⟩⟩,
⟨37592, 47789, 13168183/1250000, 107745509/10000000, ⟨183727992627008, 183727992627008, 328444773/10000000, 41055597/1250000, 328444773/10000000, 341720773/10000000⟩⟩,
⟨47789, 59868, 53872753/5000000, 859367/78125, ⟨164150392871922, 164150392871922, 8182951/250000, 327318043/10000000, 8182951/250000, 8514851/250000⟩⟩,
⟨59868, 71293, 109998973/10000000, 873012/78125, ⟨150423557822564, 150423557822564, 8161119/250000, 326444763/10000000, 8161119/250000, 8493019/250000⟩⟩,
⟨71293, 83663, 111745533/10000000, 113345523/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨83663, 106357, 1416819/125000, 3617049/312500, ⟨123156194864450, 123156194864450, 40555593/1250000, 324444747/10000000, 40555593/1250000, 42215093/1250000⟩⟩,
⟨106357, 135206, 23149113/2000000, 2362911/200000, ⟨109229845454185, 109229845454185, 323244753/10000000, 80811189/2500000, 323244753/10000000, 336520753/10000000⟩⟩,
⟨135206, 171881, 118145547/10000000, 60272789/5000000, ⟨96878044879951, 96878044879951, 322044739/10000000, 161022371/5000000, 322044739/10000000, 335320739/10000000⟩⟩,
⟨171881, 218504, 4821823/400000, 122945597/10000000, ⟨85923034351627, 85923034351627, 320844729/10000000, 80211183/2500000, 320844729/10000000, 334120729/10000000⟩⟩,
⟨218504, 277773, 61472797/5000000, 125345597/10000000, ⟨76206898490293, 76206898490293, 31964473/1000000, 319644733/10000000, 31964473/1000000, 33292073/1000000⟩⟩,
⟨277773, 353118, 62672797/5000000, 127745577/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨353118, 448902, 63872787/5000000, 81341/6250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨448902, 570666, 130145597/10000000, 26509119/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨570666, 785880, 16568199/1250000, 27149119/2000000, ⟨45306569866588, 45306569866588, 31444473/1000000, 314444733/10000000, 31444473/1000000, 32772073/1000000⟩⟩,
⟨785880, 1082257, 16968199/1250000, 69472797/5000000, ⟨38607715097683, 38607715097683, 312844731/10000000, 156422367/5000000, 312844731/10000000, 326120731/10000000⟩⟩,
⟨1082257, 1490407, 138945591/10000000, 142145599/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1490407, 2052481, 35536399/2500000, 90841/6250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2052481, 2826528, 145345597/10000000, 74272799/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2826528, 4216685, 29709119/2000000, 95341/6250, ⟨19559318646912, 19559318646912, 38255591/1250000, 306044731/10000000, 38255591/1250000, 39915091/1250000⟩⟩,
⟨4216685, 6290555, 152545597/10000000, 97841/6250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6290555, 9384406, 156545597/10000000, 160545601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9384406, 13999889, 80272799/5000000, 164545601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨13999889, 22624863, 82272799/5000000, 169345601/10000000, ⟨8443963015470, 8443963015470, 297644727/10000000, 29764473/1000000, 297644727/10000000, 310920727/10000000⟩⟩,
⟨22624863, 42907620, 84672799/5000000, 175745601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨42907620, 167176383, 87872799/5000000, 189345601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨167176383, 1570343151, 94672799/5000000, 211745601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1570343151, 108994144767, 105872799/5000000, 254145601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨108994144767, 1123879011978382, 127072799/5000000, 173277813/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨38231753/1000000,[]⟩,⟨171920321/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2476 bins2 (restrictWindow PackedActualS8Row220.row (221) (443/2)) (443/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨43751661628337416, 1215544780227938, 191586529/5000000, 383173061/10000000, 173669843/5000000, 393205619/10000000⟩, ⟨30429649, 30429649, 86154639/5000000, 172309281/10000000, 86154639/5000000, 92792639/5000000⟩, 0, 1/20, 1504383034230548754066029285401483658998706746151009517176519728249/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2520, 2957, 3916007/500000, 79919307/10000000, ⟨804579363641478, 804579363641478, 171606703/5000000, 343213409/10000000, 171606703/5000000, 178244703/5000000⟩⟩,
⟨2957, 3760, 9989913/1250000, 5145109/625000, ⟨713510928072408, 713510928072408, 342012187/10000000, 34201219/1000000, 342012187/10000000, 355288187/10000000⟩⟩,
⟨3760, 4780, 82321741/10000000, 2118049/250000, ⟨632820592877547, 632820592877547, 340812079/10000000, 170406041/5000000, 340812079/10000000, 354088079/10000000⟩⟩,
⟨4780, 6002, 84721957/10000000, 43499241/5000000, ⟨564737407792411, 564737407792411, 169836909/5000000, 339673821/10000000, 169836909/5000000, 176474909/5000000⟩⟩,
⟨6002, 7131, 86998479/10000000, 88722069/10000000, ⟨518106848967609, 518106848967609, 13552481/400000, 84703007/2500000, 13552481/400000, 14083521/400000⟩⟩,
⟨7131, 9065, 44361033/5000000, 91121763/10000000, ⟨459526591000720, 459526591000720, 168806089/5000000, 337612181/10000000, 168806089/5000000, 175444089/5000000⟩⟩,
⟨9065, 11524, 569511/62500, 5845117/625000, ⟨407561288679208, 407561288679208, 336412123/10000000, 168206063/5000000, 336412123/10000000, 349688123/10000000⟩⟩,
⟨11524, 14650, 93521869/10000000, 47960979/5000000, ⟨361472896584507, 361472896584507, 4190151/125000, 335212083/10000000, 4190151/125000, 4356101/125000⟩⟩,
⟨14650, 18624, 19184391/2000000, 19664413/2000000, ⟨320595978322538, 320595978322538, 334012027/10000000, 33401203/1000000, 334012027/10000000, 347288027/10000000⟩⟩,
⟨18624, 23676, 49161031/5000000, 100722173/10000000, ⟨284341588904276, 284341588904276, 332811973/10000000, 41601497/1250000, 332811973/10000000, 346087973/10000000⟩⟩,
⟨23676, 30098, 10072217/1000000, 51561071/5000000, ⟨252188763715511, 252188763715511, 82902997/2500000, 331611991/10000000, 82902997/2500000, 86221997/2500000⟩⟩,
⟨30098, 38263, 103122139/10000000, 26380597/2500000, ⟨223668612002652, 223668612002652, 66082373/2000000, 82602967/2500000, 66082373/2000000, 68737573/2000000⟩⟩,
⟨38263, 48641, 21104477/2000000, 53961111/5000000, ⟨198377907102681, 198377907102681, 82302987/2500000, 329211951/10000000, 82302987/2500000, 85621987/2500000⟩⟩,
⟨48641, 59868, 107922219/10000000, 859367/78125, ⟨178812212381372, 178812212381372, 328173571/10000000, 164086787/5000000, 328173571/10000000, 341449571/10000000⟩⟩,
⟨59868, 72565, 109998973/10000000, 111922381/10000000, ⟨162416800817838, 162416800817838, 81802967/2500000, 327211871/10000000, 81802967/2500000, 85121967/2500000⟩⟩,
⟨72565, 89997, 55961189/5000000, 57037659/5000000, ⟨145841302803077, 145841302803077, 1630677/50000, 326135403/10000000, 1630677/50000, 1697057/50000⟩⟩,
⟨89997, 108254, 22815063/2000000, 115922357/10000000, ⟨132975788832741, 132975788832741, 8130297/250000, 325211883/10000000, 8130297/250000, 8462197/250000⟩⟩,
⟨108254, 137618, 57961177/5000000, 29580593/2500000, ⟨117938861368934, 117938861368934, 324011873/10000000, 81002969/2500000, 324011873/10000000, 337287873/10000000⟩⟩,
⟨137618, 174947, 118322369/10000000, 24144477/2000000, ⟨104602316347012, 104602316347012, 322811867/10000000, 32281187/1000000, 322811867/10000000, 336087867/10000000⟩⟩,
⟨174947, 222401, 60361191/5000000, 984979/80000, ⟨92773979046279, 92773979046279, 10050371/312500, 514579/16000, 10050371/312500, 5232623/156250⟩⟩,
⟨222401, 282727, 30780593/2500000, 31380593/2500000, ⟨82283149984940, 82283149984940, 320411873/10000000, 80102969/2500000, 320411873/10000000, 333687873/10000000⟩⟩,
⟨282727, 359417, 125522369/10000000, 127922387/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨359417, 456909, 7995149/625000, 130322397/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨456909, 580845, 65161197/5000000, 66361197/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨580845, 799898, 132722391/10000000, 33980599/2500000, ⟨48918963448091, 48918963448091, 315211861/10000000, 39401483/1250000, 315211861/10000000, 328487861/10000000⟩⟩,
⟨799898, 1101562, 135922393/10000000, 139122399/10000000, ⟨41685986029365, 41685986029365, 15680593/500000, 313611863/10000000, 15680593/500000, 16344393/500000⟩⟩,
⟨1101562, 1516992, 34780599/2500000, 142322401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1516992, 2089091, 71161199/5000000, 72761199/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2089091, 2876946, 29104479/2000000, 185903/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2876946, 4291899, 148722397/10000000, 190903/12500, ⟨21118827601174, 21118827601174, 306811859/10000000, 153405931/5000000, 306811859/10000000, 320087859/10000000⟩⟩,
⟨4291899, 6402761, 152722397/10000000, 195903/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6402761, 9551798, 156722397/10000000, 160722401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9551798, 14249608, 80361199/5000000, 164722401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨14249608, 23028427, 82361199/5000000, 169522401/10000000, ⟨9117219584797, 9117219584797, 298411859/10000000, 149205931/5000000, 298411859/10000000, 311687859/10000000⟩⟩,
⟨23028427, 43672972, 84761199/5000000, 175922401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨43672972, 170158344, 87961199/5000000, 189522401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨170158344, 1598353701, 94761199/5000000, 211922401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1598353701, 120178022351, 105961199/5000000, 255122401/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨120178022351, 1215544780227938, 127561199/5000000, 347339689/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨383173061/10000000,[]⟩,⟨172309281/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2520 bins3 (restrictWindow PackedActualS8Row220.row (443/2) (222)) (222) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1)) (.split (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job8 entry :=
  priceJob pe _ _ _ 222 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 31).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row220.row 220 222) 222 entry=true
    exact (windowNode PackedActualS8Row220.row (220) (221) (222) entry (.split (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1)) (.split (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3)) (by decide +kernel) (windowNode PackedActualS8Row220.row (220) (441/2) (221) entry (.leaf rules0 v0 2390 bins0) (.leaf rules1 v1 2432 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row220.row (221) (443/2) (222) entry (.leaf rules2 v2 2476 bins2) (.leaf rules3 v3 2520 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon220J8K78End83MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon220J55K10End11PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 72941619496055794773606284695068183170205681110576267196423120655552927714290213778255633669407410927463093/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 70231936133630178293887555657064043248942589217712451124556262404958425977179951671382497370178026101683919/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 270491655499643904311817456015596494972872634123792085379403303526558262859494208195504816355266659588576573/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 53083981281069814647318563742035363188563398611074875351381724581892728949444209741732208907073007163847891/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 130221626589728578590220463358989839551054267307505968591327798045296004233103474830937308208390737078754897/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨7210, 19, 102151159/10000000, 22208061/2500000, 88832241/10000000, 0, 524288/524287, 63889978190923486285474854434919280391330377567763400701074890903601604127785745925172784174900875236721701/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7210, 88832241/10000000, 22208061/2500000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5))))
private def physicalStep : AbelStep := (priorityStep (2609/3200) (2611/3200) 1553244975004000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (441/2) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 221 (885/4)) (885/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (885/4) (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (443/2) (887/4)) (887/4) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (887/4) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job55 (priorityStep (2609/3200) (2611/3200) 1553244975004000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5))) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (by decide +kernel) (S8FlexTree.windowNode row 221 (885/4) (443/2) physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3) (S8FlexTree.windowNode row (443/2) (887/4) 222 physicalStep (.leaf base4 q4 s4) (.leaf base5 q5 s5) (by decide +kernel) leafCheck4 leafCheck5))))
end ClosedCusp.SimplifiedKeptCoupon220J55K10End11PureD3

namespace ClosedCusp.SimplifiedKeptCoupon220J55K12End13PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 31339166976904917368283799939578063976185787064462475763117446879673023456892846500773094494662066251263209/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 3844256590176565801941068147576401183352981712685033707166316044588067650739218642232051269644672768021759/125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 301798627732647664330613537824794366043701281525827025054036607416453206523099419522928959594928557893995273/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 296163931714577142984927565185383343894654180143200632471583248827813510247016359579328712054398825026772769/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 58126887526035081205461796887707671206151119751238148370132662158898935190906877581852820158495288383919733/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 142604090659515643505805227974680306361329797588697943795731138850459893237507813893171559581806297200718397/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 279883235292361091090805819402674771330024959173896887271045372721147808340479240979565169741901135662806517/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private def q7 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 4291526688255238420046057775112951767972583312703015245176203507994682497503234701553223913163927629635131/156250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base7 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s7 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3))) (.split (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7))))
private def physicalStep : AbelStep := (priorityStep (2611/3200) (2613/3200) 1551231979759000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (881/4)) (881/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (881/4) (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (441/2) (883/4)) (883/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (883/4) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row 221 (885/4)) (885/4) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (885/4) (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (443/2) (887/4)) (887/4) physicalStep = true := by decide +kernel
private theorem leafCheck7 : S8FlexTree.check base7 q7 s7 (H25.restrictWindow row (887/4) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job55 (priorityStep (2611/3200) (2613/3200) 1551231979759000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3))) (.split (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7))) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 220 (881/4) (441/2) physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row (441/2) (883/4) 221 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7)) (by decide +kernel) (S8FlexTree.windowNode row 221 (885/4) (443/2) physicalStep (.leaf base4 q4 s4) (.leaf base5 q5 s5) (by decide +kernel) leafCheck4 leafCheck5) (S8FlexTree.windowNode row (443/2) (887/4) 222 physicalStep (.leaf base6 q6 s6) (.leaf base7 q7 s7) (by decide +kernel) leafCheck6 leafCheck7))))
end ClosedCusp.SimplifiedKeptCoupon220J55K12End13PureD3

namespace ClosedCusp.SimplifiedKeptCoupon220J55K14End15PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 168309840388763858881754898598674459212155241134959994321020026483172832559406557736376001894615912092214517/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 324220065384524330457206684499426611787021140149825711213723393211098747284279658682687843716804364468964541/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 318192604633281253547866522691857922558235756798883562803718749597079009787933149406221960982064010532955313/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 156138599138263479266302416194430604711183990314698457421885529975118034665318981872623854979981514772057027/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 306471763150580676848246158179782707514104889634951922103307719995885844620189687778210334186414989241833509/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 150387127409561024884834738034530889301144275274575712221797632954431291399791878790291722342493226859810343/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 147591333426612222963050314336791522533927837772561086323896196671813836683269319331176139728591845703282543/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))))
private def physicalStep : AbelStep := (priorityStep (2613/3200) (523/640) 1549587059654000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (441/2) (883/4)) (883/4) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (883/4) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row 221 (885/4)) (885/4) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (885/4) (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (443/2) (887/4)) (887/4) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (887/4) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job55 (priorityStep (2613/3200) (523/640) 1549587059654000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2)) (by decide +kernel) leafCheck0 (S8FlexTree.windowNode row (441/2) (883/4) 221 physicalStep (.leaf base1 q1 s1) (.leaf base2 q2 s2) (by decide +kernel) leafCheck1 leafCheck2)) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6)) (by decide +kernel) (S8FlexTree.windowNode row 221 (885/4) (443/2) physicalStep (.leaf base3 q3 s3) (.leaf base4 q4 s4) (by decide +kernel) leafCheck3 leafCheck4) (S8FlexTree.windowNode row (443/2) (887/4) 222 physicalStep (.leaf base5 q5 s5) (.leaf base6 q6 s6) (by decide +kernel) leafCheck5 leafCheck6))))
end ClosedCusp.SimplifiedKeptCoupon220J55K14End15PureD3

namespace ClosedCusp.SimplifiedKeptCoupon220J55K16End17PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 90392327251606113565116306457162223036009605447599245522352857751293635906648277391967651627963832837239789/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 348307252381100934854335584137964777266975515704610227905107318557162256491399099661433743767917304136310477/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 67106327356515946393055841211030799343469838114084441341284648029280835099752313692205455747930331383429509/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 329320642816911472192662156783688113518103501572125719421532717856444920415839003559595346363111177086997923/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 323224619965178930470935878934303047144553588583112980509898654467265294538786606449244921512771231907753017/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 317241440008112745832154035052443777419497630726680919122285947408219010450539266464028278586234962907458973/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5))))
private def physicalStep : AbelStep := (priorityStep (523/640) (2617/3200) 1548356953423000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (441/2) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 221 (885/4)) (885/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (885/4) (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (443/2) (887/4)) (887/4) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (887/4) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job55 (priorityStep (523/640) (2617/3200) 1548356953423000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5))) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (by decide +kernel) (S8FlexTree.windowNode row 221 (885/4) (443/2) physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3) (S8FlexTree.windowNode row (443/2) (887/4) 222 physicalStep (.leaf base4 q4 s4) (.leaf base5 q5 s5) (by decide +kernel) leafCheck4 leafCheck5))))
end ClosedCusp.SimplifiedKeptCoupon220J55K16End17PureD3

namespace ClosedCusp.SimplifiedKeptCoupon220J55K18End19PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 194184078770166158121327969125359840899676624634918645099855607297816806956037507901842243290486097095987163/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 381210083864686531448829842047797013169213354442967843853824717451025025124563151949246122771650953133229229/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 74836788350769789356799270270060145660352568166334232112468849980342120208665514171954371643706481678197741/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 367287299556710415203305007109265791340060318313047491397921181146562089185823935857726967504800207785318391/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 45064721305037510171903835668858953019910134619593301866480479001535132274753583286908077354848258431243261/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 70774602312747066365787028644631997967422570938002925455309934536590076779618578727046050955402842214881707/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 347350723267396801537935551299364553950722864190094666650885410558065548560967842809827288414683844253600689/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private def q7 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 340948648277047821566314118951086822170979196678617035182224986077797121925898541360723786080251659011455021/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base7 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s7 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3))) (.split (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7))))
private def physicalStep : AbelStep := (priorityStep (2617/3200) (2619/3200) 1546178240915000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (881/4)) (881/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (881/4) (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (441/2) (883/4)) (883/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (883/4) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row 221 (885/4)) (885/4) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (885/4) (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (443/2) (887/4)) (887/4) physicalStep = true := by decide +kernel
private theorem leafCheck7 : S8FlexTree.check base7 q7 s7 (H25.restrictWindow row (887/4) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job55 (priorityStep (2617/3200) (2619/3200) 1546178240915000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3))) (.split (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7))) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 220 (881/4) (441/2) physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row (441/2) (883/4) 221 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7)) (by decide +kernel) (S8FlexTree.windowNode row 221 (885/4) (443/2) physicalStep (.leaf base4 q4 s4) (.leaf base5 q5 s5) (by decide +kernel) leafCheck4 leafCheck5) (S8FlexTree.windowNode row (443/2) (887/4) 222 physicalStep (.leaf base6 q6 s6) (.leaf base7 q7 s7) (by decide +kernel) leafCheck6 leafCheck7))))
end ClosedCusp.SimplifiedKeptCoupon220J55K18End19PureD3

namespace ClosedCusp.SimplifiedKeptCoupon220J55K20End21PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 417153287168498048320991344825888761448787809046549195949355852231187024486758654286152007408121733687083513/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 100495770120551280072878389310095708268160706924045973464691042843790951480349319519884096839466081826254721/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 78921225699626058072255033672712977858687447621338407823635188453932450725695243153417410497366748796729419/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 387364553904840332243611009008733720799403810686840681945724709618828447572997430006012629549042900017280541/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 380255872337793456341711893069243252015686350795085330456525921044723993418390369023998014844994469100468529/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 373277645024013353216848303680114230700932014595127004095737616843242509914003820962731731834242506556398489/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 73285495589084035005096423323914096083466499353432575949118357795257677125071864323372480717099582403623153/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))))
private def physicalStep : AbelStep := (priorityStep (2619/3200) (2621/3200) 1544749164144000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (441/2) (883/4)) (883/4) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (883/4) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row 221 (885/4)) (885/4) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (885/4) (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (443/2) (887/4)) (887/4) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (887/4) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job55 (priorityStep (2619/3200) (2621/3200) 1544749164144000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2)) (by decide +kernel) leafCheck0 (S8FlexTree.windowNode row (441/2) (883/4) 221 physicalStep (.leaf base1 q1 s1) (.leaf base2 q2 s2) (by decide +kernel) leafCheck1 leafCheck2)) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6)) (by decide +kernel) (S8FlexTree.windowNode row 221 (885/4) (443/2) physicalStep (.leaf base3 q3 s3) (.leaf base4 q4 s4) (by decide +kernel) leafCheck3 leafCheck4) (S8FlexTree.windowNode row (443/2) (887/4) 222 physicalStep (.leaf base5 q5 s5) (.leaf base6 q6 s6) (by decide +kernel) leafCheck5 leafCheck6))))
end ClosedCusp.SimplifiedKeptCoupon220J55K20End21PureD3

namespace ClosedCusp.SimplifiedKeptCoupon220J55K22End23PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 448071917372401026371621768028657020316491629536057280506015738625791575052561725798023579300838593427654091/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 86369498507374601198105795355773688668155138709082009685751472293887560630269987684784472157071795761506071/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 105989232976622533744655888647505522061151016347175580960392819078073910270170017283076719894695631989735447/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 83242108947161423962406099477253964310544528884230803757491915886446082080426454300964641427694065169661793/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 16344227869588032950380013755417997985509334072131233410420472402346623939559340488884639694619028796905503/400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 200569900882874839808783828623705837076828864789485325227828802762118587642273436811911080234810431718937249/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 78762064182954087595849863767086116644591490446851135816507836191013606869467356467122971069083459759360987/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))))
private def physicalStep : AbelStep := (priorityStep (2621/3200) (2623/3200) 1542974003825000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (441/2) (883/4)) (883/4) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (883/4) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row 221 (885/4)) (885/4) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (885/4) (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (443/2) (887/4)) (887/4) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (887/4) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job55 (priorityStep (2621/3200) (2623/3200) 1542974003825000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2)) (by decide +kernel) leafCheck0 (S8FlexTree.windowNode row (441/2) (883/4) 221 physicalStep (.leaf base1 q1 s1) (.leaf base2 q2 s2) (by decide +kernel) leafCheck1 leafCheck2)) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6)) (by decide +kernel) (S8FlexTree.windowNode row 221 (885/4) (443/2) physicalStep (.leaf base3 q3 s3) (.leaf base4 q4 s4) (by decide +kernel) leafCheck3 leafCheck4) (S8FlexTree.windowNode row (443/2) (887/4) 222 physicalStep (.leaf base5 q5 s5) (.leaf base6 q6 s6) (by decide +kernel) leafCheck5 leafCheck6))))
end ClosedCusp.SimplifiedKeptCoupon220J55K22End23PureD3

namespace ClosedCusp.SimplifiedKeptCoupon220J55K24End25PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 481282179269235083968754374114274284454750872401821480437697969033083165251131830914510182678023221731840657/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 9278612253365235067024687224125604175240437055116487054401639264070604884659586094234268370905681231191001/200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 455490848040430159339437250423586385101168388305662698353382636019199791927324335611080750696441417491726093/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 44720461849958824710812146346479817285248754570066718222549145792411744846619689566652864408371366527623383/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 439069130955646846038595912855709138665389179080952986635338675183415214695591926240549696825060238212005189/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 431081643130043969180733205923373052155095428667653528886067625793960981040735374354769963994325595176120261/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 423239462631388200214636427724084703016569516353797066652084983977130544103164791617158256335773568501759509/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))))
private def physicalStep : AbelStep := (priorityStep (2623/3200) (105/128) 1541017411462000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (441/2) (883/4)) (883/4) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (883/4) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row 221 (885/4)) (885/4) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (885/4) (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (443/2) (887/4)) (887/4) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (887/4) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job55 (priorityStep (2623/3200) (105/128) 1541017411462000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2)) (by decide +kernel) leafCheck0 (S8FlexTree.windowNode row (441/2) (883/4) 221 physicalStep (.leaf base1 q1 s1) (.leaf base2 q2 s2) (by decide +kernel) leafCheck1 leafCheck2)) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6)) (by decide +kernel) (S8FlexTree.windowNode row 221 (885/4) (443/2) physicalStep (.leaf base3 q3 s3) (.leaf base4 q4 s4) (by decide +kernel) leafCheck3 leafCheck4) (S8FlexTree.windowNode row (443/2) (887/4) 222 physicalStep (.leaf base5 q5 s5) (.leaf base6 q6 s6) (by decide +kernel) leafCheck5 leafCheck6))))
end ClosedCusp.SimplifiedKeptCoupon220J55K24End25PureD3

namespace ClosedCusp.SimplifiedKeptCoupon220J55K26End27PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 258476962181084397200578666040463190814961601459456305402441328044242394860132328260705197814803793619693299/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 498397274710055925606688724597504624409085127083862555963291973162957917290659547253272777889428111776834919/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 480506737123416068190851631934255789515377302965772251039918982099618242286278528762384756665662007012583519/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 471803754319551487844639456775133273151227586087413857073686991749147261389046277555531373422843002849180251/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 231629200375654846889263686424152876157231135051115704027997130750836354889127296847519513852410747176555271/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 113716955355821186046920108825812058419883751948234933043694292370161233058747665124828358737445996503691937/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5))))
private def physicalStep : AbelStep := (priorityStep (105/128) (2627/3200) 1539853433494000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (441/2) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 221 (885/4)) (885/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (885/4) (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (443/2) (887/4)) (887/4) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (887/4) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job55 (priorityStep (105/128) (2627/3200) 1539853433494000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5))) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (by decide +kernel) (S8FlexTree.windowNode row 221 (885/4) (443/2) physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3) (S8FlexTree.windowNode row (443/2) (887/4) 222 physicalStep (.leaf base4 q4 s4) (.leaf base5 q5 s5) (by decide +kernel) leafCheck4 leafCheck5))))
end ClosedCusp.SimplifiedKeptCoupon220J55K26End27PureD3

namespace ClosedCusp.SimplifiedKeptCoupon220J55K28End29PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 555269593233679423998152944317482835137927322738413410600801033139179926607830733308497710703060810635058057/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 545256798927569118615067346502844699902189466211205177285622446952712890292764680476406764857862188808413241/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 107084911689598619246991735246810943906594935655571857362865631494379719404939647950269157018740652577500949/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 262884807996048787134451805919925085434104521098678334769430340221219424509341910019733716361035131713122689/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 516288774466680214076221210271407201565072780129324942933883514541565614432530476922193025971996986528149767/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 126744723607379848607279614521743167492254455026218222483843896225857439729159942332056308401655120322772179/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 248918446524896882679910054646477760212673852961976385861319357857506685562914790161784361527303721679946221/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private def q7 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 488859743087247840506519378069938156514165232882106026757882698669019572899360157033181739989698360295952781/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base7 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s7 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3))) (.split (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7))))
private def physicalStep : AbelStep := (priorityStep (2627/3200) (2629/3200) 1537470950964000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (881/4)) (881/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (881/4) (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (441/2) (883/4)) (883/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (883/4) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row 221 (885/4)) (885/4) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (885/4) (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (443/2) (887/4)) (887/4) physicalStep = true := by decide +kernel
private theorem leafCheck7 : S8FlexTree.check base7 q7 s7 (H25.restrictWindow row (887/4) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job55 (priorityStep (2627/3200) (2629/3200) 1537470950964000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3))) (.split (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7))) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 220 (881/4) (441/2) physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row (441/2) (883/4) 221 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7)) (by decide +kernel) (S8FlexTree.windowNode row 221 (885/4) (443/2) physicalStep (.leaf base4 q4 s4) (.leaf base5 q5 s5) (by decide +kernel) leafCheck4 leafCheck5) (S8FlexTree.windowNode row (443/2) (887/4) 222 physicalStep (.leaf base6 q6 s6) (.leaf base7 q7 s7) (by decide +kernel) leafCheck6 leafCheck7))))
end ClosedCusp.SimplifiedKeptCoupon220J55K28End29PureD3

namespace ClosedCusp.SimplifiedKeptCoupon220J55K30End31PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 119285029724966744484846311349282920488301185138108423854660327350176776376161004699811143083633438357927117/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 575202699404820661668017804911156265932168384292860635562857472144697642032336812056610038526092238997444061/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 35304772466097286571278408255550092807220656527425111165096824559912415910153643457054623797749558417104967/625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 69341925421287936864071536997620232581210898774588392914876293518841204577744744386835138907825570442823863/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 544776503034975086340238768227275465204905299030570211395481711740830372173794665901809925502697529757961123/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 66874548761426622685062874547237098331225416189933998213984784848813829132816485107975092972446821046981181/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 262695927427387323797594518778470846068266643734024880662653342080297161184701797339374130252132224266148959/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))))
private def physicalStep : AbelStep := (priorityStep (2629/3200) (2631/3200) 1535768429259000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (441/2) (883/4)) (883/4) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (883/4) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row 221 (885/4)) (885/4) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (885/4) (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (443/2) (887/4)) (887/4) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (887/4) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job55 (priorityStep (2629/3200) (2631/3200) 1535768429259000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2)) (by decide +kernel) leafCheck0 (S8FlexTree.windowNode row (441/2) (883/4) 221 physicalStep (.leaf base1 q1 s1) (.leaf base2 q2 s2) (by decide +kernel) leafCheck1 leafCheck2)) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6)) (by decide +kernel) (S8FlexTree.windowNode row 221 (885/4) (443/2) physicalStep (.leaf base3 q3 s3) (.leaf base4 q4 s4) (by decide +kernel) leafCheck3 leafCheck4) (S8FlexTree.windowNode row (443/2) (887/4) 222 physicalStep (.leaf base5 q5 s5) (.leaf base6 q6 s6) (by decide +kernel) leafCheck5 leafCheck6))))
end ClosedCusp.SimplifiedKeptCoupon220J55K30End31PureD3

namespace ClosedCusp.SimplifiedKeptCoupon220J55K32End33PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 640631077672662027169370991791317345473349121849988443789693362356210033895721837103451052627627018979599991/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 308968033107811939771752477039028339157141414119199161666233797275144377054089486451267143425583482631682771/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 119209009752457899132981349254763222926455396768202235366340647500245115473784848001607180539373030478944567/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 585392097225216476458929139877673719411694637225965805482223945725573335128088202285898929530364276184033137/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 574929543002384863917883004773320117732208117836843063649087349853802897334228550525991780346878299345930011/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 14116349579355601024152150208051454790993454467620296539923831067808068787880514323855050438430601839348583/250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5))))
private def physicalStep : AbelStep := (priorityStep (2631/3200) (2633/3200) 1534408768091000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (441/2) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 221 (885/4)) (885/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (885/4) (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (443/2) (887/4)) (887/4) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (887/4) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job55 (priorityStep (2631/3200) (2633/3200) 1534408768091000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5))) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (by decide +kernel) (S8FlexTree.windowNode row 221 (885/4) (443/2) physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3) (S8FlexTree.windowNode row (443/2) (887/4) 222 physicalStep (.leaf base4 q4 s4) (.leaf base5 q5 s5) (by decide +kernel) leafCheck4 leafCheck5))))
end ClosedCusp.SimplifiedKeptCoupon220J55K32End33PureD3

namespace ClosedCusp.SimplifiedKeptCoupon220J55K34End35PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 13762269368630977261355028200840014162942771679569184150426628292389294545321698871534862357444265286158129/200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 168967478798533654060564730336102272298713894821304150797956327600735324925348193026905668006089138246344563/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 165961052653762876915246561842204950897452351459568678894070817756288322091650988125213251628417510640027613/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 163008119632214577804879480636983426924326665989188580633870726698570942058888028825338922880988172163502477/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 32021545586922274942815558058726426035690675555256671986819338826286502195838858464592957957882720175002109/500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 629035770787886696628148631089089681772752069789908102047209862362801374453987589413897341168990265527129877/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 308921691378562353091826520485421416836107292261642556933730192764236296510951736465374495336148663177695137/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private def q7 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 303425070039051795394985948178790851628311736105416062325111621052736065224885614096396673137515383500393543/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base7 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s7 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3))) (.split (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7))))
private def physicalStep : AbelStep := (priorityStep (2633/3200) (527/640) 1532169423164000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (881/4)) (881/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (881/4) (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (441/2) (883/4)) (883/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (883/4) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row 221 (885/4)) (885/4) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (885/4) (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (443/2) (887/4)) (887/4) physicalStep = true := by decide +kernel
private theorem leafCheck7 : S8FlexTree.check base7 q7 s7 (H25.restrictWindow row (887/4) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job55 (priorityStep (2633/3200) (527/640) 1532169423164000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3))) (.split (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7))) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 220 (881/4) (441/2) physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row (441/2) (883/4) 221 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7)) (by decide +kernel) (S8FlexTree.windowNode row 221 (885/4) (443/2) physicalStep (.leaf base4 q4 s4) (.leaf base5 q5 s5) (by decide +kernel) leafCheck4 leafCheck5) (S8FlexTree.windowNode row (443/2) (887/4) 222 physicalStep (.leaf base6 q6 s6) (.leaf base7 q7 s7) (by decide +kernel) leafCheck6 leafCheck7))))
end ClosedCusp.SimplifiedKeptCoupon220J55K34End35PureD3

namespace ClosedCusp.SimplifiedKeptCoupon220J55K36End37PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 739115166184361551847126152739907412328566144246268978681233417303886799116120599579688625489976594702974019/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 713162995430899360329547760436880504661959777486126652014559919310815537946545683461316015010727304478018597/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 175132663393105954423288601050628883610536080731096460971491795032676123356023268513543776168314982717429799/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 43007629368978959127416787458560765328122088491813119021493933322092419431917025981271519817798654679012411/625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 675933280968908347597011148929866898472700980028716175726870670167597518287520322336289447823876893175710763/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 41497524594851037885427722314159453297489553093233589625108230035856315984789390169914744600308522228562219/625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 652199583260860718799344623902460361900375201282257138756781548094297436604330369610261386324996758262219697/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))))
private def physicalStep : AbelStep := (priorityStep (527/640) (2637/3200) 1530700867366000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (441/2) (883/4)) (883/4) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (883/4) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row 221 (885/4)) (885/4) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (885/4) (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (443/2) (887/4)) (887/4) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (887/4) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job55 (priorityStep (527/640) (2637/3200) 1530700867366000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2)) (by decide +kernel) leafCheck0 (S8FlexTree.windowNode row (441/2) (883/4) 221 physicalStep (.leaf base1 q1 s1) (.leaf base2 q2 s2) (by decide +kernel) leafCheck1 leafCheck2)) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6)) (by decide +kernel) (S8FlexTree.windowNode row 221 (885/4) (443/2) physicalStep (.leaf base3 q3 s3) (.leaf base4 q4 s4) (by decide +kernel) leafCheck3 leafCheck4) (S8FlexTree.windowNode row (443/2) (887/4) 222 physicalStep (.leaf base5 q5 s5) (.leaf base6 q6 s6) (by decide +kernel) leafCheck5 leafCheck6))))
end ClosedCusp.SimplifiedKeptCoupon220J55K36End37PureD3

namespace ClosedCusp.SimplifiedKeptCoupon220J55K38End39PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 99237126932155009829143819651230856921213564708075301538355005152876924630366551436715942830378479546170513/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 383072903189706123908997610808278057301374308456764161007185002711861221710049895247044254484813468388760407/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 752636122822963792223580377951366545785074821058868298366471328055434753305974543225887587693951053545628977/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 739364659652603298025963618956484493954461277093139423441696791441017504287113767768333169408155160649567947/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 726327216255332631008020450856484304797292599480507797968191790180211392539102349006683124537930457641562247/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 713519666088848654394056136518920355108197750178133474924653756072035971264955594543923150424207438739605019/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 35046897768771599375228747072375134000402461592322644988243002413304594245692186710953977315792746039899417/500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))))
private def physicalStep : AbelStep := (priorityStep (2637/3200) (2639/3200) 1528840259474000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (441/2) (883/4)) (883/4) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (883/4) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row 221 (885/4)) (885/4) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (885/4) (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (443/2) (887/4)) (887/4) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (887/4) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job55 (priorityStep (2637/3200) (2639/3200) 1528840259474000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2)) (by decide +kernel) leafCheck0 (S8FlexTree.windowNode row (441/2) (883/4) 221 physicalStep (.leaf base1 q1 s1) (.leaf base2 q2 s2) (by decide +kernel) leafCheck1 leafCheck2)) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6)) (by decide +kernel) (S8FlexTree.windowNode row 221 (885/4) (443/2) physicalStep (.leaf base3 q3 s3) (.leaf base4 q4 s4) (by decide +kernel) leafCheck3 leafCheck4) (S8FlexTree.windowNode row (443/2) (887/4) 222 physicalStep (.leaf base5 q5 s5) (.leaf base6 q6 s6) (by decide +kernel) leafCheck5 leafCheck6))))
end ClosedCusp.SimplifiedKeptCoupon220J55K38End39PureD3

namespace ClosedCusp.SimplifiedKeptCoupon220J55K40End41PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨3700, 15, 95480767/10000000, 41080441/5000000, 82160879/10000000, 0, 524288/524287, 13324049907659726325444387574163729703363022975743932413551446657923949844074733556881219989008044146672003/156250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3700, 82160879/10000000, 41080441/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨3700, 15, 95480767/10000000, 41080441/5000000, 82160879/10000000, 0, 524288/524287, 837770648918042103976049737175617881165263259005287117453517377273499648487171727232487726840993522235431171/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3700, 82160879/10000000, 41080441/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨3700, 15, 95480767/10000000, 41080441/5000000, 82160879/10000000, 0, 524288/524287, 20576621347203445412739952450344738919980077102957294818760770250469126440419550539379357421593148336440593/250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3700, 82160879/10000000, 41080441/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 161723439363933653216212621872447231589771067669042987531512118329894949388582308801434126786352292213002417/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 397211573245821061916897136570412636050281267662449841280950796952191860736674575850650784530021026769562079/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 780478251221790525991853384650404588466310165638321785590415867554727891153246321958941778250348716568910129/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 383389068735192626832747952533456764443758819235249470598503190739771094147164073428528333673198327002003583/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private def q7 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 753318508468564770145782567858808235558457209962413743424929458672018417251086597062707111541244312929003977/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base7 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s7 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3))) (.split (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7))))
private def physicalStep : AbelStep := (priorityStep (2639/3200) (2641/3200) 1526822987288000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (881/4)) (881/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (881/4) (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (441/2) (883/4)) (883/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (883/4) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row 221 (885/4)) (885/4) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (885/4) (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (443/2) (887/4)) (887/4) physicalStep = true := by decide +kernel
private theorem leafCheck7 : S8FlexTree.check base7 q7 s7 (H25.restrictWindow row (887/4) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job55 (priorityStep (2639/3200) (2641/3200) 1526822987288000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3))) (.split (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7))) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 220 (881/4) (441/2) physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row (441/2) (883/4) 221 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7)) (by decide +kernel) (S8FlexTree.windowNode row 221 (885/4) (443/2) physicalStep (.leaf base4 q4 s4) (.leaf base5 q5 s5) (by decide +kernel) leafCheck4 leafCheck5) (S8FlexTree.windowNode row (443/2) (887/4) 222 physicalStep (.leaf base6 q6 s6) (.leaf base7 q7 s7) (by decide +kernel) leafCheck6 leafCheck7))))
end ClosedCusp.SimplifiedKeptCoupon220J55K40End41PureD3

namespace ClosedCusp.SimplifiedKeptCoupon220J55K42End43PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨3700, 15, 95480767/10000000, 41080441/5000000, 82160879/10000000, 0, 524288/524287, 36637705847468716802294505823308265907325974270287497125717840761188409418545829518048225176175939832327247/400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3700, 82160879/10000000, 41080441/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨3700, 15, 95480767/10000000, 41080441/5000000, 82160879/10000000, 0, 524288/524287, 884212571634726947378498076085717994497190148140973233295617902931938819987481097512570034231847384177796241/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3700, 82160879/10000000, 41080441/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨3700, 15, 95480767/10000000, 41080441/5000000, 82160879/10000000, 0, 524288/524287, 853581689958257655550910651975755855864783646286569127804676444637812084989401339828608104381794516581567391/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3700, 82160879/10000000, 41080441/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨3700, 15, 95480767/10000000, 41080441/5000000, 82160879/10000000, 0, 524288/524287, 209666623732878777785545090391653825362615333287596258314281349043251556177998278222227397328283057207547289/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3700, 82160879/10000000, 41080441/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨3700, 15, 95480767/10000000, 41080441/5000000, 82160879/10000000, 0, 524288/524287, 82401192293043358707258084563090442285743125805764471786918953421205810357983238519403827296473226376487547/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3700, 82160879/10000000, 41080441/5000000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 809613419917242680849843498340538260000094785424172626182292438240294496260749900446445116097549036780592461/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row220.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5))))
private def physicalStep : AbelStep := (priorityStep (2641/3200) (2643/3200) 1525620071688000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 220 (441/2)) (441/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (441/2) 221) 221 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 221 (885/4)) (885/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (885/4) (443/2)) (443/2) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (443/2) (887/4)) (887/4) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (887/4) 222) 222 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row220.row PackedActualS8Row220.job55 (priorityStep (2641/3200) (2643/3200) 1525620071688000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 222 certificate rfl rfl (S8RowBasis.geometry 31).1 (S8RowBasis.geometry 31).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 220 222) 222 physicalStep=true
      exact (S8FlexTree.windowNode row 220 221 222 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5))) (by decide +kernel) (S8FlexTree.windowNode row 220 (441/2) 221 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 221 (443/2) 222 physicalStep (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (by decide +kernel) (S8FlexTree.windowNode row 221 (885/4) (443/2) physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3) (S8FlexTree.windowNode row (443/2) (887/4) 222 physicalStep (.leaf base4 q4 s4) (.leaf base5 q5 s5) (by decide +kernel) leafCheck4 leafCheck5))))
end ClosedCusp.SimplifiedKeptCoupon220J55K42End43PureD3
