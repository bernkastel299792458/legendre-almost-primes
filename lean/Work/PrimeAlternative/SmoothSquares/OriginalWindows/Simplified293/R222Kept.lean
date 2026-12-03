import CofactorWindow
import FlexWindowJoin
import PrimeAlternative.SmoothSquares.OriginalWindows.Packs.R222Basis00
import S8.S8RawGeometry
import S9High.FlexTree

namespace ClosedCusp.SimplifiedKeptCoupon222J52K84End89PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨180626, 56, 26825029/2000000, 1513023/125000, 121041837/10000000, 0, 524288/524287, 353058592776814202730146722466582114134230859379751468675331088150022344949672290081144401781985318286463/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 180626, 121041837/10000000, 1513023/125000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨185443, 57, 134388443/10000000, 12130503/1000000, 121305027/10000000, 0, 524288/524287, 66990603676971426255546815112961077930062028853993288568819056913506580438779449280246642984209938692563/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 185443, 121305027/10000000, 12130503/1000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨190389, 57, 134651769/10000000, 15196031/1250000, 24313649/2000000, 0, 524288/524287, 79443983817757919095265699201109401649660801501652012147071323719922840461704123113133571891372290504851/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 190389, 24313649/2000000, 15196031/1250000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨195467, 58, 134915097/10000000, 12183147/1000000, 121831467/10000000, 0, 524288/524287, 2411837827867603633263530323721714933606560990908871803011377325100893763044787536559247517228242615199/80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 195467, 121831467/10000000, 12183147/1000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2423/3200) (2429/3200) 1684188438234000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (445/2) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 223 (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (447/2) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job52 (priorityStep (2423/3200) (2429/3200) 1684188438234000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon222J52K84End89PureD2

namespace ClosedCusp.SimplifiedKeptCoupon222J52K90End95PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨162098, 54, 66521207/5000000, 23991913/2000000, 59979781/5000000, 0, 524288/524287, 219189542815620705012809749953915002076647299699219629395849812846008055944559567505541545351431170109/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 162098, 59979781/5000000, 23991913/2000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨166381, 55, 66651659/5000000, 60110179/5000000, 24044071/2000000, 0, 524288/524287, 416100899764719162815450786182135192339842314165321219675597592423149500640099087056102411825062737605579/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 166381, 24044071/2000000, 60110179/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨170777, 55, 133564211/10000000, 6024057/500000, 120481137/10000000, 0, 524288/524287, 394954879144603790400197041319265463806372502225688250220125422672554364783153185307738877723238527354661/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 170777, 120481137/10000000, 6024057/500000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨175289, 55, 26765019/2000000, 24148383/2000000, 15092739/1250000, 0, 524288/524287, 74976697550200679690946232802858636516463394855510317642236230028817980037284236892312234448124057029887/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 175289, 15092739/1250000, 24148383/2000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2429/3200) (487/640) 1681543960852000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (445/2) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 223 (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (447/2) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job52 (priorityStep (2429/3200) (487/640) 1681543960852000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon222J52K90End95PureD2

namespace ClosedCusp.SimplifiedKeptCoupon222J52K96End101PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨145471, 52, 65979849/5000000, 59438661/5000000, 118877319/10000000, 0, 524288/524287, 544318214173500769633497091442553300384526210881647630888082207543687604988823970031409204193271165444093/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 145471, 118877319/10000000, 59438661/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨149278, 53, 132218149/10000000, 59567829/5000000, 23827131/2000000, 0, 524288/524287, 516908190945377443103624880551768793886955215022752701460750663672580912050552664430253958478554238677471/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 149278, 23827131/2000000, 59567829/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨153185, 53, 66238311/5000000, 59697009/5000000, 23878803/2000000, 0, 524288/524287, 98175688745647169115432100741678348286201542487447571327854915101154945686980845540251300963770338331051/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 153185, 23878803/2000000, 59697009/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨157194, 53, 66367539/5000000, 119652361/10000000, 59826179/5000000, 0, 524288/524287, 466159466493189083978617712566186034097671008257123264253879326824178122954363978995587868783069466987117/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 157194, 59826179/5000000, 119652361/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (487/640) (2441/3200) 1678856597672000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (445/2) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 223 (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (447/2) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job52 (priorityStep (487/640) (2441/3200) 1678856597672000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon222J52K96End101PureD2

namespace ClosedCusp.SimplifiedKeptCoupon222J53K0End5PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨125924, 50, 130516059/10000000, 5871717/500000, 117434337/10000000, 0, 524288/524287, 363212058830851898313604120412950952860809954759449451677340642850028288368124432555264338882022264731483/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 125924, 117434337/10000000, 5871717/500000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨129177, 50, 130771227/10000000, 11768939/1000000, 117689387/10000000, 0, 524288/524287, 34514620083519152398165143959775556412730701961866237433617676108134502349964350058860928840542707398973/500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 129177, 117689387/10000000, 11768939/1000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨132515, 50, 32756617/2500000, 117944513/10000000, 11794451/1000000, 0, 524288/524287, 655957846413042015741646897717532987377304653760272403218861267474071833000877521342246940631698122789801/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 132515, 11794451/1000000, 117944513/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨135939, 51, 131281689/10000000, 118199617/10000000, 59099807/5000000, 0, 524288/524287, 77916382830963079725696794031158976590812040639813231125648880451629895144710393395866963006782614728681/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 135939, 59099807/5000000, 118199617/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (24500242166666666666666708767/32083029333333333333333388800) (2449/3200) 1673273406076000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (445/2) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 223 (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (447/2) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job53 (priorityStep (24500242166666666666666708767/32083029333333333333333388800) (2449/3200) 1673273406076000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon222J53K0End5PureD2

namespace ClosedCusp.SimplifiedKeptCoupon222J53K12End17PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨101415, 46, 64175217/5000000, 28817441/2500000, 115269761/10000000, 0, 524288/524287, 1119944073158791611382272456438286765414751327605737378648348285932549896741569815171982754739808528144653/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 101415, 115269761/10000000, 28817441/2500000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨103985, 47, 8037551/625000, 115520021/10000000, 57760009/5000000, 0, 524288/524287, 106527714928902356109382101344419443010638173860617878664200784134671324447802474200400062451142905399243/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 103985, 57760009/5000000, 115520021/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨106620, 47, 8053199/625000, 23154053/2000000, 57885131/5000000, 0, 524288/524287, 20265572754836097333733178702396086138007145062254900718329092056303528134485937907638959737654032761819/200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 106620, 57885131/5000000, 23154053/2000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨109321, 47, 129101481/10000000, 116020439/10000000, 29005109/2500000, 0, 524288/524287, 240954571866377667875246032671623073319251375963351648961516150254319342901587953357509670706434178454501/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 109321, 29005109/2500000, 116020439/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (491/640) (2461/3200) 1669576786470000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (445/2) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 223 (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (447/2) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job53 (priorityStep (491/640) (2461/3200) 1669576786470000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon222J53K12End17PureD2

namespace ClosedCusp.SimplifiedKeptCoupon222J53K18End23PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨91013, 44, 127167693/10000000, 57093789/5000000, 4567503/400000, 0, 524288/524287, 347647719666066501838635098513872043009378413998371124398676099456231508812663351774946302894355070207917/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 91013, 4567503/400000, 57093789/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨93296, 45, 127415571/10000000, 114435327/10000000, 28608831/2500000, 0, 524288/524287, 330839517774291336782204643345709635009647105313530761658221470019641279825051485854730680535203193405421/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 93296, 28608831/2500000, 114435327/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨95637, 45, 31915881/2500000, 7167697/625000, 114683149/10000000, 0, 524288/524287, 1259375860440132692247233645464472027293239248193413029397645875064701031973702360986108336669977194290077/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 95637, 114683149/10000000, 7167697/625000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨98036, 46, 639557/50000, 57465451/5000000, 114930899/10000000, 0, 524288/524287, 1198487085618774442873255905740911294091115551130136298509287351391704544641365614091285017928561578766783/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 98036, 114930899/10000000, 57465451/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2461/3200) (2467/3200) 1668020485700000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (445/2) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 223 (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (447/2) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job53 (priorityStep (2461/3200) (2467/3200) 1668020485700000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon222J53K18End23PureD2

namespace ClosedCusp.SimplifiedKeptCoupon222J53K24End29PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨81677, 43, 63047523/5000000, 113105279/10000000, 28276319/2500000, 0, 524288/524287, 863321231019225613792395606120845956578616949798592712822463113552902666702462940604158943593290221232731/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 81677, 28276319/2500000, 113105279/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨83706, 43, 25268099/2000000, 113350661/10000000, 56675329/5000000, 0, 524288/524287, 821981671862031768800315309968448448448473693371416133225458815052838052608155090592526733153707120629977/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 83706, 56675329/5000000, 113350661/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨85785, 44, 25317179/2000000, 28398999/2500000, 113595993/10000000, 0, 524288/524287, 782621629818408237213517439541639319873689598331961456622320459683166158224077841355993066562772382812057/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 85785, 113595993/10000000, 28398999/2500000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨87916, 44, 126831337/10000000, 28460343/2500000, 113841369/10000000, 0, 524288/524287, 1490292634073301218759248292495311352958390358860703637128926049154751607905186908559194393811714727356347/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 87916, 113841369/10000000, 28460343/2500000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2467/3200) (2473/3200) 1664963122229000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (445/2) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 223 (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (447/2) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job53 (priorityStep (2467/3200) (2473/3200) 1664963122229000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon222J53K24End29PureD2

namespace ClosedCusp.SimplifiedKeptCoupon222J53K30End35PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨73299, 41, 31253123/2500000, 7001439/625000, 112023021/10000000, 0, 524288/524287, 2143904607355018424213147491925826583887536277812160202537180140351501760216824472096286268971267084081953/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 73299, 112023021/10000000, 7001439/625000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨75101, 42, 125255429/10000000, 112265893/10000000, 11226589/1000000, 0, 524288/524287, 1021120260092458419335568571887438508362293833446906011533018845884676989178301290988714787271785669707721/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 75101, 11226589/1000000, 112265893/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨76948, 42, 125498457/10000000, 112508853/10000000, 2250177/200000, 0, 524288/524287, 972698675112858674229616373426687910985928870754975133022615664613149129260624960623808365917679174857151/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 76948, 2250177/200000, 112508853/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨78840, 42, 12574143/1000000, 112751759/10000000, 28187939/2500000, 0, 524288/524287, 926573244644701413568449202023529991572135731872581943917732226769484202828289456309629945370978078690473/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 78840, 28187939/2500000, 112751759/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2473/3200) (2479/3200) 1661986182061000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (445/2) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 223 (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (447/2) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job53 (priorityStep (2473/3200) (2479/3200) 1661986182061000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon222J53K30End35PureD2

namespace ClosedCusp.SimplifiedKeptCoupon222J53K36End41PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨65780, 40, 12392987/1000000, 110940713/10000000, 11094071/1000000, 0, 524288/524287, 665500685071145961212544197642592142271963071217245372831188200425789740921807156111827601981515411754229/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 65780, 11094071/1000000, 110940713/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨67381, 40, 31042603/2500000, 22236237/2000000, 55590591/5000000, 0, 524288/524287, 2537006897512195561149726781826332302399297389079161728422025184515219804616137261242223771560657546853471/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 67381, 55590591/5000000, 22236237/2000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨69021, 41, 124410959/10000000, 55710831/5000000, 111421659/10000000, 0, 524288/524287, 2417880305163159374161390589674531150608852751614634188551006591666804521053325491349804879496041724419969/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 69021, 111421659/10000000, 55710831/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨70701, 41, 124651517/10000000, 111662151/10000000, 27915537/2500000, 0, 524288/524287, 2304347369267564242274868008345076688883735402553922793470519238724719151195630002485686752675686372791031/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 70701, 27915537/2500000, 111662151/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2479/3200) (497/640) 1658959030613000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (445/2) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 223 (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (447/2) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job53 (priorityStep (2479/3200) (497/640) 1658959030613000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon222J53K36End41PureD2

namespace ClosedCusp.SimplifiedKeptCoupon222J53K42End47PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨59033, 38, 122830609/10000000, 2746463/250000, 109858517/10000000, 0, 524288/524287, 3305304986505489627662368457256618010580408790389795152160357229576425127033718671350850929425635678988067/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 59033, 109858517/10000000, 2746463/250000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨60455, 39, 123085453/10000000, 110096547/10000000, 3440517/312500, 0, 524288/524287, 3151638572640634617993935962564335663600838941047232192591732630853552545199280841797555525809020311419959/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 60455, 3440517/312500, 110096547/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨61911, 39, 12332351/1000000, 110334533/10000000, 11033453/1000000, 0, 524288/524287, 3005116239835316002534904554919936548773773851382240878024536524206291464598429387310218297576580931526969/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 61911, 11033453/1000000, 110334533/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨63403, 39, 61780857/5000000, 55286333/5000000, 110572663/10000000, 0, 524288/524287, 1432702926870745008845829405530900375868355960064450789321943451400460000258996391790581254521682152945463/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 63403, 110572663/10000000, 55286333/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (497/640) (2491/3200) 1655880577775000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (445/2) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 223 (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (447/2) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job53 (priorityStep (497/640) (2491/3200) 1655880577775000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon222J53K42End47PureD2

namespace ClosedCusp.SimplifiedKeptCoupon222J53K48End53PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨52978, 37, 12174757/1000000, 54388161/5000000, 108776319/10000000, 0, 524288/524287, 4104068297333976598869808462787999182876275299051296274340656328602918505187889535865493019633941799229651/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 52978, 108776319/10000000, 54388161/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨54241, 37, 121983359/10000000, 4360477/400000, 54505961/5000000, 0, 524288/524287, 3915174886712590457623490302689515842227331714040811671586807813962842165934736571428453482164255521579803/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 54241, 54505961/5000000, 4360477/400000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨55534, 38, 15277391/1250000, 109247509/10000000, 54623753/5000000, 0, 524288/524287, 3734975464102866496093199986384151262209555361289662551212575164603523073467653884077033828037503403661283/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 55534, 54623753/5000000, 109247509/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨56858, 38, 4898197/400000, 27370781/2500000, 109483121/10000000, 0, 524288/524287, 556729668896564304913824563548855409929669102833465178523303109239632373068227844725884026097831191587/1562500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 56858, 109483121/10000000, 27370781/2500000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2491/3200) (2497/3200) 1652982787222000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (445/2) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 223 (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (447/2) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job53 (priorityStep (2491/3200) (2497/3200) 1652982787222000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon222J53K48End53PureD2

namespace ClosedCusp.SimplifiedKeptCoupon222J53K54End59PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨47543, 36, 7541517/625000, 1076939/100000, 107693897/10000000, 0, 524288/524287, 5095861549220972143119976213082582362619390977292282836752136112543894834395337578653537234725909414500153/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 47543, 107693897/10000000, 1076939/100000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨48665, 36, 120897719/10000000, 21585431/2000000, 6745447/625000, 0, 524288/524287, 4863690439193217689171787578094913465925420098695619660005184459916532974553403008816198066911118615978633/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 48665, 6745447/625000, 21585431/2000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨49813, 36, 30282767/2500000, 54080157/5000000, 108160311/10000000, 0, 524288/524287, 4642097211592382915180445377800529726212331590336982513053446195480684302963080875627077296658343509690943/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 49813, 108160311/10000000, 54080157/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨50988, 37, 121364399/10000000, 108393457/10000000, 54196727/5000000, 0, 524288/524287, 1107649982625554744768016264658284326887380515252514418641401252182286861221216130235003461074362453493769/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 50988, 54196727/5000000, 108393457/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2497/3200) (2503/3200) 1649807687157000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (445/2) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 223 (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (447/2) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job53 (priorityStep (2497/3200) (2503/3200) 1649807687157000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon222J53K54End59PureD2

namespace ClosedCusp.SimplifiedKeptCoupon222J53K60End65PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨42667, 34, 119581273/10000000, 26652953/2500000, 106611809/10000000, 0, 524288/524287, 6327332550897750805948725953989823272847738211634939149276795938003352816183710943407453778004980788884619/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 42667, 106611809/10000000, 26652953/2500000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨43662, 35, 59905997/5000000, 3338823/312500, 106842333/10000000, 0, 524288/524287, 1208399898997209472821614987610102851940149456329145858225854766565579093754413247533522821763865558768097/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 43662, 106842333/10000000, 3338823/312500, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨44682, 35, 30010779/2500000, 53536631/5000000, 107073259/10000000, 0, 524288/524287, 5769533623174594900751601979171307384165705924114046135315689066529469518280238802730800196486512258842737/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 44682, 107073259/10000000, 53536631/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨45724, 35, 30068459/2500000, 26825947/2500000, 21460757/2000000, 0, 524288/524287, 5509354685740343500042204668880274827479692850533324439000603746428036157662190922326261044298357371933027/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 45724, 21460757/2000000, 26825947/2500000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2503/3200) (2509/3200) 1646578657878000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (445/2) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 223 (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (447/2) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job53 (priorityStep (2503/3200) (2509/3200) 1646578657878000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon222J53K60End65PureD2

namespace ClosedCusp.SimplifiedKeptCoupon222J53K66End71PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨38290, 33, 59248977/5000000, 52764721/5000000, 105529439/10000000, 0, 524288/524287, 7856402067236424676772439310847278734337438737884816467460743262821215292769219125999908853441005979315627/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 38290, 105529439/10000000, 52764721/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨39174, 33, 59363201/5000000, 105757687/10000000, 26439421/2500000, 0, 524288/524287, 375288665611160817448491598193794439418139994446641589370136207109394865823793869415317181296726944720069/500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 39174, 26439421/2500000, 105757687/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨40079, 34, 29738749/2500000, 105986079/10000000, 26496519/2500000, 0, 524288/524287, 7170793008344505403042173300823779561239689850634259833530727276002403092904527262494357010194455558310793/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 40079, 26496519/2500000, 105986079/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨41004, 34, 14897921/1250000, 106214251/10000000, 13276781/1250000, 0, 524288/524287, 6850762770144428333133373833733689153823568334117678961309134334421820684838920833615343845637515828421337/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 41004, 13276781/1250000, 106214251/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2509/3200) (503/640) 1643294685111000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (445/2) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 223 (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (447/2) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job53 (priorityStep (2509/3200) (503/640) 1643294685111000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon222J53K66End71PureD2

namespace ClosedCusp.SimplifiedKeptCoupon222J53K6End11PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨113007, 48, 16179157/1250000, 29088013/2500000, 116352049/10000000, 0, 524288/524287, 901972496905991878720148289531405144593233066165118926140972380518861571469238502065689478011579622265617/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 113007, 116352049/10000000, 29088013/2500000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨115899, 48, 16210759/1250000, 58302373/5000000, 116604743/10000000, 0, 524288/524287, 857527096847265209486597742219427701867925663336874514612932686904060142574526554019772892854193102949841/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 115899, 116604743/10000000, 58302373/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨118864, 49, 129938801/10000000, 58428677/5000000, 116857351/10000000, 0, 524288/524287, 815271778629344559840950224701223154225026089517353056503555125460481187358129833893226847735598269553333/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 118864, 116857351/10000000, 58428677/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨121906, 49, 16273953/1250000, 117110057/10000000, 58555027/5000000, 0, 524288/524287, 775098624257047286943121863261777584365607002598421868288491135961018945481349676792200298753174275384363/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 121906, 58555027/5000000, 117110057/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2449/3200) (491/640) 1672413960527000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (445/2) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 223 (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (447/2) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job53 (priorityStep (2449/3200) (491/640) 1672413960527000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon222J53K6End11PureD2

namespace ClosedCusp.SimplifiedKeptCoupon222J53K72End77PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨34362, 32, 11741459/1000000, 104447067/10000000, 13055883/1250000, 0, 524288/524287, 9754988053112403782777514988615257765544297576182279428439849742153804051064901118891082884342987095292951/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 34362, 13055883/1250000, 104447067/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨35147, 32, 2941017/250000, 104672947/10000000, 6542059/625000, 0, 524288/524287, 4662085213780077453370849035589505689193180751172182144690361151965707389612301942586045942825425237010347/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 35147, 6542059/625000, 104672947/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨35950, 33, 58933393/5000000, 20979769/2000000, 52449421/5000000, 0, 524288/524287, 891237935800940319563725083494002700846619812654592491353772084023912058454083837431744775185411004653997/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 35950, 52449421/5000000, 20979769/2000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨36771, 33, 29523199/2500000, 105124649/10000000, 52562323/5000000, 0, 524288/524287, 1703754911778389561715941525924012689046905642324850199416043860009025732344152411243721879274784104943221/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 36771, 52562323/5000000, 105124649/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (503/640) (2521/3200) 1639954901789000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (445/2) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 223 (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (447/2) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job53 (priorityStep (503/640) (2521/3200) 1639954901789000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon222J53K72End77PureD2

namespace ClosedCusp.SimplifiedKeptCoupon222J53K78End83PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨30838, 31, 116331523/10000000, 103365031/10000000, 25841257/2500000, 0, 524288/524287, 6056194114174187516314945624704916836212399189308358514902863442361555480005631392318198611167604090927247/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 30838, 25841257/2500000, 103365031/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨31534, 31, 58277463/5000000, 51794109/5000000, 20717643/2000000, 0, 524288/524287, 11583104171372335453634970519287131838251844094339055378715235299690622421482456025086387224213704086397021/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 31534, 20717643/2000000, 51794109/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨32247, 31, 116778727/10000000, 25952951/2500000, 103811801/10000000, 0, 524288/524287, 11076948634361777400137617329294875058578958133181779305123683401249129585969268608201638296370617120871843/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 32247, 103811801/10000000, 25952951/2500000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨32975, 32, 58501093/5000000, 104035051/10000000, 13004381/1250000, 0, 524288/524287, 529645547656989694290697758819029155554360578168880170139653301617132920176239145205867364646948459196399/500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 32975, 13004381/1250000, 104035051/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2521/3200) (2527/3200) 1636558335659000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (445/2) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 223 (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (447/2) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job53 (priorityStep (2521/3200) (2527/3200) 1636558335659000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon222J53K78End83PureD2

namespace ClosedCusp.SimplifiedKeptCoupon222J53K84End87PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨29144, 30, 57882991/5000000, 20560009/2000000, 51400021/5000000, 0, 524288/524287, 3390351190916413709869839932825353025663332011453301968039756861279792340346828114161897542294749043834487/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 29144, 51400021/5000000, 20560009/2000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨29798, 31, 115988123/10000000, 103021967/10000000, 25755491/2500000, 0, 524288/524287, 12972102964015402078241573225142982978207134976275049697632781405839374019562857285907138796829697179793939/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 29798, 25755491/2500000, 103021967/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨30468, 31, 116210699/10000000, 25811081/2500000, 103244321/10000000, 0, 524288/524287, 12408408881052543680804312941002339297660226878067742760779262937276054010486086132096134687181128984261011/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 30468, 103244321/10000000, 25811081/2500000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨31152, 31, 11643293/1000000, 103466339/10000000, 3233323/312500, 0, 524288/524287, 11869209748526694793645048773702271995129895544940871692664349665555206048948286690375334807236711151045703/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 31152, 3233323/312500, 103466339/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2527/3200) (38050457833333333333333398713/48124544000000000000000083200) 1625601848184000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (445/2) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 223 (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (447/2) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job53 (priorityStep (2527/3200) (38050457833333333333333398713/48124544000000000000000083200) 1625601848184000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon222J53K84End87PureD2

namespace ClosedCusp.SimplifiedKeptCoupon222J54K0End5PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨26217, 29, 114706497/10000000, 20348327/2000000, 1589713/156250, 0, 524288/524287, 16758469116435206529966217369028563300909837194831829655715671198553841481756894075889818037538033506793371/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 26217, 1589713/156250, 20348327/2000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨26799, 29, 114926289/10000000, 254903/25000, 101961197/10000000, 0, 524288/524287, 16037885216376306404300722208371906926253856663850819452928133420983702538692122148219344837355325227398113/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 26799, 101961197/10000000, 254903/25000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨27395, 30, 115146473/10000000, 102181159/10000000, 25545289/2500000, 0, 524288/524287, 383707128059521638338324966640532697463705318859239547652676874068199586750208553580343942212856840739853/250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 27395, 25545289/2500000, 102181159/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨28003, 30, 1802597/156250, 102400671/10000000, 25600167/2500000, 0, 524288/524287, 587533463470251363452039779328379122439968087253300125212556638349035507471847660790966837344373736204561/400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 28003, 25600167/2500000, 102400671/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (38050457833333333333333398713/48124544000000000000000083200) (317/400) 1630928273475000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (445/2) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 223 (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (447/2) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job54 (priorityStep (38050457833333333333333398713/48124544000000000000000083200) (317/400) 1630928273475000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon222J54K0End5PureD2

namespace ClosedCusp.SimplifiedKeptCoupon222J54K12End17PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨20572, 27, 112644911/10000000, 775913/78125, 99316861/10000000, 0, 524288/524287, 12918450603333906231265685291048834750490093036203942275576925530689883409637633228472802585456181067472067/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 20572, 99316861/10000000, 775913/78125, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨20572, 27, 112644911/10000000, 775913/78125, 99316861/10000000, 0, 524288/524287, 24750080694186732257419138256124741329766205292127993031819768901560202381410399616197770429669715189197163/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 20572, 99316861/10000000, 775913/78125, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨20572, 27, 112644911/10000000, 775913/78125, 99316861/10000000, 0, 524288/524287, 5927244229763395492321970959525263433603829774850212065298025260915231775969715041627702526718334714707161/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 20572, 99316861/10000000, 775913/78125, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨20572, 27, 112644911/10000000, 775913/78125, 99316861/10000000, 0, 524288/524287, 22711666822170987414079592532674308731186581258145945529516096852377207304611073723739233292676604694037657/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 20572, 99316861/10000000, 775913/78125, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (1271/1600) (637/800) 1621240930418000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (445/2) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 223 (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (447/2) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job54 (priorityStep (1271/1600) (637/800) 1621240930418000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon222J54K12End17PureD2

namespace ClosedCusp.SimplifiedKeptCoupon222J54K18End23PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨18702, 26, 2233903/200000, 98363859/10000000, 6147741/625000, 0, 524288/524287, 6416134521718765893304618143323751876457114100804745185816195781664404431241983981610365973505254475802837/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 18702, 6147741/625000, 98363859/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨18702, 26, 2233903/200000, 98363859/10000000, 6147741/625000, 0, 524288/524287, 30746195080611820382471446396901408269440046590281769799291793930692626537704940252097845564323732216421487/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 18702, 6147741/625000, 98363859/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨20572, 27, 112644911/10000000, 775913/78125, 99316861/10000000, 0, 524288/524287, 7366807138590060213775175168749443310033181592857330381015427589195249878470029176593590293429809848316001/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 20572, 99316861/10000000, 775913/78125, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨20572, 27, 112644911/10000000, 775913/78125, 99316861/10000000, 0, 524288/524287, 28241463907917963032307742900681404031861905575540394105409527232893102660218665443701185939015667691327217/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 20572, 99316861/10000000, 775913/78125, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (637/800) (1277/1600) 1615178224334000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (445/2) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 223 (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (447/2) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job54 (priorityStep (637/800) (1277/1600) 1615178224334000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon222J54K18End23PureD2

namespace ClosedCusp.SimplifiedKeptCoupon222J54K24End29PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨17002, 25, 110737871/10000000, 6088179/625000, 97410861/10000000, 0, 524288/524287, 995833001399345330111724874735391477432577129213566029610203462562123328511009336249039465000120767597991/250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 17002, 97410861/10000000, 6088179/625000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨17002, 25, 110737871/10000000, 6088179/625000, 97410861/10000000, 0, 524288/524287, 38194966861545176642591565356567818884367850858322240175953459096379396997409410594515213410433115073103057/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 17002, 97410861/10000000, 6088179/625000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨18702, 26, 2233903/200000, 98363859/10000000, 6147741/625000, 0, 524288/524287, 36623999493503160749676180942383139642428912566843955097171213489304449562290624003798992959149201716622153/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 18702, 6147741/625000, 98363859/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨18702, 26, 2233903/200000, 98363859/10000000, 6147741/625000, 0, 524288/524287, 8779411589505544837658275699820822465007497922584215555325497366606020045225934103113244829617787910381199/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 18702, 6147741/625000, 98363859/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (1277/1600) (4/5) 1611499851909000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (445/2) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 223 (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (447/2) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job54 (priorityStep (1277/1600) (4/5) 1611499851909000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon222J54K24End29PureD2

namespace ClosedCusp.SimplifiedKeptCoupon222J54K30End35PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨15456, 24, 27445609/2500000, 96457527/10000000, 24114381/2500000, 0, 524288/524287, 12364870010990668077654024440509324209685192296017712734538495669341753155718781583409082457873750797597579/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 15456, 24114381/2500000, 96457527/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨15456, 24, 27445609/2500000, 96457527/10000000, 24114381/2500000, 0, 524288/524287, 47448326198726021830147781547693447438040231524801603296429270753677092210917783721861601072644291743824523/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 15456, 24114381/2500000, 96457527/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨15456, 24, 27445609/2500000, 96457527/10000000, 24114381/2500000, 0, 524288/524287, 45518951211366869955762451538067256135849894591614913424949417490434907633240360851274970723395047197018859/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 15456, 24114381/2500000, 96457527/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨17002, 25, 110737871/10000000, 6088179/625000, 97410861/10000000, 0, 524288/524287, 43668029736282448448259079581782142069079605275973380272561519817674068356524135614900928720222210707494931/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 17002, 97410861/10000000, 6088179/625000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (4/5) (1283/1600) 1607997924408000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (445/2) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 223 (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (447/2) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job54 (priorityStep (4/5) (1283/1600) 1607997924408000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon222J54K30End35PureD2

namespace ClosedCusp.SimplifiedKeptCoupon222J54K36End41PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨14051, 24, 54410817/5000000, 9550449/1000000, 95504487/10000000, 0, 524288/524287, 7676488436005598591434135123108779499145358960729855064295825818610159628867918925474086204393028943674209/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 14051, 95504487/10000000, 9550449/1000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨14051, 24, 54410817/5000000, 9550449/1000000, 95504487/10000000, 0, 524288/524287, 29471732063830793435699226545439606570608096458953286724849653213305876847323181051452218347356946544551369/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 14051, 95504487/10000000, 9550449/1000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨14051, 24, 54410817/5000000, 9550449/1000000, 95504487/10000000, 0, 524288/524287, 28287119758047617630976010795162186862990611730346684002340510465899439123880963058016991364422414415679789/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 14051, 95504487/10000000, 9550449/1000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨14051, 24, 54410817/5000000, 9550449/1000000, 95504487/10000000, 0, 524288/524287, 27150122784541948257773526208839674218755603904041729657139646036114227377215730923095286326634029580862663/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 14051, 95504487/10000000, 9550449/1000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (1283/1600) (643/800) 1604232948017000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (445/2) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 223 (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (447/2) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job54 (priorityStep (1283/1600) (643/800) 1604232948017000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon222J54K36End41PureD2

namespace ClosedCusp.SimplifiedKeptCoupon222J54K42End47PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨12774, 23, 53934029/5000000, 94551673/10000000, 9455167/1000000, 0, 524288/524287, 76252770509676264240394760052146422494235293459337836780199915610595770493562608688164589958323918059056187/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 12774, 9455167/1000000, 94551673/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨12774, 23, 53934029/5000000, 94551673/10000000, 9455167/1000000, 0, 524288/524287, 73223488407526054378263302816876226740721791671947779380120696004130024579926687028381983828079773391548301/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 12774, 9455167/1000000, 94551673/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨12774, 23, 53934029/5000000, 94551673/10000000, 9455167/1000000, 0, 524288/524287, 14062910026034415981697076942452964359877013617418434392961987626301706174333783310259951934302841463885527/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 12774, 9455167/1000000, 94551673/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨12774, 23, 53934029/5000000, 94551673/10000000, 9455167/1000000, 0, 524288/524287, 33760587398485063733484432827319892276318237270200315443598897343593582483378028488429770751188821207226277/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 12774, 9455167/1000000, 94551673/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (643/800) (1289/1600) 1600010867863000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (445/2) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 223 (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (447/2) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job54 (priorityStep (643/800) (1289/1600) 1600010867863000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon222J54K42End47PureD2

namespace ClosedCusp.SimplifiedKeptCoupon222J54K48End53PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨10557, 21, 105972897/10000000, 46322723/5000000, 92645443/10000000, 0, 524288/524287, 47340045670566621283295622109078304949666315066529406675345589609958881827360596119708324545646173536293743/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 10557, 92645443/10000000, 46322723/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨11613, 22, 53462059/5000000, 46799403/5000000, 93598803/10000000, 0, 524288/524287, 9096308359065290556620035708659782867804787695371576937508010863990203412717413577346196613452765932494637/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 11613, 93598803/10000000, 46799403/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨11613, 22, 53462059/5000000, 46799403/5000000, 93598803/10000000, 0, 524288/524287, 87392000357369656625010698761431064372061890748449946430286189196510620139987240592905050809959142986618191/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 11613, 93598803/10000000, 46799403/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨11613, 22, 53462059/5000000, 46799403/5000000, 93598803/10000000, 0, 524288/524287, 83961112849161270127981716998115468789421569102492226660385801720059522304611550596574053365870579825313929/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 11613, 93598803/10000000, 46799403/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (1289/1600) (323/400) 1595620822444000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (445/2) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 223 (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (447/2) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job54 (priorityStep (1289/1600) (323/400) 1595620822444000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon222J54K48End53PureD2

namespace ClosedCusp.SimplifiedKeptCoupon222J54K54End59PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨9597, 21, 105020169/10000000, 4584603/500000, 91692057/10000000, 0, 524288/524287, 29390144241473141168196874119399912737810717908595543898228782546639352790727883511758635092457850296926873/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 9597, 91692057/10000000, 4584603/500000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨9597, 21, 105020169/10000000, 4584603/500000, 91692057/10000000, 0, 524288/524287, 108617088672593830394381589140581190872500686046192133766677110965988894317370490085856980507433694740805991/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 9597, 91692057/10000000, 4584603/500000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨9597, 21, 105020169/10000000, 4584603/500000, 91692057/10000000, 0, 524288/524287, 104403818388329817177722017656370206017984021446244035087614271133105092317175082060743886044137313339052793/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 9597, 91692057/10000000, 4584603/500000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2)))
private def physicalStep : AbelStep := (priorityStep (323/400) (259/320) 1590512762053000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row 223 (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (447/2) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job54 (priorityStep (323/400) (259/320) 1590512762053000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2)) (by decide +kernel) leafCheck0 (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.leaf base1 q1 s1) (.leaf base2 q2 s2) (by decide +kernel) leafCheck1 leafCheck2)))
end ClosedCusp.SimplifiedKeptCoupon222J54K54End59PureD2

namespace ClosedCusp.SimplifiedKeptCoupon222J54K60End65PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨8725, 20, 20813423/2000000, 90739479/10000000, 22684869/2500000, 0, 524288/524287, 2919407672888317354112479652023720064405418454974634885046047257545583056687481112913460687541874975169/200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 8725, 22684869/2500000, 90739479/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨9597, 21, 105020169/10000000, 4584603/500000, 91692057/10000000, 0, 524288/524287, 140376591345214291387866405545838276986058877909683555627411205609548523640249765874508553296284507705750559/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 9597, 91692057/10000000, 4584603/500000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨9597, 21, 105020169/10000000, 4584603/500000, 91692057/10000000, 0, 524288/524287, 134997161107037579406535184878173713463209021470550432419457646727541646953800477226519122379873154717953459/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 9597, 91692057/10000000, 4584603/500000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨9597, 21, 105020169/10000000, 4584603/500000, 91692057/10000000, 0, 524288/524287, 25964775654286122124436365897825731170358299433445402683184902612554443059830696418836290502255335024213383/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 9597, 91692057/10000000, 4584603/500000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (259/320) (649/800) 1582457734031000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (445/2) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 223 (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (447/2) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job54 (priorityStep (259/320) (649/800) 1582457734031000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon222J54K60End65PureD2

namespace ClosedCusp.SimplifiedKeptCoupon222J54K66End69PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨8725, 20, 20813423/2000000, 90739479/10000000, 22684869/2500000, 0, 524288/524287, 82186348783836452821678076218656867602085993053644921897218974813367237150463089368563146856853326239381333/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 8725, 22684869/2500000, 90739479/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨8725, 20, 20813423/2000000, 90739479/10000000, 22684869/2500000, 0, 524288/524287, 19764497443365554611924437863178753587193530749266267271553487116066986516749139609937876396737650856580881/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 8725, 22684869/2500000, 90739479/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨8725, 20, 20813423/2000000, 90739479/10000000, 22684869/2500000, 0, 524288/524287, 76048709299153993968968657237622641368371390935878793785310695085370102344769478982434843783834642241316263/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 8725, 22684869/2500000, 90739479/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨8725, 20, 20813423/2000000, 90739479/10000000, 22684869/2500000, 0, 524288/524287, 292615898918723857181881156653203013596940793595511692979284513250850685786913392838904367184033232912103/20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 8725, 22684869/2500000, 90739479/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (649/800) (13030177833333333333333355721/16041514666666666666666694400) 1570919763740000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (445/2) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 223 (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (447/2) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job54 (priorityStep (649/800) (13030177833333333333333355721/16041514666666666666666694400) 1570919763740000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon222J54K66End69PureD2

namespace ClosedCusp.SimplifiedKeptCoupon222J54K6End11PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨20572, 27, 112644911/10000000, 775913/78125, 99316861/10000000, 0, 524288/524287, 5202084383544793886588093837720021296736706708930013357879370867815124503814789959067227829122125877593849/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 20572, 99316861/10000000, 775913/78125, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨24044, 28, 2846009/250000, 100876409/10000000, 50438203/5000000, 0, 524288/524287, 9961663431242518490361077100523943905463868632355673487074100136947394938187276284929348791537726085992561/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 24044, 50438203/5000000, 100876409/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨24573, 29, 5702911/500000, 101094037/10000000, 50547017/5000000, 0, 524288/524287, 19075957058915321269786069385931936522540019008093574231601310274221308215454230210386174791607242990569251/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 24573, 50547017/5000000, 101094037/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨25112, 29, 4571017/400000, 25327753/2500000, 101311009/10000000, 0, 524288/524287, 18264627199324731941012670749830824922478853456789539875890079112453980308527822671161328262693083606352683/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 25112, 101311009/10000000, 25327753/2500000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (317/400) (1271/1600) 1627812709897000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (445/2) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 223 (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (447/2) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job54 (priorityStep (317/400) (1271/1600) 1627812709897000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon222J54K6End11PureD2

namespace ClosedCusp.SimplifiedKeptCoupon222J55K0End5PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨7932, 19, 103125251/10000000, 44893303/5000000, 89786603/10000000, 0, 524288/524287, 50490459026359810821575014006462353218604238597530204051131137650906934022383945733941625118425628751149931/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7932, 89786603/10000000, 44893303/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨7932, 19, 103125251/10000000, 44893303/5000000, 89786603/10000000, 0, 524288/524287, 194364448920775012398605101433439403286170201928769573575757067906835695471513200765975228133127358750749929/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7932, 89786603/10000000, 44893303/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨7932, 19, 103125251/10000000, 44893303/5000000, 89786603/10000000, 0, 524288/524287, 187052859751947626816487335270650284429087840761288098638728581862424557724583420163335332423475189504952529/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7932, 89786603/10000000, 44893303/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨7932, 19, 103125251/10000000, 44893303/5000000, 89786603/10000000, 0, 524288/524287, 180016317467828590857210812448193165822655111953109118458004790396498369018051211422834435578071461184981159/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7932, 89786603/10000000, 44893303/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (13030177833333333333333355721/16041514666666666666666694400) (521/640) 1574859772478000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (445/2) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 223 (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (447/2) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job55 (priorityStep (13030177833333333333333355721/16041514666666666666666694400) (521/640) 1574859772478000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon222J55K0End5PureD2

namespace ClosedCusp.SimplifiedKeptCoupon222J55K12End17PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 77842253530426612317598924549259297942264249063019842301919606614712922042850847056132332924025506607167511/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 149974130939604710531935827346626758689402845651449658593612540364046886993727346470961837510784367185504063/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 57789282635035838890894251089479587764831962887843318274165279083771497329968061439089178745501321897874539/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 69587025745479397595256279378810368011699514497470966781286951771200045074273117277287009467892708750688131/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (2611/3200) (2617/3200) 1566207684405000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (445/2) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 223 (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (447/2) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job55 (priorityStep (2611/3200) (2617/3200) 1566207684405000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon222J55K12End17PureD2

namespace ClosedCusp.SimplifiedKeptCoupon222J55K6End11PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨7210, 19, 102151159/10000000, 22208061/2500000, 88832241/10000000, 0, 524288/524287, 250768135532329274845578750028709653733859887808730745465417502950944114957809192652445428756188054475494787/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7210, 88832241/10000000, 22208061/2500000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨7210, 19, 102151159/10000000, 22208061/2500000, 88832241/10000000, 0, 524288/524287, 60363108883291265113816749953692782815171976313952534322666807109064436705686769541051794022673843511694397/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7210, 88832241/10000000, 22208061/2500000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨7210, 19, 102151159/10000000, 22208061/2500000, 88832241/10000000, 0, 524288/524287, 29060350162282295961834519441227849830943529882124747429328462973014770402722835554940269078698555711351939/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7210, 88832241/10000000, 22208061/2500000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨7210, 19, 102151159/10000000, 22208061/2500000, 88832241/10000000, 0, 524288/524287, 111923188474240105673386009390979559562247227661571834890626622077181791577750647737206276168724506884080891/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7210, 88832241/10000000, 22208061/2500000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (521/640) (2611/3200) 1571101623020000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (445/2) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 223 (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (447/2) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job55 (priorityStep (521/640) (2611/3200) 1571101623020000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
end ClosedCusp.SimplifiedKeptCoupon222J55K6End11PureD2

namespace ClosedCusp.SimplifiedKeptCoupon222J7K12End17MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨173/640, 871/3200, 1993983964053/1000000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨244162189896143488, 35653734077118, 40036609/1000000, 400366093/10000000, 78012187/2500000, 99621163/2500000⟩, ⟨333382154, 2565, 98123999/5000000, 196248001/10000000, 4906071/625000, 131301/10000⟩, 0, 1/20, 68763912496545366695187249085702307057872281835747528891439173567/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2565, 3010, 4906071/625000, 16019391/2000000, ⟨4773047731495595, 35653734077119, 361017613/10000000, 22563601/625000, 78012187/2500000, 46059543/1250000⟩⟩,
⟨3010, 3827, 10012119/1250000, 41249183/5000000, ⟨4678204930283829, 35653734077119, 360816907/10000000, 36081691/1000000, 78012187/2500000, 184156541/5000000⟩⟩,
⟨3827, 4865, 82498363/10000000, 84898221/10000000, ⟨4149225622521733, 35653734077119, 17980849/500000, 359616983/10000000, 78012187/2500000, 367334781/10000000⟩⟩,
⟨4865, 6002, 42449109/5000000, 43499241/5000000, ⟨3735600955958760, 35653734077119, 358566849/10000000, 89641713/2500000, 78012187/2500000, 366475459/10000000⟩⟩,
⟨6002, 7258, 86998479/10000000, 88898597/10000000, ⟨3397034765393868, 35653734077119, 44702099/1250000, 71523359/2000000, 78012187/2500000, 365695487/10000000⟩⟩,
⟨7258, 9227, 44449297/5000000, 45649447/5000000, ⟨3012854876990323, 35653734077119, 356416643/10000000, 178208323/5000000, 78012187/2500000, 364706737/10000000⟩⟩,
⟨9227, 11730, 91298891/10000000, 93699051/10000000, ⟨2672141594796158, 35653734077119, 71043313/2000000, 44402071/1250000, 78012187/2500000, 90928543/2500000⟩⟩,
⟨11730, 14911, 11712381/1250000, 48049273/5000000, ⟨2370036793862687, 35653734077119, 354016817/10000000, 17700841/500000, 78012187/2500000, 90679499/2500000⟩⟩,
⟨14911, 18956, 96098543/10000000, 98498759/10000000, ⟨2102011672774868, 35653734077119, 352816711/10000000, 176408357/5000000, 78012187/2500000, 180858813/5000000⟩⟩,
⟨18956, 24098, 24624689/2500000, 100898843/10000000, ⟨1864309331586231, 35653734077119, 351616669/10000000, 10988021/312500, 78012187/2500000, 360713397/10000000⟩⟩,
⟨24098, 30635, 2522471/250000, 51649493/5000000, ⟨1653482226853810, 35653734077119, 350416597/10000000, 1752083/50000, 78012187/2500000, 359705221/10000000⟩⟩,
⟨30635, 38945, 103298983/10000000, 52849529/5000000, ⟨1466501863990392, 35653734077119, 349216561/10000000, 87304141/2500000, 78012187/2500000, 179346569/5000000⟩⟩,
⟨38945, 49509, 21139811/2000000, 108099099/10000000, ⟨1300667822335413, 35653734077119, 348016541/10000000, 10875517/312500, 78012187/2500000, 1117741/31250⟩⟩,
⟨49509, 59874, 13512387/1250000, 54999989/5000000, ⟨1182740141906482, 35653734077119, 347066101/10000000, 43383263/1250000, 78012187/2500000, 178434801/5000000⟩⟩,
⟨59874, 73859, 4399999/400000, 112099133/10000000, ⟨1064894935907724, 35653734077119, 86504131/2500000, 346016527/10000000, 78012187/2500000, 355974959/10000000⟩⟩,
⟨73859, 89997, 11209913/1000000, 57037659/5000000, ⟨964704839190867, 35653734077119, 21564277/625000, 69005687/2000000, 78012187/2500000, 17756497/500000⟩⟩,
⟨89997, 110185, 22815063/2000000, 58049581/5000000, ⟨871860968147106, 35653734077119, 344016509/10000000, 2687629/78125, 78012187/2500000, 177130867/5000000⟩⟩,
⟨110185, 140073, 116099159/10000000, 118499191/10000000, ⟨773270172377958, 35653734077119, 68563299/2000000, 171408249/5000000, 78012187/2500000, 176614229/5000000⟩⟩,
⟨140073, 178067, 29624797/2500000, 120899153/10000000, ⟨685830432802490, 35653734077119, 170808257/5000000, 341616517/10000000, 78012187/2500000, 352191191/10000000⟩⟩,
⟨178067, 226368, 2417983/200000, 61649587/5000000, ⟨608276385359067, 35653734077119, 340416503/10000000, 170208253/5000000, 78012187/2500000, 70229973/2000000⟩⟩,
⟨226368, 287770, 123299171/10000000, 12569917/1000000, ⟨539492877011740, 35653734077119, 67843301/2000000, 84804127/2500000, 78012187/2500000, 43763063/1250000⟩⟩,
⟨287770, 365828, 125699167/10000000, 128099187/10000000, ⟨478486844762632, 35653734077119, 338016497/10000000, 676033/20000, 78012187/2500000, 13962203/400000⟩⟩,
⟨365828, 465059, 8006199/625000, 130499197/10000000, ⟨424379548775737, 35653734077119, 84204123/2500000, 67363299/2000000, 78012187/2500000, 13920063/400000⟩⟩,
⟨465059, 591206, 65249597/5000000, 132899199/10000000, ⟨376390849722681, 35653734077119, 335616491/10000000, 167808247/5000000, 78012187/2500000, 346943991/10000000⟩⟩,
⟨591206, 751570, 33224799/2500000, 67649599/5000000, ⟨333828764609955, 35653734077119, 334416491/10000000, 167208247/5000000, 78012187/2500000, 172941153/5000000⟩⟩,
⟨751570, 955433, 27059839/2000000, 137699201/10000000, ⟨296079510917327, 35653734077119, 33321649/1000000, 333216493/10000000, 78012187/2500000, 68963301/2000000⟩⟩,
⟨955433, 1214593, 68849599/5000000, 140099197/10000000, ⟨262599011224789, 35653734077119, 83004123/2500000, 66403299/2000000, 78012187/2500000, 21484161/625000⟩⟩,
⟨1214593, 1544050, 70049597/5000000, 28499839/2000000, ⟨232904453793778, 35653734077119, 330816493/10000000, 20676031/625000, 78012187/2500000, 42834063/1250000⟩⟩,
⟨1544050, 1962873, 17812399/1250000, 144899199/10000000, ⟨206567680437245, 35653734077119, 329616491/10000000, 164808247/5000000, 78012187/2500000, 34159427/1000000⟩⟩,
⟨1962873, 2495301, 36224799/2500000, 147299201/10000000, ⟨183209083888289, 35653734077119, 32841649/1000000, 328416493/10000000, 78012187/2500000, 68102373/2000000⟩⟩,
⟨2495301, 3172149, 73649599/5000000, 46781/3125, ⟨162491887762921, 35653734077119, 32721649/1000000, 327216493/10000000, 78012187/2500000, 339425273/10000000⟩⟩,
⟨3172149, 4032592, 149699197/10000000, 152099201/10000000, ⟨144117371071192, 35653734077119, 32601649/1000000, 326016493/10000000, 78012187/2500000, 4229181/125000⟩⟩,
⟨4032592, 5126429, 76049599/5000000, 48281/3125, ⟨127820643603807, 35653734077119, 32481649/1000000, 324816493/10000000, 78012187/2500000, 33723947/1000000⟩⟩,
⟨5126429, 6516969, 154499197/10000000, 156899201/10000000, ⟨113366736788395, 35653734077119, 32361649/1000000, 323616493/10000000, 78012187/2500000, 336140229/10000000⟩⟩,
⟨6516969, 8284691, 78449599/5000000, 159299201/10000000, ⟨100547277545833, 35653734077119, 32241649/1000000, 322416493/10000000, 78012187/2500000, 167518371/5000000⟩⟩,
⟨8284691, 10531907, 79649599/5000000, 161699201/10000000, ⟨89177432747863, 35653734077119, 32121649/1000000, 321216493/10000000, 78012187/2500000, 166964497/5000000⟩⟩,
⟨10531907, 13388678, 80849599/5000000, 164099201/10000000, ⟨79093287081186, 35653734077119, 32001649/1000000, 320016493/10000000, 78012187/2500000, 332816969/10000000⟩⟩,
⟨13388678, 17020345, 82049599/5000000, 166499201/10000000, ⟨70149453814581, 35653734077119, 31881649/1000000, 318816493/10000000, 78012187/2500000, 82925163/2500000⟩⟩,
⟨17020345, 21637100, 83249599/5000000, 168899201/10000000, ⟨62216982946665, 35653734077119, 31761649/1000000, 317616493/10000000, 78012187/2500000, 330580029/10000000⟩⟩,
⟨21637100, 25391372, 84449599/5000000, 170499201/10000000, ⟨57433514056402, 35653734077119, 31681649/1000000, 316816493/10000000, 78012187/2500000, 164915273/5000000⟩⟩,
⟨25391372, 29797051, 85249599/5000000, 172099201/10000000, ⟨53017815719409, 35653734077119, 31601649/1000000, 316016493/10000000, 78012187/2500000, 329079137/10000000⟩⟩,
⟨29797051, 37879476, 86049599/5000000, 174499201/10000000, ⟨47022584126304, 35653734077119, 31481649/1000000, 314816493/10000000, 78012187/2500000, 81987101/2500000⟩⟩,
⟨37879476, 48154252, 87249599/5000000, 176899201/10000000, ⟨41705290710134, 35653734077119, 31361649/1000000, 313616493/10000000, 78012187/2500000, 326813311/10000000⟩⟩,
⟨48154252, 61216051, 88449599/5000000, 179299201/10000000, ⟨36989274933849, 35653734077119, 31241649/1000000, 312416493/10000000, 78012187/2500000, 325673843/10000000⟩⟩,
⟨61216051, 77820854, 89649599/5000000, 181699201/10000000, ⟨32806543629411, 32806543629411, 31121649/1000000, 311216493/10000000, 31121649/1000000, 32449249/1000000⟩⟩,
⟨77820854, 98929694, 90849599/5000000, 184099201/10000000, ⟨29096794080152, 29096794080152, 31001649/1000000, 310016493/10000000, 31001649/1000000, 32329249/1000000⟩⟩,
⟨98929694, 136238829, 92049599/5000000, 187299201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨136238829, 238509571, 93649599/5000000, 192899201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨238509571, 575022656, 96449599/5000000, 201699201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨575022656, 2848105860, 100849599/5000000, 217699201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2848105860, 59540345777, 108849599/5000000, 248099201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨59540345777, 35653734077118, 124049599/5000000, 312048751/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨400366093/10000000,[]⟩,⟨196248001/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2565 bins0 (restrictWindow PackedActualS8Row222.row (222) (445/2)) (445/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨267053320886982976, 38249677699161, 200631123/5000000, 401262249/10000000, 312751561/10000000, 399356619/10000000⟩, ⟨348448151, 2611, 98344999/5000000, 196690001/10000000, 19668721/2500000, 65804729/5000000⟩, 0, 1/20, 4598449517903530957526378315947558019371048798103163704037146197/400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2611, 3064, 19668721/2500000, 80274767/10000000, ⟨5174331110192467, 38249677699162, 361824863/10000000, 180912433/5000000, 312751561/10000000, 184638237/5000000⟩⟩,
⟨3064, 3895, 20068691/2500000, 82674491/10000000, ⟨5071942412185698, 38249677699162, 361625001/10000000, 90406251/2500000, 312751561/10000000, 184556939/5000000⟩⟩,
⟨3895, 4952, 10334311/1250000, 8507547/1000000, ⟨4498189286296305, 38249677699162, 5631633/156250, 72084903/2000000, 312751561/10000000, 92033749/2500000⟩⟩,
⟨4952, 6002, 85075467/10000000, 43499241/5000000, ⟨4085827708302071, 38249677699162, 179731503/5000000, 359463009/10000000, 312751561/10000000, 367348217/10000000⟩⟩,
⟨6002, 7387, 86998479/10000000, 89074771/10000000, ⟨3682934501857241, 38249677699162, 358424861/10000000, 11200777/312500, 312751561/10000000, 366495957/10000000⟩⟩,
⟨7387, 9391, 5567173/625000, 714649/78125, ⟨3266420740833810, 38249677699162, 357224711/10000000, 178612357/5000000, 312751561/10000000, 182753553/5000000⟩⟩,
⟨9391, 11939, 91475069/10000000, 46937829/5000000, ⟨2896970473053480, 38249677699162, 178012209/5000000, 356024421/10000000, 312751561/10000000, 11391071/312500⟩⟩,
⟨11939, 15177, 18775131/2000000, 48137683/5000000, ⟨2569419866839900, 38249677699162, 88706141/2500000, 354824567/10000000, 312751561/10000000, 14540717/400000⟩⟩,
⟨15177, 19294, 96275363/10000000, 12334437/1250000, ⟨2278856129060229, 38249677699162, 353624499/10000000, 176812251/5000000, 312751561/10000000, 362517513/10000000⟩⟩,
⟨19294, 24528, 98675493/10000000, 25268927/2500000, ⟨2021142694066637, 38249677699162, 352424393/10000000, 88106099/2500000, 312751561/10000000, 90378291/2500000⟩⟩,
⟨24528, 31182, 20215141/2000000, 25868991/2500000, ⟨1792569741345180, 38249677699162, 43903033/1250000, 351224267/10000000, 312751561/10000000, 360504881/10000000⟩⟩,
⟨31182, 39640, 103475961/10000000, 105875941/10000000, ⟨1589868562843002, 38249677699162, 87506069/2500000, 350024279/10000000, 312751561/10000000, 359492789/10000000⟩⟩,
⟨39640, 50392, 52937969/5000000, 108275879/10000000, ⟨1410091345744573, 38249677699162, 348824307/10000000, 34882431/1000000, 312751561/10000000, 358476773/10000000⟩⟩,
⟨50392, 59874, 27068969/2500000, 54999989/5000000, ⟨1293626514313362, 38249677699162, 173981129/5000000, 347962261/10000000, 312751561/10000000, 89436109/2500000⟩⟩,
⟨59874, 75176, 4399999/400000, 898207/80000, ⟨1154485381022374, 38249677699162, 346824309/10000000, 43353039/1250000, 312751561/10000000, 356774581/10000000⟩⟩,
⟨75176, 95568, 3508621/312500, 22935187/2000000, ⟨1023933604001168, 38249677699162, 345624279/10000000, 172812141/5000000, 312751561/10000000, 355747943/10000000⟩⟩,
⟨95568, 121491, 28668983/2500000, 29268989/2500000, ⟨908146662984184, 38249677699162, 344424269/10000000, 21526517/625000, 312751561/10000000, 354717333/10000000⟩⟩,
⟨121491, 154446, 117075953/10000000, 119475999/10000000, ⟨805452089231700, 38249677699162, 343224247/10000000, 1372897/40000, 312751561/10000000, 353682713/10000000⟩⟩,
⟨154446, 196339, 29868999/2500000, 60937991/5000000, ⟨714372548681887, 38249677699162, 5344129/156250, 342024259/10000000, 312751561/10000000, 44080513/1250000⟩⟩,
⟨196339, 249596, 121875979/10000000, 12427599/1000000, ⟨633591342413474, 38249677699162, 340824251/10000000, 170412127/5000000, 312751561/10000000, 70320291/2000000⟩⟩,
⟨249596, 317299, 124275987/10000000, 31669/2500, ⟨561944847048356, 38249677699162, 339624247/10000000, 1358497/40000, 312751561/10000000, 70110953/2000000⟩⟩,
⟨317299, 403366, 126675997/10000000, 64537999/5000000, ⟨498400421141749, 38249677699162, 42303031/1250000, 338424251/10000000, 312751561/10000000, 13980161/400000⟩⟩,
⟨403366, 512778, 25815199/2000000, 8217249/625000, ⟨442041814332150, 38249677699162, 168612127/5000000, 337224257/10000000, 312751561/10000000, 348449219/10000000⟩⟩,
⟨512778, 651869, 131475981/10000000, 133875991/10000000, ⟨392055797766737, 38249677699162, 336024251/10000000, 168012127/5000000, 312751561/10000000, 86847581/2500000⟩⟩,
⟨651869, 828688, 33468997/2500000, 17034499/1250000, ⟨347722280987921, 38249677699162, 334824251/10000000, 167412127/5000000, 312751561/10000000, 173163667/5000000⟩⟩,
⟨828688, 1053469, 136275989/10000000, 17334499/1250000, ⟨308401984997296, 38249677699162, 1334497/40000, 333624253/10000000, 312751561/10000000, 43157529/1250000⟩⟩,
⟨1053469, 1339222, 138675989/10000000, 35268999/2500000, ⟨273527979422195, 38249677699162, 332424249/10000000, 83106063/2500000, 312751561/10000000, 172094503/5000000⟩⟩,
⟨1339222, 1702485, 141075993/10000000, 143475997/10000000, ⟨242597542822234, 38249677699162, 41403031/1250000, 331224251/10000000, 312751561/10000000, 343113641/10000000⟩⟩,
⟨1702485, 2164283, 71737997/5000000, 72937999/5000000, ⟨215164699224590, 38249677699162, 330024247/10000000, 1320097/40000, 312751561/10000000, 342034123/10000000⟩⟩,
⟨2164283, 2751343, 29175199/2000000, 148275999/10000000, ⟨190833966394617, 38249677699162, 328824247/10000000, 1315297/40000, 312751561/10000000, 170475219/5000000⟩⟩,
⟨2751343, 3497643, 37068999/2500000, 37669/2500, ⟨169254531531668, 38249677699162, 327624247/10000000, 1310497/40000, 312751561/10000000, 33986257/1000000⟩⟩,
⟨3497643, 4446376, 150675997/10000000, 153076001/10000000, ⟨150115297821123, 38249677699162, 163212123/5000000, 326424249/10000000, 312751561/10000000, 67754101/2000000⟩⟩,
⟨4446376, 5652452, 76537999/5000000, 155476001/10000000, ⟨133140322109710, 38249677699162, 162612123/5000000, 325224249/10000000, 312751561/10000000, 33767423/1000000⟩⟩,
⟨5652452, 7185674, 77737999/5000000, 39469/2500, ⟨118084879221900, 38249677699162, 162012123/5000000, 324024249/10000000, 312751561/10000000, 10517929/312500⟩⟩,
⟨7185674, 9134783, 157875997/10000000, 160276001/10000000, ⟨104731886727340, 38249677699162, 161412123/5000000, 322824249/10000000, 312751561/10000000, 67093797/2000000⟩⟩,
⟨9134783, 11612585, 80137999/5000000, 162676001/10000000, ⟨92888851222841, 38249677699162, 160812123/5000000, 321624249/10000000, 312751561/10000000, 167179993/5000000⟩⟩,
⟨11612585, 14762489, 81337999/5000000, 165076001/10000000, ⟨82385019974508, 38249677699162, 160212123/5000000, 320424249/10000000, 312751561/10000000, 83311679/2500000⟩⟩,
⟨14762489, 18766801, 82537999/5000000, 167476001/10000000, ⟨73068959058670, 38249677699162, 159612123/5000000, 319224249/10000000, 312751561/10000000, 332129159/10000000⟩⟩,
⟨18766801, 23857280, 83737999/5000000, 169876001/10000000, ⟨64806352841777, 38249677699162, 159012123/5000000, 318024249/10000000, 312751561/10000000, 331007301/10000000⟩⟩,
⟨23857280, 30328547, 84937999/5000000, 172276001/10000000, ⟨57478078697177, 38249677699162, 158412123/5000000, 316824249/10000000, 312751561/10000000, 2639049/80000⟩⟩,
⟨30328547, 38555140, 86137999/5000000, 174676001/10000000, ⟨50978482398117, 38249677699162, 157812123/5000000, 315624249/10000000, 312751561/10000000, 328750617/10000000⟩⟩,
⟨38555140, 49013189, 87337999/5000000, 177076001/10000000, ⟨45213857855814, 38249677699162, 157212123/5000000, 314424249/10000000, 312751561/10000000, 4095197/125000⟩⟩,
⟨49013189, 62307975, 88537999/5000000, 179476001/10000000, ⟨40101094513567, 38249677699162, 156612123/5000000, 313224249/10000000, 312751561/10000000, 163238269/5000000⟩⟩,
⟨62307975, 79208961, 89737999/5000000, 181876001/10000000, ⟨35566480096487, 35566480096487, 156012123/5000000, 312024249/10000000, 156012123/5000000, 162650123/5000000⟩⟩,
⟨79208961, 100694324, 90937999/5000000, 184276001/10000000, ⟨31544638117481, 31544638117481, 155412123/5000000, 310824249/10000000, 155412123/5000000, 162050123/5000000⟩⟩,
⟨100694324, 138668950, 92137999/5000000, 187476001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨138668950, 242763918, 93737999/5000000, 193076001/10000000, ⟨20315895760951, 20315895760951, 153212123/5000000, 306424249/10000000, 153212123/5000000, 159850123/5000000⟩⟩,
⟨242763918, 585279459, 96537999/5000000, 201876001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨585279459, 2898908141, 100937999/5000000, 217876001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2898908141, 60602379807, 108937999/5000000, 248276001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨60602379807, 38249677699161, 124137999/5000000, 78187891/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨401262249/10000000,[]⟩,⟨196690001/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2611 bins1 (restrictWindow PackedActualS8Row222.row (445/2) (223)) (223) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨292090582194980288, 41034631630034, 201079201/5000000, 80431681/2000000, 313454373/10000000, 80045717/2000000⟩, ⟨364195001, 2657, 98565999/5000000, 197132001/10000000, 9856191/1250000, 26382417/2000000⟩, 0, 1/20, 12012193015400678990712643863396944576569576736801745363276409811/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2657, 3378, 9856191/1250000, 10156299/1250000, ⟨5389994790857390, 41034631630035, 362233207/10000000, 36223321/1000000, 313454373/10000000, 46218991/1250000⟩⟩,
⟨3378, 4295, 81250389/10000000, 8365207/1000000, ⟨5282822662002607, 41034631630035, 22627023/625000, 362032371/10000000, 313454373/10000000, 369588303/10000000⟩⟩,
⟨4295, 5460, 83652067/10000000, 43026021/5000000, ⟨4685449861704256, 41034631630035, 180416191/5000000, 72166477/2000000, 313454373/10000000, 92152109/2500000⟩⟩,
⟨5460, 6941, 86052039/10000000, 88452013/10000000, ⟨4155627332611900, 41034631630035, 89908099/2500000, 359632399/10000000, 313454373/10000000, 367624741/10000000⟩⟩,
⟨6941, 8824, 8845201/1000000, 90852307/10000000, ⟨3685656581958355, 41034631630035, 358432249/10000000, 89608063/2500000, 313454373/10000000, 14665483/400000⟩⟩,
⟨8824, 11218, 5678269/625000, 93252751/10000000, ⟨3268811659971595, 41034631630035, 89308007/2500000, 357232031/10000000, 313454373/10000000, 73129099/2000000⟩⟩,
⟨11218, 14260, 23313187/2500000, 47826069/5000000, ⟨2899264604486041, 41034631630035, 178016167/5000000, 356032337/10000000, 313454373/10000000, 45581311/1250000⟩⟩,
⟨14260, 18129, 19130427/2000000, 98052683/10000000, ⟨2571347021929105, 41034631630035, 354832061/10000000, 5544251/156250, 313454373/10000000, 181825561/5000000⟩⟩,
⟨18129, 23046, 2451317/250000, 25113119/2500000, ⟨2280603767851829, 41034631630035, 70726433/2000000, 44204021/1250000, 313454373/10000000, 181324091/5000000⟩⟩,
⟨23046, 29298, 100452473/10000000, 102852747/10000000, ⟨2022686747185154, 41034631630035, 352432029/10000000, 11013501/312500, 313454373/10000000, 361641139/10000000⟩⟩,
⟨29298, 37245, 12856593/1250000, 105252731/10000000, ⟨1793963600498153, 41034631630035, 351232037/10000000, 8780801/250000, 313454373/10000000, 180315151/5000000⟩⟩,
⟨37245, 47348, 13156591/1250000, 67283/6250, ⟨1591097512619393, 41034631630035, 350032003/10000000, 175016003/5000000, 313454373/10000000, 179807751/5000000⟩⟩,
⟨47348, 59874, 107652797/10000000, 54999989/5000000, ⟨1414908904535067, 41034631630035, 174429207/5000000, 348858417/10000000, 313454373/10000000, 71723851/2000000⟩⟩,
⟨59874, 76517, 4399999/400000, 28113171/2500000, ⟨1251608918522094, 41034631630035, 347632061/10000000, 5431751/156250, 313454373/10000000, 357574177/10000000⟩⟩,
⟨76517, 97273, 112452681/10000000, 114852769/10000000, ⟨1110072799680653, 41034631630035, 173216009/5000000, 346432021/10000000, 313454373/10000000, 356547511/10000000⟩⟩,
⟨97273, 123658, 57426383/5000000, 117252751/10000000, ⟨984547122507123, 41034631630035, 345232027/10000000, 34523203/1000000, 313454373/10000000, 35551691/1000000⟩⟩,
⟨123658, 157200, 29313187/2500000, 119652743/10000000, ⟨873215317788041, 41034631630035, 344032031/10000000, 172016017/5000000, 313454373/10000000, 44310289/1250000⟩⟩,
⟨157200, 199841, 5982637/500000, 4882111/400000, ⟨774471283318345, 41034631630035, 68566403/2000000, 171416009/5000000, 313454373/10000000, 353443691/10000000⟩⟩,
⟨199841, 254048, 30513193/2500000, 124452787/10000000, ⟨686894005215239, 41034631630035, 34163201/1000000, 341632013/10000000, 313454373/10000000, 352401061/10000000⟩⟩,
⟨254048, 322958, 7778299/625000, 126852777/10000000, ⟨609220617945885, 41034631630035, 170216007/5000000, 340432017/10000000, 313454373/10000000, 175677203/5000000⟩⟩,
⟨322958, 410561, 63426387/5000000, 129252799/10000000, ⟨540329613162548, 41034631630035, 339232003/10000000, 169616003/5000000, 313454373/10000000, 87575923/2500000⟩⟩,
⟨410561, 521925, 32313199/2500000, 131652793/10000000, ⟨479229524492834, 41034631630035, 169016003/5000000, 338032009/10000000, 313454373/10000000, 349248931/10000000⟩⟩,
⟨521925, 663497, 13165279/1000000, 67026399/5000000, ⟨425038367154353, 41034631630035, 84208001/2500000, 336832007/10000000, 313454373/10000000, 87047523/2500000⟩⟩,
⟨663497, 843470, 26810559/2000000, 68226399/5000000, ⟨376975213657363, 41034631630035, 83908001/2500000, 335632007/10000000, 313454373/10000000, 347127167/10000000⟩⟩,
⟨843470, 1072260, 27290559/2000000, 138852793/10000000, ⟨334347102328580, 41034631630035, 167216003/5000000, 334432009/10000000, 313454373/10000000, 173030071/5000000⟩⟩,
⟨1072260, 1363110, 13885279/1000000, 35313199/2500000, ⟨296539236017671, 41034631630035, 66646401/2000000, 41654001/1250000, 313454373/10000000, 344989/10000⟩⟩,
⟨1363110, 1732853, 141252793/10000000, 143652799/10000000, ⟨263006665402670, 41034631630035, 332032003/10000000, 166016003/5000000, 313454373/10000000, 2686826/78125⟩⟩,
⟨1732853, 2202888, 35913199/2500000, 146052799/10000000, ⟨233265981449440, 41034631630035, 330832003/10000000, 165416003/5000000, 313454373/10000000, 342834313/10000000⟩⟩,
⟨2202888, 2800420, 36513199/2500000, 148452801/10000000, ⟨206888347604464, 41034631630035, 164816001/5000000, 65926401/2000000, 313454373/10000000, 17087537/500000⟩⟩,
⟨2800420, 3560031, 74226399/5000000, 94283/6250, ⟨183493517668414, 41034631630035, 328432003/10000000, 164216003/5000000, 313454373/10000000, 85165749/2500000⟩⟩,
⟨3560031, 4525687, 150852797/10000000, 153252801/10000000, ⟨162744139747151, 41034631630035, 163616001/5000000, 65446401/2000000, 313454373/10000000, 42446383/1250000⟩⟩,
⟨4525687, 5753276, 76626399/5000000, 155652801/10000000, ⟨144341100403920, 41034631630035, 163016001/5000000, 65206401/2000000, 313454373/10000000, 338474931/10000000⟩⟩,
⟨5753276, 7313847, 77826399/5000000, 158052801/10000000, ⟨128019073789333, 41034631630035, 162416001/5000000, 64966401/2000000, 313454373/10000000, 337374581/10000000⟩⟩,
⟨7313847, 9297722, 79026399/5000000, 160452801/10000000, ⟨113542731516497, 41034631630035, 161816001/5000000, 64726401/2000000, 313454373/10000000, 336270001/10000000⟩⟩,
⟨9297722, 11819721, 80226399/5000000, 162852801/10000000, ⟨100703369842394, 41034631630035, 161216001/5000000, 64486401/2000000, 313454373/10000000, 167580587/5000000⟩⟩,
⟨11819721, 15025810, 81426399/5000000, 165252801/10000000, ⟨89315877586595, 41034631630035, 160616001/5000000, 64246401/2000000, 313454373/10000000, 334048087/10000000⟩⟩,
⟨15025810, 19101549, 82626399/5000000, 167652801/10000000, ⟨79216075486481, 41034631630035, 160016001/5000000, 64006401/2000000, 313454373/10000000, 332930723/10000000⟩⟩,
⟨19101549, 24282828, 83826399/5000000, 170052801/10000000, ⟨70258356173007, 41034631630035, 159416001/5000000, 63766401/2000000, 313454373/10000000, 82952267/2500000⟩⟩,
⟨24282828, 30869524, 85026399/5000000, 172452801/10000000, ⟨62313572406697, 41034631630035, 158816001/5000000, 63526401/2000000, 313454373/10000000, 66136621/2000000⟩⟩,
⟨30869524, 39242857, 86226399/5000000, 174852801/10000000, ⟨55267180257913, 41034631630035, 158216001/5000000, 63286401/2000000, 313454373/10000000, 329552821/10000000⟩⟩,
⟨39242857, 49887448, 87426399/5000000, 177252801/10000000, ⟨49017591953808, 41034631630035, 157616001/5000000, 63046401/2000000, 313454373/10000000, 328418199/10000000⟩⟩,
⟨49887448, 63419376, 88626399/5000000, 179652801/10000000, ⟨43474704021948, 41034631630035, 157016001/5000000, 62806401/2000000, 313454373/10000000, 327279223/10000000⟩⟩,
⟨63419376, 80621828, 89826399/5000000, 182052801/10000000, ⟨38558603442361, 38558603442361, 156416001/5000000, 62566401/2000000, 156416001/5000000, 163054001/5000000⟩⟩,
⟨80621828, 102490431, 91026399/5000000, 184452801/10000000, ⟨34198413294584, 34198413294584, 155816001/5000000, 62326401/2000000, 155816001/5000000, 162454001/5000000⟩⟩,
⟨102490431, 141142418, 92226399/5000000, 187652801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨141142418, 247094150, 93826399/5000000, 193252801/10000000, ⟨22025023705343, 22025023705343, 153616001/5000000, 61446401/2000000, 153616001/5000000, 160254001/5000000⟩⟩,
⟨247094150, 645334922, 96626399/5000000, 202852801/10000000, ⟨13628718853557, 13628718853557, 151216001/5000000, 60486401/2000000, 151216001/5000000, 157854001/5000000⟩⟩,
⟨645334922, 3196364796, 101426399/5000000, 218852801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3196364796, 66820783544, 109426399/5000000, 249252801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨66820783544, 41034631630034, 124626399/5000000, 39181797/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨80431681/2000000,[]⟩,⟨197132001/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2657 bins2 (restrictWindow PackedActualS8Row222.row (223) (447/2)) (447/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨319475181673957504, 44022357685108, 201527279/5000000, 403054561/10000000, 157078593/5000000, 401100549/10000000⟩, ⟨380653473, 2705, 98786999/5000000, 197574001/10000000, 7902857/1000000, 132222843/10000000⟩, 0, 1/20, 80329145296099733823050242833998276075754410366623246742404487797/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2705, 3439, 7902857/1000000, 40714681/5000000, ⟨5842808489290205, 44022357685109, 181519939/5000000, 363039881/10000000, 157078593/5000000, 185275771/5000000⟩⟩,
⟨3439, 4371, 81429359/10000000, 5239217/625000, ⟨5727654125555641, 44022357685109, 362840823/10000000, 181420413/5000000, 157078593/5000000, 370389349/10000000⟩⟩,
⟨4371, 5557, 83827469/10000000, 43114069/5000000, ⟨5079804392921359, 44022357685109, 36164049/1000000, 361640493/10000000, 157078593/5000000, 184704541/5000000⟩⟩,
⟨5557, 7065, 17245627/2000000, 22157271/2500000, ⟨4505169181869616, 44022357685109, 360440017/10000000, 18022001/500000, 157078593/5000000, 184212439/5000000⟩⟩,
⟨7065, 8981, 88629081/10000000, 91028667/10000000, ⟨3995810092761725, 44022357685109, 179620113/5000000, 359240229/10000000, 157078593/5000000, 367437403/10000000⟩⟩,
⟨8981, 11418, 11378583/1250000, 18685893/2000000, ⟨3543824190609325, 44022357685109, 358039827/10000000, 35803983/1000000, 157078593/5000000, 183222791/5000000⟩⟩,
⟨11418, 14515, 46714731/5000000, 4791469/500000, ⟨3143103394186190, 44022357685109, 356839869/10000000, 5575623/156250, 157078593/5000000, 365450269/10000000⟩⟩,
⟨14515, 18452, 95829377/10000000, 49114641/5000000, ⟨2787696338995089, 44022357685109, 177819959/5000000, 355639921/10000000, 157078593/5000000, 182225547/5000000⟩⟩,
⟨18452, 23457, 98229279/10000000, 25157311/2500000, ⟨2472469561851847, 44022357685109, 354439937/10000000, 17721997/500000, 157078593/5000000, 181724007/5000000⟩⟩,
⟨23457, 29820, 100629241/10000000, 103029347/10000000, ⟨2192872433750036, 44022357685109, 70647977/2000000, 22077493/625000, 157078593/5000000, 362440981/10000000⟩⟩,
⟨29820, 37909, 3219667/312500, 329467/31250, ⟨1944894389637843, 44022357685109, 352039839/10000000, 176019921/5000000, 157078593/5000000, 11294689/312500⟩⟩,
⟨37909, 48192, 105429437/10000000, 21565897/2000000, ⟨1724962716417589, 44022357685109, 350839817/10000000, 17541991/500000, 157078593/5000000, 72083043/2000000⟩⟩,
⟨48192, 59868, 53914741/5000000, 859367/78125, ⟨1547639525419174, 44022357685109, 349755071/10000000, 174877537/5000000, 157078593/5000000, 179747243/5000000⟩⟩,
⟨59868, 71894, 109998973/10000000, 55914741/5000000, ⟨1412280179313145, 44022357685109, 174419909/5000000, 348839821/10000000, 157078593/5000000, 358715117/10000000⟩⟩,
⟨71894, 89997, 111829479/10000000, 57037659/5000000, ⟨1262272647101271, 44022357685109, 3477169/100000, 347716903/10000000, 157078593/5000000, 357755771/10000000⟩⟩,
⟨89997, 107254, 22815063/2000000, 115829553/10000000, ⟨1156273144018409, 44022357685109, 346839783/10000000, 173419893/5000000, 157078593/5000000, 357004007/10000000⟩⟩,
⟨107254, 136347, 2316591/200000, 23645917/2000000, ⟨1025520613487876, 44022357685109, 172819883/5000000, 345639769/10000000, 157078593/5000000, 355972049/10000000⟩⟩,
⟨136347, 173331, 59114791/5000000, 24125917/2000000, ⟨909555211101799, 44022357685109, 344439767/10000000, 34443977/1000000, 157078593/5000000, 354936119/10000000⟩⟩,
⟨173331, 220347, 60314791/5000000, 12302959/1000000, ⟨806702897236781, 44022357685109, 85809941/2500000, 343239767/10000000, 157078593/5000000, 44237023/1250000⟩⟩,
⟨220347, 280116, 123029587/10000000, 15678699/1250000, ⟨715481204854404, 44022357685109, 342039763/10000000, 171019883/5000000, 157078593/5000000, 88213059/2500000⟩⟩,
⟨280116, 356097, 125429589/10000000, 63914793/5000000, ⟨634575104924921, 44022357685109, 170419883/5000000, 340839769/10000000, 157078593/5000000, 43975533/1250000⟩⟩,
⟨356097, 452688, 127829583/10000000, 65114793/5000000, ⟨562817634586923, 44022357685109, 169819883/5000000, 339639769/10000000, 157078593/5000000, 43844031/1250000⟩⟩,
⟨452688, 575480, 130229583/10000000, 132629599/10000000, ⟨499174130633709, 44022357685109, 4230497/125000, 338439763/10000000, 157078593/5000000, 87424043/2500000⟩⟩,
⟨575480, 731578, 33157399/2500000, 135029593/10000000, ⟨442727877438964, 44022357685109, 337239763/10000000, 168619883/5000000, 157078593/5000000, 174318017/5000000⟩⟩,
⟨731578, 930018, 13502959/1000000, 68714797/5000000, ⟨392664383594195, 44022357685109, 168019881/5000000, 67207953/2000000, 157078593/5000000, 347571811/10000000⟩⟩,
⟨930018, 1182285, 137429591/10000000, 139829597/10000000, ⟨348262006530748, 44022357685109, 334839761/10000000, 83709941/2500000, 157078593/5000000, 346503491/10000000⟩⟩,
⟨1182285, 1502979, 69914797/5000000, 71114799/5000000, ⟨308880670546439, 44022357685109, 4170497/125000, 333639763/10000000, 157078593/5000000, 345431061/10000000⟩⟩,
⟨1502979, 1910661, 28445919/2000000, 180787/12500, ⟨273952563206107, 44022357685109, 332439759/10000000, 166219881/5000000, 157078593/5000000, 172177253/5000000⟩⟩,
⟨1910661, 2428926, 144629597/10000000, 147029599/10000000, ⟨242974135641557, 44022357685109, 4140497/125000, 331239763/10000000, 157078593/5000000, 171636907/5000000⟩⟩,
⟨2428926, 3087770, 36757399/2500000, 149429599/10000000, ⟨215498730461580, 44022357685109, 4125497/125000, 330039763/10000000, 157078593/5000000, 42773621/1250000⟩⟩,
⟨3087770, 3925326, 37357399/2500000, 151829601/10000000, ⟨191130203516667, 44022357685109, 328839759/10000000, 164419881/5000000, 157078593/5000000, 341099953/10000000⟩⟩,
⟨3925326, 4990067, 75914799/5000000, 192787/12500, ⟨169517289385855, 44022357685109, 327639759/10000000, 163819881/5000000, 157078593/5000000, 170003379/5000000⟩⟩,
⟨4990067, 6343619, 154229597/10000000, 156629601/10000000, ⟨150348341623501, 44022357685109, 163219879/5000000, 326439761/10000000, 157078593/5000000, 67781873/2000000⟩⟩,
⟨6343619, 8064320, 78314799/5000000, 159029601/10000000, ⟨133347018992718, 44022357685109, 325239759/10000000, 162619881/5000000, 157078593/5000000, 337807763/10000000⟩⟩,
⟨8064320, 10251760, 79514799/5000000, 161429601/10000000, ⟨118268196019544, 44022357685109, 324039759/10000000, 162019881/5000000, 157078593/5000000, 168350967/5000000⟩⟩,
⟨10251760, 13032541, 80714799/5000000, 163829601/10000000, ⟨104894480825206, 44022357685109, 322839759/10000000, 161419881/5000000, 157078593/5000000, 41948983/1250000⟩⟩,
⟨13032541, 16567607, 81914799/5000000, 166229601/10000000, ⟨93033057823979, 44022357685109, 321639759/10000000, 160819881/5000000, 157078593/5000000, 167238769/5000000⟩⟩,
⟨16567607, 21061557, 83114799/5000000, 168629601/10000000, ⟨82512918945509, 44022357685109, 160219879/5000000, 320439761/10000000, 157078593/5000000, 16667947/500000⟩⟩,
⟨21061557, 26774486, 84314799/5000000, 171029601/10000000, ⟨73182394708232, 44022357685109, 159619879/5000000, 319239761/10000000, 157078593/5000000, 41529507/1250000⟩⟩,
⟨26774486, 34037043, 85514799/5000000, 173429601/10000000, ⟨64906961072068, 44022357685109, 159019879/5000000, 318039761/10000000, 157078593/5000000, 331108871/10000000⟩⟩,
⟨34037043, 43269562, 86714799/5000000, 175829601/10000000, ⟨57567310255501, 44022357685109, 158419879/5000000, 316839761/10000000, 157078593/5000000, 329977369/10000000⟩⟩,
⟨43269562, 55006394, 87914799/5000000, 178229601/10000000, ⟨51057623918691, 44022357685109, 157819879/5000000, 315639761/10000000, 157078593/5000000, 164420767/5000000⟩⟩,
⟨55006394, 69926832, 89114799/5000000, 180629601/10000000, ⟨45284049985437, 44022357685109, 157219879/5000000, 314439761/10000000, 157078593/5000000, 327701351/10000000⟩⟩,
⟨69926832, 88894426, 90314799/5000000, 183029601/10000000, ⟨40163349336243, 40163349336243, 156619879/5000000, 313239761/10000000, 156619879/5000000, 163257879/5000000⟩⟩,
⟨88894426, 113006963, 91514799/5000000, 185429601/10000000, ⟨35621695415408, 35621695415408, 156019879/5000000, 312039761/10000000, 156019879/5000000, 162657879/5000000⟩⟩,
⟨113006963, 155625027, 92714799/5000000, 188629601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨155625027, 272448455, 94314799/5000000, 194229601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨272448455, 656845901, 97114799/5000000, 203029601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨656845901, 3253379047, 101514799/5000000, 219029601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3253379047, 68012680317, 109514799/5000000, 249429601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨68012680317, 44022357685108, 124714799/5000000, 314157189/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨403054561/10000000,[]⟩,⟨197574001/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2705 bins3 (restrictWindow PackedActualS8Row222.row (447/2) (224)) (224) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1)) (.split (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job7 entry :=
  priceJob pe _ _ _ 224 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 32).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row222.row 222 224) 224 entry=true
    exact (windowNode PackedActualS8Row222.row (222) (223) (224) entry (.split (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1)) (.split (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3)) (by decide +kernel) (windowNode PackedActualS8Row222.row (222) (445/2) (223) entry (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row222.row (223) (447/2) (224) entry (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon222J7K12End17MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon222J7K18End23MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨871/3200, 877/3200, 993202699783/500000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨219117412690986272, 44269851134729, 623881/15625, 399283843/10000000, 2454791/78125, 398408987/10000000⟩, ⟨333382154, 2565, 98123999/5000000, 196248001/10000000, 4906071/625000, 131301/10000⟩, 0, 1/20, 34152587362424742356790418691769560952572493334985117329557695587/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2565, 3261, 4906071/625000, 80897893/10000000, ⟨4548116218237163, 44269851134730, 180267447/5000000, 360534897/10000000, 2454791/78125, 368513719/10000000⟩⟩,
⟨3261, 4146, 8089789/1000000, 41649497/5000000, ⟨4033595132291502, 44269851134730, 359334343/10000000, 179667173/5000000, 2454791/78125, 183762853/5000000⟩⟩,
⟨4146, 5270, 83298991/10000000, 42848929/5000000, ⟨3577681254845408, 44269851134730, 358134911/10000000, 179067457/5000000, 2454791/78125, 183267387/5000000⟩⟩,
⟨5270, 6700, 17139571/2000000, 8809863/1000000, ⟨3172996198329366, 44269851134730, 178467263/5000000, 356934529/10000000, 2454791/78125, 182769599/5000000⟩⟩,
⟨6700, 8517, 88098627/10000000, 22624549/2500000, ⟨2814256186671762, 44269851134730, 177867371/5000000, 71146949/2000000, 2454791/78125, 182270127/5000000⟩⟩,
⟨8517, 10828, 90498193/10000000, 23224727/2500000, ⟨2495932462359318, 44269851134730, 177267193/5000000, 354534389/10000000, 2454791/78125, 363536953/10000000⟩⟩,
⟨10828, 13765, 18579781/2000000, 47649423/5000000, ⟨2213700408693140, 44269851134730, 176667209/5000000, 353334421/10000000, 2454791/78125, 362530083/10000000⟩⟩,
⟨13765, 17499, 95298843/10000000, 6106187/625000, ⟨1963361802761102, 44269851134730, 70426869/2000000, 88033587/2500000, 2454791/78125, 18075961/500000⟩⟩,
⟨17499, 22246, 97698989/10000000, 12512397/1250000, ⟨1741329616942876, 44269851134730, 87733563/2500000, 70186851/2000000, 2454791/78125, 360504423/10000000⟩⟩,
⟨22246, 28280, 100099173/10000000, 102499103/10000000, ⟨1544426520271236, 44269851134730, 349734289/10000000, 87433573/2500000, 2454791/78125, 71897161/2000000⟩⟩,
⟨28280, 35951, 1024991/100000, 104899123/10000000, ⟨1369782033533224, 44269851134730, 348534279/10000000, 174267141/5000000, 2454791/78125, 358463203/10000000⟩⟩,
⟨35951, 45703, 1311239/125000, 53649597/5000000, ⟨1214883402342787, 44269851134730, 86833561/2500000, 347334247/10000000, 2454791/78125, 2859493/80000⟩⟩,
⟨45703, 58099, 107299191/10000000, 109699039/10000000, ⟨1077513262672292, 44269851134730, 346134321/10000000, 86533581/2500000, 2454791/78125, 356406173/10000000⟩⟩,
⟨58099, 73859, 27424759/2500000, 112099133/10000000, ⟨955664033170272, 44269851134730, 172467137/5000000, 344934277/10000000, 2454791/78125, 22210727/625000⟩⟩,
⟨73859, 89997, 11209913/1000000, 57037659/5000000, ⟨865750870205951, 44269851134730, 171973091/5000000, 68789237/2000000, 2454791/78125, 70903363/2000000⟩⟩,
⟨89997, 110185, 22815063/2000000, 58049581/5000000, ⟨782430398612958, 44269851134730, 342934259/10000000, 171467131/5000000, 2454791/78125, 70727713/2000000⟩⟩,
⟨110185, 140073, 116099159/10000000, 118499191/10000000, ⟨693952489345884, 44269851134730, 68346849/2000000, 42716781/1250000, 2454791/78125, 44074171/1250000⟩⟩,
⟨140073, 178067, 29624797/2500000, 120899153/10000000, ⟨615481823964402, 44269851134730, 42566783/1250000, 340534267/10000000, 2454791/78125, 43943021/1250000⟩⟩,
⟨178067, 226368, 2417983/200000, 61649587/5000000, ⟨545882832299291, 44269851134730, 339334253/10000000, 21208391/625000, 2454791/78125, 350490897/10000000⟩⟩,
⟨226368, 287770, 123299171/10000000, 12569917/1000000, ⟨484154747409133, 44269851134730, 67626851/2000000, 169067129/5000000, 2454791/78125, 349433579/10000000⟩⟩,
⟨287770, 365828, 125699167/10000000, 128099187/10000000, ⟨429406369084657, 44269851134730, 336934247/10000000, 1347737/40000, 2454791/78125, 17418609/500000⟩⟩,
⟨365828, 465059, 8006199/625000, 130499197/10000000, ⟨380849093654760, 44269851134730, 167867121/5000000, 67146849/2000000, 2454791/78125, 347306697/10000000⟩⟩,
⟨465059, 591206, 65249597/5000000, 132899199/10000000, ⟨337782804073295, 44269851134730, 334534241/10000000, 83633561/2500000, 2454791/78125, 173118559/5000000⟩⟩,
⟨591206, 751570, 33224799/2500000, 67649599/5000000, ⟨299586497050488, 44269851134730, 333334241/10000000, 83333561/2500000, 2454791/78125, 13806537/400000⟩⟩,
⟨751570, 955433, 27059839/2000000, 137699201/10000000, ⟨265709348407355, 44269851134730, 2075839/62500, 332134243/10000000, 2454791/78125, 86021401/2500000⟩⟩,
⟨955433, 1214593, 68849599/5000000, 140099197/10000000, ⟨235663089109996, 44269851134730, 165467121/5000000, 66186849/2000000, 2454791/78125, 343003643/10000000⟩⟩,
⟨1214593, 1544050, 70049597/5000000, 28499839/2000000, ⟨209014431518686, 44269851134730, 329734243/10000000, 164867123/5000000, 2454791/78125, 85479381/2500000⟩⟩,
⟨1544050, 1962873, 17812399/1250000, 144899199/10000000, ⟨185379135492848, 44269851134730, 328534241/10000000, 82133561/2500000, 2454791/78125, 340827231/10000000⟩⟩,
⟨1962873, 2495301, 36224799/2500000, 147299201/10000000, ⟨164416531733122, 44269851134730, 2045839/62500, 327334243/10000000, 2454791/78125, 169866377/5000000⟩⟩,
⟨2495301, 3172149, 73649599/5000000, 46781/3125, ⟨145824388473212, 44269851134730, 2038339/62500, 326134243/10000000, 2454791/78125, 338634077/10000000⟩⟩,
⟨3172149, 4032592, 149699197/10000000, 152099201/10000000, ⟨129334625833667, 44269851134730, 2030839/62500, 324934243/10000000, 2454791/78125, 67506237/2000000⟩⟩,
⟨4032592, 5126429, 76049599/5000000, 48281/3125, ⟨114709524545452, 44269851134730, 2023339/62500, 323734243/10000000, 2454791/78125, 336424063/10000000⟩⟩,
⟨5126429, 6516969, 154499197/10000000, 156899201/10000000, ⟨101738217784086, 44269851134730, 2015839/62500, 322534243/10000000, 2454791/78125, 335312697/10000000⟩⟩,
⟨6516969, 8284691, 78449599/5000000, 159299201/10000000, ⟨90233706202982, 44269851134730, 2008339/62500, 321334243/10000000, 2454791/78125, 33419707/1000000⟩⟩,
⟨8284691, 10531907, 79649599/5000000, 161699201/10000000, ⟨80030115811329, 44269851134730, 2000839/62500, 320134243/10000000, 2454791/78125, 333077169/10000000⟩⟩,
⟨10531907, 13388678, 80849599/5000000, 164099201/10000000, ⟨70980344802063, 44269851134730, 1993339/62500, 318934243/10000000, 2454791/78125, 165976489/5000000⟩⟩,
⟨13388678, 17020345, 82049599/5000000, 166499201/10000000, ⟨62953919392986, 44269851134730, 1985839/62500, 317734243/10000000, 2454791/78125, 330824481/10000000⟩⟩,
⟨17020345, 21637100, 83249599/5000000, 168899201/10000000, ⟨55835116544913, 44269851134730, 1978339/62500, 316534243/10000000, 2454791/78125, 329691663/10000000⟩⟩,
⟨21637100, 25391372, 84449599/5000000, 170499201/10000000, ⟨51542308852747, 44269851134730, 1973339/62500, 315734243/10000000, 2454791/78125, 328934043/10000000⟩⟩,
⟨25391372, 32278760, 85249599/5000000, 172899201/10000000, ⟨45713927134088, 44269851134730, 1965839/62500, 314534243/10000000, 2454791/78125, 327793989/10000000⟩⟩,
⟨32278760, 41034346, 86449599/5000000, 175299201/10000000, ⟨40544616328203, 40544616328203, 1958339/62500, 313334243/10000000, 1958339/62500, 1020657/31250⟩⟩,
⟨41034346, 52164878, 87649599/5000000, 177699201/10000000, ⟨35959848643347, 35959848643347, 1950839/62500, 312134243/10000000, 1950839/62500, 1016907/31250⟩⟩,
⟨52164878, 66314557, 88849599/5000000, 180099201/10000000, ⟨31893524623150, 31893524623150, 1943339/62500, 310934243/10000000, 1943339/62500, 1013157/31250⟩⟩,
⟨66314557, 84302324, 90049599/5000000, 182499201/10000000, ⟨28287018827511, 28287018827511, 1935839/62500, 309734243/10000000, 1935839/62500, 1009407/31250⟩⟩,
⟨84302324, 116095072, 91249599/5000000, 185699201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨116095072, 203244450, 92849599/5000000, 191299201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨203244450, 490001984, 95649599/5000000, 200099201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨490001984, 2629133076, 100049599/5000000, 216899201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2629133076, 59540345777, 108449599/5000000, 248099201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨59540345777, 44269851134729, 124049599/5000000, 314213251/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨399283843/10000000,[]⟩,⟨196248001/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2565 bins0 (restrictWindow PackedActualS8Row222.row (222) (445/2)) (445/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨239602090738928864, 47516291637189, 200088779/5000000, 400177561/10000000, 39365117/1250000, 399280407/10000000⟩, ⟨348448151, 2611, 98344999/5000000, 196690001/10000000, 19668721/2500000, 65804729/5000000⟩, 0, 1/20, 142812489879088055342992575694574620017431036368558842808861020741/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2611, 3319, 19668721/2500000, 8107419/1000000, ⟨4929660819011068, 47516291637190, 22583779/625000, 361340467/10000000, 39365117/1250000, 184656561/5000000⟩⟩,
⟨3319, 4220, 81074187/10000000, 41737953/5000000, ⟨4371841816597127, 47516291637190, 180069803/5000000, 360139609/10000000, 39365117/1250000, 46040591/1250000⟩⟩,
⟨4220, 5364, 83475903/10000000, 42937327/5000000, ⟨3877718518362563, 47516291637190, 44867529/1250000, 71788047/2000000, 39365117/1250000, 367333723/10000000⟩⟩,
⟨5364, 6819, 85874651/10000000, 88274683/10000000, ⟨3439222869718435, 47516291637190, 178870109/5000000, 357740221/10000000, 39365117/1250000, 45792293/1250000⟩⟩,
⟨6819, 8669, 2206867/250000, 90675089/10000000, ⟨3050255112988698, 47516291637190, 71308003/2000000, 178270009/5000000, 39365117/1250000, 91334737/2500000⟩⟩,
⟨8669, 11021, 45337543/5000000, 4653779/500000, ⟨2705267182025678, 47516291637190, 355339769/10000000, 88834943/2500000, 39365117/1250000, 364335643/10000000⟩⟩,
⟨11021, 14011, 93075577/10000000, 47737991/5000000, ⟨2399308533914289, 47516291637190, 22133723/625000, 354139571/10000000, 39365117/1250000, 363328491/10000000⟩⟩,
⟨14011, 17811, 95475979/10000000, 97875717/10000000, ⟨2128023959733282, 47516291637190, 352939701/10000000, 44117463/1250000, 39365117/1250000, 90579431/2500000⟩⟩,
⟨17811, 22642, 48937857/5000000, 5013781/500000, ⟨1887397051382278, 47516291637190, 351739749/10000000, 43967469/1250000, 39365117/1250000, 5645359/156250⟩⟩,
⟨22642, 28784, 100275617/10000000, 102675751/10000000, ⟨1673960062177922, 47516291637190, 87634921/2500000, 350539687/10000000, 39365117/1250000, 36028421/1000000⟩⟩,
⟨28784, 36592, 25668937/2500000, 105075851/10000000, ⟨1484661995705146, 47516291637190, 174669817/5000000, 349339637/10000000, 39365117/1250000, 359261523/10000000⟩⟩,
⟨36592, 46518, 13134481/1250000, 26868987/2500000, ⟨1316770681108611, 47516291637190, 69627917/2000000, 87034897/2500000, 39365117/1250000, 44779361/1250000⟩⟩,
⟨46518, 59136, 21495189/2000000, 109875953/10000000, ⟨1167870511312477, 47516291637190, 346939583/10000000, 173469793/5000000, 39365117/1250000, 357204333/10000000⟩⟩,
⟨59136, 75176, 2197519/200000, 898207/80000, ⟨1035812286856205, 47516291637190, 172869811/5000000, 2765917/80000, 39365117/1250000, 4452123/125000⟩⟩,
⟨75176, 89997, 3508621/312500, 57037659/5000000, ⟨946687513387776, 47516291637190, 3448399/100000, 344839903/10000000, 39365117/1250000, 355391571/10000000⟩⟩,
⟨89997, 112150, 22815063/2000000, 116275927/10000000, ⟨848049156062336, 47516291637190, 85934899/2500000, 343739599/10000000, 39365117/1250000, 354436741/10000000⟩⟩,
⟨112150, 142571, 29068981/2500000, 29668989/2500000, ⟨752151052172834, 47516291637190, 342539581/10000000, 5352181/156250, 39365117/1250000, 17669577/500000⟩⟩,
⟨142571, 181244, 118675953/10000000, 30268999/2500000, ⟨667096782627735, 47516291637190, 341339561/10000000, 85334891/2500000, 39365117/1250000, 352342313/10000000⟩⟩,
⟨181244, 230406, 121075993/10000000, 7717249/625000, ⟨591662130573076, 47516291637190, 340139567/10000000, 34013957/1000000, 39365117/1250000, 351289073/10000000⟩⟩,
⟨230406, 292903, 123475981/10000000, 125875969/10000000, ⟨524757621973800, 47516291637190, 169469787/5000000, 338939577/10000000, 39365117/1250000, 43778973/1250000⟩⟩,
⟨292903, 372353, 62937983/5000000, 64137989/5000000, ⟨465418065434061, 47516291637190, 33773957/1000000, 337739573/10000000, 39365117/1250000, 349170423/10000000⟩⟩,
⟨372353, 473354, 5131039/400000, 13067599/1000000, ⟨412788547439527, 47516291637190, 84134891/2500000, 336539567/10000000, 39365117/1250000, 348104983/10000000⟩⟩,
⟨473354, 601751, 130675987/10000000, 16634499/1250000, ⟨366110559311969, 47516291637190, 335339563/10000000, 167669783/5000000, 39365117/1250000, 5422429/156250⟩⟩,
⟨601751, 764976, 133075989/10000000, 135475999/10000000, ⟨324710819881769, 47516291637190, 8353489/250000, 334139563/10000000, 39365117/1250000, 345961823/10000000⟩⟩,
⟨764976, 972475, 33868999/2500000, 68937999/5000000, ⟨287992675505214, 47516291637190, 8323489/250000, 332939563/10000000, 39365117/1250000, 13795363/400000⟩⟩,
⟨972475, 1236258, 27575199/2000000, 70137999/5000000, ⟨255426591334032, 47516291637190, 8293489/250000, 331739563/10000000, 39365117/1250000, 343802193/10000000⟩⟩,
⟨1236258, 1571592, 28055199/2000000, 71337999/5000000, ⟨226543059039721, 47516291637190, 8263489/250000, 330539563/10000000, 39365117/1250000, 85679041/2500000⟩⟩,
⟨1571592, 1997885, 28535199/2000000, 72537999/5000000, ⟨200925668589824, 47516291637190, 8233489/250000, 329339563/10000000, 39365117/1250000, 170812987/5000000⟩⟩,
⟨1997885, 2539810, 29015199/2000000, 36869/2500, ⟨178205068005289, 47516291637190, 328139559/10000000, 164069781/5000000, 39365117/1250000, 340531607/10000000⟩⟩,
⟨2539810, 3228731, 147475997/10000000, 149875999/10000000, ⟨158053724192902, 47516291637190, 8173489/250000, 326939563/10000000, 39365117/1250000, 339433051/10000000⟩⟩,
⟨3228731, 4104522, 37468999/2500000, 38069/2500, ⟨140181070237044, 47516291637190, 325739559/10000000, 162869781/5000000, 39365117/1250000, 21145643/625000⟩⟩,
⟨4104522, 5217870, 152275997/10000000, 38669/2500, ⟨124329457284777, 47516291637190, 324539559/10000000, 162269781/5000000, 39365117/1250000, 337223307/10000000⟩⟩,
⟨5217870, 6633213, 154675997/10000000, 39269/2500, ⟨110270334922568, 47516291637190, 323339559/10000000, 161669781/5000000, 39365117/1250000, 33611209/1000000⟩⟩,
⟨6633213, 8432467, 157075997/10000000, 159476001/10000000, ⟨97801010069911, 47516291637190, 322139559/10000000, 161069781/5000000, 39365117/1250000, 20937289/625000⟩⟩,
⟨8432467, 10719767, 79737999/5000000, 161876001/10000000, ⟨86741712575506, 47516291637190, 160469779/5000000, 320939561/10000000, 39365117/1250000, 333876893/10000000⟩⟩,
⟨10719767, 13627494, 80937999/5000000, 164276001/10000000, ⟨76932999547844, 47516291637190, 319739559/10000000, 159869781/5000000, 39365117/1250000, 332752883/10000000⟩⟩,
⟨13627494, 17323941, 82137999/5000000, 166676001/10000000, ⟨68233447919448, 47516291637190, 159269779/5000000, 318539561/10000000, 39365117/1250000, 2590817/78125⟩⟩,
⟨17323941, 22023045, 83337999/5000000, 169076001/10000000, ⟨60517639807291, 47516291637190, 317339559/10000000, 158669781/5000000, 39365117/1250000, 330491961/10000000⟩⟩,
⟨22023045, 27996778, 84537999/5000000, 171476001/10000000, ⟨53674330802038, 47516291637190, 158069779/5000000, 316139561/10000000, 39365117/1250000, 329355017/10000000⟩⟩,
⟨27996778, 35590880, 85737999/5000000, 173876001/10000000, ⟨47604861078785, 47516291637190, 157469779/5000000, 314939561/10000000, 39365117/1250000, 328213733/10000000⟩⟩,
⟨35590880, 45244876, 86937999/5000000, 176276001/10000000, ⟨42221724158815, 42221724158815, 156869779/5000000, 313739561/10000000, 156869779/5000000, 163507779/5000000⟩⟩,
⟨45244876, 57517511, 88137999/5000000, 178676001/10000000, ⟨37447309760153, 37447309760153, 156269779/5000000, 312539561/10000000, 156269779/5000000, 162907779/5000000⟩⟩,
⟨57517511, 67497424, 89337999/5000000, 180276001/10000000, ⟨34568223878139, 34568223878139, 155869779/5000000, 311739561/10000000, 155869779/5000000, 162507779/5000000⟩⟩,
⟨67497424, 85806043, 90137999/5000000, 182676001/10000000, ⟨30659264202257, 30659264202257, 155269779/5000000, 310539561/10000000, 155269779/5000000, 161907779/5000000⟩⟩,
⟨85806043, 118165884, 91337999/5000000, 185876001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨118165884, 206869765, 92937999/5000000, 191476001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨206869765, 540281036, 95737999/5000000, 201076001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨540281036, 2898908141, 100537999/5000000, 217876001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2898908141, 65649774315, 108937999/5000000, 249076001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨65649774315, 47516291637189, 124537999/5000000, 314920939/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨400177561/10000000,[]⟩,⟨196690001/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2611 bins1 (restrictWindow PackedActualS8Row222.row (445/2) (223)) (223) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨262001824416521696, 51000803325024, 401071277/10000000, 5013391/125000, 315628623/10000000, 200075913/5000000⟩, ⟨364195001, 2657, 98565999/5000000, 197132001/10000000, 9856191/1250000, 26382417/2000000⟩, 0, 1/20, 11943696709728062532677013841874222675244202859539552442818307763/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2657, 3378, 9856191/1250000, 10156299/1250000, ⟨5343238439361621, 51000803325025, 181073041/5000000, 72429217/2000000, 315628623/10000000, 370112563/10000000⟩⟩,
⟨3378, 4295, 81250389/10000000, 8365207/1000000, ⟨4738629931552155, 51000803325025, 360945243/10000000, 180472623/5000000, 315628623/10000000, 369124057/10000000⟩⟩,
⟨4295, 5460, 83652067/10000000, 43026021/5000000, ⟨4202793540118977, 51000803325025, 359745257/10000000, 17987263/500000, 315628623/10000000, 368132427/10000000⟩⟩,
⟨5460, 6941, 86052039/10000000, 88452013/10000000, ⟨3727548949225219, 51000803325025, 358545271/10000000, 179272637/5000000, 315628623/10000000, 367136959/10000000⟩⟩,
⟨6941, 8824, 8845201/1000000, 90852307/10000000, ⟨3305990701203917, 51000803325025, 89336281/2500000, 357345127/10000000, 315628623/10000000, 73227501/2000000⟩⟩,
⟨8824, 11218, 5678269/625000, 93252751/10000000, ⟨2932085698041635, 51000803325025, 356144903/10000000, 178072453/5000000, 315628623/10000000, 182567063/5000000⟩⟩,
⟨11218, 14260, 23313187/2500000, 47826069/5000000, ⟨2600606326069496, 51000803325025, 354945209/10000000, 88736303/2500000, 315628623/10000000, 182063657/5000000⟩⟩,
⟨14260, 18129, 19130427/2000000, 98052683/10000000, ⟨2306468102774020, 51000803325025, 44218117/1250000, 353744939/10000000, 315628623/10000000, 181558063/5000000⟩⟩,
⟨18129, 23046, 2451317/250000, 25113119/2500000, ⟨2045674815867587, 51000803325025, 4406813/125000, 352545043/10000000, 315628623/10000000, 90525339/2500000⟩⟩,
⟨23046, 29298, 100452473/10000000, 102852747/10000000, ⟨1814326275100072, 51000803325025, 43918113/1250000, 351344907/10000000, 315628623/10000000, 361082469/10000000⟩⟩,
⟨29298, 37245, 12856593/1250000, 105252731/10000000, ⟨1609164296689269, 51000803325025, 21884057/625000, 70028983/2000000, 315628623/10000000, 360059779/10000000⟩⟩,
⟨37245, 47348, 13156591/1250000, 67283/6250, ⟨1427195796585432, 51000803325025, 174472439/5000000, 348944881/10000000, 315628623/10000000, 359033113/10000000⟩⟩,
⟨47348, 59868, 107652797/10000000, 859367/78125, ⟨1269220278940980, 51000803325025, 34777179/1000000, 347771793/10000000, 315628623/10000000, 358025681/10000000⟩⟩,
⟨59868, 70634, 109998973/10000000, 11165267/1000000, ⟨1168496664150797, 51000803325025, 346944943/10000000, 173472473/5000000, 315628623/10000000, 357313321/10000000⟩⟩,
⟨70634, 89794, 111652667/10000000, 891037/78125, ⟨1036360181236495, 51000803325025, 34574491/1000000, 345744913/10000000, 315628623/10000000, 356276089/10000000⟩⟩,
⟨89794, 114151, 114052733/10000000, 14556597/1250000, ⟨919167197503838, 51000803325025, 34454489/1000000, 344544893/10000000, 315628623/10000000, 177617441/5000000⟩⟩,
⟨114151, 145114, 116452773/10000000, 118852751/10000000, ⟨815229188376957, 51000803325025, 343344903/10000000, 171672453/5000000, 315628623/10000000, 44273713/1250000⟩⟩,
⟨145114, 184476, 29713187/2500000, 30313187/2500000, ⟨723043524197683, 51000803325025, 42768113/1250000, 342144907/10000000, 315628623/10000000, 176570251/5000000⟩⟩,
⟨184476, 234516, 24250549/2000000, 15456599/1250000, ⟨641280653923338, 51000803325025, 170472441/5000000, 68188977/2000000, 315628623/10000000, 88021813/2500000⟩⟩,
⟨234516, 298128, 123652789/10000000, 7878299/625000, ⟨568765171120564, 51000803325025, 169872443/5000000, 339744889/10000000, 315628623/10000000, 175514993/5000000⟩⟩,
⟨298128, 378995, 126052781/10000000, 8028299/625000, ⟨504449431789658, 51000803325025, 169272443/5000000, 338544889/10000000, 315628623/10000000, 174984331/5000000⟩⟩,
⟨378995, 481797, 128452781/10000000, 130852783/10000000, ⟨447406543647747, 51000803325025, 168672443/5000000, 337344889/10000000, 315628623/10000000, 348903271/10000000⟩⟩,
⟨481797, 612485, 6542639/500000, 133252799/10000000, ⟨396813691850917, 51000803325025, 168072439/5000000, 336144881/10000000, 315628623/10000000, 347833791/10000000⟩⟩,
⟨612485, 778621, 33313199/2500000, 67826399/5000000, ⟨351942180970510, 51000803325025, 334944879/10000000, 167472441/5000000, 315628623/10000000, 10836257/312500⟩⟩,
⟨778621, 989821, 27130559/2000000, 27610559/2000000, ⟨312144757731941, 51000803325025, 4171811/125000, 333744883/10000000, 315628623/10000000, 345682547/10000000⟩⟩,
⟨989821, 1258309, 17256599/1250000, 28090559/2000000, ⟨276847576421634, 51000803325025, 332544881/10000000, 83136221/2500000, 315628623/10000000, 344600747/10000000⟩⟩,
⟨1258309, 1599625, 17556599/1250000, 142852799/10000000, ⟨245541715598405, 51000803325025, 165672439/5000000, 331344881/10000000, 315628623/10000000, 171757403/5000000⟩⟩,
⟨1599625, 2033522, 35713199/2500000, 90783/6250, ⟨217775961458629, 51000803325025, 165072439/5000000, 330144881/10000000, 315628623/10000000, 85606179/2500000⟩⟩,
⟨2033522, 2585113, 145252797/10000000, 147652799/10000000, ⟨193149955126864, 51000803325025, 164472439/5000000, 328944881/10000000, 315628623/10000000, 17066523/500000⟩⟩,
⟨2585113, 3286323, 36913199/2500000, 93783/6250, ⟨171308634857262, 51000803325025, 163872439/5000000, 327744881/10000000, 315628623/10000000, 340232023/10000000⟩⟩,
⟨3286323, 4177735, 150052797/10000000, 152452799/10000000, ⟨151937135085985, 51000803325025, 163272439/5000000, 326544881/10000000, 315628623/10000000, 339129391/10000000⟩⟩,
⟨4177735, 5310943, 38113199/2500000, 154852801/10000000, ⟨134756138392972, 51000803325025, 325344877/10000000, 4066811/125000, 315628623/10000000, 84505637/2500000⟩⟩,
⟨5310943, 6751531, 77426399/5000000, 98283/6250, ⟨119517979983700, 51000803325025, 162072439/5000000, 324144881/10000000, 315628623/10000000, 168455741/5000000⟩⟩,
⟨6751531, 8582879, 157252797/10000000, 159652801/10000000, ⟨106002933118410, 51000803325025, 322944877/10000000, 4036811/125000, 315628623/10000000, 13431847/400000⟩⟩,
⟨8582879, 10910978, 79826399/5000000, 162052801/10000000, ⟨94016166166713, 51000803325025, 321744877/10000000, 4021811/125000, 315628623/10000000, 334676613/10000000⟩⟩,
⟨10910978, 13870571, 81026399/5000000, 164452801/10000000, ⟨83384860693058, 51000803325025, 320544877/10000000, 4006811/125000, 315628623/10000000, 333552783/10000000⟩⟩,
⟨13870571, 17632952, 82226399/5000000, 166852801/10000000, ⟨73955736218923, 51000803325025, 319344877/10000000, 3991811/125000, 315628623/10000000, 332424667/10000000⟩⟩,
⟨17632952, 22415875, 83426399/5000000, 169252801/10000000, ⟨65592854227372, 51000803325025, 318144877/10000000, 3976811/125000, 315628623/10000000, 331292251/10000000⟩⟩,
⟨22415875, 28496162, 84626399/5000000, 171652801/10000000, ⟨58175642965312, 51000803325025, 316944877/10000000, 3961811/125000, 315628623/10000000, 330155519/10000000⟩⟩,
⟨28496162, 33440556, 85826399/5000000, 173252801/10000000, ⟨53702886893337, 51000803325025, 316144877/10000000, 3951811/125000, 315628623/10000000, 329395293/10000000⟩⟩,
⟨33440556, 42511279, 86626399/5000000, 175652801/10000000, ⟨47630187561001, 47630187561001, 314944877/10000000, 3936811/125000, 314944877/10000000, 328220877/10000000⟩⟩,
⟨42511279, 54042428, 87826399/5000000, 178052801/10000000, ⟨42244186481992, 42244186481992, 313744877/10000000, 3921811/125000, 313744877/10000000, 327020877/10000000⟩⟩,
⟨54042428, 68701390, 89026399/5000000, 180452801/10000000, ⟨37467232507786, 37467232507786, 312544877/10000000, 3906811/125000, 312544877/10000000, 325820877/10000000⟩⟩,
⟨68701390, 87336584, 90226399/5000000, 182852801/10000000, ⟨33230454154352, 33230454154352, 311344877/10000000, 3891811/125000, 311344877/10000000, 324620877/10000000⟩⟩,
⟨87336584, 120273635, 91426399/5000000, 186052801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨120273635, 210559746, 93026399/5000000, 191652801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨210559746, 549918146, 95826399/5000000, 201252801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨549918146, 2950616592, 100626399/5000000, 218052801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2950616592, 66820783544, 109026399/5000000, 249252801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨66820783544, 51000803325024, 124626399/5000000, 157814313/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨5013391/125000,[]⟩,⟨197132001/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2657 bins2 (restrictWindow PackedActualS8Row222.row (223) (447/2)) (447/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨286495646953185856, 54740844669831, 100491249/2500000, 401964999/10000000, 316336311/10000000, 100255811/2500000⟩, ⟨380653473, 2705, 98786999/5000000, 197574001/10000000, 7902857/1000000, 132222843/10000000⟩, 0, 1/20, 99887545700481054028714104828614327877615591807569158276864963853/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2705, 3439, 7902857/1000000, 40714681/5000000, ⟨5790712476452594, 54740844669832, 90737579/2500000, 362950319/10000000, 316336311/10000000, 74182173/2000000⟩⟩,
⟨3439, 4371, 81429359/10000000, 5239217/625000, ⟨5136386387283805, 54740844669832, 18087563/500000, 361751263/10000000, 316336311/10000000, 3699237/100000⟩⟩,
⟨4371, 5557, 83827469/10000000, 43114069/5000000, ⟨4555414409094535, 54740844669832, 22534433/625000, 360550931/10000000, 316336311/10000000, 184465833/5000000⟩⟩,
⟨5557, 7065, 17245627/2000000, 22157271/2500000, ⟨4040098991822578, 54740844669832, 179675227/5000000, 359350457/10000000, 316336311/10000000, 183967841/5000000⟩⟩,
⟨7065, 8981, 88629081/10000000, 91028667/10000000, ⟨3583321219599922, 54740844669832, 358150663/10000000, 179075333/5000000, 316336311/10000000, 366936423/10000000⟩⟩,
⟨8981, 11418, 11378583/1250000, 18685893/2000000, ⟨3177993980180689, 54740844669832, 44618783/1250000, 356950267/10000000, 316336311/10000000, 365932801/10000000⟩⟩,
⟨11418, 14515, 46714731/5000000, 4791469/500000, ⟨2818639731699462, 54740844669832, 177875153/5000000, 355750309/10000000, 316336311/10000000, 4561571/125000⟩⟩,
⟨14515, 18452, 95829377/10000000, 49114641/5000000, ⟨2499921471097247, 54740844669832, 88637589/2500000, 354550359/10000000, 316336311/10000000, 363914687/10000000⟩⟩,
⟨18452, 23457, 98229279/10000000, 25157311/2500000, ⟨2217235664389473, 54740844669832, 2826803/80000, 176675189/5000000, 316336311/10000000, 5670309/156250⟩⟩,
⟨23457, 29820, 100629241/10000000, 103029347/10000000, ⟨1966501445593299, 54740844669832, 352150323/10000000, 176075163/5000000, 316336311/10000000, 3618809/100000⟩⟩,
⟨29820, 37909, 3219667/312500, 329467/31250, ⟨1744122261689703, 54740844669832, 350950277/10000000, 8773757/250000, 316336311/10000000, 2819204/78125⟩⟩,
⟨37909, 48192, 105429437/10000000, 21565897/2000000, ⟨1546894212003397, 54740844669832, 174875127/5000000, 349750257/10000000, 316336311/10000000, 359831413/10000000⟩⟩,
⟨48192, 59868, 53914741/5000000, 859367/78125, ⟨1387876156019513, 54740844669832, 348665509/10000000, 43583189/1250000, 316336311/10000000, 358899949/10000000⟩⟩,
⟨59868, 71894, 109998973/10000000, 55914741/5000000, ⟨1266490002545511, 54740844669832, 69550051/2000000, 173875129/5000000, 316336311/10000000, 44763939/1250000⟩⟩,
⟨71894, 89997, 111829479/10000000, 57037659/5000000, ⟨1131967800339672, 54740844669832, 173313669/5000000, 346627341/10000000, 316336311/10000000, 89285259/2500000⟩⟩,
⟨89997, 107254, 22815063/2000000, 115829553/10000000, ⟨1036910663026785, 54740844669832, 17287511/500000, 345750223/10000000, 316336311/10000000, 44547571/1250000⟩⟩,
⟨107254, 136347, 2316591/200000, 23645917/2000000, ⟨919655761945483, 54740844669832, 86137551/2500000, 344550207/10000000, 316336311/10000000, 177668347/5000000⟩⟩,
⟨136347, 173331, 59114791/5000000, 24125917/2000000, ⟨815661508599407, 54740844669832, 85837551/2500000, 343350207/10000000, 316336311/10000000, 354288833/10000000⟩⟩,
⟨173331, 220347, 60314791/5000000, 12302959/1000000, ⟨723426675060873, 54740844669832, 171075101/5000000, 68430041/2000000, 316336311/10000000, 176618479/5000000⟩⟩,
⟨220347, 280116, 123029587/10000000, 15678699/1250000, ⟨641621829882241, 54740844669832, 1704751/50000, 340950203/10000000, 316336311/10000000, 352181057/10000000⟩⟩,
⟨280116, 356097, 125429589/10000000, 63914793/5000000, ⟨569067694940357, 54740844669832, 84937551/2500000, 339750207/10000000, 316336311/10000000, 2194507/62500⟩⟩,
⟨356097, 452688, 127829583/10000000, 65114793/5000000, ⟨504717773358062, 54740844669832, 84637551/2500000, 338550207/10000000, 316336311/10000000, 175028563/5000000⟩⟩,
⟨452688, 575480, 130229583/10000000, 132629599/10000000, ⟨447644210573294, 54740844669832, 337350197/10000000, 1686751/50000, 316336311/10000000, 174494529/5000000⟩⟩,
⟨575480, 731578, 33157399/2500000, 135029593/10000000, ⟨397024923834405, 54740844669832, 1680751/50000, 336150203/10000000, 316336311/10000000, 173958459/5000000⟩⟩,
⟨731578, 930018, 13502959/1000000, 68714797/5000000, ⟨352129501965824, 54740844669832, 1674751/50000, 334950203/10000000, 316336311/10000000, 8671017/250000⟩⟩,
⟨930018, 1182285, 137429591/10000000, 139829597/10000000, ⟨312310797813609, 54740844669832, 166875099/5000000, 333750201/10000000, 316336311/10000000, 345760331/10000000⟩⟩,
⟨1182285, 1502979, 69914797/5000000, 71114799/5000000, ⟨276994810914130, 54740844669832, 332550197/10000000, 1662751/50000, 316336311/10000000, 17233793/500000⟩⟩,
⟨1502979, 1910661, 28445919/2000000, 180787/12500, ⟨245672344308473, 54740844669832, 331350197/10000000, 1656751/50000, 316336311/10000000, 85896813/2500000⟩⟩,
⟨1910661, 2428926, 144629597/10000000, 147029599/10000000, ⟨217891830654190, 54740844669832, 330150197/10000000, 1650751/50000, 316336311/10000000, 85623623/2500000⟩⟩,
⟨2428926, 3087770, 36757399/2500000, 149429599/10000000, ⟨193252721158757, 54740844669832, 328950197/10000000, 1644751/50000, 316336311/10000000, 170698783/5000000⟩⟩,
⟨3087770, 3925326, 37357399/2500000, 151829601/10000000, ⟨171399765771743, 54740844669832, 81937549/2500000, 327750199/10000000, 316336311/10000000, 340296459/10000000⟩⟩,
⟨3925326, 4990067, 75914799/5000000, 192787/12500, ⟨152017960324428, 54740844669832, 81637549/2500000, 326550199/10000000, 316336311/10000000, 339191157/10000000⟩⟩,
⟨4990067, 6343619, 154229597/10000000, 156629601/10000000, ⟨134827829742727, 54740844669832, 81337549/2500000, 325350199/10000000, 316336311/10000000, 169040823/5000000⟩⟩,
⟨6343619, 8064320, 78314799/5000000, 159029601/10000000, ⟨119581559592275, 54740844669832, 81037549/2500000, 324150199/10000000, 316336311/10000000, 33696791/1000000⟩⟩,
⟨8064320, 10251760, 79514799/5000000, 161429601/10000000, ⟨106059328787502, 54740844669832, 80737549/2500000, 322950199/10000000, 316336311/10000000, 167924967/5000000⟩⟩,
⟨10251760, 13032541, 80714799/5000000, 163829601/10000000, ⟨94066186889300, 54740844669832, 80437549/2500000, 321750199/10000000, 316336311/10000000, 41840963/1250000⟩⟩,
⟨13032541, 16567607, 81914799/5000000, 166229601/10000000, ⟨83429222732285, 54740844669832, 80137549/2500000, 320550199/10000000, 316336311/10000000, 83400301/2500000⟩⟩,
⟨16567607, 21061557, 83114799/5000000, 168629601/10000000, ⟨73995081469003, 54740844669832, 79837549/2500000, 319350199/10000000, 316336311/10000000, 332470419/10000000⟩⟩,
⟨21061557, 26774486, 84314799/5000000, 171029601/10000000, ⟨65627750511511, 54740844669832, 79537549/2500000, 318150199/10000000, 316336311/10000000, 165667667/5000000⟩⟩,
⟨26774486, 34037043, 85514799/5000000, 173429601/10000000, ⟨58206592783427, 54740844669832, 79237549/2500000, 316950199/10000000, 316336311/10000000, 330195933/10000000⟩⟩,
⟨34037043, 43269562, 86714799/5000000, 175829601/10000000, ⟨51624616687240, 51624616687240, 78937549/2500000, 315750199/10000000, 78937549/2500000, 82256549/2500000⟩⟩,
⟨43269562, 55006394, 87914799/5000000, 178229601/10000000, ⟨45786927547337, 45786927547337, 78637549/2500000, 314550199/10000000, 78637549/2500000, 81956549/2500000⟩⟩,
⟨55006394, 69926832, 89114799/5000000, 180629601/10000000, ⟨40609361670161, 40609361670161, 78337549/2500000, 313350199/10000000, 78337549/2500000, 81656549/2500000⟩⟩,
⟨69926832, 88894426, 90314799/5000000, 183029601/10000000, ⟨36017272739629, 36017272739629, 78037549/2500000, 312150199/10000000, 78037549/2500000, 81356549/2500000⟩⟩,
⟨88894426, 122418982, 91514799/5000000, 186229601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨122418982, 214315545, 93114799/5000000, 191829601/10000000, ⟨23196435461929, 23196435461929, 76937549/2500000, 307750199/10000000, 76937549/2500000, 80256549/2500000⟩⟩,
⟨214315545, 559727155, 95914799/5000000, 201429601/10000000, ⟨14353568988278, 14353568988278, 75737549/2500000, 302950199/10000000, 75737549/2500000, 79056549/2500000⟩⟩,
⟨559727155, 3003247379, 100714799/5000000, 218229601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3003247379, 73677257026, 109114799/5000000, 250229601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨73677257026, 54740844669831, 125114799/5000000, 158168157/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨401964999/10000000,[]⟩,⟨197574001/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2705 bins3 (restrictWindow PackedActualS8Row222.row (447/2) (224)) (224) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1)) (.split (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job7 entry :=
  priceJob pe _ _ _ 224 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 32).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row222.row 222 224) 224 entry=true
    exact (windowNode PackedActualS8Row222.row (222) (223) (224) entry (.split (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1)) (.split (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3)) (by decide +kernel) (windowNode PackedActualS8Row222.row (222) (445/2) (223) entry (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row222.row (223) (447/2) (224) entry (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon222J7K18End23MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon222J7K24End29MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨877/3200, 883/3200, 989733269013/500000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨196641587154891456, 54968147663076, 39820159/1000000, 398201593/10000000, 79094437/2500000, 199147953/5000000⟩, ⟨333382154, 2565, 98123999/5000000, 196248001/10000000, 4906071/625000, 131301/10000⟩, 0, 1/20, 53007419753359600401628931687232419932237643124017230359118277823/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2565, 3533, 4906071/625000, 20424757/2500000, ⟨3921332005787137, 54968147663077, 89763019/2500000, 359052079/10000000, 79094437/2500000, 367695069/10000000⟩⟩,
⟨3533, 4491, 3267961/400000, 21024577/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4491, 5709, 16819661/2000000, 86497993/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5709, 7258, 8649799/1000000, 88898597/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7258, 9227, 44449297/5000000, 45649447/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9227, 11730, 91298891/10000000, 93699051/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨11730, 14911, 11712381/1250000, 48049273/5000000, ⟨1908763174834276, 54968147663077, 351852317/10000000, 2199077/62500, 79094437/2500000, 36163387/1000000⟩⟩,
⟨14911, 18956, 96098543/10000000, 98498759/10000000, ⟨1692903031908328, 54968147663077, 350652211/10000000, 175326107/5000000, 79094437/2500000, 360609899/10000000⟩⟩,
⟨18956, 24098, 24624689/2500000, 100898843/10000000, ⟨1501464031211101, 54968147663077, 349452169/10000000, 87363043/2500000, 79094437/2500000, 11236939/312500⟩⟩,
⟨24098, 30635, 2522471/250000, 51649493/5000000, ⟨1331669615017962, 54968147663077, 348252097/10000000, 3482521/100000, 79094437/2500000, 22409389/625000⟩⟩,
⟨30635, 38945, 103298983/10000000, 52849529/5000000, ⟨1181080716155684, 54968147663077, 347052061/10000000, 10845377/312500, 79094437/2500000, 357514473/10000000⟩⟩,
⟨38945, 49509, 21139811/2000000, 108099099/10000000, ⟨1047522489268817, 54968147663077, 345852041/10000000, 86463011/2500000, 79094437/2500000, 178237381/5000000⟩⟩,
⟨49509, 59874, 13512387/1250000, 54999989/5000000, ⟨952546742782821, 54968147663077, 344901601/10000000, 86225401/2500000, 79094437/2500000, 355648463/10000000⟩⟩,
⟨59874, 73859, 4399999/400000, 112099133/10000000, ⟨857637418959807, 54968147663077, 42981503/1250000, 343852027/10000000, 79094437/2500000, 177366531/5000000⟩⟩,
⟨73859, 89997, 11209913/1000000, 57037659/5000000, ⟨776947039978579, 54968147663077, 85715983/2500000, 68572787/2000000, 79094437/2500000, 70773697/2000000⟩⟩,
⟨89997, 110185, 22815063/2000000, 58049581/5000000, ⟨702173111355913, 54968147663077, 341852009/10000000, 85463003/2500000, 79094437/2500000, 352980231/10000000⟩⟩,
⟨110185, 140073, 116099159/10000000, 118499191/10000000, ⟨622770765861078, 54968147663077, 68130399/2000000, 170325999/5000000, 79094437/2500000, 351923159/10000000⟩⟩,
⟨140073, 178067, 29624797/2500000, 120899153/10000000, ⟨552349177744404, 54968147663077, 169726007/5000000, 339452017/10000000, 79094437/2500000, 43857759/1250000⟩⟩,
⟨178067, 226368, 2417983/200000, 61649587/5000000, ⟨489889257205329, 54968147663077, 338252003/10000000, 169126003/5000000, 79094437/2500000, 174898451/5000000⟩⟩,
⟨226368, 287770, 123299171/10000000, 12569917/1000000, ⟨434492890317998, 54968147663077, 67410401/2000000, 42131501/1250000, 79094437/2500000, 43590959/1250000⟩⟩,
⟨287770, 365828, 125699167/10000000, 128099187/10000000, ⟨385360291152709, 54968147663077, 335851997/10000000, 83963/2500, 79094437/2500000, 347654349/10000000⟩⟩,
⟨365828, 465059, 8006199/625000, 130499197/10000000, ⟨341783746545010, 54968147663077, 41831499/1250000, 66930399/2000000, 79094437/2500000, 346576929/10000000⟩⟩,
⟨465059, 591206, 65249597/5000000, 132899199/10000000, ⟨303134953497629, 54968147663077, 333451991/10000000, 166725997/5000000, 79094437/2500000, 345495401/10000000⟩⟩,
⟨591206, 751570, 33224799/2500000, 67649599/5000000, ⟨268856607727762, 54968147663077, 332251991/10000000, 166125997/5000000, 79094437/2500000, 172204873/5000000⟩⟩,
⟨751570, 955433, 27059839/2000000, 137699201/10000000, ⟨238454385486928, 54968147663077, 33105199/1000000, 331051993/10000000, 79094437/2500000, 6866399/200000⟩⟩,
⟨955433, 1214593, 68849599/5000000, 140099197/10000000, ⟨211490101618569, 54968147663077, 41231499/1250000, 65970399/2000000, 79094437/2500000, 342226001/10000000⟩⟩,
⟨1214593, 1544050, 70049597/5000000, 28499839/2000000, ⟨187574912679693, 54968147663077, 328651993/10000000, 82162999/2500000, 79094437/2500000, 341127881/10000000⟩⟩,
⟨1544050, 1962873, 17812399/1250000, 144899199/10000000, ⟨166363991711258, 54968147663077, 327451991/10000000, 163725997/5000000, 79094437/2500000, 170012787/5000000⟩⟩,
⟨1962873, 2495301, 36224799/2500000, 147299201/10000000, ⟨147551613344848, 54968147663077, 32625199/1000000, 326251993/10000000, 79094437/2500000, 33891907/1000000⟩⟩,
⟨2495301, 3172149, 73649599/5000000, 46781/3125, ⟨130866547040255, 54968147663077, 32505199/1000000, 325051993/10000000, 79094437/2500000, 337808353/10000000⟩⟩,
⟨3172149, 4032592, 149699197/10000000, 152099201/10000000, ⟨116068211036624, 54968147663077, 32385199/1000000, 323851993/10000000, 79094437/2500000, 336693407/10000000⟩⟩,
⟨4032592, 5126429, 76049599/5000000, 48281/3125, ⟨102943269963723, 54968147663077, 32265199/1000000, 322651993/10000000, 79094437/2500000, 167787109/5000000⟩⟩,
⟨5126429, 6516969, 154499197/10000000, 156899201/10000000, ⟨91302486523909, 54968147663077, 32145199/1000000, 321451993/10000000, 79094437/2500000, 334450771/10000000⟩⟩,
⟨6516969, 8284691, 78449599/5000000, 159299201/10000000, ⟨80978042706474, 54968147663077, 32025199/1000000, 320251993/10000000, 79094437/2500000, 6666461/200000⟩⟩,
⟨8284691, 10531907, 79649599/5000000, 161699201/10000000, ⟨71821078936904, 54968147663077, 31905199/1000000, 319051993/10000000, 79094437/2500000, 332191041/10000000⟩⟩,
⟨10531907, 13388678, 80849599/5000000, 164099201/10000000, ⟨63699582279949, 54968147663077, 31785199/1000000, 317851993/10000000, 79094437/2500000, 41381841/1250000⟩⟩,
⟨13388678, 17020345, 82049599/5000000, 166499201/10000000, ⟨56496462216429, 54968147663077, 31665199/1000000, 316651993/10000000, 79094437/2500000, 65982819/2000000⟩⟩,
⟨17020345, 21637100, 83249599/5000000, 168899201/10000000, ⟨50107865922340, 50107865922340, 31545199/1000000, 315451993/10000000, 31545199/1000000, 32872799/1000000⟩⟩,
⟨21637100, 27506145, 84449599/5000000, 171299201/10000000, ⟨44441690319067, 44441690319067, 31425199/1000000, 314251993/10000000, 31425199/1000000, 32752799/1000000⟩⟩,
⟨27506145, 34967163, 85649599/5000000, 173699201/10000000, ⟨39416243645425, 39416243645425, 31305199/1000000, 313051993/10000000, 31305199/1000000, 32632799/1000000⟩⟩,
⟨34967163, 44451977, 86849599/5000000, 176099201/10000000, ⟨34959071733973, 34959071733973, 31185199/1000000, 311851993/10000000, 31185199/1000000, 32512799/1000000⟩⟩,
⟨44451977, 56509538, 88049599/5000000, 178499201/10000000, ⟨31005915167151, 31005915167151, 31065199/1000000, 310651993/10000000, 31065199/1000000, 32392799/1000000⟩⟩,
⟨56509538, 71837702, 89249599/5000000, 180899201/10000000, ⟨27499779852935, 27499779852935, 30945199/1000000, 309451993/10000000, 30945199/1000000, 32272799/1000000⟩⟩,
⟨71837702, 107169258, 90449599/5000000, 184899201/10000000, ⟨22514915475341, 22514915475341, 30745199/1000000, 307451993/10000000, 30745199/1000000, 32072799/1000000⟩⟩,
⟨107169258, 187618274, 92449599/5000000, 190499201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨187618274, 490001984, 95249599/5000000, 200099201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨490001984, 2629133076, 100049599/5000000, 216899201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2629133076, 64499286585, 108449599/5000000, 248899201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨64499286585, 54968147663076, 124449599/5000000, 316377751/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨398201593/10000000,[]⟩,⟨196248001/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2565 bins0 (restrictWindow PackedActualS8Row222.row (222) (445/2)) (445/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨214972656755545344, 59027895312171, 399092871/10000000, 199546437/5000000, 317090311/10000000, 399166697/10000000⟩, ⟨348448151, 2611, 98344999/5000000, 196690001/10000000, 19668721/2500000, 65804729/5000000⟩, 0, 1/20, 35482233193701439814105439856337250507074051851437134716064428639/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2611, 3596, 19668721/2500000, 3275031/400000, ⟨4249163518391174, 59027895312172, 44981873/1250000, 359854987/10000000, 317090311/10000000, 184246377/5000000⟩⟩,
⟨3596, 4571, 20468943/2500000, 42137437/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4571, 6002, 84274871/10000000, 43499241/5000000, ⟨3289010728575930, 59027895312172, 357293631/10000000, 178646817/5000000, 317090311/10000000, 5724253/156250⟩⟩,
⟨6002, 8003, 86998479/10000000, 89875719/10000000, ⟨2848307524917246, 59027895312172, 88963753/2500000, 71171003/2000000, 317090311/10000000, 73028441/2000000⟩⟩,
⟨8003, 10174, 22468929/2500000, 92275909/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨10174, 12933, 46137953/5000000, 5917211/625000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨12933, 16442, 94675373/10000000, 19415189/2000000, ⟨1987174308741294, 59027895312172, 352254899/10000000, 176127451/5000000, 317090311/10000000, 362089763/10000000⟩⟩,
⟨16442, 20901, 48537971/5000000, 24868881/2500000, ⟨1762502546118430, 59027895312172, 351055109/10000000, 43881889/1250000, 317090311/10000000, 180532339/5000000⟩⟩,
⟨20901, 26571, 99475521/10000000, 50937879/5000000, ⟨1563181245797667, 59027895312172, 21865937/625000, 69970999/2000000, 317090311/10000000, 45004423/1250000⟩⟩,
⟨26571, 33779, 20375151/2000000, 104275947/10000000, ⟨1386404283199700, 59027895312172, 174327449/5000000, 348654901/10000000, 317090311/10000000, 44875271/1250000⟩⟩,
⟨33779, 42941, 13034493/1250000, 4267033/400000, ⟨1229637809774111, 59027895312172, 347454959/10000000, 173727481/5000000, 317090311/10000000, 35796513/1000000⟩⟩,
⟨42941, 54589, 53337911/5000000, 54537939/5000000, ⟨1090588004045512, 59027895312172, 86563733/2500000, 69250987/2000000, 317090311/10000000, 356924049/10000000⟩⟩,
⟨54589, 69397, 872607/80000, 111475991/10000000, ⟨967259352010800, 59027895312172, 86263719/2500000, 345054879/10000000, 317090311/10000000, 355878961/10000000⟩⟩,
⟨69397, 88220, 27868997/2500000, 113875891/10000000, ⟨857886352405709, 59027895312172, 171927463/5000000, 343854929/10000000, 317090311/10000000, 354829971/10000000⟩⟩,
⟨88220, 112150, 7117243/625000, 116275927/10000000, ⟨760875581576879, 59027895312172, 85663727/2500000, 342654911/10000000, 317090311/10000000, 176888457/5000000⟩⟩,
⟨112150, 142571, 29068981/2500000, 29668989/2500000, ⟨674835137992401, 59027895312172, 170727447/5000000, 341454897/10000000, 317090311/10000000, 352719839/10000000⟩⟩,
⟨142571, 181244, 118675953/10000000, 30268999/2500000, ⟨598523857752218, 59027895312172, 170127437/5000000, 340254877/10000000, 317090311/10000000, 14066349/400000⟩⟩,
⟨181244, 230406, 121075993/10000000, 7717249/625000, ⟨530843365008569, 59027895312172, 2119093/62500, 339054883/10000000, 317090311/10000000, 70118717/2000000⟩⟩,
⟨230406, 292903, 123475981/10000000, 125875969/10000000, ⟨470816176104851, 59027895312172, 337854887/10000000, 33785489/1000000, 317090311/10000000, 69904877/2000000⟩⟩,
⟨292903, 372353, 62937983/5000000, 64137989/5000000, ⟨417576314629923, 59027895312172, 336654883/10000000, 168327443/5000000, 317090311/10000000, 348451099/10000000⟩⟩,
⟨372353, 473354, 5131039/400000, 13067599/1000000, ⟨370356746252382, 59027895312172, 335454877/10000000, 2096593/62500, 317090311/10000000, 347373723/10000000⟩⟩,
⟨473354, 601751, 130675987/10000000, 16634499/1250000, ⟨328476931728065, 59027895312172, 83563719/2500000, 334254879/10000000, 317090311/10000000, 346292247/10000000⟩⟩,
⟨601751, 764976, 133075989/10000000, 135475999/10000000, ⟨291332798524341, 59027895312172, 41631859/1250000, 2664439/80000, 317090311/10000000, 345206651/10000000⟩⟩,
⟨764976, 972475, 33868999/2500000, 68937999/5000000, ⟨258389024856012, 59027895312172, 331854873/10000000, 82963719/2500000, 317090311/10000000, 344116929/10000000⟩⟩,
⟨972475, 1236258, 27575199/2000000, 70137999/5000000, ⟨229170508386423, 59027895312172, 330654873/10000000, 82663719/2500000, 317090311/10000000, 17151153/500000⟩⟩,
⟨1236258, 1571592, 28055199/2000000, 71337999/5000000, ⟨203256002988562, 59027895312172, 41181859/1250000, 2635639/80000, 317090311/10000000, 341925029/10000000⟩⟩,
⟨1571592, 1997885, 28535199/2000000, 72537999/5000000, ⟨180271902694716, 59027895312172, 41031859/1250000, 2626039/80000, 317090311/10000000, 170411413/5000000⟩⟩,
⟨1997885, 2539810, 29015199/2000000, 36869/2500, ⟨159886822348897, 59027895312172, 40881859/1250000, 2616439/80000, 317090311/10000000, 339716433/10000000⟩⟩,
⟨2539810, 3228731, 147475997/10000000, 149875999/10000000, ⟨141806896989384, 59027895312172, 40731859/1250000, 2606839/80000, 317090311/10000000, 84651459/2500000⟩⟩,
⟨3228731, 4104522, 37468999/2500000, 38069/2500, ⟨125771427965245, 59027895312172, 40581859/1250000, 2597239/80000, 317090311/10000000, 337491021/10000000⟩⟩,
⟨4104522, 5217870, 152275997/10000000, 38669/2500, ⟨111549250939575, 59027895312172, 40431859/1250000, 2587639/80000, 317090311/10000000, 336371973/10000000⟩⟩,
⟨5217870, 6633213, 154675997/10000000, 39269/2500, ⟨98935308897023, 59027895312172, 40281859/1250000, 2578039/80000, 317090311/10000000, 83812169/2500000⟩⟩,
⟨6633213, 8432467, 157075997/10000000, 159476001/10000000, ⟨87747744200667, 59027895312172, 321054871/10000000, 160527437/5000000, 317090311/10000000, 66824223/2000000⟩⟩,
⟨8432467, 10719767, 79737999/5000000, 161876001/10000000, ⟨77825265824581, 59027895312172, 319854871/10000000, 159927437/5000000, 317090311/10000000, 332989277/10000000⟩⟩,
⟨10719767, 13627494, 80937999/5000000, 164276001/10000000, ⟨69024820501227, 59027895312172, 318654871/10000000, 159327437/5000000, 317090311/10000000, 66370629/2000000⟩⟩,
⟨13627494, 17323941, 82137999/5000000, 166676001/10000000, ⟨61219522474108, 59027895312172, 317454871/10000000, 158727437/5000000, 317090311/10000000, 2583693/78125⟩⟩,
⟨17323941, 22023045, 83337999/5000000, 169076001/10000000, ⟨54296845949161, 54296845949161, 316254871/10000000, 158127437/5000000, 316254871/10000000, 329530871/10000000⟩⟩,
⟨22023045, 27996778, 84537999/5000000, 171476001/10000000, ⟨48156981671177, 48156981671177, 315054871/10000000, 157527437/5000000, 315054871/10000000, 328330871/10000000⟩⟩,
⟨27996778, 35590880, 85737999/5000000, 173876001/10000000, ⟨42711411361330, 42711411361330, 313854871/10000000, 156927437/5000000, 313854871/10000000, 327130871/10000000⟩⟩,
⟨35590880, 45244876, 86937999/5000000, 176276001/10000000, ⟨37881623600313, 37881623600313, 312654871/10000000, 156327437/5000000, 312654871/10000000, 325930871/10000000⟩⟩,
⟨45244876, 57517511, 88137999/5000000, 178676001/10000000, ⟨33597985905137, 33597985905137, 311454871/10000000, 155727437/5000000, 311454871/10000000, 324730871/10000000⟩⟩,
⟨57517511, 73119087, 89337999/5000000, 181076001/10000000, ⟨29798740329224, 29798740329224, 310254871/10000000, 155127437/5000000, 310254871/10000000, 323530871/10000000⟩⟩,
⟨73119087, 109080859, 90537999/5000000, 185076001/10000000, ⟨24397145206200, 24397145206200, 308254871/10000000, 154127437/5000000, 308254871/10000000, 321530871/10000000⟩⟩,
⟨109080859, 190964861, 92537999/5000000, 190676001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨190964861, 498742256, 95337999/5000000, 200276001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨498742256, 2676029491, 100137999/5000000, 217076001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2676029491, 65649774315, 108537999/5000000, 249076001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨65649774315, 59027895312171, 124537999/5000000, 158545157/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨199546437/5000000,[]⟩,⟨196690001/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2611 bins1 (restrictWindow PackedActualS8Row222.row (445/2) (223)) (223) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨235012561794142528, 63387481170758, 49998019/1250000, 79996831/2000000, 317802873/10000000, 400037487/10000000⟩, ⟨364195001, 2657, 98565999/5000000, 197132001/10000000, 9856191/1250000, 26382417/2000000⟩, 0, 1/20, 148444887323110779587493961910411232819574828813260441005179817881/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2657, 3660, 9856191/1250000, 41026093/5000000, ⟨4604480052343437, 63387481170759, 18032903/500000, 360658063/10000000, 317802873/10000000, 369290577/10000000⟩⟩,
⟨3660, 4653, 82052183/10000000, 21113169/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4653, 6002, 84452673/10000000, 43499241/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6002, 8145, 86998479/10000000, 90051597/10000000, ⟨3086566186963389, 63387481170759, 71331671/2000000, 178329179/5000000, 317802873/10000000, 36593987/1000000⟩⟩,
⟨8145, 10355, 45025797/5000000, 92452249/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨10355, 13164, 46226123/5000000, 94852413/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨13164, 16735, 9485241/1000000, 48626289/5000000, ⟨2153318542588476, 63387481170759, 44132233/1250000, 353057867/10000000, 317802873/10000000, 362886841/10000000⟩⟩,
⟨16735, 21274, 3890103/400000, 99652411/10000000, ⟨1909838135684996, 63387481170759, 351857947/10000000, 7037159/200000, 317802873/10000000, 14474463/400000⟩⟩,
⟨21274, 27045, 12456551/1250000, 3189143/312500, ⟨1693860519709001, 63387481170759, 70131573/2000000, 87664467/2500000, 317802873/10000000, 360832247/10000000⟩⟩,
⟨27045, 34381, 102052573/10000000, 20890519/2000000, ⟨1502318053963061, 63387481170759, 69891571/2000000, 174728929/5000000, 317802873/10000000, 44974881/1250000⟩⟩,
⟨34381, 43707, 6528287/625000, 106852637/10000000, ⟨1332433795635540, 63387481170759, 174128917/5000000, 348257837/10000000, 317802873/10000000, 358761893/10000000⟩⟩,
⟨43707, 55563, 53426317/5000000, 109252729/10000000, ⟨1181757304327021, 63387481170759, 86764447/2500000, 347057791/10000000, 317802873/10000000, 357720757/10000000⟩⟩,
⟨55563, 70634, 54626363/5000000, 11165267/1000000, ⟨1048127794917270, 63387481170759, 172928909/5000000, 345857821/10000000, 317802873/10000000, 71335143/2000000⟩⟩,
⟨70634, 89794, 111652667/10000000, 891037/78125, ⟨929602920423311, 63387481170759, 68931557/2000000, 86164447/2500000, 317802873/10000000, 44453329/1250000⟩⟩,
⟨89794, 114151, 114052733/10000000, 14556597/1250000, ⟨824482189326697, 63387481170759, 68691553/2000000, 42932221/1250000, 317802873/10000000, 177286781/5000000⟩⟩,
⟨114151, 145114, 116452773/10000000, 118852751/10000000, ⟨731251014898465, 63387481170759, 171128889/5000000, 342257781/10000000, 317802873/10000000, 353516509/10000000⟩⟩,
⟨145114, 184476, 29713187/2500000, 30313187/2500000, ⟨648561555969263, 63387481170759, 341057779/10000000, 170528891/5000000, 317802873/10000000, 17622771/500000⟩⟩,
⟨184476, 234516, 24250549/2000000, 15456599/1250000, ⟨575221220856679, 63387481170759, 339857757/10000000, 2124111/62500, 317802873/10000000, 5490473/156250⟩⟩,
⟨234516, 298128, 123652789/10000000, 7878299/625000, ⟨510175683783905, 63387481170759, 338657761/10000000, 84664441/2500000, 317802873/10000000, 175160547/5000000⟩⟩,
⟨298128, 378995, 126052781/10000000, 8028299/625000, ⟨452485220377774, 63387481170759, 337457761/10000000, 84364441/2500000, 317802873/10000000, 174623923/5000000⟩⟩,
⟨378995, 481797, 128452781/10000000, 130852783/10000000, ⟨401318419138039, 63387481170759, 336257761/10000000, 84064441/2500000, 317802873/10000000, 174085259/5000000⟩⟩,
⟨481797, 612485, 6542639/500000, 133252799/10000000, ⟨355937224805814, 63387481170759, 335057753/10000000, 83764439/2500000, 317802873/10000000, 347089089/10000000⟩⟩,
⟨612485, 778621, 33313199/2500000, 67826399/5000000, ⟨315688006133146, 63387481170759, 166928877/5000000, 333857757/10000000, 317802873/10000000, 8650089/250000⟩⟩,
⟨778621, 989821, 27130559/2000000, 27610559/2000000, ⟨279990184528541, 63387481170759, 66531551/2000000, 166328879/5000000, 317802873/10000000, 344913909/10000000⟩⟩,
⟨989821, 1258309, 17256599/1250000, 28090559/2000000, ⟨248329027121255, 63387481170759, 82864439/2500000, 331457759/10000000, 317802873/10000000, 171910061/5000000⟩⟩,
⟨1258309, 1599625, 17556599/1250000, 142852799/10000000, ⟨220248037350964, 63387481170759, 330257753/10000000, 82564439/2500000, 317802873/10000000, 342722181/10000000⟩⟩,
⟨1599625, 2033522, 35713199/2500000, 90783/6250, ⟨195342481731009, 63387481170759, 329057753/10000000, 82264439/2500000, 317802873/10000000, 341620077/10000000⟩⟩,
⟨2033522, 2585113, 145252797/10000000, 147652799/10000000, ⟨173253243048510, 63387481170759, 327857753/10000000, 81964439/2500000, 317802873/10000000, 68102759/2000000⟩⟩,
⟨2585113, 3286323, 36913199/2500000, 93783/6250, ⟨153661835084246, 63387481170759, 326657753/10000000, 81664439/2500000, 317802873/10000000, 169701659/5000000⟩⟩,
⟨3286323, 4177735, 150052797/10000000, 152452799/10000000, ⟨136285827122542, 63387481170759, 325457753/10000000, 81364439/2500000, 317802873/10000000, 338288633/10000000⟩⟩,
⟨4177735, 5310943, 38113199/2500000, 154852801/10000000, ⟨120874674715516, 63387481170759, 40532219/1250000, 64851551/2000000, 317802873/10000000, 84292431/2500000⟩⟩,
⟨5310943, 6751531, 77426399/5000000, 98283/6250, ⟨107206225448939, 63387481170759, 323057753/10000000, 80764439/2500000, 317802873/10000000, 168023289/5000000⟩⟩,
⟨6751531, 8582879, 157252797/10000000, 159652801/10000000, ⟨95083387015835, 63387481170759, 40232219/1250000, 64371551/2000000, 317802873/10000000, 334919177/10000000⟩⟩,
⟨8582879, 10910978, 79826399/5000000, 162052801/10000000, ⟨84331397730183, 63387481170759, 40082219/1250000, 64131551/2000000, 317802873/10000000, 333787509/10000000⟩⟩,
⟨10910978, 13870571, 81026399/5000000, 164452801/10000000, ⟨74795241483394, 63387481170759, 39932219/1250000, 63891551/2000000, 317802873/10000000, 332651557/10000000⟩⟩,
⟨13870571, 17632952, 82226399/5000000, 166852801/10000000, ⟨66337427485048, 63387481170759, 39782219/1250000, 63651551/2000000, 317802873/10000000, 331511307/10000000⟩⟩,
⟨17632952, 22415875, 83426399/5000000, 169252801/10000000, ⟨58836020480751, 58836020480751, 39632219/1250000, 63411551/2000000, 39632219/1250000, 41291719/1250000⟩⟩,
⟨22415875, 28496162, 84626399/5000000, 171652801/10000000, ⟨52182869022943, 52182869022943, 39482219/1250000, 63171551/2000000, 39482219/1250000, 41141719/1250000⟩⟩,
⟨28496162, 36225722, 85826399/5000000, 174052801/10000000, ⟨46282052810456, 46282052810456, 39332219/1250000, 62931551/2000000, 39332219/1250000, 40991719/1250000⟩⟩,
⟨36225722, 46051919, 87026399/5000000, 176452801/10000000, ⟨41048498184316, 41048498184316, 39182219/1250000, 62691551/2000000, 39182219/1250000, 40841719/1250000⟩⟩,
⟨46051919, 58543463, 88226399/5000000, 178852801/10000000, ⟨36406751904943, 36406751904943, 39032219/1250000, 62451551/2000000, 39032219/1250000, 40691719/1250000⟩⟩,
⟨58543463, 74423328, 89426399/5000000, 181252801/10000000, ⟨32289892211262, 32289892211262, 38882219/1250000, 62211551/2000000, 38882219/1250000, 40541719/1250000⟩⟩,
⟨74423328, 111026558, 90626399/5000000, 185252801/10000000, ⟨26436727861113, 26436727861113, 38632219/1250000, 61811551/2000000, 38632219/1250000, 40291719/1250000⟩⟩,
⟨111026558, 194371143, 92626399/5000000, 190852801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨194371143, 507638429, 95426399/5000000, 200452801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨507638429, 2723762408, 100226399/5000000, 217252801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2723762408, 66820783544, 108626399/5000000, 249252801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨66820783544, 63387481170758, 124626399/5000000, 79450719/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨79996831/2000000,[]⟩,⟨197132001/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2657 bins2 (restrictWindow PackedActualS8Row222.row (223) (447/2)) (447/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨256920601134178144, 68069050199469, 400875433/10000000, 100218859/2500000, 79628859/2500000, 100227069/2500000⟩, ⟨380653473, 2705, 98786999/5000000, 197574001/10000000, 7902857/1000000, 132222843/10000000⟩, 0, 1/20, 31051997843645753269230729299801317853336840876281979529134663451/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2705, 3725, 7902857/1000000, 82228223/10000000, ⟨4989601399692537, 68069050199470, 361461323/10000000, 180730663/5000000, 79628859/2500000, 74017711/2000000⟩⟩,
⟨3725, 5130, 4111411/500000, 85428611/10000000, ⟨4251775341295355, 68069050199470, 359861129/10000000, 89965283/2500000, 79628859/2500000, 184376489/5000000⟩⟩,
⟨5130, 7065, 667411/78125, 22157271/2500000, ⟨3623038160123461, 68069050199470, 89565223/2500000, 71652179/2000000, 79628859/2500000, 367410541/10000000⟩⟩,
⟨7065, 8981, 88629081/10000000, 91028667/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨8981, 11418, 11378583/1250000, 18685893/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨11418, 14515, 46714731/5000000, 4791469/500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨14515, 18452, 95829377/10000000, 49114641/5000000, ⟨2241853703443873, 68069050199470, 353460793/10000000, 88365199/2500000, 79628859/2500000, 363342521/10000000⟩⟩,
⟨18452, 23457, 98229279/10000000, 25157311/2500000, ⟨1988349651414317, 68069050199470, 88065203/2500000, 70452163/2000000, 79628859/2500000, 181157913/5000000⟩⟩,
⟨23457, 29820, 100629241/10000000, 103029347/10000000, ⟨1763498813703166, 68069050199470, 8776519/250000, 351060763/10000000, 79628859/2500000, 361285153/10000000⟩⟩,
⟨29820, 37909, 3219667/312500, 329467/31250, ⟨1564075910717222, 68069050199470, 174930357/5000000, 349860717/10000000, 79628859/2500000, 360250557/10000000⟩⟩,
⟨37909, 48192, 105429437/10000000, 21565897/2000000, ⟨1387207781568274, 68069050199470, 87165173/2500000, 69732139/2000000, 79628859/2500000, 359212039/10000000⟩⟩,
⟨48192, 59868, 53914741/5000000, 859367/78125, ⟨1244605215110278, 68069050199470, 173787973/5000000, 347575949/10000000, 79628859/2500000, 8956747/250000⟩⟩,
⟨59868, 71894, 109998973/10000000, 55914741/5000000, ⟨1135749796706653, 68069050199470, 346660693/10000000, 43332587/1250000, 79628859/2500000, 178736207/5000000⟩⟩,
⟨71894, 89997, 111829479/10000000, 57037659/5000000, ⟨1015114368475293, 68069050199470, 13821511/400000, 172768889/5000000, 79628859/2500000, 356490847/10000000⟩⟩,
⟨89997, 116187, 22815063/2000000, 29157391/2500000, ⟨893408792608995, 68069050199470, 86065163/2500000, 68852131/2000000, 79628859/2500000, 355370241/10000000⟩⟩,
⟨116187, 147703, 116629561/10000000, 119029589/10000000, ⟨792381510701698, 68069050199470, 343060639/10000000, 171530321/5000000, 79628859/2500000, 177156581/5000000⟩⟩,
⟨147703, 187767, 59514793/5000000, 121429573/10000000, ⟨702779941738002, 68069050199470, 42732581/1250000, 341860651/10000000, 79628859/2500000, 353252087/10000000⟩⟩,
⟨187767, 238699, 12142957/1000000, 30957397/2500000, ⟨623309421778229, 68069050199470, 2129129/62500, 340660643/10000000, 79628859/2500000, 352186967/10000000⟩⟩,
⟨238699, 303446, 24765917/2000000, 126229591/10000000, ⟨552825774331640, 68069050199470, 339460639/10000000, 169730321/5000000, 79628859/2500000, 351117809/10000000⟩⟩,
⟨303446, 385755, 31557397/2500000, 128629579/10000000, ⟨490312775683792, 68069050199470, 67652129/2000000, 42282581/1250000, 79628859/2500000, 350044601/10000000⟩⟩,
⟨385755, 490391, 16078697/1250000, 26205917/2000000, ⟨434868295206963, 68069050199470, 168530321/5000000, 67412129/2000000, 79628859/2500000, 348967313/10000000⟩⟩,
⟨490391, 623410, 65514791/5000000, 66714799/5000000, ⟨385693312907308, 68069050199470, 67172127/2000000, 167930319/5000000, 79628859/2500000, 173942969/5000000⟩⟩,
⟨623410, 792509, 26685919/2000000, 135829593/10000000, ⟨342079374930113, 68069050199470, 167330319/5000000, 334660641/10000000, 79628859/2500000, 346800473/10000000⟩⟩,
⟨792509, 1007477, 13582959/1000000, 138229599/10000000, ⟨303397097188006, 68069050199470, 66692127/2000000, 166730319/5000000, 79628859/2500000, 345710889/10000000⟩⟩,
⟨1007477, 1280754, 34557399/2500000, 140629597/10000000, ⟨269089115373931, 68069050199470, 83065159/2500000, 332260639/10000000, 79628859/2500000, 344617183/10000000⟩⟩,
⟨1280754, 1628158, 70314797/5000000, 178787/12500, ⟨238660594260070, 68069050199470, 165530317/5000000, 331060637/10000000, 79628859/2500000, 343519333/10000000⟩⟩,
⟨1628158, 2069794, 143029597/10000000, 72714799/5000000, ⟨211672982730299, 68069050199470, 65972127/2000000, 164930319/5000000, 79628859/2500000, 342417331/10000000⟩⟩,
⟨2069794, 2631224, 29085919/2000000, 73914799/5000000, ⟨187737089426903, 68069050199470, 65732127/2000000, 164330319/5000000, 79628859/2500000, 170655579/5000000⟩⟩,
⟨2631224, 3344942, 29565919/2000000, 150229601/10000000, ⟨166507843280338, 68069050199470, 163730317/5000000, 327460637/10000000, 79628859/2500000, 425251/12500⟩⟩,
⟨3344942, 4252255, 75114799/5000000, 152629601/10000000, ⟨147679203441967, 68069050199470, 326260633/10000000, 81565159/2500000, 79628859/2500000, 84771561/2500000⟩⟩,
⟨4252255, 5405675, 76314799/5000000, 193787/12500, ⟨130979710343106, 68069050199470, 162530317/5000000, 325060637/10000000, 79628859/2500000, 84491869/2500000⟩⟩,
⟨5405675, 6871960, 155029597/10000000, 157429601/10000000, ⟨116168579791113, 68069050199470, 161930317/5000000, 323860637/10000000, 79628859/2500000, 168422239/5000000⟩⟩,
⟨6871960, 8735973, 78714799/5000000, 199787/12500, ⟨103032289355369, 68069050199470, 161330317/5000000, 322660637/10000000, 79628859/2500000, 167858619/5000000⟩⟩,
⟨8735973, 11105599, 159829597/10000000, 162229601/10000000, ⟨91381439999698, 68069050199470, 160730317/5000000, 321460637/10000000, 79628859/2500000, 334585739/10000000⟩⟩,
⟨11105599, 14117983, 81114799/5000000, 164629601/10000000, ⟨81048067512135, 68069050199470, 160130317/5000000, 320260637/10000000, 79628859/2500000, 333449967/10000000⟩⟩,
⟨14117983, 17947475, 82314799/5000000, 167029601/10000000, ⟨71883185216072, 68069050199470, 319060633/10000000, 79765159/2500000, 79628859/2500000, 66461981/2000000⟩⟩,
⟨17947475, 22815712, 83514799/5000000, 169429601/10000000, ⟨63754666505314, 63754666505314, 317860633/10000000, 79465159/2500000, 317860633/10000000, 331136633/10000000⟩⟩,
⟨22815712, 29004455, 84714799/5000000, 171829601/10000000, ⟨56545316166395, 56545316166395, 316660633/10000000, 79165159/2500000, 316660633/10000000, 329936633/10000000⟩⟩,
⟨29004455, 36871888, 85914799/5000000, 174229601/10000000, ⟨50151197035179, 50151197035179, 315460633/10000000, 78865159/2500000, 315460633/10000000, 328736633/10000000⟩⟩,
⟨36871888, 46873357, 87114799/5000000, 176629601/10000000, ⟨44480121239809, 44480121239809, 314260633/10000000, 78565159/2500000, 314260633/10000000, 327536633/10000000⟩⟩,
⟨46873357, 59587715, 88314799/5000000, 179029601/10000000, ⟨39450328640967, 39450328640967, 313060633/10000000, 78265159/2500000, 313060633/10000000, 326336633/10000000⟩⟩,
⟨59587715, 75750833, 89514799/5000000, 181429601/10000000, ⟨34989302490561, 34989302490561, 311860633/10000000, 77965159/2500000, 311860633/10000000, 325136633/10000000⟩⟩,
⟨75750833, 113006963, 90714799/5000000, 185429601/10000000, ⟨28646818045745, 28646818045745, 309860633/10000000, 77465159/2500000, 309860633/10000000, 323136633/10000000⟩⟩,
⟨113006963, 197838183, 92714799/5000000, 191029601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨197838183, 516693286, 95514799/5000000, 200629601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨516693286, 2772346748, 100314799/5000000, 217429601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2772346748, 73677257026, 108714799/5000000, 250229601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨73677257026, 68069050199469, 125114799/5000000, 318515439/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨100218859/2500000,[]⟩,⟨197574001/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2705 bins3 (restrictWindow PackedActualS8Row222.row (447/2) (224)) (224) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1)) (.split (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job7 entry :=
  priceJob pe _ _ _ 224 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 32).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row222.row 222 224) 224 entry=true
    exact (windowNode PackedActualS8Row222.row (222) (223) (224) entry (.split (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1)) (.split (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3)) (by decide +kernel) (windowNode PackedActualS8Row222.row (222) (445/2) (223) entry (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row222.row (223) (447/2) (224) entry (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon222J7K24End29MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon222J7K30End34MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨883/3200, 8899107166666666666666682017/32083029333333333333333388800, 986718252127/500000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨214491874849082240, 68251805236802, 399070481/10000000, 99767621/2500000, 39817781/1250000, 39958931/1000000⟩, ⟨333382154, 2565, 98123999/5000000, 196248001/10000000, 4906071/625000, 131301/10000⟩, 0, 1/20, 978015787675101847665438514109917754853161009287166736640412301/39062500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2565, 3533, 4906071/625000, 20424757/2500000, ⟨3608602341936727, 68251805236803, 44777621/1250000, 358220971/10000000, 39817781/1250000, 367381551/10000000⟩⟩,
⟨3533, 4491, 3267961/400000, 21024577/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4491, 6002, 16819661/2000000, 43499241/5000000, ⟨2768616799603988, 68251805236803, 355571241/10000000, 88892811/2500000, 39817781/1250000, 36514311/1000000⟩⟩,
⟨6002, 7862, 86998479/10000000, 17939593/2000000, ⟨2419047106952528, 68251805236803, 708443/20000, 354221503/10000000, 39817781/1250000, 363995607/10000000⟩⟩,
⟨7862, 9995, 44848981/5000000, 23024601/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9995, 12707, 92098401/10000000, 18899817/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨12707, 16153, 47249541/5000000, 24224653/2500000, ⟨1687657247626990, 68251805236803, 43827647/1250000, 350621179/10000000, 39817781/1250000, 360910581/10000000⟩⟩,
⟨16153, 20535, 96898609/10000000, 49649431/5000000, ⟨1496799025562521, 68251805236803, 349421051/10000000, 174710527/5000000, 39817781/1250000, 359874373/10000000⟩⟩,
⟨20535, 26105, 99298859/10000000, 101698823/10000000, ⟨1327544221225443, 68251805236803, 34822107/1000000, 348221073/10000000, 39817781/1250000, 179417171/5000000⟩⟩,
⟨26105, 33187, 5084941/500000, 104099137/10000000, ⟨1177407634955473, 68251805236803, 347020913/10000000, 86755229/2500000, 39817781/1250000, 178895099/5000000⟩⟩,
⟨33187, 42189, 52049567/5000000, 2129983/200000, ⟨1044266219933577, 68251805236803, 345820907/10000000, 34582091/1000000, 39817781/1250000, 356742213/10000000⟩⟩,
⟨42189, 53633, 106499147/10000000, 34031/3125, ⟨926178724011619, 68251805236803, 172310441/5000000, 68924177/2000000, 39817781/1250000, 177845113/5000000⟩⟩,
⟨53633, 68180, 108899197/10000000, 111299067/10000000, ⟨821452294266141, 68251805236803, 85855237/2500000, 343420951/10000000, 39817781/1250000, 354634319/10000000⟩⟩,
⟨68180, 86674, 13912383/1250000, 56849547/5000000, ⟨728561848588105, 68251805236803, 68444187/2000000, 171110469/5000000, 39817781/1250000, 353574331/10000000⟩⟩,
⟨86674, 110185, 113699091/10000000, 58049581/5000000, ⟨646174190388482, 68251805236803, 341020901/10000000, 42627613/1250000, 39817781/1250000, 176255149/5000000⟩⟩,
⟨110185, 129303, 116099159/10000000, 117699139/10000000, ⟨596494638938431, 68251805236803, 21263807/625000, 68044183/2000000, 39817781/1250000, 351798729/10000000⟩⟩,
⟨129303, 164377, 1839049/156250, 6004959/500000, ⟨529042205680551, 68251805236803, 84755223/2500000, 67804179/2000000, 39817781/1250000, 10960249/312500⟩⟩,
⟨164377, 208964, 120099177/10000000, 61249587/5000000, ⟨469218480607600, 68251805236803, 67564179/2000000, 168910449/5000000, 39817781/1250000, 174826583/5000000⟩⟩,
⟨208964, 265646, 122499171/10000000, 39031/3125, ⟨416158917261771, 68251805236803, 168310441/5000000, 67324177/2000000, 39817781/1250000, 348574273/10000000⟩⟩,
⟨265646, 337702, 124899197/10000000, 127299193/10000000, ⟨369099986239579, 68251805236803, 67084177/2000000, 41927611/1250000, 39817781/1250000, 69498261/2000000⟩⟩,
⟨337702, 429303, 12729919/1000000, 8106199/625000, ⟨327362466085400, 68251805236803, 33422089/1000000, 334220893/10000000, 39817781/1250000, 86601059/2500000⟩⟩,
⟨429303, 545752, 129699181/10000000, 132099201/10000000, ⟨290344215060227, 68251805236803, 333020881/10000000, 83255221/2500000, 39817781/1250000, 69062607/2000000⟩⟩,
⟨545752, 693786, 66049599/5000000, 13449919/1000000, ⟨257512360230520, 68251805236803, 331820887/10000000, 33182089/1000000, 39817781/1250000, 344217717/10000000⟩⟩,
⟨693786, 881975, 134499187/10000000, 136899191/10000000, ⟨228392957257846, 68251805236803, 165310443/5000000, 330620889/10000000, 39817781/1250000, 171559123/5000000⟩⟩,
⟨881975, 1121211, 34224797/2500000, 139299201/10000000, ⟨202566288292181, 68251805236803, 329420881/10000000, 82355221/2500000, 39817781/1250000, 342014611/10000000⟩⟩,
⟨1121211, 1425338, 69649599/5000000, 141699197/10000000, ⟨179660214346967, 68251805236803, 328220883/10000000, 164110443/5000000, 39817781/1250000, 340906807/10000000⟩⟩,
⟨1425338, 1811960, 70849597/5000000, 72049599/5000000, ⟨159344303520141, 68251805236803, 327020883/10000000, 163510443/5000000, 39817781/1250000, 84948703/2500000⟩⟩,
⟨1811960, 2303453, 28819839/2000000, 45781/3125, ⟨141325707315245, 68251805236803, 162910441/5000000, 65164177/2000000, 39817781/1250000, 84669653/2500000⟩⟩,
⟨2303453, 2928263, 146499197/10000000, 148899201/10000000, ⟨125344650968333, 68251805236803, 324620881/10000000, 81155221/2500000, 39817781/1250000, 337558193/10000000⟩⟩,
⟨2928263, 3722551, 74449599/5000000, 151299199/10000000, ⟨111170745279215, 68251805236803, 161710441/5000000, 64684177/2000000, 39817781/1250000, 168216771/5000000⟩⟩,
⟨3722551, 4732291, 37824799/2500000, 153699201/10000000, ⟨98599593407936, 68251805236803, 322220881/10000000, 80555221/2500000, 39817781/1250000, 335304641/10000000⟩⟩,
⟨4732291, 6015920, 76849599/5000000, 48781/3125, ⟨87450001080098, 68251805236803, 160510441/5000000, 64204177/2000000, 39817781/1250000, 167085739/5000000⟩⟩,
⟨6015920, 7647734, 156099197/10000000, 158499201/10000000, ⟨77561189033373, 68251805236803, 319820881/10000000, 79955221/2500000, 39817781/1250000, 166517017/5000000⟩⟩,
⟨7647734, 9722175, 79249599/5000000, 160899201/10000000, ⟨68790604885839, 68251805236803, 318620881/10000000, 79655221/2500000, 39817781/1250000, 331892297/10000000⟩⟩,
⟨9722175, 12359307, 80449599/5000000, 163299201/10000000, ⟨61011792606720, 61011792606720, 317420881/10000000, 79355221/2500000, 317420881/10000000, 330696881/10000000⟩⟩,
⟨12359307, 15711759, 81649599/5000000, 165699201/10000000, ⟨54112604921049, 54112604921049, 316220881/10000000, 79055221/2500000, 316220881/10000000, 329496881/10000000⟩⟩,
⟨15711759, 19973560, 82849599/5000000, 168099201/10000000, ⟨47993575523444, 47993575523444, 315020881/10000000, 78755221/2500000, 315020881/10000000, 328296881/10000000⟩⟩,
⟨19973560, 25391372, 84049599/5000000, 170499201/10000000, ⟨42566482274613, 42566482274613, 313820881/10000000, 78455221/2500000, 313820881/10000000, 327096881/10000000⟩⟩,
⟨25391372, 29797051, 85249599/5000000, 172099201/10000000, ⟨39293815642948, 39293815642948, 313020881/10000000, 78255221/2500000, 313020881/10000000, 326296881/10000000⟩⟩,
⟨29797051, 37879476, 86049599/5000000, 174499201/10000000, ⟨34850488022606, 34850488022606, 311820881/10000000, 77955221/2500000, 311820881/10000000, 325096881/10000000⟩⟩,
⟨37879476, 48154252, 87249599/5000000, 176899201/10000000, ⟨30909609953992, 30909609953992, 310620881/10000000, 77655221/2500000, 310620881/10000000, 323896881/10000000⟩⟩,
⟨48154252, 61216051, 88449599/5000000, 179299201/10000000, ⟨27414364969489, 27414364969489, 309420881/10000000, 77355221/2500000, 309420881/10000000, 322696881/10000000⟩⟩,
⟨61216051, 77820854, 89649599/5000000, 181699201/10000000, ⟨24314360366689, 24314360366689, 308220881/10000000, 77055221/2500000, 308220881/10000000, 321496881/10000000⟩⟩,
⟨77820854, 116095072, 90849599/5000000, 185699201/10000000, ⟨19906914572663, 19906914572663, 306220881/10000000, 76555221/2500000, 306220881/10000000, 319496881/10000000⟩⟩,
⟨116095072, 203244450, 92849599/5000000, 191299201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨203244450, 530812813, 95649599/5000000, 200899201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨530812813, 2848105860, 100449599/5000000, 217699201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2848105860, 75690613979, 108849599/5000000, 250499201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨75690613979, 68251805236802, 125249599/5000000, 318542251/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨99767621/2500000,[]⟩,⟨196248001/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2565 bins0 (restrictWindow PackedActualS8Row222.row (222) (445/2)) (445/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨234443072340288608, 73328374436057, 39995989/1000000, 399959893/10000000, 159629843/5000000, 50057501/1250000⟩, ⟨348448151, 2611, 98344999/5000000, 196690001/10000000, 19668721/2500000, 65804729/5000000⟩, 0, 1/20, 104785868569179034020011299547791381828041994497790732848929459491/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2611, 3596, 19668721/2500000, 3275031/400000, ⟨3909557118843618, 73328374436058, 359022003/10000000, 179511003/5000000, 159629843/5000000, 36817817/1000000⟩⟩,
⟨3596, 4571, 20468943/2500000, 42137437/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4571, 6002, 84274871/10000000, 43499241/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6002, 8003, 86998479/10000000, 89875719/10000000, ⟨2620661904984126, 73328374436058, 22188877/625000, 71004407/2000000, 159629843/5000000, 364791409/10000000⟩⟩,
⟨8003, 10174, 22468929/2500000, 92275909/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨10174, 12933, 46137953/5000000, 5917211/625000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨12933, 16442, 94675373/10000000, 19415189/2000000, ⟨1828353140917527, 73328374436058, 351421919/10000000, 175710961/5000000, 159629843/5000000, 36170629/1000000⟩⟩,
⟨16442, 20901, 48537971/5000000, 24868881/2500000, ⟨1621637846209845, 73328374436058, 350222129/10000000, 87555533/2500000, 159629843/5000000, 180335149/5000000⟩⟩,
⟨20901, 26571, 99475521/10000000, 50937879/5000000, ⟨1438246925800821, 73328374436058, 87255503/2500000, 69804403/2000000, 159629843/5000000, 71926017/2000000⟩⟩,
⟨26571, 33779, 20375151/2000000, 104275947/10000000, ⟨1275598529338520, 73328374436058, 347821917/10000000, 2173887/62500, 159629843/5000000, 358585939/10000000⟩⟩,
⟨33779, 42941, 13034493/1250000, 4267033/400000, ⟨1131361321350564, 73328374436058, 346621979/10000000, 173310991/5000000, 159629843/5000000, 357537967/10000000⟩⟩,
⟨42941, 54589, 53337911/5000000, 54537939/5000000, ⟨1003424809727238, 73328374436058, 2698609/78125, 69084391/2000000, 159629843/5000000, 17824297/500000⟩⟩,
⟨54589, 69397, 872607/80000, 111475991/10000000, ⟨889952968167643, 73328374436058, 43027737/1250000, 344221899/10000000, 159629843/5000000, 44428737/1250000⟩⟩,
⟨69397, 88220, 27868997/2500000, 113875891/10000000, ⟨789321399774327, 73328374436058, 171510973/5000000, 343021949/10000000, 159629843/5000000, 354369943/10000000⟩⟩,
⟨88220, 112150, 7117243/625000, 116275927/10000000, ⟨700064032281451, 73328374436058, 42727741/1250000, 341821931/10000000, 159629843/5000000, 353305913/10000000⟩⟩,
⟨112150, 131610, 29068981/2500000, 7367249/625000, ⟨646238696078038, 73328374436058, 341021899/10000000, 170510951/5000000, 159629843/5000000, 176297153/5000000⟩⟩,
⟨131610, 154446, 117875981/10000000, 119475999/10000000, ⟨596553051581074, 73328374436058, 340221891/10000000, 170110947/5000000, 159629843/5000000, 175940461/5000000⟩⟩,
⟨154446, 196339, 29868999/2500000, 60937991/5000000, ⟨529095559598623, 73328374436058, 3390219/100000, 339021903/10000000, 159629843/5000000, 350807491/10000000⟩⟩,
⟨196339, 249596, 121875979/10000000, 12427599/1000000, ⟨469265464482985, 73328374436058, 42227737/1250000, 337821899/10000000, 159629843/5000000, 69945997/2000000⟩⟩,
⟨249596, 317299, 124275987/10000000, 31669/2500, ⟨416200935857925, 73328374436058, 336621891/10000000, 168310947/5000000, 159629843/5000000, 348648403/10000000⟩⟩,
⟨317299, 403366, 126675997/10000000, 64537999/5000000, ⟨369137154296801, 73328374436058, 83855473/2500000, 67084379/2000000, 159629843/5000000, 347562737/10000000⟩⟩,
⟨403366, 512778, 25815199/2000000, 8217249/625000, ⟨327395504700740, 73328374436058, 334221899/10000000, 167110951/5000000, 159629843/5000000, 86618243/2500000⟩⟩,
⟨512778, 651869, 131475981/10000000, 133875991/10000000, ⟨290373674206859, 73328374436058, 41627737/1250000, 333021899/10000000, 159629843/5000000, 345379081/10000000⟩⟩,
⟨651869, 828688, 33468997/2500000, 17034499/1250000, ⟨257538332322090, 73328374436058, 66364379/2000000, 165910949/5000000, 159629843/5000000, 344281059/10000000⟩⟩,
⟨828688, 1053469, 136275989/10000000, 17334499/1250000, ⟨228416001055119, 73328374436058, 66124379/2000000, 165310949/5000000, 159629843/5000000, 85794723/2500000⟩⟩,
⟨1053469, 1339222, 138675989/10000000, 35268999/2500000, ⟨202586786971727, 73328374436058, 329421893/10000000, 41177737/1250000, 159629843/5000000, 342072563/10000000⟩⟩,
⟨1339222, 1702485, 141075993/10000000, 143475997/10000000, ⟨179678352581740, 73328374436058, 328221893/10000000, 41027737/1250000, 159629843/5000000, 340962061/10000000⟩⟩,
⟨1702485, 2164283, 71737997/5000000, 72937999/5000000, ⟨159360388570585, 73328374436058, 81755473/2500000, 65404379/2000000, 159629843/5000000, 339847369/10000000⟩⟩,
⟨2164283, 2751343, 29175199/2000000, 148275999/10000000, ⟨141339983495009, 73328374436058, 81455473/2500000, 65164379/2000000, 159629843/5000000, 338728473/10000000⟩⟩,
⟨2751343, 3497643, 37068999/2500000, 37669/2500, ⟨125357310048637, 73328374436058, 324621891/10000000, 162310947/5000000, 159629843/5000000, 337605357/10000000⟩⟩,
⟨3497643, 4446376, 150675997/10000000, 153076001/10000000, ⟨111181956321714, 73328374436058, 323421891/10000000, 161710947/5000000, 159629843/5000000, 336478009/10000000⟩⟩,
⟨4446376, 5652452, 76537999/5000000, 155476001/10000000, ⟨98609546743861, 73328374436058, 32222189/1000000, 322221893/10000000, 159629843/5000000, 335346411/10000000⟩⟩,
⟨5652452, 7185674, 77737999/5000000, 39469/2500, ⟨87458827144643, 73328374436058, 321021891/10000000, 160510947/5000000, 159629843/5000000, 41776319/1250000⟩⟩,
⟨7185674, 9134783, 157875997/10000000, 160276001/10000000, ⟨77569016779923, 73328374436058, 31982189/1000000, 319821893/10000000, 159629843/5000000, 333070411/10000000⟩⟩,
⟨9134783, 11612585, 80137999/5000000, 162676001/10000000, ⟨68797546614725, 68797546614725, 318621891/10000000, 159310947/5000000, 318621891/10000000, 331897891/10000000⟩⟩,
⟨11612585, 14762489, 81337999/5000000, 165076001/10000000, ⟨61017949704793, 61017949704793, 31742189/1000000, 317421893/10000000, 31742189/1000000, 33069789/1000000⟩⟩,
⟨14762489, 18766801, 82537999/5000000, 167476001/10000000, ⟨54118067461816, 54118067461816, 316221891/10000000, 158110947/5000000, 316221891/10000000, 329497891/10000000⟩⟩,
⟨18766801, 23857280, 83737999/5000000, 169876001/10000000, ⟨47998419851985, 47998419851985, 315021891/10000000, 157510947/5000000, 315021891/10000000, 328297891/10000000⟩⟩,
⟨23857280, 30328547, 84937999/5000000, 172276001/10000000, ⟨42570779447012, 42570779447012, 313821891/10000000, 156910947/5000000, 313821891/10000000, 327097891/10000000⟩⟩,
⟨30328547, 38555140, 86137999/5000000, 174676001/10000000, ⟨37756894104747, 37756894104747, 312621891/10000000, 156310947/5000000, 312621891/10000000, 325897891/10000000⟩⟩,
⟨38555140, 49013189, 87337999/5000000, 177076001/10000000, ⟨33487360996688, 33487360996688, 31142189/1000000, 311421893/10000000, 31142189/1000000, 32469789/1000000⟩⟩,
⟨49013189, 62307975, 88537999/5000000, 179476001/10000000, ⟨29700624808892, 29700624808892, 31022189/1000000, 310221893/10000000, 31022189/1000000, 32349789/1000000⟩⟩,
⟨62307975, 79208961, 89737999/5000000, 181876001/10000000, ⟨26342091006053, 26342091006053, 30902189/1000000, 309021893/10000000, 30902189/1000000, 32229789/1000000⟩⟩,
⟨79208961, 118165884, 90937999/5000000, 185876001/10000000, ⟨21567080033892, 21567080033892, 30702189/1000000, 307021893/10000000, 30702189/1000000, 32029789/1000000⟩⟩,
⟨118165884, 206869765, 92937999/5000000, 191476001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨206869765, 540281036, 95737999/5000000, 201076001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨540281036, 2898908141, 100537999/5000000, 217876001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2898908141, 77040723837, 108937999/5000000, 250676001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨77040723837, 73328374436057, 125337999/5000000, 319259689/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨399959893/10000000,[]⟩,⟨196690001/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2611 bins1 (restrictWindow PackedActualS8Row222.row (445/2) (223)) (223) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨256250052394883872, 78782538846830, 4008493/100000, 400849303/10000000, 319977123/10000000, 80266141/2000000⟩, ⟨364195001, 2657, 98565999/5000000, 197132001/10000000, 9856191/1250000, 26382417/2000000⟩, 0, 1/20, 175420197553424138011220531216004621355987363471240094852929987897/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2657, 3660, 9856191/1250000, 41026093/5000000, ⟨4235682709997492, 78782538846831, 44977901/1250000, 359823211/10000000, 319977123/10000000, 368974931/10000000⟩⟩,
⟨3660, 5040, 82052183/10000000, 17050323/2000000, ⟨3609513700931894, 78782538846831, 358223493/10000000, 44777937/1250000, 319977123/10000000, 183812723/5000000⟩⟩,
⟨5040, 6941, 21312903/2500000, 88452013/10000000, ⟨3075763512698714, 78782538846831, 178311647/5000000, 356623297/10000000, 319977123/10000000, 3662687/100000⟩⟩,
⟨6941, 8824, 8845201/1000000, 90852307/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨8824, 11218, 5678269/625000, 93252751/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨11218, 14260, 23313187/2500000, 47826069/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨14260, 18129, 19130427/2000000, 98052683/10000000, ⟨1903167612377094, 78782538846831, 351822959/10000000, 175911481/5000000, 319977123/10000000, 362157277/10000000⟩⟩,
⟨18129, 23046, 2451317/250000, 25113119/2500000, ⟨1687975676027003, 78782538846831, 175311531/5000000, 70124613/2000000, 319977123/10000000, 361119811/10000000⟩⟩,
⟨23046, 29298, 100452473/10000000, 102852747/10000000, ⟨1497079886299891, 78782538846831, 349422927/10000000, 34942293/1000000, 319977123/10000000, 180039103/5000000⟩⟩,
⟨29298, 37245, 12856593/1250000, 105252731/10000000, ⟨1327791773391223, 78782538846831, 69644587/2000000, 174111469/5000000, 319977123/10000000, 359032777/10000000⟩⟩,
⟨37245, 47348, 13156591/1250000, 67283/6250, ⟨1177641612869192, 78782538846831, 347022901/10000000, 43377863/1250000, 319977123/10000000, 357983353/10000000⟩⟩,
⟨47348, 59874, 107652797/10000000, 54999989/5000000, ⟨1047236634577189, 78782538846831, 10807791/312500, 69169863/2000000, 319977123/10000000, 89238303/2500000⟩⟩,
⟨59874, 76517, 4399999/400000, 28113171/2500000, ⟨926371095297166, 78782538846831, 344622959/10000000, 172311481/5000000, 319977123/10000000, 355872683/10000000⟩⟩,
⟨76517, 97273, 112452681/10000000, 114852769/10000000, ⟨821613956309952, 78782538846831, 85855729/2500000, 343422919/10000000, 319977123/10000000, 354811293/10000000⟩⟩,
⟨97273, 123658, 57426383/5000000, 117252751/10000000, ⟨728706853036455, 78782538846831, 13688917/400000, 21388933/625000, 319977123/10000000, 22109121/625000⟩⟩,
⟨123658, 157200, 29313187/2500000, 119652743/10000000, ⟨646305262289721, 78782538846831, 341022929/10000000, 85255733/2500000, 319977123/10000000, 7053531/200000⟩⟩,
⟨157200, 199841, 5982637/500000, 4882111/400000, ⟨573220436820623, 78782538846831, 339822913/10000000, 84955729/2500000, 319977123/10000000, 70320621/2000000⟩⟩,
⟨199841, 254048, 30513193/2500000, 124452787/10000000, ⟨508400621430271, 78782538846831, 338622907/10000000, 33862291/1000000, 319977123/10000000, 350525617/10000000⟩⟩,
⟨254048, 322958, 7778299/625000, 126852777/10000000, ⟨450911113505450, 78782538846831, 5272233/156250, 67484583/2000000, 319977123/10000000, 43680509/1250000⟩⟩,
⟨322958, 410561, 63426387/5000000, 129252799/10000000, ⟨399921835135158, 78782538846831, 336222901/10000000, 42027863/1250000, 319977123/10000000, 10886201/312500⟩⟩,
⟨410561, 521925, 32313199/2500000, 131652793/10000000, ⟨354698958223613, 78782538846831, 41877863/1250000, 335022907/10000000, 319977123/10000000, 347268711/10000000⟩⟩,
⟨521925, 663497, 13165279/1000000, 67026399/5000000, ⟨314589686840064, 78782538846831, 166911451/5000000, 66764581/2000000, 319977123/10000000, 86543719/2500000⟩⟩,
⟨663497, 843470, 26810559/2000000, 68226399/5000000, ⟨279016022023888, 78782538846831, 166311451/5000000, 66524581/2000000, 319977123/10000000, 345076921/10000000⟩⟩,
⟨843470, 1072260, 27290559/2000000, 138852793/10000000, ⟨247465072204257, 78782538846831, 41427863/1250000, 331422907/10000000, 319977123/10000000, 343974831/10000000⟩⟩,
⟨1072260, 1363110, 13885279/1000000, 35313199/2500000, ⟨219481798829501, 78782538846831, 330222903/10000000, 165111453/5000000, 319977123/10000000, 85717147/2500000⟩⟩,
⟨1363110, 1732853, 141252793/10000000, 143652799/10000000, ⟨194662860813761, 78782538846831, 329022901/10000000, 41127863/1250000, 319977123/10000000, 170879089/5000000⟩⟩,
⟨1732853, 2202888, 35913199/2500000, 146052799/10000000, ⟨172650465758943, 78782538846831, 327822901/10000000, 40977863/1250000, 319977123/10000000, 34064359/1000000⟩⟩,
⟨2202888, 2800420, 36513199/2500000, 148452801/10000000, ⟨153127212772561, 78782538846831, 3266229/100000, 326622903/10000000, 319977123/10000000, 42440601/1250000⟩⟩,
⟨2800420, 3560031, 74226399/5000000, 94283/6250, ⟨135811664831485, 78782538846831, 325422901/10000000, 40677863/1250000, 319977123/10000000, 169200909/5000000⟩⟩,
⟨3560031, 4525687, 150852797/10000000, 153252801/10000000, ⟨120454132884243, 78782538846831, 3242229/100000, 324222903/10000000, 319977123/10000000, 168637301/5000000⟩⟩,
⟨4525687, 5753276, 76626399/5000000, 155652801/10000000, ⟨106833229852235, 78782538846831, 3230229/100000, 323022903/10000000, 319977123/10000000, 336143149/10000000⟩⟩,
⟨5753276, 7313847, 77826399/5000000, 158052801/10000000, ⟨94752576344046, 78782538846831, 3218229/100000, 321822903/10000000, 319977123/10000000, 167503721/5000000⟩⟩,
⟨7313847, 9297722, 79026399/5000000, 160452801/10000000, ⟨84037995416468, 78782538846831, 3206229/100000, 320622903/10000000, 319977123/10000000, 166933733/5000000⟩⟩,
⟨9297722, 11819721, 80226399/5000000, 162852801/10000000, ⟨74535016202322, 74535016202322, 3194229/100000, 319422903/10000000, 3194229/100000, 3326989/100000⟩⟩,
⟨11819721, 15025810, 81426399/5000000, 165252801/10000000, ⟨66106629733049, 66106629733049, 3182229/100000, 318222903/10000000, 3182229/100000, 3314989/100000⟩⟩,
⟨15025810, 19101549, 82626399/5000000, 167652801/10000000, ⟨58631319677880, 58631319677880, 3170229/100000, 317022903/10000000, 3170229/100000, 3302989/100000⟩⟩,
⟨19101549, 24282828, 83826399/5000000, 170052801/10000000, ⟨52001315585558, 52001315585558, 3158229/100000, 315822903/10000000, 3158229/100000, 3290989/100000⟩⟩,
⟨24282828, 30869524, 85026399/5000000, 172452801/10000000, ⟨46121029874438, 46121029874438, 3146229/100000, 314622903/10000000, 3146229/100000, 3278989/100000⟩⟩,
⟨30869524, 39242857, 86226399/5000000, 174852801/10000000, ⟨40905683518110, 40905683518110, 3134229/100000, 313422903/10000000, 3134229/100000, 3266989/100000⟩⟩,
⟨39242857, 49887448, 87426399/5000000, 177252801/10000000, ⟨36280086914607, 36280086914607, 3122229/100000, 312222903/10000000, 3122229/100000, 3254989/100000⟩⟩,
⟨49887448, 63419376, 88626399/5000000, 179652801/10000000, ⟨32177550500429, 32177550500429, 3110229/100000, 311022903/10000000, 3110229/100000, 3242989/100000⟩⟩,
⟨63419376, 80621828, 89826399/5000000, 182052801/10000000, ⟨28538927116473, 28538927116473, 3098229/100000, 309822903/10000000, 3098229/100000, 3230989/100000⟩⟩,
⟨80621828, 120273635, 91026399/5000000, 186052801/10000000, ⟨23365697210396, 23365697210396, 3078229/100000, 307822903/10000000, 3078229/100000, 3210989/100000⟩⟩,
⟨120273635, 210559746, 93026399/5000000, 191652801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨210559746, 549918146, 95826399/5000000, 201252801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨549918146, 3196364796, 100626399/5000000, 218852801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3196364796, 84945864304, 109426399/5000000, 251652801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨84945864304, 78782538846830, 125826399/5000000, 159988563/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨400849303/10000000,[]⟩,⟨197132001/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2657 bins2 (restrictWindow PackedActualS8Row222.row (223) (447/2)) (447/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨280085432667724032, 84642384000542, 401738709/10000000, 50217339/1250000, 320694561/10000000, 402201399/10000000⟩, ⟨380653473, 2705, 98786999/5000000, 197574001/10000000, 7902857/1000000, 132222843/10000000⟩, 0, 1/20, 29366789749294002699644387110234673159179595064299563667170426973/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2705, 3725, 7902857/1000000, 82228223/10000000, ⟨4589098538275146, 84642384000543, 360624599/10000000, 180312301/5000000, 320694561/10000000, 46221481/1250000⟩⟩,
⟨3725, 5130, 4111411/500000, 85428611/10000000, ⟨3910495937614406, 84642384000543, 89756101/2500000, 359024407/10000000, 320694561/10000000, 368421793/10000000⟩⟩,
⟨5130, 7065, 667411/78125, 22157271/2500000, ⟨3332225922047013, 84642384000543, 44678021/1250000, 357424171/10000000, 320694561/10000000, 73412973/2000000⟩⟩,
⟨7065, 8981, 88629081/10000000, 91028667/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨8981, 11418, 11378583/1250000, 18685893/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨11418, 14515, 46714731/5000000, 4791469/500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨14515, 18452, 95829377/10000000, 49114641/5000000, ⟨2061905697343872, 84642384000543, 352624069/10000000, 44078009/1250000, 320694561/10000000, 362953281/10000000⟩⟩,
⟨18452, 23457, 98229279/10000000, 25157311/2500000, ⟨1828749783389019, 84642384000543, 43928011/1250000, 351424091/10000000, 320694561/10000000, 361915673/10000000⟩⟩,
⟨23457, 29820, 100629241/10000000, 103029347/10000000, ⟨1621947161693886, 84642384000543, 87556009/2500000, 350224039/10000000, 320694561/10000000, 360874079/10000000⟩⟩,
⟨29820, 37909, 3219667/312500, 329467/31250, ⟨1438531437815066, 84642384000543, 34902399/1000000, 349023993/10000000, 320694561/10000000, 44978569/1250000⟩⟩,
⟨37909, 48192, 105429437/10000000, 21565897/2000000, ⟨1275860072323844, 84642384000543, 10869499/312500, 347823971/10000000, 320694561/10000000, 179389547/5000000⟩⟩,
⟨48192, 59868, 53914741/5000000, 859367/78125, ⟨1144703858256917, 84642384000543, 173369611/5000000, 13869569/400000, 320694561/10000000, 178913519/5000000⟩⟩,
⟨59868, 71894, 109998973/10000000, 55914741/5000000, ⟨1044585992827797, 84642384000543, 345823969/10000000, 86455993/2500000, 320694561/10000000, 11156913/312500⟩⟩,
⟨71894, 89997, 111829479/10000000, 57037659/5000000, ⟨933633669583130, 84642384000543, 344701051/10000000, 172350527/5000000, 320694561/10000000, 35602939/1000000⟩⟩,
⟨89997, 107254, 22815063/2000000, 115829553/10000000, ⟨855231665654337, 84642384000543, 171911967/5000000, 343823937/10000000, 320694561/10000000, 71050447/2000000⟩⟩,
⟨107254, 136347, 2316591/200000, 23645917/2000000, ⟨758521208395489, 84642384000543, 342623917/10000000, 4282799/125000, 320694561/10000000, 354185509/10000000⟩⟩,
⟨136347, 173331, 59114791/5000000, 24125917/2000000, ⟨672747976738263, 84642384000543, 341423917/10000000, 4267799/125000, 320694561/10000000, 353114777/10000000⟩⟩,
⟨173331, 220347, 60314791/5000000, 12302959/1000000, ⟨596673775622175, 84642384000543, 68044783/2000000, 170111959/5000000, 320694561/10000000, 352040009/10000000⟩⟩,
⟨220347, 280116, 123029587/10000000, 15678699/1250000, ⟨529202105694035, 84642384000543, 169511957/5000000, 339023917/10000000, 320694561/10000000, 350961193/10000000⟩⟩,
⟨280116, 356097, 125429589/10000000, 63914793/5000000, ⟨469360312288872, 84642384000543, 337823917/10000000, 4222799/125000, 320694561/10000000, 349878319/10000000⟩⟩,
⟨356097, 452688, 127829583/10000000, 65114793/5000000, ⟨416285257144868, 84642384000543, 336623917/10000000, 4207799/125000, 320694561/10000000, 174395683/5000000⟩⟩,
⟨452688, 575480, 130229583/10000000, 132629599/10000000, ⟨369211656780144, 84642384000543, 33542391/1000000, 335423913/10000000, 320694561/10000000, 347700317/10000000⟩⟩,
⟨575480, 731578, 33157399/2500000, 135029593/10000000, ⟨327461467052552, 84642384000543, 167111957/5000000, 334223917/10000000, 320694561/10000000, 173302587/5000000⟩⟩,
⟨731578, 930018, 13502959/1000000, 68714797/5000000, ⟨290432253452953, 84642384000543, 333023913/10000000, 83255979/2500000, 320694561/10000000, 345505909/10000000⟩⟩,
⟨930018, 1182285, 137429591/10000000, 139829597/10000000, ⟨257590256653640, 84642384000543, 331823911/10000000, 165911957/5000000, 320694561/10000000, 21525157/625000⟩⟩,
⟨1182285, 1502979, 69914797/5000000, 71114799/5000000, ⟨228462047852989, 84642384000543, 330623911/10000000, 165311957/5000000, 320694561/10000000, 34329497/1000000⟩⟩,
⟨1502979, 1910661, 28445919/2000000, 180787/12500, ⟨202627647414514, 84642384000543, 32942391/1000000, 329423913/10000000, 320694561/10000000, 171091633/5000000⟩⟩,
⟨1910661, 2428926, 144629597/10000000, 147029599/10000000, ⟨179714607928612, 84642384000543, 32822391/1000000, 328223913/10000000, 320694561/10000000, 341067389/10000000⟩⟩,
⟨2428926, 3087770, 36757399/2500000, 149429599/10000000, ⟨159392561482962, 84642384000543, 327023911/10000000, 163511957/5000000, 320694561/10000000, 339947323/10000000⟩⟩,
⟨3087770, 3925326, 37357399/2500000, 151829601/10000000, ⟨141368502032604, 84642384000543, 325823909/10000000, 40727989/1250000, 320694561/10000000, 338823051/10000000⟩⟩,
⟨3925326, 4990067, 75914799/5000000, 192787/12500, ⟨125382617860374, 84642384000543, 32462391/1000000, 324623913/10000000, 320694561/10000000, 168847281/5000000⟩⟩,
⟨4990067, 6343619, 154229597/10000000, 156629601/10000000, ⟨111204401226659, 84642384000543, 323423909/10000000, 40427989/1250000, 320694561/10000000, 168280919/5000000⟩⟩,
⟨6343619, 8064320, 78314799/5000000, 159029601/10000000, ⟨98629457713468, 84642384000543, 322223909/10000000, 40277989/1250000, 320694561/10000000, 167712433/5000000⟩⟩,
⟨8064320, 10251760, 79514799/5000000, 161429601/10000000, ⟨87476481486210, 84642384000543, 321023909/10000000, 40127989/1250000, 320694561/10000000, 33428363/1000000⟩⟩,
⟨10251760, 13032541, 80714799/5000000, 163829601/10000000, ⟨77584679725692, 77584679725692, 319823909/10000000, 39977989/1250000, 319823909/10000000, 333099909/10000000⟩⟩,
⟨13032541, 16567607, 81914799/5000000, 166229601/10000000, ⟨68811437345336, 68811437345336, 318623909/10000000, 39827989/1250000, 318623909/10000000, 331899909/10000000⟩⟩,
⟨16567607, 21061557, 83114799/5000000, 168629601/10000000, ⟨61030269078571, 61030269078571, 317423909/10000000, 39677989/1250000, 317423909/10000000, 330699909/10000000⟩⟩,
⟨21061557, 26774486, 84314799/5000000, 171029601/10000000, ⟨54128993349601, 54128993349601, 316223909/10000000, 39527989/1250000, 316223909/10000000, 329499909/10000000⟩⟩,
⟨26774486, 34037043, 85514799/5000000, 173429601/10000000, ⟨48008110122933, 48008110122933, 315023909/10000000, 39377989/1250000, 315023909/10000000, 328299909/10000000⟩⟩,
⟨34037043, 43269562, 86714799/5000000, 175829601/10000000, ⟨42579373992853, 42579373992853, 313823909/10000000, 39227989/1250000, 313823909/10000000, 327099909/10000000⟩⟩,
⟨43269562, 55006394, 87914799/5000000, 178229601/10000000, ⟨37764516951921, 37764516951921, 312623909/10000000, 39077989/1250000, 312623909/10000000, 325899909/10000000⟩⟩,
⟨55006394, 69926832, 89114799/5000000, 180629601/10000000, ⟨33494121779934, 33494121779934, 311423909/10000000, 38927989/1250000, 311423909/10000000, 324699909/10000000⟩⟩,
⟨69926832, 88894426, 90314799/5000000, 183029601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨88894426, 132614900, 91514799/5000000, 187029601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨132614900, 232165259, 93514799/5000000, 192629601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨232165259, 606345188, 96314799/5000000, 202229601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨606345188, 3253379047, 101114799/5000000, 219029601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3253379047, 86461062065, 109514799/5000000, 251829601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨86461062065, 84642384000542, 125914799/5000000, 80173641/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨50217339/1250000,[]⟩,⟨197574001/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2705 bins3 (restrictWindow PackedActualS8Row222.row (447/2) (224)) (224) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1)) (.split (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job7 entry :=
  priceJob pe _ _ _ 224 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 32).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row222.row 222 224) 224 entry=true
    exact (windowNode PackedActualS8Row222.row (222) (223) (224) entry (.split (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1)) (.split (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3)) (by decide +kernel) (windowNode PackedActualS8Row222.row (222) (445/2) (223) entry (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row222.row (223) (447/2) (224) entry (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon222J7K30End34MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon222J8K0End5MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨8899107166666666666666682017/32083029333333333333333388800, 893/3200, 246119260171/125000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨194611977493948032, 80594112591191, 4976223/125000, 398097843/10000000, 160102233/5000000, 399357867/10000000⟩, ⟨333382154, 2565, 98123999/5000000, 196248001/10000000, 4906071/625000, 131301/10000⟩, 0, 1/20, 152068196233560396305318722098611196995296362206651956188792436023/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2565, 3533, 4906071/625000, 20424757/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3533, 4865, 3267961/400000, 84898221/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4865, 6700, 42449109/5000000, 8809863/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6700, 9227, 88098627/10000000, 45649447/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9227, 12707, 91298891/10000000, 18899817/2000000, ⟨1726426329155241, 80594112591192, 175424149/5000000, 350848301/10000000, 160102233/5000000, 361347233/10000000⟩⟩,
⟨12707, 17499, 47249541/5000000, 6106187/625000, ⟨1471170304333250, 80594112591192, 69849669/2000000, 87312087/2500000, 160102233/5000000, 89989399/2500000⟩⟩,
⟨17499, 24098, 97698989/10000000, 100898843/10000000, ⟨1253657968878935, 80594112591192, 347648419/10000000, 173824211/5000000, 160102233/5000000, 89640241/2500000⟩⟩,
⟨24098, 30635, 2522471/250000, 51649493/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨30635, 38945, 103298983/10000000, 52849529/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨38945, 49509, 21139811/2000000, 108099099/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨49509, 62938, 13512387/1250000, 22099811/2000000, ⟨775734481976879, 80594112591192, 342848313/10000000, 85712079/2500000, 160102233/5000000, 177164177/5000000⟩⟩,
⟨62938, 80011, 27624763/2500000, 28224799/2500000, ⟨688009945872455, 80594112591192, 341648243/10000000, 170824123/5000000, 160102233/5000000, 88315037/2500000⟩⟩,
⟨80011, 101713, 112899193/10000000, 57649553/5000000, ⟨610212828646110, 80594112591192, 10639009/312500, 340448291/10000000, 160102233/5000000, 352188013/10000000⟩⟩,
⟨101713, 129303, 115299103/10000000, 117699139/10000000, ⟨541209317742337, 80594112591192, 339248271/10000000, 169624137/5000000, 160102233/5000000, 10972243/312500⟩⟩,
⟨129303, 164377, 1839049/156250, 6004959/500000, ⟨480008624558361, 80594112591192, 1352193/40000, 338048253/10000000, 160102233/5000000, 87507869/2500000⟩⟩,
⟨164377, 208964, 120099177/10000000, 61249587/5000000, ⟨425729582773245, 80594112591192, 336848253/10000000, 2631627/78125, 160102233/5000000, 2791577/80000⟩⟩,
⟨208964, 265646, 122499171/10000000, 39031/3125, ⟨377587775280710, 80594112591192, 4195603/125000, 335648243/10000000, 160102233/5000000, 347858671/10000000⟩⟩,
⟨265646, 337702, 124899197/10000000, 127299193/10000000, ⟨334890439395965, 80594112591192, 83612061/2500000, 334448247/10000000, 160102233/5000000, 346766133/10000000⟩⟩,
⟨337702, 429303, 12729919/1000000, 8106199/625000, ⟨297021306410795, 80594112591192, 41656031/1250000, 333248251/10000000, 160102233/5000000, 345669479/10000000⟩⟩,
⟨429303, 545752, 129699181/10000000, 132099201/10000000, ⟨263434043301434, 80594112591192, 4150603/125000, 332048243/10000000, 160102233/5000000, 68913737/2000000⟩⟩,
⟨545752, 693786, 66049599/5000000, 13449919/1000000, ⟨233645165761438, 80594112591192, 66169649/2000000, 41356031/1250000, 160102233/5000000, 343463759/10000000⟩⟩,
⟨693786, 881975, 134499187/10000000, 136899191/10000000, ⟨207224656360124, 80594112591192, 65929649/2000000, 41206031/1250000, 160102233/5000000, 342354671/10000000⟩⟩,
⟨881975, 1121211, 34224797/2500000, 139299201/10000000, ⟨183791698244456, 80594112591192, 4105603/125000, 328448243/10000000, 160102233/5000000, 170620703/5000000⟩⟩,
⟨1121211, 1425338, 69649599/5000000, 141699197/10000000, ⟨163008643640468, 80594112591192, 163624121/5000000, 65449649/2000000, 160102233/5000000, 170061981/5000000⟩⟩,
⟨1425338, 1811960, 70849597/5000000, 72049599/5000000, ⟨144575686292403, 80594112591192, 326048241/10000000, 81512061/2500000, 160102233/5000000, 42375289/1250000⟩⟩,
⟨1811960, 2303453, 28819839/2000000, 45781/3125, ⟨128227119981596, 80594112591192, 4060603/125000, 324848243/10000000, 160102233/5000000, 337876447/10000000⟩⟩,
⟨2303453, 2928263, 146499197/10000000, 148899201/10000000, ⟨113727246826480, 80594112591192, 4045603/125000, 323648243/10000000, 160102233/5000000, 21046647/625000⟩⟩,
⟨2928263, 3722551, 74449599/5000000, 151299199/10000000, ⟨100867030946915, 80594112591192, 322448241/10000000, 80612061/2500000, 160102233/5000000, 83903003/2500000⟩⟩,
⟨3722551, 4732291, 37824799/2500000, 153699201/10000000, ⟨89461019755265, 80594112591192, 4015603/125000, 321248243/10000000, 160102233/5000000, 33447341/1000000⟩⟩,
⟨4732291, 6015920, 76849599/5000000, 48781/3125, ⟨79344812730180, 79344812730180, 4000603/125000, 320048243/10000000, 4000603/125000, 4166553/125000⟩⟩,
⟨6015920, 7647734, 156099197/10000000, 158499201/10000000, ⟨70372532223829, 70372532223829, 3985603/125000, 318848243/10000000, 3985603/125000, 4151553/125000⟩⟩,
⟨7647734, 9722175, 79249599/5000000, 160899201/10000000, ⟨62414838134347, 62414838134347, 3970603/125000, 317648243/10000000, 3970603/125000, 4136553/125000⟩⟩,
⟨9722175, 12359307, 80449599/5000000, 163299201/10000000, ⟨55356994841874, 55356994841874, 3955603/125000, 316448243/10000000, 3955603/125000, 4121553/125000⟩⟩,
⟨12359307, 15711759, 81649599/5000000, 165699201/10000000, ⟨49097249294146, 49097249294146, 3940603/125000, 315248243/10000000, 3940603/125000, 4106553/125000⟩⟩,
⟨15711759, 19973560, 82849599/5000000, 168099201/10000000, ⟨43545354089493, 43545354089493, 3925603/125000, 314048243/10000000, 3925603/125000, 4091553/125000⟩⟩,
⟨19973560, 25391372, 84049599/5000000, 170499201/10000000, ⟨38621263841589, 38621263841589, 3910603/125000, 312848243/10000000, 3910603/125000, 4076553/125000⟩⟩,
⟨25391372, 32278760, 85249599/5000000, 172899201/10000000, ⟨34253988235661, 34253988235661, 3895603/125000, 311648243/10000000, 3895603/125000, 4061553/125000⟩⟩,
⟨32278760, 41034346, 86449599/5000000, 175299201/10000000, ⟨30380562287986, 30380562287986, 3880603/125000, 310448243/10000000, 3880603/125000, 4046553/125000⟩⟩,
⟨41034346, 52164878, 87649599/5000000, 177699201/10000000, ⟨26945141439551, 26945141439551, 3865603/125000, 309248243/10000000, 3865603/125000, 4031553/125000⟩⟩,
⟨52164878, 66314557, 88849599/5000000, 180099201/10000000, ⟨23898196583082, 23898196583082, 3850603/125000, 308048243/10000000, 3850603/125000, 4016553/125000⟩⟩,
⟨66314557, 98929694, 90049599/5000000, 184099201/10000000, ⟨19566188480307, 19566188480307, 3825603/125000, 306048243/10000000, 3825603/125000, 3991553/125000⟩⟩,
⟨98929694, 173193495, 92049599/5000000, 189699201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨173193495, 490001984, 94849599/5000000, 200099201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨490001984, 2848105860, 100049599/5000000, 217699201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2848105860, 75690613979, 108849599/5000000, 250499201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨75690613979, 80594112591191, 125249599/5000000, 320204469/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨398097843/10000000,[]⟩,⟨196248001/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2565 bins0 (restrictWindow PackedActualS8Row222.row (222) (445/2)) (445/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨212667431732549184, 86621125159758, 199492529/5000000, 398985061/10000000, 320925647/10000000, 80045543/2000000⟩, ⟨348448151, 2611, 98344999/5000000, 196690001/10000000, 19668721/2500000, 65804729/5000000⟩, 0, 1/20, 127343139615466318678649539667358547920323185090392022057915783767/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2611, 3596, 19668721/2500000, 3275031/400000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3596, 4952, 20468943/2500000, 8507547/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4952, 6819, 85075467/10000000, 88274683/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6819, 9391, 2206867/250000, 714649/78125, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9391, 12933, 91475069/10000000, 5917211/625000, ⟨1870041943793295, 86621125159759, 351647371/10000000, 175823687/5000000, 320925647/10000000, 362141933/10000000⟩⟩,
⟨12933, 17811, 94675373/10000000, 97875717/10000000, ⟨1593517490055457, 86621125159759, 350047201/10000000, 87511801/2500000, 320925647/10000000, 180376001/5000000⟩⟩,
⟨17811, 24528, 48937857/5000000, 25268927/2500000, ⟨1357906657637277, 86621125159759, 69689441/2000000, 43555901/1250000, 320925647/10000000, 359355217/10000000⟩⟩,
⟨24528, 31182, 20215141/2000000, 25868991/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨31182, 39640, 103475961/10000000, 105875941/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨39640, 50392, 52937969/5000000, 108275879/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨50392, 64061, 27068969/2500000, 13834489/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨64061, 81438, 110675909/10000000, 56537987/5000000, ⟨745225035899115, 86621125159759, 10701471/312500, 13697883/400000, 320925647/10000000, 44256779/1250000⟩⟩,
⟨81438, 103528, 113075971/10000000, 4619039/400000, ⟨660955276956327, 86621125159759, 341247071/10000000, 170623537/5000000, 320925647/10000000, 176491021/5000000⟩⟩,
⟨103528, 131610, 28868993/2500000, 7367249/625000, ⟨586214480168664, 86621125159759, 340047067/10000000, 34004707/1000000, 320925647/10000000, 351905811/10000000⟩⟩,
⟨131610, 167309, 117875981/10000000, 60137989/5000000, ⟨519925759186883, 86621125159759, 33884707/1000000, 338847073/10000000, 320925647/10000000, 5481649/156250⟩⟩,
⟨167309, 212691, 4811039/400000, 61337979/5000000, ⟨461133241131718, 86621125159759, 8441177/250000, 337647083/10000000, 320925647/10000000, 87435301/2500000⟩⟩,
⟨212691, 270384, 24535191/2000000, 62537993/5000000, ⟨408987930668488, 86621125159759, 168223533/5000000, 336447069/10000000, 320925647/10000000, 87163193/2500000⟩⟩,
⟨270384, 343725, 125075983/10000000, 127475973/10000000, ⟨362739981111658, 86621125159759, 10476471/312500, 13409883/400000, 320925647/10000000, 347560267/10000000⟩⟩,
⟨343725, 436961, 12747597/1000000, 64937997/5000000, ⟨321721176365821, 86621125159759, 167023531/5000000, 66809413/2000000, 320925647/10000000, 346463641/10000000⟩⟩,
⟨436961, 555486, 129875991/10000000, 33068997/2500000, ⟨285341163288477, 86621125159759, 66569413/2000000, 83211767/2500000, 320925647/10000000, 345362907/10000000⟩⟩,
⟨555486, 706162, 26455197/2000000, 134676001/10000000, ⟨253074748874097, 86621125159759, 331647059/10000000, 165823531/5000000, 320925647/10000000, 344258031/10000000⟩⟩,
⟨706162, 897707, 67337999/5000000, 17134499/1250000, ⟨224457272118904, 86621125159759, 330447063/10000000, 165223533/5000000, 320925647/10000000, 42893627/1250000⟩⟩,
⟨897707, 1141210, 137075989/10000000, 69737999/5000000, ⟨199075677354373, 86621125159759, 16462353/500000, 329247063/10000000, 320925647/10000000, 42754479/1250000⟩⟩,
⟨1141210, 1450762, 27895199/2000000, 35468999/2500000, ⟨176564301476162, 86621125159759, 328047061/10000000, 41005883/1250000, 320925647/10000000, 170459237/5000000⟩⟩,
⟨1450762, 1844280, 141875993/10000000, 144275997/10000000, ⟨156598485667989, 86621125159759, 326847061/10000000, 40855883/1250000, 320925647/10000000, 84949231/2500000⟩⟩,
⟨1844280, 2344540, 72137997/5000000, 146675999/10000000, ⟨138890379021036, 86621125159759, 325647059/10000000, 162823531/5000000, 320925647/10000000, 169335583/5000000⟩⟩,
⟨2344540, 2980495, 36668999/2500000, 149076001/10000000, ⟨123184704931090, 86621125159759, 324447059/10000000, 162223531/5000000, 320925647/10000000, 337541189/10000000⟩⟩,
⟨2980495, 3788951, 74537999/5000000, 151475999/10000000, ⟨109255042909838, 86621125159759, 16162353/500000, 323247063/10000000, 320925647/10000000, 336406977/10000000⟩⟩,
⟨3788951, 4816701, 37868999/2500000, 38469/2500, ⟨96900527749412, 86621125159759, 322047059/10000000, 161023531/5000000, 320925647/10000000, 10477141/312500⟩⟩,
⟨4816701, 6123228, 153875997/10000000, 156276001/10000000, ⟨85943051748011, 85943051748011, 320847059/10000000, 160423531/5000000, 320847059/10000000, 334123059/10000000⟩⟩,
⟨6123228, 7784148, 78137999/5000000, 158676001/10000000, ⟨76224650909538, 76224650909538, 319647059/10000000, 159823531/5000000, 319647059/10000000, 332923059/10000000⟩⟩,
⟨7784148, 9895592, 79337999/5000000, 161076001/10000000, ⟨67605199071149, 67605199071149, 318447059/10000000, 159223531/5000000, 318447059/10000000, 331723059/10000000⟩⟩,
⟨9895592, 12579763, 80537999/5000000, 163476001/10000000, ⟨59960432498470, 59960432498470, 317247059/10000000, 158623531/5000000, 317247059/10000000, 330523059/10000000⟩⟩,
⟨12579763, 15992013, 81737999/5000000, 165876001/10000000, ⟨53180133018852, 53180133018852, 316047059/10000000, 158023531/5000000, 316047059/10000000, 329323059/10000000⟩⟩,
⟨15992013, 20329833, 82937999/5000000, 168276001/10000000, ⟨47166546730042, 47166546730042, 314847059/10000000, 157423531/5000000, 314847059/10000000, 328123059/10000000⟩⟩,
⟨20329833, 25844283, 84137999/5000000, 170676001/10000000, ⟨41832974165513, 41832974165513, 313647059/10000000, 156823531/5000000, 313647059/10000000, 326923059/10000000⟩⟩,
⟨25844283, 32854523, 85337999/5000000, 173076001/10000000, ⟨37102519605618, 37102519605618, 156223529/5000000, 312447061/10000000, 156223529/5000000, 162861529/5000000⟩⟩,
⟨32854523, 41766285, 86537999/5000000, 175476001/10000000, ⟨32906982674452, 32906982674452, 155623529/5000000, 311247061/10000000, 155623529/5000000, 162261529/5000000⟩⟩,
⟨41766285, 53095354, 87737999/5000000, 177876001/10000000, ⟨29185875532160, 29185875532160, 155023529/5000000, 310047061/10000000, 155023529/5000000, 161661529/5000000⟩⟩,
⟨53095354, 67497424, 88937999/5000000, 180276001/10000000, ⟨25885549407475, 25885549407475, 154423529/5000000, 308847061/10000000, 154423529/5000000, 161061529/5000000⟩⟩,
⟨67497424, 100694324, 90137999/5000000, 184276001/10000000, ⟨21193295376043, 21193295376043, 153423529/5000000, 306847061/10000000, 153423529/5000000, 160061529/5000000⟩⟩,
⟨100694324, 190964861, 92137999/5000000, 190676001/10000000, ⟨15389490994295, 15389490994295, 151823529/5000000, 303647061/10000000, 151823529/5000000, 158461529/5000000⟩⟩,
⟨190964861, 498742256, 95337999/5000000, 200276001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨498742256, 2898908141, 100137999/5000000, 217876001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2898908141, 77040723837, 108937999/5000000, 250676001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨77040723837, 86621125159758, 125337999/5000000, 6418513/200000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨398985061/10000000,[]⟩,⟨196690001/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2611 bins1 (restrictWindow PackedActualS8Row222.row (445/2) (223)) (223) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨232398011171358944, 93098851550139, 399872277/10000000, 9996807/250000, 80411707/2500000, 401097563/10000000⟩, ⟨364195001, 2657, 98565999/5000000, 197132001/10000000, 9856191/1250000, 26382417/2000000⟩, 0, 1/20, 106638176875705899259081763779261165211507713856238820218486721783/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2657, 3660, 9856191/1250000, 41026093/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3660, 5040, 82052183/10000000, 17050323/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5040, 6941, 21312903/2500000, 88452013/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6941, 9559, 8845201/1000000, 18330477/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9559, 13164, 45826191/5000000, 94852413/10000000, ⟨2025529022516494, 93098851550140, 44055759/1250000, 14097843/400000, 80411707/2500000, 362936313/10000000⟩⟩,
⟨13164, 18129, 9485241/1000000, 98052683/10000000, ⟨1726018644322487, 93098851550140, 21927871/625000, 350845939/10000000, 80411707/2500000, 361546303/10000000⟩⟩,
⟨18129, 24966, 2451317/250000, 101252703/10000000, ⟨1470814572182156, 93098851550140, 174622963/5000000, 349245929/10000000, 80411707/2500000, 180074707/5000000⟩⟩,
⟨24966, 34381, 1012527/100000, 20890519/2000000, ⟨1253352278648620, 93098851550140, 17382299/500000, 347645983/10000000, 80411707/2500000, 179372781/5000000⟩⟩,
⟨34381, 43707, 6528287/625000, 106852637/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨43707, 55563, 53426317/5000000, 109252729/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨55563, 70634, 54626363/5000000, 11165267/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨70634, 89794, 111652667/10000000, 891037/78125, ⟨775548117442524, 93098851550140, 34284591/1000000, 342845913/10000000, 80411707/2500000, 354491373/10000000⟩⟩,
⟨89794, 114151, 114052733/10000000, 14556597/1250000, ⟨687848107777068, 93098851550140, 34164589/1000000, 341645893/10000000, 80411707/2500000, 35341781/1000000⟩⟩,
⟨114151, 145114, 116452773/10000000, 118852751/10000000, ⟨610067304569345, 93098851550140, 340445903/10000000, 170222953/5000000, 80411707/2500000, 88085061/2500000⟩⟩,
⟨145114, 184476, 29713187/2500000, 30313187/2500000, ⟨541081232348658, 93098851550140, 21202869/625000, 339245907/10000000, 80411707/2500000, 351258621/10000000⟩⟩,
⟨184476, 234516, 24250549/2000000, 15456599/1250000, ⟨479894937018101, 93098851550140, 169022941/5000000, 67609177/2000000, 80411707/2500000, 175086459/5000000⟩⟩,
⟨234516, 298128, 123652789/10000000, 7878299/625000, ⟨425628816810716, 93098851550140, 168422943/5000000, 336845889/10000000, 80411707/2500000, 69816633/2000000⟩⟩,
⟨298128, 378995, 126052781/10000000, 8028299/625000, ⟨377498879494429, 93098851550140, 167822943/5000000, 335645889/10000000, 80411707/2500000, 347989321/10000000⟩⟩,
⟨378995, 481797, 128452781/10000000, 130852783/10000000, ⟨334811495983456, 93098851550140, 167222943/5000000, 334445889/10000000, 80411707/2500000, 346891377/10000000⟩⟩,
⟨481797, 612485, 6542639/500000, 133252799/10000000, ⟨296950922335918, 93098851550140, 166622939/5000000, 333245881/10000000, 80411707/2500000, 345789309/10000000⟩⟩,
⟨612485, 778621, 33313199/2500000, 67826399/5000000, ⟨263371847782338, 93098851550140, 332045879/10000000, 166022941/5000000, 80411707/2500000, 344683121/10000000⟩⟩,
⟨778621, 989821, 27130559/2000000, 27610559/2000000, ⟨233589907844324, 93098851550140, 8271147/250000, 330845883/10000000, 80411707/2500000, 34357279/1000000⟩⟩,
⟨989821, 1258309, 17256599/1250000, 28090559/2000000, ⟨207175671740062, 93098851550140, 329645881/10000000, 82411471/2500000, 80411707/2500000, 3424583/100000⟩⟩,
⟨1258309, 1599625, 17556599/1250000, 142852799/10000000, ⟨183748294013715, 93098851550140, 164222939/5000000, 328445881/10000000, 80411707/2500000, 68267927/2000000⟩⟩,
⟨1599625, 2033522, 35713199/2500000, 90783/6250, ⟨162970114050468, 93098851550140, 163622939/5000000, 327245881/10000000, 80411707/2500000, 68043357/2000000⟩⟩,
⟨2033522, 2585113, 145252797/10000000, 147652799/10000000, ⟨144541527930977, 93098851550140, 163022939/5000000, 326045881/10000000, 80411707/2500000, 67817947/2000000⟩⟩,
⟨2585113, 3286323, 36913199/2500000, 93783/6250, ⟨128196829317278, 93098851550140, 162422939/5000000, 324845881/10000000, 80411707/2500000, 84489617/2500000⟩⟩,
⟨3286323, 4177735, 150052797/10000000, 152452799/10000000, ⟨113700392217845, 93098851550140, 161822939/5000000, 323645881/10000000, 80411707/2500000, 33682297/1000000⟩⟩,
⟨4177735, 5310943, 38113199/2500000, 154852801/10000000, ⟨100843192682106, 93098851550140, 322445877/10000000, 8061147/250000, 80411707/2500000, 167841613/5000000⟩⟩,
⟨5310943, 6751531, 77426399/5000000, 98283/6250, ⟨89439893634566, 89439893634566, 160622939/5000000, 321245881/10000000, 160622939/5000000, 167260939/5000000⟩⟩,
⟨6751531, 8582879, 157252797/10000000, 159652801/10000000, ⟨79326065118868, 79326065118868, 320045877/10000000, 8001147/250000, 320045877/10000000, 333321877/10000000⟩⟩,
⟨8582879, 10910978, 79826399/5000000, 162052801/10000000, ⟨70355907144910, 70355907144910, 318845877/10000000, 7971147/250000, 318845877/10000000, 332121877/10000000⟩⟩,
⟨10910978, 13870571, 81026399/5000000, 164452801/10000000, ⟨62400093041543, 62400093041543, 317645877/10000000, 7941147/250000, 317645877/10000000, 330921877/10000000⟩⟩,
⟨13870571, 17632952, 82226399/5000000, 166852801/10000000, ⟨55343917141075, 55343917141075, 316445877/10000000, 7911147/250000, 316445877/10000000, 329721877/10000000⟩⟩,
⟨17632952, 22415875, 83426399/5000000, 169252801/10000000, ⟨49085651431558, 49085651431558, 315245877/10000000, 7881147/250000, 315245877/10000000, 328521877/10000000⟩⟩,
⟨22415875, 28496162, 84626399/5000000, 171652801/10000000, ⟨43535067440477, 43535067440477, 314045877/10000000, 7851147/250000, 314045877/10000000, 327321877/10000000⟩⟩,
⟨28496162, 36225722, 85826399/5000000, 174052801/10000000, ⟨38612140882884, 38612140882884, 312845877/10000000, 7821147/250000, 312845877/10000000, 326121877/10000000⟩⟩,
⟨36225722, 46051919, 87026399/5000000, 176452801/10000000, ⟨34245896598724, 34245896598724, 311645877/10000000, 7791147/250000, 311645877/10000000, 324921877/10000000⟩⟩,
⟨46051919, 58543463, 88226399/5000000, 178852801/10000000, ⟨30373385541020, 30373385541020, 310445877/10000000, 7761147/250000, 310445877/10000000, 323721877/10000000⟩⟩,
⟨58543463, 74423328, 89426399/5000000, 181252801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨74423328, 111026558, 90626399/5000000, 185252801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨111026558, 194371143, 92626399/5000000, 190852801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨194371143, 507638429, 95426399/5000000, 200452801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨507638429, 2950616592, 100226399/5000000, 218052801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2950616592, 84945864304, 109026399/5000000, 251652801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨84945864304, 93098851550139, 125826399/5000000, 321646831/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨9996807/250000,[]⟩,⟨197132001/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2657 bins2 (restrictWindow PackedActualS8Row222.row (223) (447/2)) (447/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨253959128374316736, 100060997175565, 50094937/1250000, 400759499/10000000, 322368009/10000000, 25122963/625000⟩, ⟨380653473, 2705, 98786999/5000000, 197574001/10000000, 7902857/1000000, 132222843/10000000⟩, 0, 1/20, 44649836660668139790260291917567631351237329915752826958970581301/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2705, 3725, 7902857/1000000, 82228223/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3725, 5130, 4111411/500000, 85428611/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5130, 7065, 667411/78125, 22157271/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7065, 9729, 88629081/10000000, 18365733/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9729, 13399, 45914331/5000000, 19005871/2000000, ⟨2193954589411666, 100060997175566, 353244819/10000000, 176622411/5000000, 322368009/10000000, 363730733/10000000⟩⟩,
⟨13399, 18452, 11878669/1250000, 49114641/5000000, ⟨1869571611418653, 100060997175566, 43955607/1250000, 351644859/10000000, 322368009/10000000, 11323149/312500⟩⟩,
⟨18452, 25411, 98229279/10000000, 792417/78125, ⟨1593136360532026, 100060997175566, 350044809/10000000, 87511203/2500000, 322368009/10000000, 90235939/2500000⟩⟩,
⟨25411, 34994, 101429373/10000000, 2615733/250000, ⟨1357585010303096, 100060997175566, 87111209/2500000, 348444839/10000000, 322368009/10000000, 89884951/2500000⟩⟩,
⟨34994, 44487, 104629317/10000000, 26757381/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨44487, 56554, 107029521/10000000, 54714757/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨56554, 71894, 109429511/10000000, 55914741/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨71894, 91396, 111829479/10000000, 114229571/10000000, ⟨840040516612374, 100060997175566, 343644711/10000000, 171822357/5000000, 322368009/10000000, 177642717/5000000⟩⟩,
⟨91396, 116187, 1784837/156250, 29157391/2500000, ⟨745049381896658, 100060997175566, 68488943/2000000, 171222359/5000000, 322368009/10000000, 8855297/250000⟩⟩,
⟨116187, 147703, 116629561/10000000, 119029589/10000000, ⟨660798684385699, 100060997175566, 170622351/5000000, 68248941/2000000, 322368009/10000000, 353134289/10000000⟩⟩,
⟨147703, 187767, 59514793/5000000, 121429573/10000000, ⟨586076346609705, 100060997175566, 34004471/1000000, 340044713/10000000, 322368009/10000000, 352052679/10000000⟩⟩,
⟨187767, 238699, 12142957/1000000, 30957397/2500000, ⟨519802696445454, 100060997175566, 338844703/10000000, 169422353/5000000, 322368009/10000000, 70193401/2000000⟩⟩,
⟨238699, 303446, 24765917/2000000, 126229591/10000000, ⟨461023559281884, 100060997175566, 337644701/10000000, 10551397/312500, 322368009/10000000, 43734659/1250000⟩⟩,
⟨303446, 385755, 31557397/2500000, 128629579/10000000, ⟨408891465453847, 100060997175566, 336444707/10000000, 33644471/1000000, 322368009/10000000, 87195867/2500000⟩⟩,
⟨385755, 490391, 16078697/1250000, 26205917/2000000, ⟨362654092091749, 100060997175566, 10476397/312500, 335244707/10000000, 322368009/10000000, 86921391/2500000⟩⟩,
⟨490391, 623410, 65514791/5000000, 66714799/5000000, ⟨321645104414177, 100060997175566, 334044697/10000000, 3340447/100000, 322368009/10000000, 6931671/200000⟩⟩,
⟨623410, 792509, 26685919/2000000, 135829593/10000000, ⟨285273694371194, 100060997175566, 3328447/100000, 332844703/10000000, 322368009/10000000, 172738713/5000000⟩⟩,
⟨792509, 1007477, 13582959/1000000, 138229599/10000000, ⟨253014993359366, 100060997175566, 331644697/10000000, 3316447/100000, 322368009/10000000, 344367163/10000000⟩⟩,
⟨1007477, 1280754, 34557399/2500000, 140629597/10000000, ⟨224404192955161, 100060997175566, 165222349/5000000, 330444701/10000000, 322368009/10000000, 171626377/5000000⟩⟩,
⟨1280754, 1628158, 70314797/5000000, 178787/12500, ⟨199028630239120, 100060997175566, 329244697/10000000, 3292447/100000, 322368009/10000000, 171067091/5000000⟩⟩,
⟨1628158, 2069794, 143029597/10000000, 72714799/5000000, ⟨176522579867258, 100060997175566, 164022349/5000000, 328044701/10000000, 322368009/10000000, 170505717/5000000⟩⟩,
⟨2069794, 2631224, 29085919/2000000, 73914799/5000000, ⟨156561479575462, 100060997175566, 326844697/10000000, 3268447/100000, 322368009/10000000, 339884493/10000000⟩⟩,
⟨2631224, 3344942, 29565919/2000000, 150229601/10000000, ⟨138857560775380, 100060997175566, 40705587/1250000, 325644699/10000000, 322368009/10000000, 67750669/2000000⟩⟩,
⟨3344942, 4252255, 75114799/5000000, 152629601/10000000, ⟨123155603743406, 100060997175566, 40555587/1250000, 324444699/10000000, 322368009/10000000, 168808989/5000000⟩⟩,
⟨4252255, 5405675, 76314799/5000000, 193787/12500, ⟨109229227470614, 100060997175566, 40405587/1250000, 323244699/10000000, 322368009/10000000, 168239187/5000000⟩⟩,
⟨5405675, 6871960, 155029597/10000000, 157429601/10000000, ⟨96877632373002, 96877632373002, 40255587/1250000, 322044699/10000000, 40255587/1250000, 41915087/1250000⟩⟩,
⟨6871960, 8735973, 78714799/5000000, 199787/12500, ⟨85922753542019, 85922753542019, 40105587/1250000, 320844699/10000000, 40105587/1250000, 41765087/1250000⟩⟩,
⟨8735973, 11105599, 159829597/10000000, 162229601/10000000, ⟨76206643534119, 76206643534119, 39955587/1250000, 319644699/10000000, 39955587/1250000, 41615087/1250000⟩⟩,
⟨11105599, 14117983, 81114799/5000000, 164629601/10000000, ⟨67589230264340, 67589230264340, 39805587/1250000, 318444699/10000000, 39805587/1250000, 41465087/1250000⟩⟩,
⟨14117983, 17947475, 82314799/5000000, 167029601/10000000, ⟨59946267774685, 59946267774685, 39655587/1250000, 317244699/10000000, 39655587/1250000, 41315087/1250000⟩⟩,
⟨17947475, 22815712, 83514799/5000000, 169429601/10000000, ⟨53167570395292, 53167570395292, 39505587/1250000, 316044699/10000000, 39505587/1250000, 41165087/1250000⟩⟩,
⟨22815712, 29004455, 84714799/5000000, 171829601/10000000, ⟨47155404342837, 47155404342837, 39355587/1250000, 314844699/10000000, 39355587/1250000, 41015087/1250000⟩⟩,
⟨29004455, 36871888, 85914799/5000000, 174229601/10000000, ⟨41823092252452, 41823092252452, 39205587/1250000, 313644699/10000000, 39205587/1250000, 40865087/1250000⟩⟩,
⟨36871888, 46873357, 87114799/5000000, 176629601/10000000, ⟨37093754964769, 37093754964769, 39055587/1250000, 312444699/10000000, 39055587/1250000, 40715087/1250000⟩⟩,
⟨46873357, 59587715, 88314799/5000000, 179029601/10000000, ⟨32899209424320, 32899209424320, 38905587/1250000, 311244699/10000000, 38905587/1250000, 40565087/1250000⟩⟩,
⟨59587715, 75750833, 89514799/5000000, 181429601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨75750833, 113006963, 90714799/5000000, 185429601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨113006963, 197838183, 92714799/5000000, 191029601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨197838183, 516693286, 95514799/5000000, 200629601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨516693286, 3003247379, 100314799/5000000, 218229601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3003247379, 86461062065, 109114799/5000000, 251829601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨86461062065, 100060997175565, 125914799/5000000, 80592003/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨400759499/10000000,[]⟩,⟨197574001/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2705 bins3 (restrictWindow PackedActualS8Row222.row (447/2) (224)) (224) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1)) (.split (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job8 entry :=
  priceJob pe _ _ _ 224 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 32).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row222.row 222 224) 224 entry=true
    exact (windowNode PackedActualS8Row222.row (222) (223) (224) entry (.split (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1)) (.split (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3)) (by decide +kernel) (windowNode PackedActualS8Row222.row (222) (445/2) (223) entry (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row222.row (223) (447/2) (224) entry (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon222J8K0End5MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon222J8K12End17MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨899/3200, 181/640, 979484355343/500000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨156735193725285344, 121559503552739, 19796667/500000, 395933343/10000000, 40539281/1250000, 199434237/5000000⟩, ⟨333382154, 2565, 98123999/5000000, 196248001/10000000, 4906071/625000, 131301/10000⟩, 0, 1/20, 23444688983610568205979968277271535540314769166511438444544439231/500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2565, 4146, 4906071/625000, 41649497/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4146, 6700, 83298991/10000000, 8809863/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6700, 10828, 88098627/10000000, 23224727/2500000, ⟨1506233843348204, 121559503552740, 174741943/5000000, 349483889/10000000, 40539281/1250000, 4508737/125000⟩⟩,
⟨10828, 16153, 18579781/2000000, 24224653/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨16153, 24098, 96898609/10000000, 100898843/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨24098, 35951, 2522471/250000, 104899123/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨35951, 53633, 1311239/125000, 34031/3125, ⟨676784618691676, 121559503552740, 17074187/500000, 341483743/10000000, 40539281/1250000, 176773853/5000000⟩⟩,
⟨53633, 80011, 108899197/10000000, 28224799/2500000, ⟨554104498293773, 121559503552740, 339483743/10000000, 169741873/5000000, 40539281/1250000, 351732067/10000000⟩⟩,
⟨80011, 110185, 112899193/10000000, 58049581/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨110185, 151739, 116099159/10000000, 59649587/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨151739, 208964, 119299171/10000000, 61249587/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨208964, 287770, 122499171/10000000, 12569917/1000000, ⟨292175480291643, 121559503552740, 66616751/2000000, 166541879/5000000, 40539281/1250000, 345845983/10000000⟩⟩,
⟨287770, 396297, 125699167/10000000, 64449597/5000000, ⟨248975224515651, 121559503552740, 10358867/312500, 331483747/10000000, 40539281/1250000, 86089043/2500000⟩⟩,
⟨396297, 545752, 128899191/10000000, 132099201/10000000, ⟨212162613742361, 121559503552740, 16494187/500000, 329883743/10000000, 40539281/1250000, 342858989/10000000⟩⟩,
⟨545752, 693786, 66049599/5000000, 13449919/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨693786, 881975, 134499187/10000000, 136899191/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨881975, 1121211, 34224797/2500000, 139299201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1121211, 1425338, 69649599/5000000, 141699197/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1425338, 1811960, 70849597/5000000, 72049599/5000000, ⟨116437325650784, 116437325650784, 323883741/10000000, 10121367/312500, 323883741/10000000, 337159741/10000000⟩⟩,
⟨1811960, 2303453, 28819839/2000000, 45781/3125, ⟨103270634983275, 103270634983275, 16134187/500000, 322683743/10000000, 16134187/500000, 16797987/500000⟩⟩,
⟨2303453, 2928263, 146499197/10000000, 148899201/10000000, ⟨91592831503632, 91592831503632, 16074187/500000, 321483743/10000000, 16074187/500000, 16737987/500000⟩⟩,
⟨2928263, 3722551, 74449599/5000000, 151299199/10000000, ⟨81235563399230, 81235563399230, 320283741/10000000, 10008867/312500, 320283741/10000000, 333559741/10000000⟩⟩,
⟨3722551, 4732291, 37824799/2500000, 153699201/10000000, ⟨72049472199825, 72049472199825, 15954187/500000, 319083743/10000000, 15954187/500000, 16617987/500000⟩⟩,
⟨4732291, 6015920, 76849599/5000000, 48781/3125, ⟨63902154196794, 63902154196794, 15894187/500000, 317883743/10000000, 15894187/500000, 16557987/500000⟩⟩,
⟨6015920, 7647734, 156099197/10000000, 158499201/10000000, ⟨56676123500075, 56676123500075, 15834187/500000, 316683743/10000000, 15834187/500000, 16497987/500000⟩⟩,
⟨7647734, 9722175, 79249599/5000000, 160899201/10000000, ⟨50267213109344, 50267213109344, 15774187/500000, 315483743/10000000, 15774187/500000, 16437987/500000⟩⟩,
⟨9722175, 12359307, 80449599/5000000, 163299201/10000000, ⟨44583018076883, 44583018076883, 15714187/500000, 314283743/10000000, 15714187/500000, 16377987/500000⟩⟩,
⟨12359307, 15711759, 81649599/5000000, 165699201/10000000, ⟨39541589261822, 39541589261822, 15654187/500000, 313083743/10000000, 15654187/500000, 16317987/500000⟩⟩,
⟨15711759, 19973560, 82849599/5000000, 168099201/10000000, ⟨35070243861353, 35070243861353, 15594187/500000, 311883743/10000000, 15594187/500000, 16257987/500000⟩⟩,
⟨19973560, 25391372, 84049599/5000000, 170499201/10000000, ⟨31104515498359, 31104515498359, 15534187/500000, 310683743/10000000, 15534187/500000, 16197987/500000⟩⟩,
⟨25391372, 29797051, 85249599/5000000, 172099201/10000000, ⟨28713086737371, 28713086737371, 15494187/500000, 309883743/10000000, 15494187/500000, 16157987/500000⟩⟩,
⟨29797051, 37879476, 86049599/5000000, 174499201/10000000, ⟨25466223349893, 25466223349893, 15434187/500000, 308683743/10000000, 15434187/500000, 16097987/500000⟩⟩,
⟨37879476, 48154252, 87249599/5000000, 176899201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨48154252, 71837702, 88449599/5000000, 180899201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨71837702, 136238829, 90449599/5000000, 187299201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨136238829, 385449213, 93649599/5000000, 197699201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨385449213, 2426995719, 98849599/5000000, 216099201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2426995719, 75690613979, 108049599/5000000, 250499201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨75690613979, 121559503552739, 125249599/5000000, 324314251/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨395933343/10000000,[]⟩,⟨196248001/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2565 bins0 (restrictWindow PackedActualS8Row222.row (222) (445/2)) (445/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨171193088530332896, 130770991129585, 396815683/10000000, 198407843/5000000, 162522343/5000000, 399736441/10000000⟩, ⟨348448151, 2611, 98344999/5000000, 196690001/10000000, 19668721/2500000, 65804729/5000000⟩, 0, 1/20, 393038475935170172494331131531372039217317050322126173049370128127/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2611, 4220, 19668721/2500000, 41737953/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4220, 6819, 83475903/10000000, 88274683/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6819, 11021, 2206867/250000, 4653779/500000, ⟨1630706213513209, 130770991129586, 175138947/5000000, 350277897/10000000, 162522343/5000000, 36149003/1000000⟩⟩,
⟨11021, 16442, 93075577/10000000, 19415189/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨16442, 24528, 48537971/5000000, 25268927/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨24528, 36592, 20215141/2000000, 105075851/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨36592, 54589, 13134481/1250000, 54537939/5000000, ⟨732712596582220, 130770991129586, 68455549/2000000, 85569437/2500000, 162522343/5000000, 22146147/625000⟩⟩,
⟨54589, 81438, 872607/80000, 56537987/5000000, ⟨599891457316037, 130770991129586, 340277697/10000000, 3402777/100000, 162522343/5000000, 352522623/10000000⟩⟩,
⟨81438, 112150, 113075971/10000000, 116275927/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨112150, 154446, 29068981/2500000, 119475999/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨154446, 212691, 29868999/2500000, 61337979/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨212691, 292903, 24535191/2000000, 125875969/10000000, ⟨316318299510931, 130770991129586, 333877699/10000000, 166938851/5000000, 162522343/5000000, 173318279/5000000⟩⟩,
⟨292903, 403366, 62937983/5000000, 64537999/5000000, ⟨269548291210084, 130770991129586, 66455537/2000000, 41534711/1250000, 162522343/5000000, 43143349/1250000⟩⟩,
⟨403366, 555486, 25815199/2000000, 33068997/2500000, ⟨229694009234214, 130770991129586, 33067769/1000000, 330677693/10000000, 162522343/5000000, 343649683/10000000⟩⟩,
⟨555486, 706162, 26455197/2000000, 134676001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨706162, 897707, 67337999/5000000, 17134499/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨897707, 1141210, 137075989/10000000, 69737999/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1141210, 1450762, 27895199/2000000, 35468999/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1450762, 1844280, 141875993/10000000, 144275997/10000000, ⟨126058692684033, 126058692684033, 162338843/5000000, 324677689/10000000, 162338843/5000000, 168976843/5000000⟩⟩,
⟨1844280, 2344540, 72137997/5000000, 146675999/10000000, ⟨111804016054804, 111804016054804, 80869421/2500000, 323477687/10000000, 80869421/2500000, 84188421/2500000⟩⟩,
⟨2344540, 2980495, 36668999/2500000, 149076001/10000000, ⟨99161258143992, 99161258143992, 80569421/2500000, 322277687/10000000, 80569421/2500000, 83888421/2500000⟩⟩,
⟨2980495, 3788951, 74537999/5000000, 151475999/10000000, ⟨87948154923745, 87948154923745, 64215537/2000000, 40134711/1250000, 64215537/2000000, 66870737/2000000⟩⟩,
⟨3788951, 4816701, 37868999/2500000, 38469/2500, ⟨78003013862993, 78003013862993, 79969421/2500000, 319877687/10000000, 79969421/2500000, 83288421/2500000⟩⟩,
⟨4816701, 6123228, 153875997/10000000, 156276001/10000000, ⟨69182461774246, 69182461774246, 79669421/2500000, 318677687/10000000, 79669421/2500000, 82988421/2500000⟩⟩,
⟨6123228, 7784148, 78137999/5000000, 158676001/10000000, ⟨61359340755856, 61359340755856, 79369421/2500000, 317477687/10000000, 79369421/2500000, 82688421/2500000⟩⟩,
⟨7784148, 9895592, 79337999/5000000, 161076001/10000000, ⟨54420852010161, 54420852010161, 79069421/2500000, 316277687/10000000, 79069421/2500000, 82388421/2500000⟩⟩,
⟨9895592, 12579763, 80537999/5000000, 163476001/10000000, ⟨48266965681594, 48266965681594, 78769421/2500000, 315077687/10000000, 78769421/2500000, 82088421/2500000⟩⟩,
⟨12579763, 15992013, 81737999/5000000, 165876001/10000000, ⟨42808958314786, 42808958314786, 78469421/2500000, 313877687/10000000, 78469421/2500000, 81788421/2500000⟩⟩,
⟨15992013, 20329833, 82937999/5000000, 168276001/10000000, ⟨37968139946227, 37968139946227, 78169421/2500000, 312677687/10000000, 78169421/2500000, 81488421/2500000⟩⟩,
⟨20329833, 25844283, 84137999/5000000, 170676001/10000000, ⟨33674719215165, 33674719215165, 77869421/2500000, 311477687/10000000, 77869421/2500000, 81188421/2500000⟩⟩,
⟨25844283, 30328547, 85337999/5000000, 172276001/10000000, ⟨31085683794911, 31085683794911, 77669421/2500000, 310677687/10000000, 77669421/2500000, 80988421/2500000⟩⟩,
⟨30328547, 38555140, 86137999/5000000, 174676001/10000000, ⟨27570528105528, 27570528105528, 309477683/10000000, 154738843/5000000, 309477683/10000000, 322753683/10000000⟩⟩,
⟨38555140, 49013189, 87337999/5000000, 177076001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨49013189, 73119087, 88537999/5000000, 181076001/10000000, ⟨20020312272382, 20020312272382, 306277683/10000000, 153138843/5000000, 306277683/10000000, 319553683/10000000⟩⟩,
⟨73119087, 138668950, 90537999/5000000, 187476001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨138668950, 392324554, 93737999/5000000, 197876001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨392324554, 2470286567, 98937999/5000000, 216276001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2470286567, 83457219817, 108137999/5000000, 251476001/10000000, ⟨592589934766, 592589934766, 271077683/10000000, 135538843/5000000, 271077683/10000000, 284353683/10000000⟩⟩,
⟨83457219817, 130770991129585, 125737999/5000000, 325044689/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨198407843/5000000,[]⟩,⟨196690001/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2611 bins1 (restrictWindow PackedActualS8Row222.row (445/2) (223)) (223) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨186984638637840448, 140680503138075, 397698027/10000000, 39769803/1000000, 325775123/10000000, 200302203/5000000⟩, ⟨364195001, 2657, 98565999/5000000, 197132001/10000000, 9856191/1250000, 26382417/2000000⟩, 0, 1/20, 164727332993661009164198246460387260002673061242876873564526065119/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2657, 4295, 9856191/1250000, 8365207/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4295, 6941, 83652067/10000000, 88452013/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6941, 11218, 8845201/1000000, 93252751/10000000, ⟨1765420687997172, 140680503138076, 351071653/10000000, 43883957/1250000, 325775123/10000000, 362280881/10000000⟩⟩,
⟨11218, 16735, 23313187/2500000, 48626289/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨16735, 24966, 3890103/400000, 101252703/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨24966, 37245, 1012527/100000, 105252731/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨37245, 55563, 13156591/1250000, 109252729/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨55563, 82890, 54626363/5000000, 113252699/10000000, ⟨649463665867184, 140680503138076, 341071679/10000000, 170535841/5000000, 325775123/10000000, 353313207/10000000⟩⟩,
⟨82890, 114151, 14156587/1250000, 14556597/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨114151, 157200, 116452773/10000000, 119652743/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨157200, 216485, 5982637/500000, 122852767/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨216485, 298128, 30713191/2500000, 7878299/625000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨298128, 410561, 126052781/10000000, 129252799/10000000, ⟨291821364043643, 140680503138076, 83267907/2500000, 333071631/10000000, 325775123/10000000, 172968709/5000000⟩⟩,
⟨410561, 565395, 32313199/2500000, 82783/6250, ⟨248673752313457, 140680503138076, 82867907/2500000, 331471631/10000000, 325775123/10000000, 344440369/10000000⟩⟩,
⟨565395, 718757, 132452797/10000000, 33713197/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨718757, 913720, 26970557/2000000, 34313199/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨913720, 1161566, 137252793/10000000, 69826399/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1161566, 1476640, 27930559/2000000, 142052799/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1476640, 1877177, 35513199/2500000, 72226399/5000000, ⟨136475067310104, 136475067310104, 325471629/10000000, 20341977/625000, 325471629/10000000, 338747629/10000000⟩⟩,
⟨1877177, 2386360, 28890559/2000000, 146852799/10000000, ⟨121042517835410, 121042517835410, 81067907/2500000, 324271631/10000000, 81067907/2500000, 84386907/2500000⟩⟩,
⟨2386360, 3033658, 36713199/2500000, 149252799/10000000, ⟨107355084944981, 107355084944981, 323071629/10000000, 20191977/625000, 323071629/10000000, 336347629/10000000⟩⟩,
⟨3033658, 3856536, 37313199/2500000, 151652801/10000000, ⟨95215408390296, 95215408390296, 321871627/10000000, 32187163/1000000, 321871627/10000000, 335147627/10000000⟩⟩,
⟨3856536, 4902618, 75826399/5000000, 154052801/10000000, ⟨84448492566531, 84448492566531, 80167907/2500000, 320671631/10000000, 80167907/2500000, 83486907/2500000⟩⟩,
⟨4902618, 6232449, 77026399/5000000, 156452801/10000000, ⟨74899093708024, 74899093708024, 79867907/2500000, 319471631/10000000, 79867907/2500000, 83186907/2500000⟩⟩,
⟨6232449, 7922996, 78226399/5000000, 158852801/10000000, ⟨66429534786995, 66429534786995, 318271627/10000000, 31827163/1000000, 318271627/10000000, 331547627/10000000⟩⟩,
⟨7922996, 10072102, 79426399/5000000, 161252801/10000000, ⟨58917711808237, 58917711808237, 317071627/10000000, 31707163/1000000, 317071627/10000000, 330347627/10000000⟩⟩,
⟨10072102, 12804151, 80626399/5000000, 163652801/10000000, ⟨52255322910678, 52255322910678, 315871627/10000000, 31587163/1000000, 315871627/10000000, 329147627/10000000⟩⟩,
⟨12804151, 16277266, 81826399/5000000, 166052801/10000000, ⟨46346313929683, 46346313929683, 314671627/10000000, 31467163/1000000, 314671627/10000000, 327947627/10000000⟩⟩,
⟨16277266, 20692461, 83026399/5000000, 168452801/10000000, ⟨41105492565689, 41105492565689, 313471627/10000000, 31347163/1000000, 313471627/10000000, 326747627/10000000⟩⟩,
⟨20692461, 26305273, 84226399/5000000, 170852801/10000000, ⟨36457301739585, 36457301739585, 312271627/10000000, 31227163/1000000, 312271627/10000000, 325547627/10000000⟩⟩,
⟨26305273, 30869524, 85426399/5000000, 172452801/10000000, ⟨33654331088242, 33654331088242, 311471627/10000000, 31147163/1000000, 311471627/10000000, 324747627/10000000⟩⟩,
⟨30869524, 39242857, 86226399/5000000, 174852801/10000000, ⟨29848713705162, 29848713705162, 310271627/10000000, 31027163/1000000, 310271627/10000000, 323547627/10000000⟩⟩,
⟨39242857, 54042428, 87426399/5000000, 178052801/10000000, ⟨25435395975203, 25435395975203, 308671627/10000000, 30867163/1000000, 308671627/10000000, 321947627/10000000⟩⟩,
⟨54042428, 80621828, 89026399/5000000, 182052801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨80621828, 152897756, 91026399/5000000, 188452801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨152897756, 432580935, 94226399/5000000, 198852801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨432580935, 2723762408, 99426399/5000000, 217252801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2723762408, 84945864304, 108626399/5000000, 251652801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨84945864304, 140680503138075, 125826399/5000000, 162887563/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨39769803/1000000,[]⟩,⟨197132001/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2657 bins2 (restrictWindow PackedActualS8Row222.row (223) (447/2)) (447/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨204232865863209440, 151340934195187, 398580371/10000000, 199290187/5000000, 326505561/10000000, 401472369/10000000⟩, ⟨380653473, 2705, 98786999/5000000, 197574001/10000000, 7902857/1000000, 132222843/10000000⟩, 0, 1/20, 27615712859298066629448827004111329795164181183070893068627294701/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2705, 4371, 7902857/1000000, 5239217/625000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4371, 7065, 83827469/10000000, 22157271/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7065, 11418, 88629081/10000000, 18685893/2000000, ⟨1911307712279337, 151340934195188, 351865639/10000000, 175932821/5000000, 326505561/10000000, 363071933/10000000⟩⟩,
⟨11418, 18452, 46714731/5000000, 49114641/5000000, ⟨1503501648398100, 151340934195188, 349465731/10000000, 174732867/5000000, 326505561/10000000, 360944769/10000000⟩⟩,
⟨18452, 27528, 98229279/10000000, 102229591/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨27528, 41066, 25557397/2500000, 1327867/125000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨41066, 61264, 106229357/10000000, 55114739/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨61264, 89997, 4409179/400000, 57037659/5000000, ⟨680787566097932, 151340934195188, 341542713/10000000, 85385679/2500000, 326505561/10000000, 353809547/10000000⟩⟩,
⟨89997, 125864, 22815063/2000000, 58714787/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨125864, 173331, 117429571/10000000, 24125917/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨173331, 238699, 60314791/5000000, 30957397/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨238699, 328719, 24765917/2000000, 127029587/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨328719, 452688, 7939349/625000, 65114793/5000000, ⟨303547136577292, 151340934195188, 333465579/10000000, 166732791/5000000, 326505561/10000000, 5411789/156250⟩⟩,
⟨452688, 623410, 130229583/10000000, 66714799/5000000, ⟨258665643900602, 151340934195188, 82966393/2500000, 13274623/400000, 326505561/10000000, 86213917/2500000⟩⟩,
⟨623410, 858515, 26685919/2000000, 34157399/2500000, ⟨220420350055022, 151340934195188, 165132787/5000000, 330265577/10000000, 326505561/10000000, 171674739/5000000⟩⟩,
⟨858515, 1091387, 136629593/10000000, 139029601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1091387, 1387424, 69514799/5000000, 28285919/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1387424, 1763762, 17678699/1250000, 143829597/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1763762, 2242181, 71914797/5000000, 73114799/5000000, ⟨136392439599637, 136392439599637, 325465573/10000000, 40683197/1250000, 325465573/10000000, 338741573/10000000⟩⟩,
⟨2242181, 2850371, 29245919/2000000, 148629599/10000000, ⟨120969235540154, 120969235540154, 81066393/2500000, 12970623/400000, 81066393/2500000, 84385393/2500000⟩⟩,
⟨2850371, 3623532, 37157399/2500000, 151029599/10000000, ⟨107290082948671, 107290082948671, 80766393/2500000, 12922623/400000, 80766393/2500000, 84085393/2500000⟩⟩,
⟨3623532, 4606412, 37757399/2500000, 191787/12500, ⟨95157766978041, 95157766978041, 80466393/2500000, 12874623/400000, 80466393/2500000, 83785393/2500000⟩⟩,
⟨4606412, 5855898, 153429597/10000000, 155829601/10000000, ⟨84397363496537, 84397363496537, 320665571/10000000, 160332787/5000000, 320665571/10000000, 333941571/10000000⟩⟩,
⟨5855898, 7444305, 77914799/5000000, 197787/12500, ⟨74853748284313, 74853748284313, 79866393/2500000, 12778623/400000, 79866393/2500000, 83185393/2500000⟩⟩,
⟨7444305, 9463567, 158229597/10000000, 160629601/10000000, ⟨66389317034650, 66389317034650, 318265571/10000000, 159132787/5000000, 318265571/10000000, 331541571/10000000⟩⟩,
⟨9463567, 12030552, 80314799/5000000, 163029601/10000000, ⟨58882040853121, 58882040853121, 317065571/10000000, 158532787/5000000, 317065571/10000000, 330341571/10000000⟩⟩,
⟨12030552, 15293829, 81514799/5000000, 165429601/10000000, ⟨52223685401731, 52223685401731, 315865571/10000000, 157932787/5000000, 315865571/10000000, 329141571/10000000⟩⟩,
⟨15293829, 19442267, 82714799/5000000, 167829601/10000000, ⟨46318254008105, 46318254008105, 314665571/10000000, 157332787/5000000, 314665571/10000000, 327941571/10000000⟩⟩,
⟨19442267, 24715966, 83914799/5000000, 170229601/10000000, ⟨41080605577596, 41080605577596, 313465571/10000000, 156732787/5000000, 313465571/10000000, 326741571/10000000⟩⟩,
⟨24715966, 31420151, 85114799/5000000, 172629601/10000000, ⟨36435228510116, 36435228510116, 312265571/10000000, 156132787/5000000, 312265571/10000000, 325541571/10000000⟩⟩,
⟨31420151, 39942840, 86314799/5000000, 175029601/10000000, ⟨32315148887952, 32315148887952, 311065571/10000000, 155532787/5000000, 311065571/10000000, 324341571/10000000⟩⟩,
⟨39942840, 55006394, 87514799/5000000, 178229601/10000000, ⟨27537153401978, 27537153401978, 309465571/10000000, 154732787/5000000, 309465571/10000000, 322741571/10000000⟩⟩,
⟨55006394, 82059897, 89114799/5000000, 182229601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨82059897, 155625027, 91114799/5000000, 188629601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨155625027, 440296974, 94314799/5000000, 199029601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨440296974, 2772346748, 99514799/5000000, 217429601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2772346748, 93662150392, 108714799/5000000, 252629601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨93662150392, 151340934195187, 126314799/5000000, 81626391/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨199290187/5000000,[]⟩,⟨197574001/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2705 bins3 (restrictWindow PackedActualS8Row222.row (447/2) (224)) (224) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1)) (.split (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job8 entry :=
  priceJob pe _ _ _ 224 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 32).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row222.row 222 224) 224 entry=true
    exact (windowNode PackedActualS8Row222.row (222) (223) (224) entry (.split (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1)) (.split (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3)) (by decide +kernel) (windowNode PackedActualS8Row222.row (222) (445/2) (223) entry (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row222.row (223) (447/2) (224) entry (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon222J8K12End17MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon222J8K18End23MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨181/640, 911/3200, 1954274899409/1000000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨140658183567706784, 150935694832173, 39485109/1000000, 394851093/10000000, 81619687/2500000, 199300983/5000000⟩, ⟨333382154, 2565, 98123999/5000000, 196248001/10000000, 4906071/625000, 131301/10000⟩, 0, 1/20, 291103559857019200643183704549897690645220800662830414592084124793/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2565, 4491, 4906071/625000, 21024577/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4491, 7862, 16819661/2000000, 17939593/2000000, ⟨1586348071543814, 150935694832174, 87500527/2500000, 350002111/10000000, 81619687/2500000, 180709203/5000000⟩⟩,
⟨7862, 12707, 44848981/5000000, 18899817/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨12707, 20535, 47249541/5000000, 49649431/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨20535, 33187, 99298859/10000000, 104099137/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨33187, 53633, 52049567/5000000, 34031/3125, ⟨607363878329623, 150935694832174, 34040149/1000000, 340401493/10000000, 81619687/2500000, 4409563/125000⟩⟩,
⟨53633, 80011, 108899197/10000000, 28224799/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨80011, 119362, 112899193/10000000, 116899163/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨119362, 178067, 2922479/250000, 120899153/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨178067, 265646, 2417983/200000, 39031/3125, ⟨272906176137117, 150935694832174, 33240149/1000000, 332401493/10000000, 81619687/2500000, 345356813/10000000⟩⟩,
⟨265646, 365828, 124899197/10000000, 128099187/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨365828, 503792, 8006199/625000, 131299189/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨503792, 693786, 65649593/5000000, 13449919/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨693786, 955433, 134499187/10000000, 137699201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨955433, 1315753, 68849599/5000000, 70449599/5000000, ⟨122624661140291, 122624661140291, 324401491/10000000, 162200747/5000000, 324401491/10000000, 337677491/10000000⟩⟩,
⟨1315753, 1811960, 28179839/2000000, 72049599/5000000, ⟨104493842998828, 104493842998828, 322801491/10000000, 161400747/5000000, 322801491/10000000, 336077491/10000000⟩⟩,
⟨1811960, 2303453, 28819839/2000000, 45781/3125, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2303453, 2928263, 146499197/10000000, 148899201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2928263, 3722551, 74449599/5000000, 151299199/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3722551, 4732291, 37824799/2500000, 153699201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4732291, 6015920, 76849599/5000000, 48781/3125, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6015920, 7647734, 156099197/10000000, 158499201/10000000, ⟨50862607138205, 50862607138205, 31560149/1000000, 315601493/10000000, 31560149/1000000, 32887749/1000000⟩⟩,
⟨7647734, 9722175, 79249599/5000000, 160899201/10000000, ⟨45111086546164, 45111086546164, 31440149/1000000, 314401493/10000000, 31440149/1000000, 32767749/1000000⟩⟩,
⟨9722175, 12359307, 80449599/5000000, 163299201/10000000, ⟨40009944107716, 40009944107716, 31320149/1000000, 313201493/10000000, 31320149/1000000, 32647749/1000000⟩⟩,
⟨12359307, 15711759, 81649599/5000000, 165699201/10000000, ⟨35485636561605, 35485636561605, 31200149/1000000, 312001493/10000000, 31200149/1000000, 32527749/1000000⟩⟩,
⟨15711759, 19973560, 82849599/5000000, 168099201/10000000, ⟨31472936496065, 31472936496065, 31080149/1000000, 310801493/10000000, 31080149/1000000, 32407749/1000000⟩⟩,
⟨19973560, 25391372, 84049599/5000000, 170499201/10000000, ⟨27913990130520, 27913990130520, 30960149/1000000, 309601493/10000000, 30960149/1000000, 32287749/1000000⟩⟩,
⟨25391372, 32278760, 85249599/5000000, 172899201/10000000, ⟨24757488347948, 24757488347948, 30840149/1000000, 308401493/10000000, 30840149/1000000, 32167749/1000000⟩⟩,
⟨32278760, 44451977, 86449599/5000000, 176099201/10000000, ⟨21096939829844, 21096939829844, 30680149/1000000, 306801493/10000000, 30680149/1000000, 32007749/1000000⟩⟩,
⟨44451977, 66314557, 88049599/5000000, 180099201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨66314557, 125764290, 90049599/5000000, 186499201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨125764290, 355814469, 93249599/5000000, 196899201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨355814469, 2426995719, 98449599/5000000, 216099201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2426995719, 81994663268, 108049599/5000000, 251299201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨81994663268, 150935694832173, 125649599/5000000, 326478751/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨394851093/10000000,[]⟩,⟨196248001/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2565 bins0 (restrictWindow PackedActualS8Row222.row (222) (445/2)) (445/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨153595625756255712, 162452415967255, 98932749/2500000, 395730999/10000000, 327214061/10000000, 399468931/10000000⟩, ⟨348448151, 2611, 98344999/5000000, 196690001/10000000, 19668721/2500000, 65804729/5000000⟩, 0, 1/20, 19530340615216466211488443548984378652678276266691920312737269397/400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2611, 4571, 19668721/2500000, 42137437/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4571, 8003, 84274871/10000000, 89875719/10000000, ⟨1716929407098736, 162452415967256, 350793137/10000000, 17539657/500000, 327214061/10000000, 90551819/2500000⟩⟩,
⟨8003, 12933, 22468929/2500000, 5917211/625000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨12933, 20901, 94675373/10000000, 24868881/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨20901, 33779, 99475521/10000000, 104275947/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨33779, 54589, 13034493/1250000, 54537939/5000000, ⟨657394820887277, 162452415967256, 341193057/10000000, 17059653/500000, 327214061/10000000, 70710767/2000000⟩⟩,
⟨54589, 81438, 872607/80000, 56537987/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨81438, 121491, 113075971/10000000, 29268989/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨121491, 181244, 117075953/10000000, 30268999/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨181244, 270384, 121075993/10000000, 62537993/5000000, ⟨295384942706150, 162452415967256, 83298251/2500000, 333193007/10000000, 327214061/10000000, 173072767/5000000⟩⟩,
⟨270384, 372353, 125075983/10000000, 64137989/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨372353, 512778, 5131039/400000, 8217249/625000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨512778, 706162, 131475981/10000000, 134676001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨706162, 972475, 67337999/5000000, 68937999/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨972475, 1339222, 27575199/2000000, 35268999/2500000, ⟨132724946846400, 132724946846400, 325192999/10000000, 162596501/5000000, 325192999/10000000, 338468999/10000000⟩⟩,
⟨1339222, 1844280, 141075993/10000000, 144275997/10000000, ⟨113100732927013, 113100732927013, 161796499/5000000, 323593001/10000000, 161796499/5000000, 168434499/5000000⟩⟩,
⟨1844280, 2539810, 72137997/5000000, 36869/2500, ⟨96378071783653, 96378071783653, 321992997/10000000, 321993/10000, 321992997/10000000, 335268997/10000000⟩⟩,
⟨2539810, 3228731, 147475997/10000000, 149875999/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3228731, 4104522, 37468999/2500000, 38069/2500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4104522, 5217870, 152275997/10000000, 38669/2500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5217870, 6633213, 154675997/10000000, 39269/2500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6633213, 8432467, 157075997/10000000, 159476001/10000000, ⟨52893404629502, 52893404629502, 78998249/2500000, 315992999/10000000, 78998249/2500000, 82317249/2500000⟩⟩,
⟨8432467, 10719767, 79737999/5000000, 161876001/10000000, ⟨46912240458790, 46912240458790, 78698249/2500000, 314792999/10000000, 78698249/2500000, 82017249/2500000⟩⟩,
⟨10719767, 13627494, 80937999/5000000, 164276001/10000000, ⟨41607425849044, 41607425849044, 78398249/2500000, 313592999/10000000, 78398249/2500000, 81717249/2500000⟩⟩,
⟨13627494, 17323941, 82137999/5000000, 166676001/10000000, ⟨36902475419114, 36902475419114, 78098249/2500000, 312392999/10000000, 78098249/2500000, 81417249/2500000⟩⟩,
⟨17323941, 22023045, 83337999/5000000, 169076001/10000000, ⟨32729559820101, 32729559820101, 77798249/2500000, 311192999/10000000, 77798249/2500000, 81117249/2500000⟩⟩,
⟨22023045, 27996778, 84537999/5000000, 171476001/10000000, ⟨29028515097140, 29028515097140, 77498249/2500000, 309992999/10000000, 77498249/2500000, 80817249/2500000⟩⟩,
⟨27996778, 35590880, 85737999/5000000, 173876001/10000000, ⟨25745983375545, 25745983375545, 77198249/2500000, 308792999/10000000, 77198249/2500000, 80517249/2500000⟩⟩,
⟨35590880, 45244876, 86937999/5000000, 176276001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨45244876, 67497424, 88137999/5000000, 180276001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨67497424, 128007575, 90137999/5000000, 186676001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨128007575, 362161209, 93337999/5000000, 197076001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨362161209, 2470286567, 98537999/5000000, 216276001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2470286567, 83457219817, 108137999/5000000, 251476001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨83457219817, 162452415967255, 125737999/5000000, 20450879/625000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨395730999/10000000,[]⟩,⟨196690001/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2611 bins1 (restrictWindow PackedActualS8Row222.row (445/2) (223)) (223) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨167723026510575872, 174847887923015, 198305451/5000000, 79322181/2000000, 327949373/10000000, 400335893/10000000⟩, ⟨364195001, 2657, 98565999/5000000, 197132001/10000000, 9856191/1250000, 26382417/2000000⟩, 0, 1/20, 204735024503458852235327308299433453234091328400097529876899017997/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2657, 4653, 9856191/1250000, 21113169/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4653, 8145, 84452673/10000000, 90051597/10000000, ⟨1858434016774218, 174847887923016, 70317021/2000000, 87896277/2500000, 327949373/10000000, 362996981/10000000⟩⟩,
⟨8145, 13164, 45025797/5000000, 94852413/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨13164, 21274, 9485241/1000000, 99652411/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨21274, 34381, 12456551/1250000, 20890519/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨34381, 55563, 6528287/625000, 109252729/10000000, ⟨711540864799472, 174847887923016, 170992269/5000000, 341984541/10000000, 327949373/10000000, 70868511/2000000⟩⟩,
⟨55563, 82890, 54626363/5000000, 113252699/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨82890, 123658, 14156587/1250000, 117252751/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨123658, 184476, 29313187/2500000, 30313187/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨184476, 275207, 24250549/2000000, 12525279/1000000, ⟨319714955817577, 174847887923016, 83496127/2500000, 333984511/10000000, 327949373/10000000, 346934249/10000000⟩⟩,
⟨275207, 378995, 125252787/10000000, 8028299/625000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨378995, 521925, 128452781/10000000, 131652793/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨521925, 718757, 13165279/1000000, 33713197/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨718757, 989821, 26970557/2000000, 27610559/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨989821, 1363110, 17256599/1250000, 35313199/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1363110, 1877177, 141252793/10000000, 72226399/5000000, ⟨122416533781791, 122416533781791, 40548063/1250000, 324384507/10000000, 40548063/1250000, 42207563/1250000⟩⟩,
⟨1877177, 2585113, 28890559/2000000, 147652799/10000000, ⟨104316480157702, 104316480157702, 322784503/10000000, 161392253/5000000, 322784503/10000000, 336060503/10000000⟩⟩,
⟨2585113, 3286323, 36913199/2500000, 93783/6250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3286323, 4177735, 150052797/10000000, 152452799/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4177735, 5310943, 38113199/2500000, 154852801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5310943, 6751531, 77426399/5000000, 98283/6250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6751531, 8582879, 157252797/10000000, 159652801/10000000, ⟨57250092872358, 57250092872358, 158392251/5000000, 63356901/2000000, 158392251/5000000, 165030251/5000000⟩⟩,
⟨8582879, 10910978, 79826399/5000000, 162052801/10000000, ⟨50776276525621, 50776276525621, 157792251/5000000, 63116901/2000000, 157792251/5000000, 164430251/5000000⟩⟩,
⟨10910978, 13870571, 81026399/5000000, 164452801/10000000, ⟨45034518181621, 45034518181621, 157192251/5000000, 62876901/2000000, 157192251/5000000, 163830251/5000000⟩⟩,
⟨13870571, 17632952, 82226399/5000000, 166852801/10000000, ⟨39942034077939, 39942034077939, 156592251/5000000, 62636901/2000000, 156592251/5000000, 163230251/5000000⟩⟩,
⟨17632952, 22415875, 83426399/5000000, 169252801/10000000, ⟨35425406503473, 35425406503473, 155992251/5000000, 62396901/2000000, 155992251/5000000, 162630251/5000000⟩⟩,
⟨22415875, 28496162, 84626399/5000000, 171652801/10000000, ⟨31419517033108, 31419517033108, 155392251/5000000, 62156901/2000000, 155392251/5000000, 162030251/5000000⟩⟩,
⟨28496162, 36225722, 85826399/5000000, 174052801/10000000, ⟨27866611664567, 27866611664567, 154792251/5000000, 61916901/2000000, 154792251/5000000, 161430251/5000000⟩⟩,
⟨36225722, 46051919, 87026399/5000000, 176452801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨46051919, 68701390, 88226399/5000000, 180452801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨68701390, 130290873, 90226399/5000000, 186852801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨130290873, 368621157, 93426399/5000000, 197252801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨368621157, 2514349603, 98626399/5000000, 216452801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2514349603, 92020756253, 108226399/5000000, 252452801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨92020756253, 174847887923015, 126226399/5000000, 5124209/156250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨79322181/2000000,[]⟩,⟨197132001/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2657 bins2 (restrictWindow PackedActualS8Row222.row (223) (447/2)) (447/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨183149835702411616, 188189161294476, 49686351/1250000, 397490811/10000000, 164342343/5000000, 401202853/10000000⟩, ⟨380653473, 2705, 98786999/5000000, 197574001/10000000, 7902857/1000000, 132222843/10000000⟩, 0, 1/20, 343395385338228040104970277244260935082340350907640996525440727991/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2705, 4736, 7902857/1000000, 84629483/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4736, 8291, 2115737/250000, 4511463/500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨8291, 13399, 90229257/10000000, 19005871/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨13399, 21654, 11878669/1250000, 6239341/625000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨21654, 34994, 99829453/10000000, 2615733/250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨34994, 56554, 104629317/10000000, 54714757/5000000, ⟨770149201830003, 188189161294477, 85694013/2500000, 68555211/2000000, 164342343/5000000, 355131307/10000000⟩⟩,
⟨56554, 89997, 109429511/10000000, 57037659/5000000, ⟨610509627586545, 188189161294477, 6809063/200000, 340453153/10000000, 164342343/5000000, 88249699/2500000⟩⟩,
⟨89997, 136347, 22815063/2000000, 23645917/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨136347, 203406, 59114791/5000000, 61114797/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨203406, 303446, 122229591/10000000, 126229591/10000000, ⟨332480228916854, 188189161294477, 167188007/5000000, 334376017/10000000, 164342343/5000000, 21709237/625000⟩⟩,
⟨303446, 452688, 31557397/2500000, 65114793/5000000, ⟨272211859521692, 188189161294477, 20773501/625000, 332376019/10000000, 164342343/5000000, 86366259/2500000⟩⟩,
⟨452688, 623410, 130229583/10000000, 66714799/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨623410, 858515, 26685919/2000000, 34157399/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨858515, 1182285, 136629593/10000000, 139829597/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1182285, 1628158, 69914797/5000000, 178787/12500, ⟨143535147414126, 143535147414126, 325976009/10000000, 81494003/2500000, 325976009/10000000, 339252009/10000000⟩⟩,
⟨1628158, 2242181, 143029597/10000000, 73114799/5000000, ⟨122312600364996, 122312600364996, 32437601/1000000, 324376013/10000000, 32437601/1000000, 33765201/1000000⟩⟩,
⟨2242181, 3087770, 29245919/2000000, 149429599/10000000, ⟨104227917781156, 104227917781156, 32277601/1000000, 322776013/10000000, 32277601/1000000, 33605201/1000000⟩⟩,
⟨3087770, 3925326, 37357399/2500000, 151829601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3925326, 4990067, 75914799/5000000, 192787/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4990067, 6343619, 154229597/10000000, 156629601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6343619, 8064320, 78314799/5000000, 159029601/10000000, ⟨64494496566944, 64494496566944, 317976009/10000000, 79494003/2500000, 317976009/10000000, 331252009/10000000⟩⟩,
⟨8064320, 10251760, 79514799/5000000, 161429601/10000000, ⟨57201486915712, 57201486915712, 316776009/10000000, 79194003/2500000, 316776009/10000000, 330052009/10000000⟩⟩,
⟨10251760, 13032541, 80714799/5000000, 163829601/10000000, ⟨50733168124606, 50733168124606, 315576009/10000000, 78894003/2500000, 315576009/10000000, 328852009/10000000⟩⟩,
⟨13032541, 16567607, 81914799/5000000, 166229601/10000000, ⟨44996283184767, 44996283184767, 314376009/10000000, 78594003/2500000, 314376009/10000000, 327652009/10000000⟩⟩,
⟨16567607, 21061557, 83114799/5000000, 168629601/10000000, ⟨39908122490164, 39908122490164, 39147001/1250000, 313176011/10000000, 39147001/1250000, 40806501/1250000⟩⟩,
⟨21061557, 26774486, 84314799/5000000, 171029601/10000000, ⟨35395329718834, 35395329718834, 38997001/1250000, 311976011/10000000, 38997001/1250000, 40656501/1250000⟩⟩,
⟨26774486, 34037043, 85514799/5000000, 173429601/10000000, ⟨31392841097272, 31392841097272, 38847001/1250000, 310776011/10000000, 38847001/1250000, 40506501/1250000⟩⟩,
⟨34037043, 46873357, 86714799/5000000, 176629601/10000000, ⟨26751214539410, 26751214539410, 38647001/1250000, 309176011/10000000, 38647001/1250000, 40306501/1250000⟩⟩,
⟨46873357, 69926832, 88314799/5000000, 180629601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨69926832, 132614900, 90314799/5000000, 187029601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨132614900, 406445334, 93514799/5000000, 198229601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨406445334, 2559198601, 99114799/5000000, 216629601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2559198601, 93662150392, 108314799/5000000, 252629601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨93662150392, 188189161294476, 126314799/5000000, 328684689/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨397490811/10000000,[]⟩,⟨197574001/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2705 bins3 (restrictWindow PackedActualS8Row222.row (447/2) (224)) (224) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1)) (.split (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job8 entry :=
  priceJob pe _ _ _ 224 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 32).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row222.row 222 224) 224 entry=true
    exact (windowNode PackedActualS8Row222.row (222) (223) (224) entry (.split (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1)) (.split (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3)) (by decide +kernel) (windowNode PackedActualS8Row222.row (222) (445/2) (223) entry (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row222.row (223) (447/2) (224) entry (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon222J8K18End23MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon222J8K24End29MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨911/3200, 917/3200, 1950089934877/1000000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨126230262229706112, 187410965894467, 9844221/250000, 393768843/10000000, 20540203/625000, 398300231/10000000⟩, ⟨333382154, 2565, 98123999/5000000, 196248001/10000000, 4906071/625000, 131301/10000⟩, 0, 1/20, 722903874908897123067864319314638122027969262990224195089068916073/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2565, 4865, 4906071/625000, 84898221/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4865, 8517, 42449109/5000000, 22624549/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨8517, 14911, 90498193/10000000, 48049273/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨14911, 26105, 96098543/10000000, 101698823/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨26105, 45703, 5084941/500000, 53649597/5000000, ⟨590460880896579, 187410965894468, 85029811/2500000, 340119247/10000000, 20540203/625000, 352687701/10000000⟩⟩,
⟨45703, 73859, 107299191/10000000, 112099133/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨73859, 119362, 11209913/1000000, 116899163/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨119362, 192898, 2922479/250000, 12169917/1000000, ⟨287408509209069, 187410965894468, 66583851/2000000, 166459629/5000000, 20540203/625000, 345975159/10000000⟩⟩,
⟨192898, 311738, 121699167/10000000, 25299837/2000000, ⟨226083366807214, 187410965894468, 20657453/625000, 330519251/10000000, 20540203/625000, 343704721/10000000⟩⟩,
⟨311738, 465059, 63249591/5000000, 130499197/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨465059, 693786, 65249597/5000000, 13449919/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨693786, 1035008, 134499187/10000000, 138499199/10000000, ⟨124077099069847, 124077099069847, 324519241/10000000, 81129811/2500000, 324519241/10000000, 337795241/10000000⟩⟩,
⟨1035008, 1544050, 34624799/2500000, 28499839/2000000, ⟨101585753099127, 101585753099127, 322519243/10000000, 161259623/5000000, 322519243/10000000, 335795243/10000000⟩⟩,
⟨1544050, 2303453, 17812399/1250000, 45781/3125, ⟨83171360718228, 83171360718228, 8012981/250000, 320519243/10000000, 8012981/250000, 8344881/250000⟩⟩,
⟨2303453, 3172149, 146499197/10000000, 46781/3125, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3172149, 4368455, 149699197/10000000, 152899201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4368455, 6015920, 76449599/5000000, 48781/3125, ⟨51465057014844, 51465057014844, 7892981/250000, 315719243/10000000, 7892981/250000, 8224881/250000⟩⟩,
⟨6015920, 8284691, 156099197/10000000, 159299201/10000000, ⟨43855627254790, 43855627254790, 7852981/250000, 314119243/10000000, 7852981/250000, 8184881/250000⟩⟩,
⟨8284691, 11409079, 79649599/5000000, 162499201/10000000, ⟨37371298730482, 37371298730482, 7812981/250000, 312519243/10000000, 7812981/250000, 8144881/250000⟩⟩,
⟨11409079, 15711759, 81249599/5000000, 165699201/10000000, ⟨31845720561315, 31845720561315, 7772981/250000, 310919243/10000000, 7772981/250000, 8104881/250000⟩⟩,
⟨15711759, 21637100, 82849599/5000000, 168899201/10000000, ⟨27137132696435, 27137132696435, 7732981/250000, 309319243/10000000, 7732981/250000, 8064881/250000⟩⟩,
⟨21637100, 27506145, 84449599/5000000, 171299201/10000000, ⟨24068477578182, 24068477578182, 7702981/250000, 308119243/10000000, 7702981/250000, 8034881/250000⟩⟩,
⟨27506145, 37879476, 85649599/5000000, 174499201/10000000, ⟨20509803669822, 20509803669822, 7662981/250000, 306519243/10000000, 7662981/250000, 7994881/250000⟩⟩,
⟨37879476, 56509538, 87249599/5000000, 178499201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨56509538, 107169258, 89249599/5000000, 184899201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨107169258, 328458153, 92449599/5000000, 196099201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨328458153, 2240399421, 98049599/5000000, 215299201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2240399421, 81994663268, 107649599/5000000, 251299201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨81994663268, 187410965894467, 125649599/5000000, 328643251/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨393768843/10000000,[]⟩,⟨196248001/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2565 bins0 (restrictWindow PackedActualS8Row222.row (222) (445/2)) (445/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨137807060168060912, 201809187386571, 98661577/2500000, 394646311/10000000, 82345859/2500000, 79833223/2000000⟩, ⟨348448151, 2611, 98344999/5000000, 196690001/10000000, 19668721/2500000, 65804729/5000000⟩, 0, 1/20, 75818397064771741083222669835151020157988261024323630566101743797/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2611, 4952, 19668721/2500000, 8507547/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4952, 8669, 85075467/10000000, 90675089/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨8669, 15177, 45337543/5000000, 48137683/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨15177, 26571, 96275363/10000000, 50937879/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨26571, 46518, 20375151/2000000, 26868987/2500000, ⟨638941285013044, 201809187386572, 68181667/2000000, 170454169/5000000, 82345859/2500000, 552304/15625⟩⟩,
⟨46518, 75176, 21495189/2000000, 898207/80000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨75176, 121491, 3508621/312500, 29268989/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨121491, 196339, 117075953/10000000, 60937991/5000000, ⟨311005579684733, 201809187386572, 166854159/5000000, 333708321/10000000, 82345859/2500000, 173380957/5000000⟩⟩,
⟨196339, 317299, 121875979/10000000, 31669/2500, ⟨244645434975900, 201809187386572, 331308309/10000000, 41413539/1250000, 82345859/2500000, 344491521/10000000⟩⟩,
⟨317299, 473354, 126675997/10000000, 13067599/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨473354, 706162, 130675987/10000000, 134676001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨706162, 1053469, 67337999/5000000, 17334499/1250000, ⟨134264311103473, 134264311103473, 325308313/10000000, 81327079/2500000, 325308313/10000000, 338584313/10000000⟩⟩,
⟨1053469, 1571592, 138675989/10000000, 71337999/5000000, ⟨109926288100340, 109926288100340, 32330831/1000000, 323308313/10000000, 32330831/1000000, 33658431/1000000⟩⟩,
⟨1571592, 2344540, 28535199/2000000, 146675999/10000000, ⟨90000028037144, 90000028037144, 321308309/10000000, 40163539/1250000, 321308309/10000000, 334584309/10000000⟩⟩,
⟨2344540, 3228731, 36668999/2500000, 149875999/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3228731, 4446376, 37468999/2500000, 153076001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4446376, 6123228, 76537999/5000000, 156276001/10000000, ⟨55690517380956, 55690517380956, 316508309/10000000, 39563539/1250000, 316508309/10000000, 329784309/10000000⟩⟩,
⟨6123228, 8432467, 78137999/5000000, 159476001/10000000, ⟨47456329295722, 47456329295722, 314908309/10000000, 39363539/1250000, 314908309/10000000, 328184309/10000000⟩⟩,
⟨8432467, 11612585, 79737999/5000000, 162676001/10000000, ⟨40439615259730, 40439615259730, 78327077/2500000, 313308311/10000000, 78327077/2500000, 81646077/2500000⟩⟩,
⟨11612585, 15992013, 81337999/5000000, 165876001/10000000, ⟨34460367207946, 34460367207946, 311708309/10000000, 38963539/1250000, 311708309/10000000, 324984309/10000000⟩⟩,
⟨15992013, 22023045, 82937999/5000000, 169076001/10000000, ⟨29365187955030, 29365187955030, 310108309/10000000, 38763539/1250000, 310108309/10000000, 323384309/10000000⟩⟩,
⟨22023045, 27996778, 84537999/5000000, 171476001/10000000, ⟨26044584973593, 26044584973593, 77227077/2500000, 308908311/10000000, 77227077/2500000, 80546077/2500000⟩⟩,
⟨27996778, 38555140, 85737999/5000000, 174676001/10000000, ⟨22193731406572, 22193731406572, 76827077/2500000, 307308311/10000000, 76827077/2500000, 80146077/2500000⟩⟩,
⟨38555140, 57517511, 87337999/5000000, 178676001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨57517511, 109080859, 89337999/5000000, 185076001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨109080859, 334316932, 92537999/5000000, 196276001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨334316932, 2280361910, 98137999/5000000, 215476001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2280361910, 90408126932, 107737999/5000000, 252276001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨90408126932, 201809187386571, 126137999/5000000, 329383439/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨394646311/10000000,[]⟩,⟨196690001/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2611 bins1 (restrictWindow PackedActualS8Row222.row (445/2) (223)) (223) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨150445586475969536, 217313580980968, 395523777/10000000, 19776189/500000, 330123623/10000000, 200015999/5000000⟩, ⟨364195001, 2657, 98565999/5000000, 197132001/10000000, 9856191/1250000, 26382417/2000000⟩, 0, 1/20, 254459472491094838543089876106258368446978167787816861642444077643/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2657, 5040, 9856191/1250000, 17050323/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5040, 8824, 21312903/2500000, 90852307/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨8824, 15448, 5678269/625000, 1929047/200000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨15448, 27045, 96452347/10000000, 3189143/312500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨27045, 47348, 102052573/10000000, 67283/6250, ⟨691398817096010, 217313580980969, 170848689/5000000, 341697381/10000000, 330123623/10000000, 354261377/10000000⟩⟩,
⟨47348, 76517, 107652797/10000000, 28113171/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨76517, 123658, 112452681/10000000, 117252751/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨123658, 199841, 29313187/2500000, 4882111/400000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨199841, 298128, 30513193/2500000, 7878299/625000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨298128, 444755, 126052781/10000000, 13005279/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨444755, 663497, 130052787/10000000, 67026399/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨663497, 989821, 26810559/2000000, 27610559/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨989821, 1476640, 17256599/1250000, 142052799/10000000, ⟨123806126845297, 123806126845297, 162248689/5000000, 324497381/10000000, 162248689/5000000, 168886689/5000000⟩⟩,
⟨1476640, 2033522, 35513199/2500000, 90783/6250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2033522, 2800420, 145252797/10000000, 148452801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2800420, 3856536, 74226399/5000000, 151652801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3856536, 5310943, 75826399/5000000, 154852801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5310943, 7313847, 77426399/5000000, 158052801/10000000, ⟨55629674159917, 55629674159917, 316497377/10000000, 15824869/500000, 316497377/10000000, 329773377/10000000⟩⟩,
⟨7313847, 9297722, 79026399/5000000, 160452801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9297722, 11819721, 80226399/5000000, 162852801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨11819721, 15025810, 81426399/5000000, 165252801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨15025810, 19101549, 82626399/5000000, 167652801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨19101549, 24282828, 83826399/5000000, 170052801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨24282828, 30869524, 85026399/5000000, 172452801/10000000, ⟨27077869149634, 27077869149634, 309297377/10000000, 15464869/500000, 309297377/10000000, 322573377/10000000⟩⟩,
⟨30869524, 42511279, 86226399/5000000, 175652801/10000000, ⟨23074237898210, 23074237898210, 307697377/10000000, 15384869/500000, 307697377/10000000, 320973377/10000000⟩⟩,
⟨42511279, 63419376, 87826399/5000000, 179652801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨63419376, 120273635, 89826399/5000000, 186052801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨120273635, 368621157, 93026399/5000000, 197252801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨368621157, 2514349603, 98626399/5000000, 216452801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2514349603, 92020756253, 108226399/5000000, 252452801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨92020756253, 217313580980968, 126226399/5000000, 165061813/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨19776189/500000,[]⟩,⟨197132001/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2657 bins2 (restrictWindow PackedActualS8Row222.row (223) (447/2)) (447/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨164243214117589920, 234009130557124, 198200623/5000000, 396401249/10000000, 330863811/10000000, 200448939/5000000⟩, ⟨380653473, 2705, 98786999/5000000, 197574001/10000000, 7902857/1000000, 132222843/10000000⟩, 0, 1/20, 213502347870565575237145532344071124314585028794302267601894228731/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2705, 5130, 7902857/1000000, 85428611/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5130, 8981, 667411/78125, 91028667/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨8981, 15724, 11378583/1250000, 24157359/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨15724, 27528, 96629433/10000000, 102229591/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨27528, 48192, 25557397/2500000, 21565897/2000000, ⟨748169431901043, 234009130557125, 42810813/1250000, 342486507/10000000, 330863811/10000000, 14201931/400000⟩⟩,
⟨48192, 77882, 53914741/5000000, 112629503/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨77882, 125864, 225259/20000, 58714787/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨125864, 203406, 117429571/10000000, 61114797/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨203406, 328719, 122229591/10000000, 127029587/10000000, ⟨286467284788760, 234009130557125, 332886453/10000000, 41610807/1250000, 330863811/10000000, 346065153/10000000⟩⟩,
⟨328719, 490391, 7939349/625000, 26205917/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨490391, 731578, 65514791/5000000, 135029593/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨731578, 1091387, 13502959/1000000, 139029601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1091387, 1628158, 69514799/5000000, 178787/12500, ⟨128717963954078, 128717963954078, 324886447/10000000, 6497729/200000, 324886447/10000000, 338162447/10000000⟩⟩,
⟨1628158, 2242181, 143029597/10000000, 73114799/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2242181, 3087770, 29245919/2000000, 149429599/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3087770, 4252255, 37357399/2500000, 152629601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4252255, 5855898, 76314799/5000000, 155829601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5855898, 8064320, 77914799/5000000, 159029601/10000000, ⟨57836707133400, 57836707133400, 158443223/5000000, 316886449/10000000, 158443223/5000000, 165081223/5000000⟩⟩,
⟨8064320, 11105599, 79514799/5000000, 162229601/10000000, ⟨49285190696941, 49285190696941, 157643223/5000000, 315286449/10000000, 157643223/5000000, 164281223/5000000⟩⟩,
⟨11105599, 15293829, 81114799/5000000, 165429601/10000000, ⟨41998068759370, 41998068759370, 156843223/5000000, 313686449/10000000, 156843223/5000000, 163481223/5000000⟩⟩,
⟨15293829, 19442267, 82714799/5000000, 167829601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨19442267, 24715966, 83914799/5000000, 170229601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨24715966, 31420151, 85114799/5000000, 172629601/10000000, ⟨29301057948325, 29301057948325, 155043223/5000000, 310086449/10000000, 155043223/5000000, 161681223/5000000⟩⟩,
⟨31420151, 43269562, 86314799/5000000, 175829601/10000000, ⟨24968714627860, 24968714627860, 154243223/5000000, 308486449/10000000, 154243223/5000000, 160881223/5000000⟩⟩,
⟨43269562, 64550601, 87914799/5000000, 179829601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨64550601, 122418982, 89914799/5000000, 186229601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨122418982, 375196332, 93114799/5000000, 197429601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨375196332, 2559198601, 98714799/5000000, 216629601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2559198601, 101462996250, 108314799/5000000, 253429601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨101462996250, 234009130557124, 126714799/5000000, 165431907/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨396401249/10000000,[]⟩,⟨197574001/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2705 bins3 (restrictWindow PackedActualS8Row222.row (447/2) (224)) (224) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1)) (.split (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job8 entry :=
  priceJob pe _ _ _ 224 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 32).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row222.row 222 224) 224 entry=true
    exact (windowNode PackedActualS8Row222.row (222) (223) (224) entry (.split (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1)) (.split (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3)) (by decide +kernel) (windowNode PackedActualS8Row222.row (222) (445/2) (223) entry (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row222.row (223) (447/2) (224) entry (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon222J8K24End29MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon222J8K30End35MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨917/3200, 923/3200, 1948549657707/1000000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨113282275502373392, 232700887464366, 39268659/1000000, 392686593/10000000, 82701937/2500000, 397963641/10000000⟩, ⟨333382154, 2565, 98123999/5000000, 196248001/10000000, 4906071/625000, 131301/10000⟩, 0, 1/20, 89760154876665230340865522299994604541173115242556253750907115119/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2565, 4865, 4906071/625000, 84898221/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4865, 9227, 42449109/5000000, 45649447/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9227, 17499, 91298891/10000000, 6106187/625000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨17499, 33187, 97698989/10000000, 104099137/10000000, ⟨621839014533633, 232700887464367, 170318511/5000000, 13625481/400000, 82701937/2500000, 22083357/625000⟩⟩,
⟨33187, 58099, 52049567/5000000, 109699039/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨58099, 101713, 27424759/2500000, 57649553/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨101713, 178067, 115299103/10000000, 120899153/10000000, ⟨268454224845391, 232700887464367, 166118507/5000000, 332237017/10000000, 82701937/2500000, 345445227/10000000⟩⟩,
⟨178067, 287770, 2417983/200000, 12569917/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨287770, 465059, 125699167/10000000, 130499197/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨465059, 751570, 65249597/5000000, 67649599/5000000, ⟨130670407652017, 130670407652017, 325036991/10000000, 162518497/5000000, 325036991/10000000, 338312991/10000000⟩⟩,
⟨751570, 1214593, 27059839/2000000, 140099197/10000000, ⟨102788984903239, 102788984903239, 5041203/156250, 64527399/2000000, 5041203/156250, 10497281/312500⟩⟩,
⟨1214593, 1811960, 70049597/5000000, 72049599/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1811960, 2703127, 28819839/2000000, 46281/3125, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2703127, 4032592, 148099197/10000000, 152099201/10000000, ⟨56411782398718, 56411782398718, 31663699/1000000, 316636993/10000000, 31663699/1000000, 32991299/1000000⟩⟩,
⟨4032592, 6015920, 76049599/5000000, 48781/3125, ⟨46186062395179, 46186062395179, 31463699/1000000, 314636993/10000000, 31463699/1000000, 32791299/1000000⟩⟩,
⟨6015920, 8284691, 156099197/10000000, 159299201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨8284691, 11409079, 79649599/5000000, 162499201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨11409079, 15711759, 81249599/5000000, 165699201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨15711759, 21637100, 82849599/5000000, 168899201/10000000, ⟨24353559029037, 24353559029037, 30823699/1000000, 308236993/10000000, 30823699/1000000, 32151299/1000000⟩⟩,
⟨21637100, 29797051, 84449599/5000000, 172099201/10000000, ⟨20752734117951, 20752734117951, 30663699/1000000, 306636993/10000000, 30663699/1000000, 31991299/1000000⟩⟩,
⟨29797051, 48154252, 86049599/5000000, 176899201/10000000, ⟨16324678745723, 16324678745723, 30423699/1000000, 304236993/10000000, 30423699/1000000, 31751299/1000000⟩⟩,
⟨48154252, 98929694, 88449599/5000000, 184099201/10000000, ⟨11389341922834, 11389341922834, 30063699/1000000, 300636993/10000000, 30063699/1000000, 31391299/1000000⟩⟩,
⟨98929694, 303205090, 92049599/5000000, 195299201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨303205090, 2240399421, 97649599/5000000, 215299201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2240399421, 88823758337, 107649599/5000000, 252099201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨88823758337, 232700887464366, 126049599/5000000, 330807751/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨392686593/10000000,[]⟩,⟨196248001/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2565 bins0 (restrictWindow PackedActualS8Row222.row (222) (445/2)) (445/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨123641449674486976, 250700784418237, 393561621/10000000, 49195203/1250000, 331552811/10000000, 24926773/625000⟩, ⟨58635800, 8567, 89434279/5000000, 178868561/10000000, 90556727/10000000, 148126973/10000000⟩, 0, 1/20, 753493212618186729009732379171099436917367422614434147958091033717/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2611, 3596, 19668721/2500000, 3275031/400000, ⟨2061836611053347, 250700784418238, 176311867/5000000, 352623737/10000000, 331552811/10000000, 91082517/2500000⟩⟩,
⟨3596, 4571, 20468943/2500000, 42137437/5000000, ⟨1828767427413084, 250700784418238, 43928023/1250000, 351424187/10000000, 331552811/10000000, 363252883/10000000⟩⟩,
⟨4571, 6295, 84274871/10000000, 87475111/10000000, ⟨1558354362944817, 250700784418238, 174912033/5000000, 349824069/10000000, 331552811/10000000, 90452471/2500000⟩⟩,
⟨6295, 8567, 21868777/2500000, 9055673/1000000, ⟨1335825424345873, 250700784418238, 43535407/1250000, 348283259/10000000, 331552811/10000000, 180206873/5000000⟩⟩,
⟨8567, 16442, 90556727/10000000, 19415189/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨16442, 31182, 48537971/5000000, 25868991/2500000, ⟨700183874931096, 250700784418238, 341823639/10000000, 170911821/5000000, 331552811/10000000, 1107779/31250⟩⟩,
⟨31182, 54589, 103475961/10000000, 54537939/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨54589, 95568, 872607/80000, 22935187/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨95568, 167309, 28668983/2500000, 60137989/5000000, ⟨302276536022776, 250700784418238, 20838977/625000, 66684727/2000000, 331552811/10000000, 86652543/2500000⟩⟩,
⟨167309, 270384, 4811039/400000, 62537993/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨270384, 436961, 125075983/10000000, 64937997/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨436961, 706162, 129875991/10000000, 134676001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨706162, 1141210, 67337999/5000000, 69737999/5000000, ⟨115739420664937, 115739420664937, 323823623/10000000, 161911813/5000000, 323823623/10000000, 337099623/10000000⟩⟩,
⟨1141210, 1702485, 27895199/2000000, 143475997/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1702485, 2539810, 71737997/5000000, 36869/2500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2539810, 3788951, 147475997/10000000, 151475999/10000000, ⟨63519137742769, 63519137742769, 158911811/5000000, 2542589/80000, 158911811/5000000, 165549811/5000000⟩⟩,
⟨3788951, 5652452, 37868999/2500000, 155476001/10000000, ⟨52005065406489, 52005065406489, 315823621/10000000, 39477953/1250000, 315823621/10000000, 329099621/10000000⟩⟩,
⟨5652452, 8432467, 77737999/5000000, 159476001/10000000, ⟨42578147615929, 42578147615929, 313823621/10000000, 39227953/1250000, 313823621/10000000, 327099621/10000000⟩⟩,
⟨8432467, 11612585, 79737999/5000000, 162676001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨11612585, 15992013, 81337999/5000000, 165876001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨15992013, 22023045, 82937999/5000000, 169076001/10000000, ⟨26346650195540, 26346650195540, 309023621/10000000, 38627953/1250000, 309023621/10000000, 322299621/10000000⟩⟩,
⟨22023045, 30328547, 84537999/5000000, 172276001/10000000, ⟨22451134222305, 22451134222305, 307423621/10000000, 38427953/1250000, 307423621/10000000, 320699621/10000000⟩⟩,
⟨30328547, 49013189, 86137999/5000000, 177076001/10000000, ⟨17660687594955, 17660687594955, 305023621/10000000, 38127953/1250000, 305023621/10000000, 318299621/10000000⟩⟩,
⟨49013189, 100694324, 88537999/5000000, 184276001/10000000, ⟨12321443590709, 12321443590709, 301423621/10000000, 37677953/1250000, 301423621/10000000, 314699621/10000000⟩⟩,
⟨100694324, 308613425, 92137999/5000000, 195476001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨308613425, 2280361910, 97737999/5000000, 215476001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2280361910, 90408126932, 107737999/5000000, 252276001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨90408126932, 250700784418237, 126137999/5000000, 165776407/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨49195203/1250000,[]⟩,⟨178868561/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2611 bins1 (restrictWindow PackedActualS8Row222.row (445/2) (223)) (223) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨134947925523340320, 270093010786407, 98609163/2500000, 78887331/2000000, 332297873/10000000, 399693093/10000000⟩, ⟨10312960, 28608, 80744559/5000000, 161489121/10000000, 20522883/2000000, 38379987/2500000⟩, 0, 1/20, 632521214164334263476533312645026683483560061150460485758922703557/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2657, 3378, 9856191/1250000, 10156299/1250000, ⟨2321861926837354, 270093010786408, 353811457/10000000, 17690573/500000, 332297873/10000000, 365475183/10000000⟩⟩,
⟨3378, 4295, 81250389/10000000, 8365207/1000000, ⟨2059134090365856, 270093010786408, 176305309/5000000, 352610621/10000000, 332297873/10000000, 182199009/5000000⟩⟩,
⟨4295, 5460, 83652067/10000000, 43026021/5000000, ⟨1826290632151918, 270093010786408, 43926329/1250000, 70282127/2000000, 332297873/10000000, 45414713/1250000⟩⟩,
⟨5460, 6941, 86052039/10000000, 88452013/10000000, ⟨1619776860765097, 270093010786408, 175105323/5000000, 350210649/10000000, 332297873/10000000, 72446693/2000000⟩⟩,
⟨6941, 8824, 8845201/1000000, 90852307/10000000, ⟨1436592064291406, 270093010786408, 349010499/10000000, 174505251/5000000, 332297873/10000000, 180572571/5000000⟩⟩,
⟨8824, 11218, 5678269/625000, 93252751/10000000, ⟨1274114607792146, 270093010786408, 173905139/5000000, 347810281/10000000, 332297873/10000000, 360052799/10000000⟩⟩,
⟨11218, 14260, 23313187/2500000, 47826069/5000000, ⟨1130072873168374, 270093010786408, 43326323/1250000, 346610587/10000000, 332297873/10000000, 358956973/10000000⟩⟩,
⟨14260, 18129, 19130427/2000000, 98052683/10000000, ⟨1002257438830591, 270093010786408, 345410311/10000000, 172705157/5000000, 332297873/10000000, 559151/15625⟩⟩,
⟨18129, 23046, 2451317/250000, 25113119/2500000, ⟨888931782393077, 270093010786408, 68842083/2000000, 172105209/5000000, 332297873/10000000, 356752663/10000000⟩⟩,
⟨23046, 28608, 100452473/10000000, 51307209/5000000, ⟨797852231827046, 270093010786408, 85782361/2500000, 343129447/10000000, 332297873/10000000, 88938669/2500000⟩⟩,
⟨28608, 51291, 20522883/2000000, 108452707/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨51291, 89997, 3389147/312500, 57037659/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨89997, 157200, 22815063/2000000, 119652743/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨157200, 254048, 5982637/500000, 124452787/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨254048, 410561, 7778299/625000, 129252799/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨410561, 663497, 32313199/2500000, 67026399/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨663497, 1072260, 26810559/2000000, 138852793/10000000, ⟨130321527044945, 130321527044945, 20313141/625000, 325010259/10000000, 20313141/625000, 21142891/625000⟩⟩,
⟨1072260, 1599625, 13885279/1000000, 142852799/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1599625, 2386360, 35713199/2500000, 146852799/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2386360, 3560031, 36713199/2500000, 94283/6250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3560031, 5310943, 150852797/10000000, 154852801/10000000, ⟨58557212202502, 58557212202502, 79252563/2500000, 63402051/2000000, 79252563/2500000, 82571563/2500000⟩⟩,
⟨5310943, 7313847, 77426399/5000000, 158052801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7313847, 10072102, 79026399/5000000, 161252801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨10072102, 13870571, 80626399/5000000, 164452801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨13870571, 19101549, 82226399/5000000, 167652801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨19101549, 26305273, 83826399/5000000, 170852801/10000000, ⟨26311451442086, 26311451442086, 77252563/2500000, 61802051/2000000, 77252563/2500000, 80571563/2500000⟩⟩,
⟨26305273, 36225722, 85426399/5000000, 174052801/10000000, ⟨22421139862157, 22421139862157, 76852563/2500000, 61482051/2000000, 76852563/2500000, 80171563/2500000⟩⟩,
⟨36225722, 54042428, 87026399/5000000, 178052801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨54042428, 102490431, 89026399/5000000, 184452801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨102490431, 314118229, 92226399/5000000, 195652801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨314118229, 2321037219, 97826399/5000000, 215652801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2321037219, 99684895207, 107826399/5000000, 253252801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨99684895207, 270093010786407, 126626399/5000000, 83074469/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨78887331/2000000,[]⟩,⟨161489121/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2657 bins2 (restrictWindow PackedActualS8Row222.row (223) (447/2)) (447/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨147288329690384128, 290985266140872, 395311683/10000000, 197655843/5000000, 41630367/1250000, 50069727/1250000⟩, ⟨1813860, 95535, 36027419/2500000, 144109679/10000000, 57336239/5000000, 18805507/1250000⟩, 0, 1/20, 4247768443489983752183461275497043164480403397675064331394358741/80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2705, 3439, 7902857/1000000, 40714681/5000000, ⟨2511610264138055, 290985266140873, 354597003/10000000, 177298503/5000000, 41630367/1250000, 183130011/5000000⟩⟩,
⟨3439, 4371, 81429359/10000000, 5239217/625000, ⟨2227808896286945, 290985266140873, 88349487/2500000, 353397951/10000000, 41630367/1250000, 182592163/5000000⟩⟩,
⟨4371, 5557, 83827469/10000000, 43114069/5000000, ⟨1975823464523522, 290985266140873, 70439523/2000000, 176098809/5000000, 41630367/1250000, 364103579/10000000⟩⟩,
⟨5557, 7065, 17245627/2000000, 22157271/2500000, ⟨1752315304422004, 290985266140873, 175498571/5000000, 70199429/2000000, 41630367/1250000, 363018787/10000000⟩⟩,
⟨7065, 8981, 88629081/10000000, 91028667/10000000, ⟨1554196723019518, 290985266140873, 349797351/10000000, 174898677/5000000, 41630367/1250000, 361930681/10000000⟩⟩,
⟨8981, 11418, 11378583/1250000, 18685893/2000000, ⟨1378393821563117, 290985266140873, 43574619/1250000, 69719391/2000000, 41630367/1250000, 360838081/10000000⟩⟩,
⟨11418, 14515, 46714731/5000000, 4791469/500000, ⟨1222530821523454, 290985266140873, 173698497/5000000, 347396997/10000000, 41630367/1250000, 14389677/400000⟩⟩,
⟨14515, 18452, 95829377/10000000, 49114641/5000000, ⟨1084292900377844, 290985266140873, 346197043/10000000, 173098523/5000000, 41630367/1250000, 22415113/625000⟩⟩,
⟨18452, 23457, 98229279/10000000, 25157311/2500000, ⟨961683363720556, 290985266140873, 172498531/5000000, 68999413/2000000, 41630367/1250000, 178768841/5000000⟩⟩,
⟨23457, 29820, 100629241/10000000, 103029347/10000000, ⟨852932214348193, 290985266140873, 34379701/1000000, 343797013/10000000, 41630367/1250000, 71285899/2000000⟩⟩,
⟨29820, 37909, 3219667/312500, 329467/31250, ⟨756479516498986, 290985266140873, 85649241/2500000, 342596967/10000000, 41630367/1250000, 71063461/2000000⟩⟩,
⟨37909, 48192, 105429437/10000000, 21565897/2000000, ⟨670935639820186, 290985266140873, 170698471/5000000, 68279389/2000000, 41630367/1250000, 88550279/2500000⟩⟩,
⟨48192, 61264, 53914741/5000000, 55114739/5000000, ⟨595066720338800, 290985266140873, 68039389/2000000, 85049237/2500000, 41630367/1250000, 70616183/2000000⟩⟩,
⟨61264, 77882, 4409179/400000, 112629503/10000000, ⟨527776184737297, 290985266140873, 338996933/10000000, 42374617/1250000, 41630367/1250000, 351956651/10000000⟩⟩,
⟨77882, 95535, 225259/20000, 114672481/10000000, ⟨476526528593998, 290985266140873, 84493861/2500000, 337975447/10000000, 41630367/1250000, 350996441/10000000⟩⟩,
⟨95535, 160004, 57336239/5000000, 59914771/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨160004, 258579, 119829539/10000000, 124629567/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨258579, 417884, 31157391/2500000, 129429593/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨417884, 675332, 12942959/1000000, 134229599/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨675332, 1091387, 33557399/2500000, 139029601/10000000, ⟨140986960864307, 140986960864307, 81449221/2500000, 325796887/10000000, 81449221/2500000, 84768221/2500000⟩⟩,
⟨1091387, 1628158, 69514799/5000000, 178787/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1628158, 2428926, 143029597/10000000, 147029599/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2428926, 3623532, 36757399/2500000, 151029599/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3623532, 5405675, 37757399/2500000, 193787/12500, ⟨63349526242684, 63349526242684, 79449221/2500000, 317796887/10000000, 79449221/2500000, 82768221/2500000⟩⟩,
⟨5405675, 7444305, 155029597/10000000, 197787/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7444305, 10251760, 158229597/10000000, 161429601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨10251760, 14117983, 80714799/5000000, 164629601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨14117983, 19442267, 82314799/5000000, 167829601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨19442267, 26774486, 83914799/5000000, 171029601/10000000, ⟨28464775702001, 28464775702001, 309796883/10000000, 154898443/5000000, 309796883/10000000, 323072883/10000000⟩⟩,
⟨26774486, 36871888, 85514799/5000000, 174229601/10000000, ⟨24256081834046, 24256081834046, 308196883/10000000, 154098443/5000000, 308196883/10000000, 321472883/10000000⟩⟩,
⟨36871888, 55006394, 87114799/5000000, 178229601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨55006394, 104318575, 89114799/5000000, 184629601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨104318575, 319721224, 92314799/5000000, 195829601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨319721224, 2362438062, 97914799/5000000, 215829601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2362438062, 101462996250, 107914799/5000000, 253429601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨101462996250, 290985266140872, 126714799/5000000, 333042939/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨197655843/5000000,[]⟩,⟨144109679/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2705 bins3 (restrictWindow PackedActualS8Row222.row (447/2) (224)) (224) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1)) (.split (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job8 entry :=
  priceJob pe _ _ _ 224 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 32).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row222.row 222 224) 224 entry=true
    exact (windowNode PackedActualS8Row222.row (222) (223) (224) entry (.split (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1)) (.split (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3)) (by decide +kernel) (windowNode PackedActualS8Row222.row (222) (445/2) (223) entry (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row222.row (223) (447/2) (224) entry (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon222J8K30End35MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon222J8K48End53MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨187/640, 941/3200, 48428941093/25000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨81876148157818272, 445458408796561, 2433999/62500, 389439843/10000000, 2635166/78125, 99187087/2500000⟩, ⟨31636560, 31636560, 86349119/5000000, 172698241/10000000, 86349119/5000000, 92987119/5000000⟩, 0, 1/20, 859137586460962961562121220088697177433068943306362929885486585717/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2565, 3010, 4906071/625000, 16019391/2000000, ⟨1492361908352486, 445458408796562, 349391363/10000000, 174695683/5000000, 2635166/78125, 361930627/10000000⟩⟩,
⟨3010, 3827, 10012119/1250000, 41249183/5000000, ⟨1323512880047954, 445458408796562, 348190657/10000000, 17409533/500000, 2635166/78125, 360821151/10000000⟩⟩,
⟨3827, 4865, 82498363/10000000, 84898221/10000000, ⟨1173859126624307, 445458408796562, 34699073/1000000, 346990733/10000000, 2635166/78125, 179854217/5000000⟩⟩,
⟨4865, 6002, 42449109/5000000, 43499241/5000000, ⟨1056840402164876, 445458408796562, 345940599/10000000, 172970301/5000000, 2635166/78125, 358731367/10000000⟩⟩,
⟨6002, 7258, 86998479/10000000, 88898597/10000000, ⟨961056502006783, 445458408796562, 172495271/5000000, 68998109/2000000, 2635166/78125, 357844783/10000000⟩⟩,
⟨7258, 9227, 44449297/5000000, 45649447/5000000, ⟨852368011841249, 445458408796562, 343790393/10000000, 85947599/2500000, 2635166/78125, 178360617/5000000⟩⟩,
⟨9227, 11730, 91298891/10000000, 93699051/10000000, ⟨755976677107650, 445458408796562, 68518063/2000000, 171295159/5000000, 2635166/78125, 355593743/10000000⟩⟩,
⟨11730, 14911, 11712381/1250000, 48049273/5000000, ⟨670508083679548, 445458408796562, 341390567/10000000, 34139057/1000000, 2635166/78125, 177231271/5000000⟩⟩,
⟨14911, 18956, 96098543/10000000, 98498759/10000000, ⟨594680986486813, 445458408796562, 340190461/10000000, 2657738/78125, 2635166/78125, 353326967/10000000⟩⟩,
⟨18956, 24098, 24624689/2500000, 100898843/10000000, ⟨527432519421133, 445458408796562, 338990419/10000000, 169495211/5000000, 2635166/78125, 88046851/2500000⟩⟩,
⟨24098, 30635, 2522471/250000, 51649493/5000000, ⟨467787336549752, 445458408796562, 337790347/10000000, 6755807/200000, 2635166/78125, 56167/1600⟩⟩,
⟨30635, 38945, 103298983/10000000, 52849529/5000000, ⟨414888645223983, 414888645223983, 336590311/10000000, 168295157/5000000, 336590311/10000000, 349866311/10000000⟩⟩,
⟨38945, 49509, 21139811/2000000, 108099099/10000000, ⟨367972468324597, 367972468324597, 335390291/10000000, 167695147/5000000, 335390291/10000000, 348666291/10000000⟩⟩,
⟨49509, 59868, 13512387/1250000, 859367/78125, ⟨334626266717193, 334626266717193, 334440353/10000000, 83610089/2500000, 334440353/10000000, 347716353/10000000⟩⟩,
⟨59868, 73859, 109998973/10000000, 112099133/10000000, ⟨301269864098536, 301269864098536, 166695137/5000000, 333390277/10000000, 166695137/5000000, 173333137/5000000⟩⟩,
⟨73859, 89997, 11209913/1000000, 57037659/5000000, ⟨272925042647979, 272925042647979, 166201091/5000000, 66480437/2000000, 166201091/5000000, 172839091/5000000⟩⟩,
⟨89997, 110185, 22815063/2000000, 58049581/5000000, ⟨246658544922649, 246658544922649, 331390259/10000000, 165695131/5000000, 331390259/10000000, 344666259/10000000⟩⟩,
⟨110185, 140073, 116099159/10000000, 118499191/10000000, ⟨218766182360685, 218766182360685, 66038049/2000000, 41273781/1250000, 66038049/2000000, 68693249/2000000⟩⟩,
⟨140073, 178067, 29624797/2500000, 120899153/10000000, ⟨194028569690701, 194028569690701, 41123783/1250000, 328990267/10000000, 41123783/1250000, 42783283/1250000⟩⟩,
⟨178067, 226368, 2417983/200000, 61649587/5000000, ⟨172087722245826, 172087722245826, 327790253/10000000, 20486891/625000, 327790253/10000000, 341066253/10000000⟩⟩,
⟨226368, 287770, 123299171/10000000, 12569917/1000000, ⟨152628151622216, 152628151622216, 65318051/2000000, 163295129/5000000, 65318051/2000000, 67973251/2000000⟩⟩,
⟨287770, 365828, 125699167/10000000, 128099187/10000000, ⟨135368909958894, 135368909958894, 325390247/10000000, 1301561/40000, 325390247/10000000, 338666247/10000000⟩⟩,
⟨365828, 465059, 8006199/625000, 130499197/10000000, ⟨120061392607602, 120061392607602, 162095121/5000000, 64838049/2000000, 162095121/5000000, 168733121/5000000⟩⟩,
⟨465059, 591206, 65249597/5000000, 132899199/10000000, ⟨106484890030232, 106484890030232, 322990241/10000000, 80747561/2500000, 322990241/10000000, 336266241/10000000⟩⟩,
⟨591206, 693786, 33224799/2500000, 13449919/1000000, ⟨98297989952014, 98297989952014, 64438049/2000000, 40273781/1250000, 64438049/2000000, 67093249/2000000⟩⟩,
⟨693786, 814166, 134499187/10000000, 136099197/10000000, ⟨90740448638375, 90740448638375, 160695121/5000000, 64278049/2000000, 160695121/5000000, 167333121/5000000⟩⟩,
⟨814166, 955433, 68049597/5000000, 137699201/10000000, ⟨83763976152623, 83763976152623, 2003689/62500, 320590243/10000000, 2003689/62500, 521666/15625⟩⟩,
⟨955433, 1121211, 68849599/5000000, 139299201/10000000, ⟨77323896038763, 77323896038763, 1998689/62500, 319790243/10000000, 1998689/62500, 520416/15625⟩⟩,
⟨1121211, 1315753, 69649599/5000000, 70449599/5000000, ⟨71378960460498, 71378960460498, 318990241/10000000, 79747561/2500000, 318990241/10000000, 332266241/10000000⟩⟩,
⟨1315753, 1544050, 28179839/2000000, 28499839/2000000, ⟨65891094770381, 65891094770381, 318190243/10000000, 159095123/5000000, 318190243/10000000, 331466243/10000000⟩⟩,
⟨1544050, 1811960, 17812399/1250000, 72049599/5000000, ⟨60825137606256, 60825137606256, 317390241/10000000, 79347561/2500000, 317390241/10000000, 330666241/10000000⟩⟩,
⟨1811960, 2126355, 28819839/2000000, 45531/3125, ⟨56148675597807, 56148675597807, 316590241/10000000, 79147561/2500000, 316590241/10000000, 329866241/10000000⟩⟩,
⟨2126355, 2495301, 145699197/10000000, 147299201/10000000, ⟨51831757240533, 51831757240533, 1973689/62500, 315790243/10000000, 1973689/62500, 514166/15625⟩⟩,
⟨2495301, 2928263, 73649599/5000000, 148899201/10000000, ⟨47846741144364, 47846741144364, 1968689/62500, 314990243/10000000, 1968689/62500, 512916/15625⟩⟩,
⟨2928263, 3436348, 74449599/5000000, 47031/3125, ⟨44168111851215, 44168111851215, 1963689/62500, 314190243/10000000, 1963689/62500, 511666/15625⟩⟩,
⟨3436348, 4032592, 150499197/10000000, 152099201/10000000, ⟨40772304696750, 40772304696750, 1958689/62500, 313390243/10000000, 1958689/62500, 510416/15625⟩⟩,
⟨4032592, 4732291, 76049599/5000000, 153699201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4732291, 6015920, 76849599/5000000, 48781/3125, ⟨33381540675484, 33381540675484, 1946189/62500, 311390243/10000000, 1946189/62500, 507291/15625⟩⟩,
⟨6015920, 7647734, 156099197/10000000, 158499201/10000000, ⟨29606769063216, 29606769063216, 1938689/62500, 310190243/10000000, 1938689/62500, 505416/15625⟩⟩,
⟨7647734, 9722175, 79249599/5000000, 160899201/10000000, ⟨26258849019161, 26258849019161, 1931189/62500, 308990243/10000000, 1931189/62500, 503541/15625⟩⟩,
⟨9722175, 12359307, 80449599/5000000, 163299201/10000000, ⟨23289509564671, 23289509564671, 1923689/62500, 307790243/10000000, 1923689/62500, 501666/15625⟩⟩,
⟨12359307, 15711759, 81649599/5000000, 165699201/10000000, ⟨20655941680022, 20655941680022, 1916189/62500, 306590243/10000000, 1916189/62500, 499791/15625⟩⟩,
⟨15711759, 19973560, 82849599/5000000, 168099201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨19973560, 25391372, 84049599/5000000, 170499201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨25391372, 31636560, 85249599/5000000, 172698241/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨31636560, 34967163, 86349119/5000000, 173699201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨34967163, 71837702, 86849599/5000000, 180899201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨71837702, 238509571, 90449599/5000000, 192899201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨238509571, 1909142451, 96449599/5000000, 213699201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1909142451, 96221628708, 106849599/5000000, 252899201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨96221628708, 445458408796561, 126449599/5000000, 337301251/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨389439843/10000000,[]⟩,⟨172698241/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2565 bins0 (restrictWindow PackedActualS8Row222.row (222) (445/2)) (445/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨89298044733273472, 480617931890094, 195153779/5000000, 390307561/10000000, 42257617/1250000, 7952183/200000⟩, ⟨32891341, 32891341, 86543599/5000000, 173087201/10000000, 86543599/5000000, 93181599/5000000⟩, 0, 1/20, 1444520209149492190497338507261265519591312844447884801233779941109/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2611, 3064, 19668721/2500000, 80274767/10000000, ⟨1613234753076130, 480617931890095, 5471409/156250, 350170179/10000000, 42257617/1250000, 181354797/5000000⟩⟩,
⟨3064, 3895, 20068691/2500000, 82674491/10000000, ⟨1430830597417726, 480617931890095, 174485157/5000000, 348970317/10000000, 42257617/1250000, 180800381/5000000⟩⟩,
⟨3895, 4952, 10334311/1250000, 8507547/1000000, ⟨1268970808569516, 480617931890095, 10867807/312500, 347769827/10000000, 42257617/1250000, 360487397/10000000⟩⟩,
⟨4952, 6002, 85075467/10000000, 43499241/5000000, ⟨1152640709557343, 480617931890095, 173404159/5000000, 346808321/10000000, 42257617/1250000, 35959281/1000000⟩⟩,
⟨6002, 7387, 86998479/10000000, 89074771/10000000, ⟨1038981704697993, 480617931890095, 345770173/10000000, 5402659/156250, 42257617/1250000, 358624053/10000000⟩⟩,
⟨7387, 9391, 5567173/625000, 714649/78125, ⟨921480245673921, 480617931890095, 344570023/10000000, 172285013/5000000, 42257617/1250000, 357500401/10000000⟩⟩,
⟨9391, 11939, 91475069/10000000, 46937829/5000000, ⟨817255728831179, 480617931890095, 34336973/1000000, 343369733/10000000, 42257617/1250000, 356372613/10000000⟩⟩,
⟨11939, 15177, 18775131/2000000, 48137683/5000000, ⟨724851400965178, 480617931890095, 85542469/2500000, 342169879/10000000, 42257617/1250000, 14209649/400000⟩⟩,
⟨15177, 19294, 96275363/10000000, 12334437/1250000, ⟨642881328608608, 480617931890095, 340969811/10000000, 170484907/5000000, 42257617/1250000, 354105611/10000000⟩⟩,
⟨19294, 24528, 98675493/10000000, 25268927/2500000, ⟨570178557522615, 480617931890095, 67953941/2000000, 84942427/2500000, 42257617/1250000, 352965919/10000000⟩⟩,
⟨24528, 31182, 20215141/2000000, 25868991/2500000, ⟨505696521269562, 480617931890095, 338569577/10000000, 16928479/500000, 42257617/1250000, 7036443/200000⟩⟩,
⟨31182, 39640, 103475961/10000000, 105875941/10000000, ⟨448513094336968, 448513094336968, 84342397/2500000, 337369591/10000000, 84342397/2500000, 87661397/2500000⟩⟩,
⟨39640, 50392, 52937969/5000000, 108275879/10000000, ⟨397796678013896, 397796678013896, 16808481/500000, 336169623/10000000, 16808481/500000, 17472281/500000⟩⟩,
⟨50392, 59874, 27068969/2500000, 54999989/5000000, ⟨364941130613655, 364941130613655, 33530757/1000000, 335307573/10000000, 33530757/1000000, 34858357/1000000⟩⟩,
⟨59874, 75176, 4399999/400000, 898207/80000, ⟨325688439101659, 325688439101659, 167084811/5000000, 2673357/80000, 167084811/5000000, 173722811/5000000⟩⟩,
⟨75176, 89997, 3508621/312500, 57037659/5000000, ⟨297665110237390, 297665110237390, 3332699/100000, 333269903/10000000, 3332699/100000, 3465459/100000⟩⟩,
⟨89997, 112150, 22815063/2000000, 116275927/10000000, ⟨266650443737944, 266650443737944, 83042399/2500000, 332169599/10000000, 83042399/2500000, 86361399/2500000⟩⟩,
⟨112150, 142571, 29068981/2500000, 29668989/2500000, ⟨236497389787043, 236497389787043, 330969581/10000000, 20685599/625000, 330969581/10000000, 344245581/10000000⟩⟩,
⟨142571, 181244, 118675953/10000000, 30268999/2500000, ⟨209753941540111, 209753941540111, 329769561/10000000, 82442391/2500000, 329769561/10000000, 343045561/10000000⟩⟩,
⟨181244, 230406, 121075993/10000000, 7717249/625000, ⟨186035170877114, 186035170877114, 328569567/10000000, 32856957/1000000, 328569567/10000000, 341845567/10000000⟩⟩,
⟨230406, 292903, 123475981/10000000, 125875969/10000000, ⟨164998516600017, 164998516600017, 163684787/5000000, 327369577/10000000, 163684787/5000000, 170322787/5000000⟩⟩,
⟨292903, 372353, 62937983/5000000, 64137989/5000000, ⟨146340495458880, 146340495458880, 32616957/1000000, 326169573/10000000, 32616957/1000000, 33944557/1000000⟩⟩,
⟨372353, 473354, 5131039/400000, 13067599/1000000, ⟨129792298663169, 129792298663169, 81242391/2500000, 324969567/10000000, 81242391/2500000, 84561391/2500000⟩⟩,
⟨473354, 601751, 130675987/10000000, 16634499/1250000, ⟨115115429807122, 115115429807122, 323769563/10000000, 161884783/5000000, 323769563/10000000, 337045563/10000000⟩⟩,
⟨601751, 706162, 133075989/10000000, 134676001/10000000, ⟨106264885326879, 106264885326879, 322969559/10000000, 161484781/5000000, 322969559/10000000, 336245559/10000000⟩⟩,
⟨706162, 828688, 67337999/5000000, 17034499/1250000, ⟨98094899075755, 98094899075755, 322169563/10000000, 161084783/5000000, 322169563/10000000, 335445563/10000000⟩⟩,
⟨828688, 972475, 136275989/10000000, 68937999/5000000, ⟨90552975812522, 90552975812522, 8034239/250000, 321369563/10000000, 8034239/250000, 8366139/250000⟩⟩,
⟨972475, 1141210, 27575199/2000000, 69737999/5000000, ⟨83590931610319, 83590931610319, 8014239/250000, 320569563/10000000, 8014239/250000, 8346139/250000⟩⟩,
⟨1141210, 1339222, 27895199/2000000, 35268999/2500000, ⟨77164165205587, 77164165205587, 319769561/10000000, 79942391/2500000, 319769561/10000000, 333045561/10000000⟩⟩,
⟨1339222, 1571592, 141075993/10000000, 71337999/5000000, ⟨71231492640330, 71231492640330, 7974239/250000, 318969563/10000000, 7974239/250000, 8306139/250000⟩⟩,
⟨1571592, 1844280, 28535199/2000000, 144275997/10000000, ⟨65754960524135, 65754960524135, 318169561/10000000, 79542391/2500000, 318169561/10000000, 331445561/10000000⟩⟩,
⟨1844280, 2164283, 72137997/5000000, 72937999/5000000, ⟨60699473715446, 60699473715446, 7934239/250000, 317369563/10000000, 7934239/250000, 8266139/250000⟩⟩,
⟨2164283, 2539810, 29175199/2000000, 36869/2500, ⟨56032672304750, 56032672304750, 316569559/10000000, 158284781/5000000, 316569559/10000000, 329845559/10000000⟩⟩,
⟨2539810, 2980495, 147475997/10000000, 149076001/10000000, ⟨51724672658037, 51724672658037, 315769559/10000000, 157884781/5000000, 315769559/10000000, 329045559/10000000⟩⟩,
⟨2980495, 3497643, 74537999/5000000, 37669/2500, ⟨47747892776793, 47747892776793, 314969559/10000000, 157484781/5000000, 314969559/10000000, 328245559/10000000⟩⟩,
⟨3497643, 4104522, 150675997/10000000, 38069/2500, ⟨44076860775297, 44076860775297, 314169559/10000000, 157084781/5000000, 314169559/10000000, 327445559/10000000⟩⟩,
⟨4104522, 4816701, 152275997/10000000, 38469/2500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4816701, 6123228, 153875997/10000000, 156276001/10000000, ⟨36087079328439, 36087079328439, 312169559/10000000, 156084781/5000000, 312169559/10000000, 325445559/10000000⟩⟩,
⟨6123228, 7784148, 78137999/5000000, 158676001/10000000, ⟨32006368964187, 32006368964187, 310969559/10000000, 155484781/5000000, 310969559/10000000, 324245559/10000000⟩⟩,
⟨7784148, 9895592, 79337999/5000000, 161076001/10000000, ⟨28387102066712, 28387102066712, 309769559/10000000, 154884781/5000000, 309769559/10000000, 323045559/10000000⟩⟩,
⟨9895592, 12579763, 80537999/5000000, 163476001/10000000, ⟨25177100884015, 25177100884015, 308569559/10000000, 154284781/5000000, 308569559/10000000, 321845559/10000000⟩⟩,
⟨12579763, 15992013, 81737999/5000000, 165876001/10000000, ⟨22330085328773, 22330085328773, 307369559/10000000, 153684781/5000000, 307369559/10000000, 320645559/10000000⟩⟩,
⟨15992013, 20329833, 82937999/5000000, 168276001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨20329833, 25844283, 84137999/5000000, 170676001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨25844283, 32891341, 85337999/5000000, 173087201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨32891341, 35590880, 86543599/5000000, 173876001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨35590880, 79208961, 86937999/5000000, 181876001/10000000, ⟨10033553977710, 10033553977710, 149684779/5000000, 299369561/10000000, 149684779/5000000, 156322779/5000000⟩⟩,
⟨79208961, 262983013, 90937999/5000000, 193876001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨262983013, 2105039355, 96937999/5000000, 214676001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2105039355, 106094919781, 107337999/5000000, 253876001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨106094919781, 480617931890094, 126937999/5000000, 338060939/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨390307561/10000000,[]⟩,⟨173087201/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2611 bins1 (restrictWindow PackedActualS8Row222.row (445/2) (223)) (223) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨97392720256153456, 518552555957710, 391175277/10000000, 4889691/125000, 338820623/10000000, 7969399/200000⟩, ⟨34195889, 34195889, 86738079/5000000, 173476161/10000000, 86738079/5000000, 93376079/5000000⟩, 0, 1/20, 1214379784754129383479755071153130601494279413748060413931895213967/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2657, 3378, 9856191/1250000, 10156299/1250000, ⟨1675701558485765, 518552555957711, 175275041/5000000, 70110017/2000000, 338820623/10000000, 363120307/10000000⟩⟩,
⟨3378, 4295, 81250389/10000000, 8365207/1000000, ⟨1486089316713680, 518552555957711, 349349243/10000000, 174674623/5000000, 338820623/10000000, 2896073/80000⟩⟩,
⟨4295, 5460, 83652067/10000000, 43026021/5000000, ⟨1318044808423828, 518552555957711, 348149257/10000000, 17407463/500000, 338820623/10000000, 180447391/5000000⟩⟩,
⟨5460, 6407, 86052039/10000000, 43825733/5000000, ⟨1216743778295734, 518552555957711, 69469909/2000000, 86837387/2500000, 338820623/10000000, 90037487/2500000⟩⟩,
⟨6407, 8145, 87651463/10000000, 90051597/10000000, ⟨1079147855102639, 518552555957711, 8653737/250000, 346149483/10000000, 338820623/10000000, 14361157/400000⟩⟩,
⟨8145, 10355, 45025797/5000000, 92452249/10000000, ⟨957087060118442, 518552555957711, 344949153/10000000, 86237289/2500000, 338820623/10000000, 178951837/5000000⟩⟩,
⟨10355, 13164, 46226123/5000000, 94852413/10000000, ⟨848853139776706, 518552555957711, 21484317/625000, 13749963/400000, 338820623/10000000, 356774657/10000000⟩⟩,
⟨13164, 16735, 9485241/1000000, 48626289/5000000, ⟨752858984978784, 518552555957711, 342548989/10000000, 2676164/78125, 338820623/10000000, 88910407/2500000⟩⟩,
⟨16735, 21274, 3890103/400000, 99652411/10000000, ⟨667731583538575, 518552555957711, 21334317/625000, 13653963/400000, 338820623/10000000, 70900947/2000000⟩⟩,
⟨21274, 27045, 12456551/1250000, 3189143/312500, ⟨592219909104023, 518552555957711, 34014899/1000000, 340148993/10000000, 338820623/10000000, 353363649/10000000⟩⟩,
⟨27045, 34381, 102052573/10000000, 20890519/2000000, ⟨525251430688156, 518552555957711, 16947449/500000, 338948983/10000000, 338820623/10000000, 176109291/5000000⟩⟩,
⟨34381, 43707, 6528287/625000, 106852637/10000000, ⟨465855253225910, 465855253225910, 337748959/10000000, 168874481/5000000, 337748959/10000000, 351024959/10000000⟩⟩,
⟨43707, 55563, 53426317/5000000, 109252729/10000000, ⟨413174635814640, 413174635814640, 336548913/10000000, 84137229/2500000, 336548913/10000000, 349824913/10000000⟩⟩,
⟨55563, 70634, 54626363/5000000, 11165267/1000000, ⟨366454108949858, 366454108949858, 335348943/10000000, 167674473/5000000, 335348943/10000000, 348624943/10000000⟩⟩,
⟨70634, 89794, 111652667/10000000, 891037/78125, ⟨325014575066964, 325014575066964, 33414891/1000000, 334148913/10000000, 33414891/1000000, 34742491/1000000⟩⟩,
⟨89794, 114151, 114052733/10000000, 14556597/1250000, ⟨288261495878552, 288261495878552, 33294889/1000000, 332948893/10000000, 33294889/1000000, 34622489/1000000⟩⟩,
⟨114151, 145114, 116452773/10000000, 118852751/10000000, ⟨255665330490017, 255665330490017, 331748903/10000000, 165874453/5000000, 331748903/10000000, 345024903/10000000⟩⟩,
⟨145114, 184476, 29713187/2500000, 30313187/2500000, ⟨226754836809388, 226754836809388, 41318613/1250000, 330548907/10000000, 41318613/1250000, 42978113/1250000⟩⟩,
⟨184476, 234516, 24250549/2000000, 15456599/1250000, ⟨201113052206312, 201113052206312, 164674441/5000000, 65869777/2000000, 164674441/5000000, 171312441/5000000⟩⟩,
⟨234516, 298128, 123652789/10000000, 7878299/625000, ⟨178371355588058, 178371355588058, 164074443/5000000, 328148889/10000000, 164074443/5000000, 170712443/5000000⟩⟩,
⟨298128, 378995, 126052781/10000000, 8028299/625000, ⟨158201193643190, 158201193643190, 163474443/5000000, 326948889/10000000, 163474443/5000000, 170112443/5000000⟩⟩,
⟨378995, 481797, 128452781/10000000, 130852783/10000000, ⟨140311882199445, 140311882199445, 162874443/5000000, 325748889/10000000, 162874443/5000000, 169512443/5000000⟩⟩,
⟨481797, 612485, 6542639/500000, 133252799/10000000, ⟨124445376976759, 124445376976759, 162274439/5000000, 324548881/10000000, 162274439/5000000, 168912439/5000000⟩⟩,
⟨612485, 778621, 33313199/2500000, 67826399/5000000, ⟨110373150635520, 110373150635520, 323348879/10000000, 161674441/5000000, 323348879/10000000, 336624879/10000000⟩⟩,
⟨778621, 989821, 27130559/2000000, 27610559/2000000, ⟨97892217040396, 97892217040396, 4026861/125000, 322148883/10000000, 4026861/125000, 4192811/125000⟩⟩,
⟨989821, 1161566, 17256599/1250000, 69826399/5000000, ⟨90365894213737, 90365894213737, 321348879/10000000, 160674441/5000000, 321348879/10000000, 334624879/10000000⟩⟩,
⟨1161566, 1363110, 27930559/2000000, 35313199/2500000, ⟨83418244152311, 83418244152311, 4006861/125000, 320548883/10000000, 4006861/125000, 4172811/125000⟩⟩,
⟨1363110, 1599625, 141252793/10000000, 142852799/10000000, ⟨77004730402911, 77004730402911, 159874439/5000000, 319748881/10000000, 159874439/5000000, 166512439/5000000⟩⟩,
⟨1599625, 1877177, 35713199/2500000, 72226399/5000000, ⟨71084331575582, 71084331575582, 318948879/10000000, 159474441/5000000, 318948879/10000000, 332224879/10000000⟩⟩,
⟨1877177, 2202888, 28890559/2000000, 146052799/10000000, ⟨65619102734244, 65619102734244, 159074439/5000000, 318148881/10000000, 159074439/5000000, 165712439/5000000⟩⟩,
⟨2202888, 2585113, 36513199/2500000, 147652799/10000000, ⟨60574066551709, 60574066551709, 158674439/5000000, 317348881/10000000, 158674439/5000000, 165312439/5000000⟩⟩,
⟨2585113, 3033658, 36913199/2500000, 149252799/10000000, ⟨55916912920173, 55916912920173, 316548879/10000000, 158274441/5000000, 316548879/10000000, 329824879/10000000⟩⟩,
⟨3033658, 3560031, 37313199/2500000, 94283/6250, ⟨51617813759789, 51617813759789, 157874439/5000000, 315748881/10000000, 157874439/5000000, 164512439/5000000⟩⟩,
⟨3560031, 4177735, 150852797/10000000, 152452799/10000000, ⟨47649248100158, 47649248100158, 157474439/5000000, 314948881/10000000, 157474439/5000000, 164112439/5000000⟩⟩,
⟨4177735, 5310943, 38113199/2500000, 154852801/10000000, ⟨42261088230156, 42261088230156, 313748877/10000000, 3921861/125000, 313748877/10000000, 327024877/10000000⟩⟩,
⟨5310943, 6751531, 77426399/5000000, 98283/6250, ⟨37482224983709, 37482224983709, 156274439/5000000, 312548881/10000000, 156274439/5000000, 162912439/5000000⟩⟩,
⟨6751531, 8582879, 157252797/10000000, 159652801/10000000, ⟨33243749506302, 33243749506302, 311348877/10000000, 3891861/125000, 311348877/10000000, 324624877/10000000⟩⟩,
⟨8582879, 10910978, 79826399/5000000, 162052801/10000000, ⟨29484560338512, 29484560338512, 310148877/10000000, 3876861/125000, 310148877/10000000, 323424877/10000000⟩⟩,
⟨10910978, 13870571, 81026399/5000000, 164452801/10000000, ⟨26150459614182, 26150459614182, 308948877/10000000, 3861861/125000, 308948877/10000000, 322224877/10000000⟩⟩,
⟨13870571, 17632952, 82226399/5000000, 166852801/10000000, ⟨23193376797127, 23193376797127, 307748877/10000000, 3846861/125000, 307748877/10000000, 321024877/10000000⟩⟩,
⟨17632952, 22415875, 83426399/5000000, 169252801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨22415875, 28496162, 84626399/5000000, 171652801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨28496162, 39242857, 85826399/5000000, 174852801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨39242857, 80621828, 87426399/5000000, 182052801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨80621828, 267673898, 91026399/5000000, 194052801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨267673898, 2142587397, 97026399/5000000, 214852801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2142587397, 107987357820, 107426399/5000000, 254052801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨107987357820, 518552555957710, 127026399/5000000, 169410313/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨4889691/125000,[]⟩,⟨173476161/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2657 bins2 (restrictWindow PackedActualS8Row222.row (223) (447/2)) (447/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨106221160689748176, 559481316547640, 98010749/2500000, 392042999/10000000, 339580311/10000000, 399330749/10000000⟩, ⟨35552178, 35552178, 86932559/5000000, 173865121/10000000, 86932559/5000000, 93570559/5000000⟩, 0, 1/20, 510452623742721340679156612036654625120608526150963436648996955281/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2705, 3439, 7902857/1000000, 40714681/5000000, ⟨1811319050313345, 559481316547641, 87832079/2500000, 351328319/10000000, 339580311/10000000, 36389869/1000000⟩⟩,
⟨3439, 4371, 81429359/10000000, 5239217/625000, ⟨1606647636346928, 559481316547641, 17506463/500000, 350129263/10000000, 339580311/10000000, 14511561/400000⟩⟩,
⟨4371, 5557, 83827469/10000000, 43114069/5000000, ⟨1424921187991629, 559481316547641, 10904029/312500, 348928931/10000000, 339580311/10000000, 565116/15625⟩⟩,
⟨5557, 7065, 17245627/2000000, 22157271/2500000, ⟨1263731932607176, 559481316547641, 173864227/5000000, 347728457/10000000, 339580311/10000000, 360555369/10000000⟩⟩,
⟨7065, 8981, 88629081/10000000, 91028667/10000000, ⟨1120853092749220, 559481316547641, 346528663/10000000, 173264333/5000000, 339580311/10000000, 359433169/10000000⟩⟩,
⟨8981, 11418, 11378583/1250000, 18685893/2000000, ⟨994067839059544, 559481316547641, 43166033/1250000, 345328267/10000000, 339580311/10000000, 179153211/5000000⟩⟩,
⟨11418, 14515, 46714731/5000000, 4791469/500000, ⟨881662811399841, 559481316547641, 172064153/5000000, 344128309/10000000, 339580311/10000000, 11161753/312500⟩⟩,
⟨14515, 18452, 95829377/10000000, 49114641/5000000, ⟨781968609786643, 559481316547641, 85732089/2500000, 342928359/10000000, 339580311/10000000, 178020887/5000000⟩⟩,
⟨18452, 23457, 98229279/10000000, 25157311/2500000, ⟨693545261360149, 559481316547641, 2733827/80000, 170864189/5000000, 339580311/10000000, 88725851/2500000⟩⟩,
⟨23457, 29820, 100629241/10000000, 103029347/10000000, ⟨615116282384291, 559481316547641, 340528323/10000000, 170264163/5000000, 339580311/10000000, 44220117/1250000⟩⟩,
⟨29820, 37909, 3219667/312500, 329467/31250, ⟨545556680895585, 545556680895585, 339328277/10000000, 8483207/250000, 339328277/10000000, 352604277/10000000⟩⟩,
⟨37909, 48192, 105429437/10000000, 21565897/2000000, ⟨483864285511489, 483864285511489, 169064127/5000000, 338128257/10000000, 169064127/5000000, 175702127/5000000⟩⟩,
⟨48192, 59868, 53914741/5000000, 859367/78125, ⟨434123871819966, 434123871819966, 337043509/10000000, 42130439/1250000, 337043509/10000000, 350319509/10000000⟩⟩,
⟨59868, 71894, 109998973/10000000, 55914741/5000000, ⟨396154614474553, 396154614474553, 67225651/2000000, 168064129/5000000, 67225651/2000000, 69880851/2000000⟩⟩,
⟨71894, 89997, 111829479/10000000, 57037659/5000000, ⟨354076436955577, 354076436955577, 167502669/5000000, 335005341/10000000, 167502669/5000000, 174140669/5000000⟩⟩,
⟨89997, 107254, 22815063/2000000, 115829553/10000000, ⟨324342823970431, 324342823970431, 16706411/500000, 334128223/10000000, 16706411/500000, 17370211/500000⟩⟩,
⟨107254, 136347, 2316591/200000, 23645917/2000000, ⟨287665811092516, 287665811092516, 83232051/2500000, 332928207/10000000, 83232051/2500000, 86551051/2500000⟩⟩,
⟨136347, 173331, 59114791/5000000, 24125917/2000000, ⟨255136692616189, 255136692616189, 82932051/2500000, 331728207/10000000, 82932051/2500000, 86251051/2500000⟩⟩,
⟨173331, 220347, 60314791/5000000, 12302959/1000000, ⟨226285888544982, 226285888544982, 165264101/5000000, 66105641/2000000, 165264101/5000000, 171902101/5000000⟩⟩,
⟨220347, 280116, 123029587/10000000, 15678699/1250000, ⟨200697556352265, 200697556352265, 1646641/50000, 329328203/10000000, 1646641/50000, 1713021/50000⟩⟩,
⟨280116, 356097, 125429589/10000000, 63914793/5000000, ⟨178002821061289, 178002821061289, 82032051/2500000, 328128207/10000000, 82032051/2500000, 85351051/2500000⟩⟩,
⟨356097, 452688, 127829583/10000000, 65114793/5000000, ⟨157874341306483, 157874341306483, 81732051/2500000, 326928207/10000000, 81732051/2500000, 85051051/2500000⟩⟩,
⟨452688, 575480, 130229583/10000000, 132629599/10000000, ⟨140021886714464, 140021886714464, 325728197/10000000, 1628641/50000, 325728197/10000000, 339004197/10000000⟩⟩,
⟨575480, 731578, 33157399/2500000, 135029593/10000000, ⟨124188312045326, 124188312045326, 1622641/50000, 324528203/10000000, 1622641/50000, 1689021/50000⟩⟩,
⟨731578, 930018, 13502959/1000000, 68714797/5000000, ⟨110145146677836, 110145146677836, 1616641/50000, 323328203/10000000, 1616641/50000, 1683021/50000⟩⟩,
⟨930018, 1182285, 137429591/10000000, 139829597/10000000, ⟨97689964749362, 97689964749362, 161064099/5000000, 322128201/10000000, 161064099/5000000, 167702099/5000000⟩⟩,
⟨1182285, 1387424, 69914797/5000000, 28285919/2000000, ⟨90179213091299, 90179213091299, 321328199/10000000, 160664101/5000000, 321328199/10000000, 334604199/10000000⟩⟩,
⟨1387424, 1628158, 17678699/1250000, 178787/12500, ⟨83245883894079, 83245883894079, 320528197/10000000, 1602641/50000, 320528197/10000000, 333804197/10000000⟩⟩,
⟨1628158, 1910661, 143029597/10000000, 180787/12500, ⟨76845638458236, 76845638458236, 319728197/10000000, 1598641/50000, 319728197/10000000, 333004197/10000000⟩⟩,
⟨1910661, 2242181, 144629597/10000000, 73114799/5000000, ⟨70937472195505, 70937472195505, 159464099/5000000, 318928201/10000000, 159464099/5000000, 166102099/5000000⟩⟩,
⟨2242181, 2631224, 29245919/2000000, 73914799/5000000, ⟨65483537395428, 65483537395428, 318128197/10000000, 1590641/50000, 318128197/10000000, 331404197/10000000⟩⟩,
⟨2631224, 3087770, 29565919/2000000, 149429599/10000000, ⟨60448923475852, 60448923475852, 317328197/10000000, 1586641/50000, 317328197/10000000, 330604197/10000000⟩⟩,
⟨3087770, 3623532, 37357399/2500000, 151029599/10000000, ⟨55801386780423, 55801386780423, 316528197/10000000, 1582641/50000, 316528197/10000000, 329804197/10000000⟩⟩,
⟨3623532, 4252255, 37757399/2500000, 152629601/10000000, ⟨51511167402456, 51511167402456, 78932049/2500000, 315728199/10000000, 78932049/2500000, 82251049/2500000⟩⟩,
⟨4252255, 5405675, 76314799/5000000, 193787/12500, ⟨45686309436658, 45686309436658, 78632049/2500000, 314528199/10000000, 78632049/2500000, 81951049/2500000⟩⟩,
⟨5405675, 6871960, 155029597/10000000, 157429601/10000000, ⟨40520120782457, 40520120782457, 78332049/2500000, 313328199/10000000, 78332049/2500000, 81651049/2500000⟩⟩,
⟨6871960, 8735973, 78714799/5000000, 199787/12500, ⟨35938123859994, 35938123859994, 78032049/2500000, 312128199/10000000, 78032049/2500000, 81351049/2500000⟩⟩,
⟨8735973, 11105599, 159829597/10000000, 162229601/10000000, ⟨31874255437406, 31874255437406, 77732049/2500000, 310928199/10000000, 77732049/2500000, 81051049/2500000⟩⟩,
⟨11105599, 14117983, 81114799/5000000, 164629601/10000000, ⟨28269928845490, 28269928845490, 77432049/2500000, 309728199/10000000, 77432049/2500000, 80751049/2500000⟩⟩,
⟨14117983, 17947475, 82314799/5000000, 167029601/10000000, ⟨25073176864350, 25073176864350, 77132049/2500000, 308528199/10000000, 77132049/2500000, 80451049/2500000⟩⟩,
⟨17947475, 22815712, 83514799/5000000, 169429601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨22815712, 29004455, 84714799/5000000, 171829601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨29004455, 39942840, 85914799/5000000, 175029601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨39942840, 82059897, 87514799/5000000, 182229601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨82059897, 272448455, 91114799/5000000, 194229601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨272448455, 2180805192, 97114799/5000000, 215029601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2180805192, 119067929103, 107514799/5000000, 255029601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨119067929103, 559481316547640, 127514799/5000000, 169790157/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨392042999/10000000,[]⟩,⟨173865121/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2705 bins3 (restrictWindow PackedActualS8Row222.row (447/2) (224)) (224) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1)) (.split (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job8 entry :=
  priceJob pe _ _ _ 224 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 32).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row222.row 222 224) 224 entry=true
    exact (windowNode PackedActualS8Row222.row (222) (223) (224) entry (.split (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1)) (.split (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3)) (by decide +kernel) (windowNode PackedActualS8Row222.row (222) (445/2) (223) entry (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row222.row (223) (447/2) (224) entry (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon222J8K48End53MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon222J8K54End59MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨941/3200, 947/3200, 483181456537/250000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨73477755720801888, 553108333659591, 38835759/1000000, 388357593/10000000, 84866437/2500000, 396275911/10000000⟩, ⟨31636560, 31636560, 86349119/5000000, 172698241/10000000, 86349119/5000000, 92987119/5000000⟩, 0, 1/20, 4267030541554073340146864664693416689921712262398894596359629991/20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2565, 3010, 4906071/625000, 16019391/2000000, ⟨1339283860027102, 553108333659592, 348309113/10000000, 87077279/2500000, 84866437/2500000, 361089087/10000000⟩⟩,
⟨3010, 3827, 10012119/1250000, 41249183/5000000, ⟨1187754410552499, 553108333659592, 347108407/10000000, 34710841/1000000, 84866437/2500000, 89992089/2500000⟩⟩,
⟨3827, 4865, 82498363/10000000, 84898221/10000000, ⟨1053451293171252, 553108333659592, 540482/15625, 345908483/10000000, 84866437/2500000, 358844381/10000000⟩⟩,
⟨4865, 6002, 42449109/5000000, 43499241/5000000, ⟨948435687966956, 553108333659592, 344858349/10000000, 21553647/625000, 84866437/2500000, 7157149/200000⟩⟩,
⟨6002, 7258, 86998479/10000000, 88898597/10000000, ⟨862476758826370, 553108333659592, 85977073/2500000, 68781659/2000000, 84866437/2500000, 71392387/2000000⟩⟩,
⟨7258, 9227, 44449297/5000000, 45649447/5000000, ⟨764936919572429, 553108333659592, 342708143/10000000, 171354073/5000000, 84866437/2500000, 355827093/10000000⟩⟩,
⟨9227, 11730, 91298891/10000000, 93699051/10000000, ⟨678432863061295, 553108333659592, 68301613/2000000, 85377017/2500000, 84866437/2500000, 177344149/5000000⟩⟩,
⟨11730, 14911, 11712381/1250000, 48049273/5000000, ⟨601731154798155, 553108333659592, 340308317/10000000, 2126927/62500, 84866437/2500000, 353545783/10000000⟩⟩,
⟨14911, 18956, 96098543/10000000, 98498759/10000000, ⟨533681972589369, 533681972589369, 339108211/10000000, 169554107/5000000, 339108211/10000000, 352384211/10000000⟩⟩,
⟨18956, 24098, 24624689/2500000, 100898843/10000000, ⟨473331473123684, 473331473123684, 337908169/10000000, 84477043/2500000, 337908169/10000000, 351184169/10000000⟩⟩,
⟨24098, 30635, 2522471/250000, 51649493/5000000, ⟨419804355940565, 419804355940565, 336708097/10000000, 3367081/100000, 336708097/10000000, 349984097/10000000⟩⟩,
⟨30635, 38945, 103298983/10000000, 52849529/5000000, ⟨372331713337827, 372331713337827, 335508061/10000000, 10484627/312500, 335508061/10000000, 348784061/10000000⟩⟩,
⟨38945, 49509, 21139811/2000000, 108099099/10000000, ⟨330227932650413, 330227932650413, 334308041/10000000, 83577011/2500000, 334308041/10000000, 347584041/10000000⟩⟩,
⟨49509, 59868, 13512387/1250000, 859367/78125, ⟨300302195899795, 300302195899795, 333358103/10000000, 166679053/5000000, 333358103/10000000, 346634103/10000000⟩⟩,
⟨59868, 73859, 109998973/10000000, 112099133/10000000, ⟨270367304499994, 270367304499994, 41538503/1250000, 332308027/10000000, 41538503/1250000, 43198003/1250000⟩⟩,
⟨73859, 89997, 11209913/1000000, 57037659/5000000, ⟨244929934602239, 244929934602239, 82829983/2500000, 66263987/2000000, 82829983/2500000, 86148983/2500000⟩⟩,
⟨89997, 110185, 22815063/2000000, 58049581/5000000, ⟨221357705730618, 221357705730618, 330308009/10000000, 82577003/2500000, 330308009/10000000, 343584009/10000000⟩⟩,
⟨110185, 140073, 116099159/10000000, 118499191/10000000, ⟨196326384046388, 196326384046388, 65821599/2000000, 164553999/5000000, 65821599/2000000, 68476799/2000000⟩⟩,
⟨140073, 178067, 29624797/2500000, 120899153/10000000, ⟨174126215843833, 174126215843833, 163954007/5000000, 327908017/10000000, 163954007/5000000, 170592007/5000000⟩⟩,
⟨178067, 226368, 2417983/200000, 61649587/5000000, ⟨154435936499543, 154435936499543, 326708003/10000000, 163354003/5000000, 326708003/10000000, 339984003/10000000⟩⟩,
⟨226368, 287770, 123299171/10000000, 12569917/1000000, ⟨136972418626704, 136972418626704, 65101601/2000000, 40688501/1250000, 65101601/2000000, 67756801/2000000⟩⟩,
⟨287770, 337702, 125699167/10000000, 127299193/10000000, ⟨126441333241856, 126441333241856, 162353997/5000000, 324707997/10000000, 162353997/5000000, 168991997/5000000⟩⟩,
⟨337702, 396297, 12729919/1000000, 64449597/5000000, ⟨116720056884975, 116720056884975, 161953997/5000000, 323907997/10000000, 161953997/5000000, 168591997/5000000⟩⟩,
⟨396297, 465059, 128899191/10000000, 130499197/10000000, ⟨107746173653850, 107746173653850, 40388499/1250000, 64621599/2000000, 40388499/1250000, 42047999/1250000⟩⟩,
⟨465059, 545752, 65249597/5000000, 132099201/10000000, ⟨99462235220584, 99462235220584, 32230799/1000000, 322307993/10000000, 32230799/1000000, 33558399/1000000⟩⟩,
⟨545752, 640445, 66049599/5000000, 133699187/10000000, ⟨91815280041731, 91815280041731, 321507997/10000000, 80377/2500, 321507997/10000000, 334783997/10000000⟩⟩,
⟨640445, 751570, 8356199/625000, 67649599/5000000, ⟨84756139041286, 84756139041286, 320707991/10000000, 160353997/5000000, 320707991/10000000, 333983991/10000000⟩⟩,
⟨751570, 881975, 27059839/2000000, 136899191/10000000, ⟨78239802479937, 78239802479937, 63981599/2000000, 159953999/5000000, 63981599/2000000, 66636799/2000000⟩⟩,
⟨881975, 1035008, 34224797/2500000, 138499199/10000000, ⟨72224414454670, 72224414454670, 319107991/10000000, 159553997/5000000, 319107991/10000000, 332383991/10000000⟩⟩,
⟨1035008, 1214593, 34624799/2500000, 140099197/10000000, ⟨66671541421774, 66671541421774, 39788499/1250000, 63661599/2000000, 39788499/1250000, 41447999/1250000⟩⟩,
⟨1214593, 1425338, 70049597/5000000, 141699197/10000000, ⟨61545591653864, 61545591653864, 39688499/1250000, 63501599/2000000, 39688499/1250000, 41347999/1250000⟩⟩,
⟨1425338, 1672650, 70849597/5000000, 143299199/10000000, ⟨56813735553061, 56813735553061, 316707991/10000000, 158353997/5000000, 316707991/10000000, 329983991/10000000⟩⟩,
⟨1672650, 1962873, 35824799/2500000, 144899199/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1962873, 2495301, 36224799/2500000, 147299201/10000000, ⟨46515148584650, 46515148584650, 31470799/1000000, 314707993/10000000, 31470799/1000000, 32798399/1000000⟩⟩,
⟨2495301, 3172149, 73649599/5000000, 46781/3125, ⟨41255237691714, 41255237691714, 31350799/1000000, 313507993/10000000, 31350799/1000000, 32678399/1000000⟩⟩,
⟨3172149, 4032592, 149699197/10000000, 152099201/10000000, ⟨36590112164379, 36590112164379, 31230799/1000000, 312307993/10000000, 31230799/1000000, 32558399/1000000⟩⟩,
⟨4032592, 5126429, 76049599/5000000, 48281/3125, ⟨32452518746516, 32452518746516, 31110799/1000000, 311107993/10000000, 31110799/1000000, 32438399/1000000⟩⟩,
⟨5126429, 6516969, 154499197/10000000, 156899201/10000000, ⟨28782801018122, 28782801018122, 30990799/1000000, 309907993/10000000, 30990799/1000000, 32318399/1000000⟩⟩,
⟨6516969, 8284691, 78449599/5000000, 159299201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨8284691, 10531907, 79649599/5000000, 161699201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨10531907, 13388678, 80849599/5000000, 164099201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨13388678, 17020345, 82049599/5000000, 166499201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨17020345, 23439190, 83249599/5000000, 169699201/10000000, ⟨15176952788703, 15176952788703, 30350799/1000000, 303507993/10000000, 30350799/1000000, 31678399/1000000⟩⟩,
⟨23439190, 31636563, 84849599/5000000, 86349121/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨31636563, 66314557, 172698239/10000000, 180099201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨66314557, 220172084, 90049599/5000000, 192099201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨220172084, 1909142451, 96049599/5000000, 213699201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1909142451, 104235646010, 106849599/5000000, 253699201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨104235646010, 553108333659591, 126849599/5000000, 339465751/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨388357593/10000000,[]⟩,⟨172698241/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2565 bins0 (restrictWindow PackedActualS8Row222.row (222) (445/2)) (445/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨80118824757268272, 597055535928168, 389222871/10000000, 194611437/5000000, 340230311/10000000, 49641907/1250000⟩, ⟨32891341, 32891341, 86543599/5000000, 173087201/10000000, 86543599/5000000, 93181599/5000000⟩, 0, 1/20, 1794479003813022874754575979016173978148270111014402611951544098383/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2611, 3064, 19668721/2500000, 80274767/10000000, ⟨1447405403557298, 597055535928169, 21817843/625000, 349085491/10000000, 340230311/10000000, 90466441/2500000⟩⟩,
⟨3064, 3895, 20068691/2500000, 82674491/10000000, ⟨1283751130657549, 597055535928169, 173942813/5000000, 347885629/10000000, 340230311/10000000, 72149137/2000000⟩⟩,
⟨3895, 4952, 10334311/1250000, 8507547/1000000, ⟨1138529406075428, 597055535928169, 346685137/10000000, 17334257/500000, 340230311/10000000, 5619079/156250⟩⟩,
⟨4952, 6002, 85075467/10000000, 43499241/5000000, ⟨1034157234830348, 597055535928169, 345723631/10000000, 172861817/5000000, 340230311/10000000, 358717439/10000000⟩⟩,
⟨6002, 7387, 86998479/10000000, 89074771/10000000, ⟨932181587775454, 597055535928169, 172342743/5000000, 344685489/10000000, 340230311/10000000, 357738923/10000000⟩⟩,
⟨7387, 9391, 5567173/625000, 714649/78125, ⟨826758464207719, 597055535928169, 42935667/1250000, 343485339/10000000, 340230311/10000000, 356603977/10000000⟩⟩,
⟨9391, 11939, 91475069/10000000, 46937829/5000000, ⟨733247505202105, 597055535928169, 342285043/10000000, 171142523/5000000, 340230311/10000000, 177732441/5000000⟩⟩,
⟨11939, 15177, 18775131/2000000, 48137683/5000000, ⟨650341701685102, 597055535928169, 341085189/10000000, 42635649/1250000, 340230311/10000000, 17716109/500000⟩⟩,
⟨15177, 19294, 96275363/10000000, 12334437/1250000, ⟨576797584542418, 576797584542418, 84971281/2500000, 339885127/10000000, 84971281/2500000, 88290281/2500000⟩⟩,
⟨19294, 24528, 98675493/10000000, 25268927/2500000, ⟨511568154341511, 511568154341511, 169342509/5000000, 338685021/10000000, 169342509/5000000, 175980509/5000000⟩⟩,
⟨24528, 31182, 20215141/2000000, 25868991/2500000, ⟨453714424419638, 453714424419638, 337484889/10000000, 84371223/2500000, 337484889/10000000, 350760889/10000000⟩⟩,
⟨31182, 39640, 103475961/10000000, 105875941/10000000, ⟨402409057374737, 402409057374737, 336284901/10000000, 42035613/1250000, 336284901/10000000, 349560901/10000000⟩⟩,
⟨39640, 50392, 52937969/5000000, 108275879/10000000, ⟨356905937078635, 356905937078635, 83771233/2500000, 67016987/2000000, 83771233/2500000, 87090233/2500000⟩⟩,
⟨50392, 59874, 27068969/2500000, 54999989/5000000, ⟨327427712193345, 327427712193345, 334222883/10000000, 167111443/5000000, 334222883/10000000, 347498883/10000000⟩⟩,
⟨59874, 75176, 4399999/400000, 898207/80000, ⟨292209925265378, 292209925265378, 166542467/5000000, 333084937/10000000, 166542467/5000000, 173180467/5000000⟩⟩,
⟨75176, 89997, 3508621/312500, 57037659/5000000, ⟨267067200347962, 267067200347962, 332185213/10000000, 2595197/78125, 332185213/10000000, 345461213/10000000⟩⟩,
⟨89997, 112150, 22815063/2000000, 116275927/10000000, ⟨239240626568029, 239240626568029, 82771227/2500000, 331084911/10000000, 82771227/2500000, 86090227/2500000⟩⟩,
⟨112150, 142571, 29068981/2500000, 29668989/2500000, ⟨212187097539431, 212187097539431, 164942447/5000000, 329884897/10000000, 164942447/5000000, 171580447/5000000⟩⟩,
⟨142571, 181244, 118675953/10000000, 30268999/2500000, ⟨188192690384145, 188192690384145, 164342437/5000000, 328684877/10000000, 164342437/5000000, 170980437/5000000⟩⟩,
⟨181244, 230406, 121075993/10000000, 7717249/625000, ⟨166912044924520, 166912044924520, 4093561/125000, 327484883/10000000, 4093561/125000, 4259511/125000⟩⟩,
⟨230406, 292903, 123475981/10000000, 125875969/10000000, ⟨148037812879012, 148037812879012, 326284887/10000000, 32628489/1000000, 326284887/10000000, 339560887/10000000⟩⟩,
⟨292903, 372353, 62937983/5000000, 64137989/5000000, ⟨131297706972000, 131297706972000, 325084883/10000000, 162542443/5000000, 325084883/10000000, 338360883/10000000⟩⟩,
⟨372353, 436961, 5131039/400000, 64937997/5000000, ⟨121202961544067, 121202961544067, 2594279/80000, 162142439/5000000, 2594279/80000, 2700487/80000⟩⟩,
⟨436961, 512778, 129875991/10000000, 8217249/625000, ⟨111884487801640, 111884487801640, 323484879/10000000, 161742441/5000000, 323484879/10000000, 336760879/10000000⟩⟩,
⟨512778, 601751, 131475981/10000000, 16634499/1250000, ⟨103282361614105, 103282361614105, 80671219/2500000, 322684879/10000000, 80671219/2500000, 83990219/2500000⟩⟩,
⟨601751, 706162, 133075989/10000000, 134676001/10000000, ⟨95341591753611, 95341591753611, 321884871/10000000, 160942437/5000000, 321884871/10000000, 335160871/10000000⟩⟩,
⟨706162, 828688, 67337999/5000000, 17034499/1250000, ⟨88011423453977, 88011423453977, 80271219/2500000, 321084879/10000000, 80271219/2500000, 83590219/2500000⟩⟩,
⟨828688, 972475, 136275989/10000000, 68937999/5000000, ⟨81244757620873, 81244757620873, 320284873/10000000, 80071219/2500000, 320284873/10000000, 333560873/10000000⟩⟩,
⟨972475, 1141210, 27575199/2000000, 69737999/5000000, ⟨74998363301100, 74998363301100, 319484873/10000000, 79871219/2500000, 319484873/10000000, 332760873/10000000⟩⟩,
⟨1141210, 1339222, 27895199/2000000, 35268999/2500000, ⟨69232223931816, 69232223931816, 159342437/5000000, 318684877/10000000, 159342437/5000000, 165980437/5000000⟩⟩,
⟨1339222, 1571592, 141075993/10000000, 71337999/5000000, ⟨63909388980415, 63909388980415, 39735609/1250000, 2543079/80000, 39735609/1250000, 41395109/1250000⟩⟩,
⟨1571592, 1844280, 28535199/2000000, 144275997/10000000, ⟨58995806401921, 58995806401921, 317084873/10000000, 79271219/2500000, 317084873/10000000, 330360873/10000000⟩⟩,
⟨1844280, 2344540, 72137997/5000000, 146675999/10000000, ⟨52324579492977, 52324579492977, 39485609/1250000, 2527079/80000, 39485609/1250000, 41145109/1250000⟩⟩,
⟨2344540, 2980495, 36668999/2500000, 149076001/10000000, ⟨46407734869162, 46407734869162, 314684871/10000000, 157342437/5000000, 314684871/10000000, 327960871/10000000⟩⟩,
⟨2980495, 3788951, 74537999/5000000, 151475999/10000000, ⟨41159972476413, 41159972476413, 39185609/1250000, 2507879/80000, 39185609/1250000, 40845109/1250000⟩⟩,
⟨3788951, 4816701, 37868999/2500000, 38469/2500, ⟨36505619776353, 36505619776353, 39035609/1250000, 2498279/80000, 39035609/1250000, 40695109/1250000⟩⟩,
⟨4816701, 6123228, 153875997/10000000, 156276001/10000000, ⟨32377577732556, 32377577732556, 311084871/10000000, 155542437/5000000, 311084871/10000000, 324360871/10000000⟩⟩,
⟨6123228, 7784148, 78137999/5000000, 158676001/10000000, ⟨28716336105875, 28716336105875, 309884871/10000000, 154942437/5000000, 309884871/10000000, 323160871/10000000⟩⟩,
⟨7784148, 9895592, 79337999/5000000, 161076001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9895592, 12579763, 80537999/5000000, 163476001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨12579763, 17323941, 81737999/5000000, 166676001/10000000, ⟨19249135166813, 19249135166813, 305884871/10000000, 152942437/5000000, 305884871/10000000, 319160871/10000000⟩⟩,
⟨17323941, 23857280, 83337999/5000000, 169876001/10000000, ⟨16403031023093, 16403031023093, 304284871/10000000, 152142437/5000000, 304284871/10000000, 317560871/10000000⟩⟩,
⟨23857280, 32891341, 84937999/5000000, 173087201/10000000, ⟨13969915524632, 13969915524632, 302679271/10000000, 151339637/5000000, 302679271/10000000, 315955271/10000000⟩⟩,
⟨32891341, 67497424, 86543599/5000000, 180276001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨67497424, 224099341, 90137999/5000000, 192276001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨224099341, 1943196238, 96137999/5000000, 213876001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1943196238, 106094919781, 106937999/5000000, 253876001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨106094919781, 597055535928168, 126937999/5000000, 170115157/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨194611437/5000000,[]⟩,⟨173087201/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2611 bins1 (restrictWindow PackedActualS8Row222.row (445/2) (223)) (223) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨87360127123052688, 644494561533509, 48761019/1250000, 78017631/2000000, 340994873/10000000, 1989973/50000⟩, ⟨34195889, 34195889, 86738079/5000000, 173476161/10000000, 86738079/5000000, 93376079/5000000⟩, 0, 1/20, 1509318887580784036255842764869463217521181535436273523857538030033/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2657, 3378, 9856191/1250000, 10156299/1250000, ⟨1503084632861610, 644494561533510, 349462957/10000000, 4368287/125000, 340994873/10000000, 362270451/10000000⟩⟩,
⟨3378, 4295, 81250389/10000000, 8365207/1000000, ⟨1333004677175714, 644494561533510, 174131059/5000000, 348262121/10000000, 340994873/10000000, 361148007/10000000⟩⟩,
⟨4295, 5460, 83652067/10000000, 43026021/5000000, ⟨1182270725316464, 644494561533510, 86765533/2500000, 69412427/2000000, 340994873/10000000, 360022401/10000000⟩⟩,
⟨5460, 6407, 86052039/10000000, 43825733/5000000, ⟨1091404890104028, 644494561533510, 17313121/500000, 346262423/10000000, 340994873/10000000, 359270053/10000000⟩⟩,
⟨6407, 8145, 87651463/10000000, 90051597/10000000, ⟨967982961748934, 644494561533510, 69012471/2000000, 172531179/5000000, 340994873/10000000, 179068873/5000000⟩⟩,
⟨8145, 10355, 45025797/5000000, 92452249/10000000, ⟨858495861085610, 644494561533510, 85965507/2500000, 343862031/10000000, 340994873/10000000, 71400239/2000000⟩⟩,
⟨10355, 13164, 46226123/5000000, 94852413/10000000, ⟨761411304712070, 644494561533510, 342661947/10000000, 6853239/200000, 340994873/10000000, 355860869/10000000⟩⟩,
⟨13164, 16735, 9485241/1000000, 48626289/5000000, ⟨675305674392266, 644494561533510, 42682733/1250000, 341461867/10000000, 340994873/10000000, 354716519/10000000⟩⟩,
⟨16735, 21274, 3890103/400000, 99652411/10000000, ⟨598947394308169, 598947394308169, 340261947/10000000, 6805239/200000, 340261947/10000000, 353537947/10000000⟩⟩,
⟨21274, 27045, 12456551/1250000, 3189143/312500, ⟨531214308503323, 531214308503323, 67812373/2000000, 84765467/2500000, 67812373/2000000, 70467573/2000000⟩⟩,
⟨27045, 34381, 102052573/10000000, 20890519/2000000, ⟨471144369269052, 471144369269052, 67572371/2000000, 168930929/5000000, 67572371/2000000, 70227571/2000000⟩⟩,
⟨34381, 43707, 6528287/625000, 106852637/10000000, ⟨417866695125875, 417866695125875, 168330917/5000000, 336661837/10000000, 168330917/5000000, 174968917/5000000⟩⟩,
⟨43707, 55563, 53426317/5000000, 109252729/10000000, ⟨370612799538348, 370612799538348, 83865447/2500000, 335461791/10000000, 83865447/2500000, 87184447/2500000⟩⟩,
⟨55563, 70634, 54626363/5000000, 11165267/1000000, ⟨328705035226718, 328705035226718, 167130909/5000000, 334261821/10000000, 167130909/5000000, 173768909/5000000⟩⟩,
⟨70634, 89794, 111652667/10000000, 891037/78125, ⟨291534259645047, 291534259645047, 66612357/2000000, 83265447/2500000, 66612357/2000000, 69267557/2000000⟩⟩,
⟨89794, 114151, 114052733/10000000, 14556597/1250000, ⟨258567178926710, 258567178926710, 66372353/2000000, 41482721/1250000, 66372353/2000000, 69027553/2000000⟩⟩,
⟨114151, 145114, 116452773/10000000, 118852751/10000000, ⟨229328801103633, 229328801103633, 165330889/5000000, 330661781/10000000, 165330889/5000000, 171968889/5000000⟩⟩,
⟨145114, 184476, 29713187/2500000, 30313187/2500000, ⟨203396427549559, 203396427549559, 329461779/10000000, 164730891/5000000, 329461779/10000000, 342737779/10000000⟩⟩,
⟨184476, 234516, 24250549/2000000, 15456599/1250000, ⟨180396047678301, 180396047678301, 328261757/10000000, 512909/15625, 328261757/10000000, 341537757/10000000⟩⟩,
⟨234516, 298128, 123652789/10000000, 7878299/625000, ⟨159997012695612, 159997012695612, 327061761/10000000, 81765441/2500000, 327061761/10000000, 340337761/10000000⟩⟩,
⟨298128, 378995, 126052781/10000000, 8028299/625000, ⟨141904614136852, 141904614136852, 325861761/10000000, 81465441/2500000, 325861761/10000000, 339137761/10000000⟩⟩,
⟨378995, 444755, 128452781/10000000, 13005279/1000000, ⟨130994432496697, 130994432496697, 162530879/5000000, 325061761/10000000, 162530879/5000000, 169168879/5000000⟩⟩,
⟨444755, 521925, 130052787/10000000, 131652793/10000000, ⟨120923081932014, 120923081932014, 81065439/2500000, 324261759/10000000, 81065439/2500000, 84384439/2500000⟩⟩,
⟨521925, 612485, 13165279/1000000, 133252799/10000000, ⟨111626042726526, 111626042726526, 323461753/10000000, 80865439/2500000, 323461753/10000000, 336737753/10000000⟩⟩,
⟨612485, 718757, 33313199/2500000, 33713197/2500000, ⟨103043882486010, 103043882486010, 322661759/10000000, 161330881/5000000, 322661759/10000000, 335937759/10000000⟩⟩,
⟨718757, 843470, 26970557/2000000, 68226399/5000000, ⟨95121444563896, 95121444563896, 160930877/5000000, 321861757/10000000, 160930877/5000000, 167568877/5000000⟩⟩,
⟨843470, 989821, 27290559/2000000, 27610559/2000000, ⟨87808169876702, 87808169876702, 64212351/2000000, 160530879/5000000, 64212351/2000000, 66867551/2000000⟩⟩,
⟨989821, 1161566, 17256599/1250000, 69826399/5000000, ⟨81057146625923, 81057146625923, 160130877/5000000, 320261757/10000000, 160130877/5000000, 166768877/5000000⟩⟩,
⟨1161566, 1363110, 27930559/2000000, 35313199/2500000, ⟨74825186054574, 74825186054574, 63892351/2000000, 159730879/5000000, 63892351/2000000, 66547551/2000000⟩⟩,
⟨1363110, 1599625, 141252793/10000000, 142852799/10000000, ⟨69072339486787, 69072339486787, 318661753/10000000, 79665439/2500000, 318661753/10000000, 331937753/10000000⟩⟩,
⟨1599625, 1877177, 35713199/2500000, 72226399/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1877177, 2386360, 28890559/2000000, 146852799/10000000, ⟨56551649496067, 56551649496067, 316661753/10000000, 79165439/2500000, 316661753/10000000, 329937753/10000000⟩⟩,
⟨2386360, 3033658, 36713199/2500000, 149252799/10000000, ⟨50156814679651, 50156814679651, 157730877/5000000, 315461757/10000000, 157730877/5000000, 164368877/5000000⟩⟩,
⟨3033658, 3856536, 37313199/2500000, 151652801/10000000, ⟨44485099105710, 44485099105710, 39282719/1250000, 62852351/2000000, 39282719/1250000, 40942219/1250000⟩⟩,
⟨3856536, 4902618, 75826399/5000000, 154052801/10000000, ⟨39454743981677, 39454743981677, 313061753/10000000, 78265439/2500000, 313061753/10000000, 326337753/10000000⟩⟩,
⟨4902618, 6232449, 77026399/5000000, 156452801/10000000, ⟨34993218669730, 34993218669730, 311861753/10000000, 77965439/2500000, 311861753/10000000, 325137753/10000000⟩⟩,
⟨6232449, 7922996, 78226399/5000000, 158852801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7922996, 10072102, 79426399/5000000, 161252801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨10072102, 12804151, 80626399/5000000, 163652801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨12804151, 17632952, 81826399/5000000, 166852801/10000000, ⟨20804186802472, 20804186802472, 38332719/1250000, 61332351/2000000, 38332719/1250000, 39992219/1250000⟩⟩,
⟨17632952, 24282828, 83426399/5000000, 170052801/10000000, ⟨17728158482948, 17728158482948, 38132719/1250000, 61012351/2000000, 38132719/1250000, 39792219/1250000⟩⟩,
⟨24282828, 34195889, 85026399/5000000, 173476161/10000000, ⟨14939164449654, 14939164449654, 37918759/1250000, 12134003/400000, 37918759/1250000, 39578259/1250000⟩⟩,
⟨34195889, 68701390, 86738079/5000000, 180452801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨68701390, 247094150, 90226399/5000000, 193252801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨247094150, 2142587397, 96626399/5000000, 214852801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2142587397, 116981308199, 107426399/5000000, 254852801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨116981308199, 644494561533509, 127426399/5000000, 85248719/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨78017631/2000000,[]⟩,⟨173476161/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2657 bins2 (restrictWindow PackedActualS8Row222.row (223) (447/2)) (447/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨95255913127502272, 695702853170169, 390953433/10000000, 97738359/2500000, 85439859/2500000, 398853941/10000000⟩, ⟨35552178, 35552178, 86932559/5000000, 173865121/10000000, 86932559/5000000, 93570559/5000000⟩, 0, 1/20, 253894695849610297528043075409454934575201831060633327020263494109/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2705, 3439, 7902857/1000000, 40714681/5000000, ⟨1624335951353349, 695702853170170, 350238753/10000000, 87559689/2500000, 85439859/2500000, 181523269/5000000⟩⟩,
⟨3439, 4371, 81429359/10000000, 5239217/625000, ⟨1440792839021780, 695702853170170, 174519849/5000000, 349039701/10000000, 85439859/2500000, 36192563/1000000⟩⟩,
⟨4371, 5557, 83827469/10000000, 43114069/5000000, ⟨1277826075477718, 695702853170170, 69567873/2000000, 43479921/1250000, 85439859/2500000, 45099947/1250000⟩⟩,
⟨5557, 7065, 17245627/2000000, 22157271/2500000, ⟨1133276443292515, 695702853170170, 86659723/2500000, 69327779/2000000, 85439859/2500000, 14386777/400000⟩⟩,
⟨7065, 8981, 88629081/10000000, 91028667/10000000, ⟨1005147036036082, 695702853170170, 345439101/10000000, 2698743/78125, 85439859/2500000, 358535939/10000000⟩⟩,
⟨8981, 11418, 11378583/1250000, 18685893/2000000, ⟨891449868420045, 695702853170170, 172119351/5000000, 68847741/2000000, 85439859/2500000, 357397887/10000000⟩⟩,
⟨11418, 14515, 46714731/5000000, 4791469/500000, ⟨790648451072319, 695702853170170, 42879843/1250000, 343038747/10000000, 85439859/2500000, 356256249/10000000⟩⟩,
⟨14515, 18452, 95829377/10000000, 49114641/5000000, ⟨701245716753496, 695702853170170, 341838793/10000000, 85459699/2500000, 85439859/2500000, 355110601/10000000⟩⟩,
⟨18452, 23457, 98229279/10000000, 25157311/2500000, ⟨621950341505634, 621950341505634, 85159703/2500000, 68127763/2000000, 85159703/2500000, 88478703/2500000⟩⟩,
⟨23457, 29820, 100629241/10000000, 103029347/10000000, ⟨551617613455109, 551617613455109, 8485969/250000, 339438763/10000000, 8485969/250000, 8817869/250000⟩⟩,
⟨29820, 37909, 3219667/312500, 329467/31250, ⟨489238673952226, 489238673952226, 169119357/5000000, 338238717/10000000, 169119357/5000000, 175757357/5000000⟩⟩,
⟨37909, 48192, 105429437/10000000, 21565897/2000000, ⟨433914806116708, 433914806116708, 84259673/2500000, 67407739/2000000, 84259673/2500000, 87578673/2500000⟩⟩,
⟨48192, 59868, 53914741/5000000, 859367/78125, ⟨389309112724175, 389309112724175, 167976973/5000000, 335953949/10000000, 167976973/5000000, 174614973/5000000⟩⟩,
⟨59868, 71894, 109998973/10000000, 55914741/5000000, ⟨355259435091915, 355259435091915, 335038693/10000000, 41879837/1250000, 335038693/10000000, 348314693/10000000⟩⟩,
⟨71894, 89997, 111829479/10000000, 57037659/5000000, ⟨317525002552447, 317525002552447, 13356631/400000, 166957889/5000000, 13356631/400000, 13887671/400000⟩⟩,
⟨89997, 107254, 22815063/2000000, 115829553/10000000, ⟨290860800833239, 290860800833239, 166519329/5000000, 333038661/10000000, 166519329/5000000, 173157329/5000000⟩⟩,
⟨107254, 136347, 2316591/200000, 23645917/2000000, ⟨257969968820215, 257969968820215, 331838641/10000000, 82959661/2500000, 331838641/10000000, 345114641/10000000⟩⟩,
⟨136347, 173331, 59114791/5000000, 24125917/2000000, ⟨228798842619234, 228798842619234, 165319321/5000000, 66127729/2000000, 165319321/5000000, 171957321/5000000⟩⟩,
⟨173331, 220347, 60314791/5000000, 12302959/1000000, ⟨202926317141072, 202926317141072, 329438639/10000000, 164719321/5000000, 329438639/10000000, 342714639/10000000⟩⟩,
⟨220347, 280116, 123029587/10000000, 15678699/1250000, ⟨179979477428537, 179979477428537, 164119319/5000000, 328238641/10000000, 164119319/5000000, 170757319/5000000⟩⟩,
⟨280116, 356097, 125429589/10000000, 63914793/5000000, ⟨159627527597719, 159627527597719, 327038641/10000000, 81759661/2500000, 327038641/10000000, 340314641/10000000⟩⟩,
⟨356097, 452688, 127829583/10000000, 65114793/5000000, ⟨141576917846685, 141576917846685, 325838641/10000000, 81459661/2500000, 325838641/10000000, 339114641/10000000⟩⟩,
⟨452688, 531235, 130229583/10000000, 131829599/10000000, ⟨130691879697434, 130691879697434, 65007727/2000000, 162519319/5000000, 65007727/2000000, 67662927/2000000⟩⟩,
⟨531235, 623410, 32957399/2500000, 66714799/5000000, ⟨120643815089821, 120643815089821, 64847727/2000000, 162119319/5000000, 64847727/2000000, 67502927/2000000⟩⟩,
⟨623410, 731578, 26685919/2000000, 135029593/10000000, ⟨111368309165751, 111368309165751, 161719319/5000000, 323438641/10000000, 161719319/5000000, 168357319/5000000⟩⟩,
⟨731578, 858515, 13502959/1000000, 34157399/2500000, ⟨102805890852248, 102805890852248, 80659659/2500000, 322638639/10000000, 80659659/2500000, 83978659/2500000⟩⟩,
⟨858515, 1007477, 136629593/10000000, 138229599/10000000, ⟨94901783533734, 94901783533734, 64367727/2000000, 160919319/5000000, 64367727/2000000, 67022927/2000000⟩⟩,
⟨1007477, 1182285, 34557399/2500000, 139829597/10000000, ⟨87605395527297, 87605395527297, 80259659/2500000, 321038639/10000000, 80259659/2500000, 83578659/2500000⟩⟩,
⟨1182285, 1387424, 69914797/5000000, 28285919/2000000, ⟨80869981389315, 80869981389315, 320238637/10000000, 4002983/125000, 320238637/10000000, 333514637/10000000⟩⟩,
⟨1387424, 1628158, 17678699/1250000, 178787/12500, ⟨74652382189624, 74652382189624, 159719317/5000000, 319438637/10000000, 159719317/5000000, 166357317/5000000⟩⟩,
⟨1628158, 2069794, 143029597/10000000, 72714799/5000000, ⟨66210730996423, 66210730996423, 63647727/2000000, 159119319/5000000, 63647727/2000000, 66302927/2000000⟩⟩,
⟨2069794, 2631224, 29085919/2000000, 73914799/5000000, ⟨58723648931305, 58723648931305, 63407727/2000000, 158519319/5000000, 63407727/2000000, 66062927/2000000⟩⟩,
⟨2631224, 3344942, 29565919/2000000, 150229601/10000000, ⟨52083198705977, 52083198705977, 157919317/5000000, 315838637/10000000, 157919317/5000000, 164557317/5000000⟩⟩,
⟨3344942, 4252255, 75114799/5000000, 152629601/10000000, ⟨46193651578674, 46193651578674, 314638633/10000000, 78659659/2500000, 314638633/10000000, 327914633/10000000⟩⟩,
⟨4252255, 5405675, 76314799/5000000, 193787/12500, ⟨40970095737567, 40970095737567, 156719317/5000000, 313438637/10000000, 156719317/5000000, 163357317/5000000⟩⟩,
⟨5405675, 6871960, 155029597/10000000, 157429601/10000000, ⟨36337214544693, 36337214544693, 156119317/5000000, 312238637/10000000, 156119317/5000000, 162757317/5000000⟩⟩,
⟨6871960, 8735973, 78714799/5000000, 199787/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨8735973, 11105599, 159829597/10000000, 162229601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨11105599, 14117983, 81114799/5000000, 164629601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨14117983, 19442267, 82314799/5000000, 167829601/10000000, ⟨21603220232774, 21603220232774, 153519317/5000000, 307038637/10000000, 153519317/5000000, 160157317/5000000⟩⟩,
⟨19442267, 26774486, 83914799/5000000, 171029601/10000000, ⟨18409049835539, 18409049835539, 305438633/10000000, 76359659/2500000, 305438633/10000000, 318714633/10000000⟩⟩,
⟨26774486, 35552181, 85514799/5000000, 86932561/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨35552181, 69926832, 173865119/10000000, 180629601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨69926832, 251501622, 90314799/5000000, 193429601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨251501622, 2180805192, 96714799/5000000, 215029601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2180805192, 119067929103, 107514799/5000000, 255029601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨119067929103, 695702853170169, 127514799/5000000, 341759439/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨97738359/2500000,[]⟩,⟨173865121/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2705 bins3 (restrictWindow PackedActualS8Row222.row (447/2) (224)) (224) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1)) (.split (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job8 entry :=
  priceJob pe _ _ _ 224 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 32).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row222.row 222 224) 224 entry=true
    exact (windowNode PackedActualS8Row222.row (222) (223) (224) entry (.split (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1)) (.split (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3)) (by decide +kernel) (windowNode PackedActualS8Row222.row (222) (445/2) (223) entry (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row222.row (223) (447/2) (224) entry (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon222J8K54End59MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon222J8K60End65MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨947/3200, 953/3200, 1928683804023/1000000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨65940822904360456, 686773047095873, 19363767/500000, 387275343/10000000, 42703781/1250000, 98942593/2500000⟩, ⟨31636560, 31636560, 86349119/5000000, 172698241/10000000, 86349119/5000000, 92987119/5000000⟩, 0, 1/20, 2649102706232018286953055211788094561640875669523970434826307321703/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2565, 3010, 4906071/625000, 16019391/2000000, ⟨1201907692557810, 686773047095874, 347226863/10000000, 173613433/5000000, 42703781/1250000, 72043151/2000000⟩⟩,
⟨3010, 3827, 10012119/1250000, 41249183/5000000, ⟨1065921277423314, 686773047095874, 346026157/10000000, 4325327/125000, 42703781/1250000, 359083809/10000000⟩⟩,
⟨3827, 4865, 82498363/10000000, 84898221/10000000, ⟨945394214615472, 686773047095874, 34482623/1000000, 344826233/10000000, 42703781/1250000, 89487153/2500000⟩⟩,
⟨4865, 6002, 42449109/5000000, 43499241/5000000, ⟨851150516546040, 686773047095874, 343776099/10000000, 171888051/5000000, 42703781/1250000, 89237963/2500000⟩⟩,
⟨6002, 7258, 86998479/10000000, 88898597/10000000, ⟨774008768435964, 686773047095874, 171413021/5000000, 68565209/2000000, 42703781/1250000, 71209487/2000000⟩⟩,
⟨7258, 9227, 44449297/5000000, 45649447/5000000, ⟨686474014505757, 686474014505757, 341625893/10000000, 42703237/1250000, 341625893/10000000, 354901893/10000000⟩⟩,
⟨9227, 11730, 91298891/10000000, 93699051/10000000, ⟨608843055109235, 608843055109235, 68085163/2000000, 170212909/5000000, 68085163/2000000, 70740363/2000000⟩⟩,
⟨11730, 14911, 11712381/1250000, 48049273/5000000, ⟨540008974489516, 540008974489516, 339226067/10000000, 33922607/1000000, 339226067/10000000, 352502067/10000000⟩⟩,
⟨14911, 18956, 96098543/10000000, 98498759/10000000, ⟨478939892713710, 478939892713710, 338025961/10000000, 84506491/2500000, 338025961/10000000, 351301961/10000000⟩⟩,
⟨18956, 24098, 24624689/2500000, 100898843/10000000, ⟨424779806325422, 424779806325422, 336825919/10000000, 168412961/5000000, 336825919/10000000, 350101919/10000000⟩⟩,
⟨24098, 30635, 2522471/250000, 51649493/5000000, ⟨376743198237326, 376743198237326, 335625847/10000000, 6712517/200000, 335625847/10000000, 348901847/10000000⟩⟩,
⟨30635, 38945, 103298983/10000000, 52849529/5000000, ⟨334140030952742, 334140030952742, 334425811/10000000, 167212907/5000000, 334425811/10000000, 347701811/10000000⟩⟩,
⟨38945, 49509, 21139811/2000000, 108099099/10000000, ⟨296355018078066, 296355018078066, 333225791/10000000, 166612897/5000000, 333225791/10000000, 346501791/10000000⟩⟩,
⟨49509, 59868, 13512387/1250000, 859367/78125, ⟨269498894234910, 269498894234910, 332275853/10000000, 20767241/625000, 332275853/10000000, 345551853/10000000⟩⟩,
⟨59868, 73859, 109998973/10000000, 112099133/10000000, ⟨242634554774733, 242634554774733, 165612887/5000000, 331225777/10000000, 165612887/5000000, 172250887/5000000⟩⟩,
⟨73859, 89997, 11209913/1000000, 57037659/5000000, ⟨219806406485146, 219806406485146, 165118841/5000000, 66047537/2000000, 165118841/5000000, 171756841/5000000⟩⟩,
⟨89997, 110185, 22815063/2000000, 58049581/5000000, ⟨198652083598763, 198652083598763, 329225759/10000000, 164612881/5000000, 329225759/10000000, 342501759/10000000⟩⟩,
⟨110185, 140073, 116099159/10000000, 118499191/10000000, ⟨176188333392323, 176188333392323, 65605149/2000000, 82006437/2500000, 65605149/2000000, 68260349/2000000⟩⟩,
⟨140073, 164377, 29624797/2500000, 6004959/500000, ⟨162642423720056, 162642423720056, 1308903/40000, 327225753/10000000, 1308903/40000, 1362007/40000⟩⟩,
⟨164377, 192898, 120099177/10000000, 12169917/1000000, ⟨150137956399661, 150137956399661, 65285151/2000000, 163212879/5000000, 65285151/2000000, 67940351/2000000⟩⟩,
⟨192898, 226368, 121699167/10000000, 61649587/5000000, ⟨138594771150616, 138594771150616, 325625753/10000000, 81406439/2500000, 325625753/10000000, 338901753/10000000⟩⟩,
⟨226368, 265646, 123299171/10000000, 39031/3125, ⟨127938932337354, 127938932337354, 16241287/500000, 324825743/10000000, 16241287/500000, 16905087/500000⟩⟩,
⟨265646, 311738, 124899197/10000000, 25299837/2000000, ⟨118102608589430, 118102608589430, 81006437/2500000, 324025751/10000000, 81006437/2500000, 84325437/2500000⟩⟩,
⟨311738, 365828, 63249591/5000000, 128099187/10000000, ⟨109022438392559, 109022438392559, 323225747/10000000, 1292903/40000, 323225747/10000000, 336501747/10000000⟩⟩,
⟨365828, 429303, 8006199/625000, 8106199/625000, ⟨100640410816776, 100640410816776, 80606437/2500000, 322425751/10000000, 80606437/2500000, 83925437/2500000⟩⟩,
⟨429303, 503792, 129699181/10000000, 131299189/10000000, ⟨92902784123934, 92902784123934, 160812873/5000000, 321625749/10000000, 160812873/5000000, 167450873/5000000⟩⟩,
⟨503792, 591206, 65649593/5000000, 132899199/10000000, ⟨85760034313525, 85760034313525, 320825741/10000000, 20051609/625000, 320825741/10000000, 334101741/10000000⟩⟩,
⟨591206, 693786, 33224799/2500000, 13449919/1000000, ⟨79166527653284, 79166527653284, 64005149/2000000, 80006437/2500000, 64005149/2000000, 66660349/2000000⟩⟩,
⟨693786, 881975, 134499187/10000000, 136899191/10000000, ⟨70214405826511, 70214405826511, 63765149/2000000, 79706437/2500000, 63765149/2000000, 66420349/2000000⟩⟩,
⟨881975, 1121211, 34224797/2500000, 139299201/10000000, ⟨62274562857295, 62274562857295, 15881287/500000, 317625743/10000000, 15881287/500000, 16545087/500000⟩⟩,
⟨1121211, 1425338, 69649599/5000000, 141699197/10000000, ⟨55232592775593, 55232592775593, 158212871/5000000, 63285149/2000000, 158212871/5000000, 164850871/5000000⟩⟩,
⟨1425338, 1811960, 70849597/5000000, 72049599/5000000, ⟨48986911539811, 48986911539811, 315225741/10000000, 19701609/625000, 315225741/10000000, 328501741/10000000⟩⟩,
⟨1811960, 2303453, 28819839/2000000, 45781/3125, ⟨43447489302171, 43447489302171, 15701287/500000, 314025743/10000000, 15701287/500000, 16365087/500000⟩⟩,
⟨2303453, 2928263, 146499197/10000000, 148899201/10000000, ⟨38534464008612, 38534464008612, 15641287/500000, 312825743/10000000, 15641287/500000, 16305087/500000⟩⟩,
⟨2928263, 3722551, 74449599/5000000, 151299199/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3722551, 4732291, 37824799/2500000, 153699201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4732291, 6015920, 76849599/5000000, 48781/3125, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6015920, 8284691, 156099197/10000000, 159299201/10000000, ⟨22909531352357, 22909531352357, 15381287/500000, 307625743/10000000, 15381287/500000, 16045087/500000⟩⟩,
⟨8284691, 11409079, 79649599/5000000, 162499201/10000000, ⟨19522213990242, 19522213990242, 15301287/500000, 306025743/10000000, 15301287/500000, 15965087/500000⟩⟩,
⟨11409079, 15711759, 81249599/5000000, 165699201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨15711759, 21637100, 82849599/5000000, 168899201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨21637100, 31636560, 84449599/5000000, 172698241/10000000, ⟨11723566072111, 11723566072111, 15046311/500000, 300926223/10000000, 15046311/500000, 15710111/500000⟩⟩,
⟨31636560, 56509538, 86349119/5000000, 178499201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨56509538, 203244450, 89249599/5000000, 191299201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨203244450, 1762360604, 95649599/5000000, 212899201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1762360604, 104235646010, 106449599/5000000, 253699201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨104235646010, 686773047095873, 126849599/5000000, 341630251/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨387275343/10000000,[]⟩,⟨172698241/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2565 bins0 (restrictWindow PackedActualS8Row222.row (222) (445/2)) (445/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨71883164963566792, 741702065881275, 388138183/10000000, 194069093/5000000, 171199843/5000000, 396628187/10000000⟩, ⟨32891341, 32891341, 86543599/5000000, 173087201/10000000, 86543599/5000000, 93181599/5000000⟩, 0, 1/20, 111461053806293990462925045439892345710335621194977598641322345329/500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2611, 3064, 19668721/2500000, 80274767/10000000, ⟨1298622161624104, 741702065881276, 348000801/10000000, 87000201/2500000, 171199843/5000000, 360990073/10000000⟩⟩,
⟨3064, 3895, 20068691/2500000, 82674491/10000000, ⟨1151790413511407, 741702065881276, 346800939/10000000, 173400471/5000000, 171199843/5000000, 179929393/5000000⟩⟩,
⟨3895, 4952, 10334311/1250000, 8507547/1000000, ⟨1021496475525455, 741702065881276, 345600449/10000000, 86400113/2500000, 171199843/5000000, 358722929/10000000⟩⟩,
⟨4952, 6002, 85075467/10000000, 43499241/5000000, ⟨927853039966510, 741702065881276, 344638943/10000000, 172319473/5000000, 171199843/5000000, 44726289/1250000⟩⟩,
⟨6002, 7387, 86998479/10000000, 89074771/10000000, ⟨836359782523940, 741702065881276, 171800399/5000000, 343600801/10000000, 171199843/5000000, 356822069/10000000⟩⟩,
⟨7387, 9391, 5567173/625000, 714649/78125, ⟨741773425255807, 741702065881276, 42800081/1250000, 342400651/10000000, 171199843/5000000, 88918967/2500000⟩⟩,
⟨9391, 11939, 91475069/10000000, 46937829/5000000, ⟨657874744609071, 657874744609071, 68240071/2000000, 170600179/5000000, 68240071/2000000, 70895271/2000000⟩⟩,
⟨11939, 15177, 18775131/2000000, 48137683/5000000, ⟨583491082982663, 583491082982663, 340000501/10000000, 42500063/1250000, 340000501/10000000, 353276501/10000000⟩⟩,
⟨15177, 19294, 96275363/10000000, 12334437/1250000, ⟨517506791267402, 517506791267402, 84700109/2500000, 338800439/10000000, 84700109/2500000, 88019109/2500000⟩⟩,
⟨19294, 24528, 98675493/10000000, 25268927/2500000, ⟨458982494314512, 458982494314512, 33760033/1000000, 337600333/10000000, 33760033/1000000, 35087633/1000000⟩⟩,
⟨24528, 31182, 20215141/2000000, 25868991/2500000, ⟨407075726781025, 407075726781025, 168200101/5000000, 67280041/2000000, 168200101/5000000, 174838101/5000000⟩⟩,
⟨31182, 39640, 103475961/10000000, 105875941/10000000, ⟨361044195814633, 361044195814633, 335200213/10000000, 41900027/1250000, 335200213/10000000, 348476213/10000000⟩⟩,
⟨39640, 50392, 52937969/5000000, 108275879/10000000, ⟨320218480852996, 320218480852996, 66800049/2000000, 41750031/1250000, 66800049/2000000, 69455249/2000000⟩⟩,
⟨50392, 59874, 27068969/2500000, 54999989/5000000, ⟨293770413140042, 293770413140042, 66627639/2000000, 166569099/5000000, 66627639/2000000, 69282839/2000000⟩⟩,
⟨59874, 75176, 4399999/400000, 898207/80000, ⟨262172770575207, 262172770575207, 332000247/10000000, 1328001/40000, 332000247/10000000, 345276247/10000000⟩⟩,
⟨75176, 89997, 3508621/312500, 57037659/5000000, ⟨239614543487533, 239614543487533, 13244021/400000, 20693783/625000, 13244021/400000, 13775061/400000⟩⟩,
⟨89997, 112150, 22815063/2000000, 116275927/10000000, ⟨214648348595709, 214648348595709, 330000221/10000000, 10312507/312500, 330000221/10000000, 343276221/10000000⟩⟩,
⟨112150, 142571, 29068981/2500000, 29668989/2500000, ⟨190375734813603, 190375734813603, 164400103/5000000, 328800209/10000000, 164400103/5000000, 171038103/5000000⟩⟩,
⟨142571, 181244, 118675953/10000000, 30268999/2500000, ⟨168847786382360, 168847786382360, 163800093/5000000, 327600189/10000000, 163800093/5000000, 170438093/5000000⟩⟩,
⟨181244, 212691, 121075993/10000000, 61337979/5000000, ⟨155866446368441, 155866446368441, 65360041/2000000, 20425013/625000, 65360041/2000000, 68015241/2000000⟩⟩,
⟨212691, 249596, 24535191/2000000, 12427599/1000000, ⟨143882634101355, 143882634101355, 326000189/10000000, 5093753/156250, 326000189/10000000, 339276189/10000000⟩⟩,
⟨249596, 292903, 124275987/10000000, 125875969/10000000, ⟨132820551927308, 132820551927308, 325200199/10000000, 162600101/5000000, 325200199/10000000, 338476199/10000000⟩⟩,
⟨292903, 343725, 62937983/5000000, 127475973/10000000, ⟨122608796695878, 122608796695878, 324400197/10000000, 1622001/50000, 324400197/10000000, 337676197/10000000⟩⟩,
⟨343725, 403366, 12747597/1000000, 64537999/5000000, ⟨113182047529149, 113182047529149, 64720037/2000000, 80900047/2500000, 64720037/2000000, 67375237/2000000⟩⟩,
⟨403366, 473354, 25815199/2000000, 13067599/1000000, ⟨104480240789961, 104480240789961, 322800189/10000000, 5043753/156250, 322800189/10000000, 336076189/10000000⟩⟩,
⟨473354, 555486, 130675987/10000000, 33068997/2500000, ⟨96447423775525, 96447423775525, 32200019/1000000, 322000193/10000000, 32200019/1000000, 33527619/1000000⟩⟩,
⟨555486, 651869, 26455197/2000000, 133875991/10000000, ⟨89032183871878, 89032183871878, 321200189/10000000, 5018753/156250, 321200189/10000000, 334476189/10000000⟩⟩,
⟨651869, 764976, 33468997/2500000, 135475999/10000000, ⟨82187029797194, 82187029797194, 64080037/2000000, 80100047/2500000, 64080037/2000000, 66735237/2000000⟩⟩,
⟨764976, 972475, 33868999/2500000, 68937999/5000000, ⟨72893359733866, 72893359733866, 63840037/2000000, 79800047/2500000, 63840037/2000000, 66495237/2000000⟩⟩,
⟨972475, 1236258, 27575199/2000000, 70137999/5000000, ⟨64650610905449, 64650610905449, 63600037/2000000, 79500047/2500000, 63600037/2000000, 66255237/2000000⟩⟩,
⟨1236258, 1571592, 28055199/2000000, 71337999/5000000, ⟨57339946819217, 57339946819217, 63360037/2000000, 79200047/2500000, 63360037/2000000, 66015237/2000000⟩⟩,
⟨1571592, 1997885, 28535199/2000000, 72537999/5000000, ⟨50855970606171, 50855970606171, 63120037/2000000, 78900047/2500000, 63120037/2000000, 65775237/2000000⟩⟩,
⟨1997885, 2539810, 29015199/2000000, 36869/2500, ⟨45105196185007, 45105196185007, 39300023/1250000, 314400187/10000000, 39300023/1250000, 40959523/1250000⟩⟩,
⟨2539810, 3228731, 147475997/10000000, 149875999/10000000, ⟨40004722184894, 40004722184894, 62640037/2000000, 78300047/2500000, 62640037/2000000, 65295237/2000000⟩⟩,
⟨3228731, 4104522, 37468999/2500000, 38069/2500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4104522, 5217870, 152275997/10000000, 38669/2500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5217870, 6633213, 154675997/10000000, 39269/2500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6633213, 9134783, 157075997/10000000, 160276001/10000000, ⟨23783626334497, 23783626334497, 308000183/10000000, 154000093/5000000, 308000183/10000000, 321276183/10000000⟩⟩,
⟨9134783, 12579763, 80137999/5000000, 163476001/10000000, ⟨20267069694032, 20267069694032, 38300023/1250000, 306400187/10000000, 38300023/1250000, 39959523/1250000⟩⟩,
⟨12579763, 17323941, 81737999/5000000, 166676001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨17323941, 23857280, 83337999/5000000, 169876001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨23857280, 32891341, 84937999/5000000, 173087201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨32891341, 62307975, 86543599/5000000, 179476001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨62307975, 224099341, 89737999/5000000, 192276001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨224099341, 1943196238, 96137999/5000000, 213876001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1943196238, 114931254545, 106937999/5000000, 254676001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨114931254545, 741702065881275, 127337999/5000000, 342399689/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨194069093/5000000,[]⟩,⟨173087201/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2611 bins1 (restrictWindow PackedActualS8Row222.row (445/2) (223)) (223) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨78361008819586688, 801024380410426, 389001027/10000000, 38900103/1000000, 343169123/10000000, 198743/5000⟩, ⟨34195889, 34195889, 86738079/5000000, 173476161/10000000, 86738079/5000000, 93376079/5000000⟩, 0, 1/20, 1875890502302248305169039728684061606818048638994976537364754937947/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2657, 3378, 9856191/1250000, 10156299/1250000, ⟨1348249276312834, 801024380410427, 43546979/1250000, 69675167/2000000, 343169123/10000000, 14455547/400000⟩⟩,
⟨3378, 4295, 81250389/10000000, 8365207/1000000, ⟨1195689552026203, 801024380410427, 347174993/10000000, 86793749/2500000, 343169123/10000000, 360255009/10000000⟩⟩,
⟨4295, 5460, 83652067/10000000, 43026021/5000000, ⟨1060482966138164, 801024380410427, 345975007/10000000, 34597501/1000000, 343169123/10000000, 359118177/10000000⟩⟩,
⟨5460, 6941, 86052039/10000000, 88452013/10000000, ⟨940565394984320, 801024380410427, 344775021/10000000, 21548439/625000, 343169123/10000000, 4474717/125000⟩⟩,
⟨6941, 8824, 8845201/1000000, 90852307/10000000, ⟨834194397457523, 801024380410427, 171787437/5000000, 343574877/10000000, 343169123/10000000, 44604049/1250000⟩⟩,
⟨8824, 11218, 5678269/625000, 93252751/10000000, ⟨739847653316431, 739847653316431, 342374653/10000000, 2674802/78125, 342374653/10000000, 355650653/10000000⟩⟩,
⟨11218, 14260, 23313187/2500000, 47826069/5000000, ⟨656206088664959, 656206088664959, 341174959/10000000, 170587481/5000000, 341174959/10000000, 354450959/10000000⟩⟩,
⟨14260, 18129, 19130427/2000000, 98052683/10000000, ⟨581986745621484, 581986745621484, 169987343/5000000, 339974689/10000000, 169987343/5000000, 176625343/5000000⟩⟩,
⟨18129, 23046, 2451317/250000, 25113119/2500000, ⟨516181267477628, 516181267477628, 33877479/1000000, 338774793/10000000, 33877479/1000000, 35205079/1000000⟩⟩,
⟨23046, 29298, 100452473/10000000, 102852747/10000000, ⟨457805526584601, 457805526584601, 168787327/5000000, 337574657/10000000, 168787327/5000000, 175425327/5000000⟩⟩,
⟨29298, 37245, 12856593/1250000, 105252731/10000000, ⟨406037391574643, 406037391574643, 168187331/5000000, 67274933/2000000, 168187331/5000000, 174825331/5000000⟩⟩,
⟨37245, 47348, 13156591/1250000, 67283/6250, ⟨360121623195412, 360121623195412, 83793657/2500000, 335174631/10000000, 83793657/2500000, 87112657/2500000⟩⟩,
⟨47348, 59868, 107652797/10000000, 859367/78125, ⟨320259958821563, 320259958821563, 16700077/500000, 334001543/10000000, 16700077/500000, 17363877/500000⟩⟩,
⟨59868, 70634, 109998973/10000000, 11165267/1000000, ⟨294844559099162, 294844559099162, 333174693/10000000, 41646837/1250000, 333174693/10000000, 346450693/10000000⟩⟩,
⟨70634, 89794, 111652667/10000000, 891037/78125, ⟨261502809617921, 261502809617921, 16598733/500000, 331974663/10000000, 16598733/500000, 17262533/500000⟩⟩,
⟨89794, 114151, 114052733/10000000, 14556597/1250000, ⟨231931725096869, 231931725096869, 4134683/125000, 330774643/10000000, 4134683/125000, 4300633/125000⟩⟩,
⟨114151, 145114, 116452773/10000000, 118852751/10000000, ⟨205705243314885, 205705243314885, 329574653/10000000, 2574802/78125, 329574653/10000000, 342850653/10000000⟩⟩,
⟨145114, 184476, 29713187/2500000, 30313187/2500000, ⟨182444208564773, 182444208564773, 164187327/5000000, 328374657/10000000, 164187327/5000000, 170825327/5000000⟩⟩,
⟨184476, 216485, 24250549/2000000, 122852767/10000000, ⟨168417072306308, 168417072306308, 81893661/2500000, 327574647/10000000, 81893661/2500000, 85212661/2500000⟩⟩,
⟨216485, 254048, 30713191/2500000, 124452787/10000000, ⟨155468399742564, 155468399742564, 65354927/2000000, 163387319/5000000, 65354927/2000000, 68010127/2000000⟩⟩,
⟨254048, 298128, 7778299/625000, 7878299/625000, ⟨143515442752141, 143515442752141, 81493659/2500000, 325974639/10000000, 81493659/2500000, 84812659/2500000⟩⟩,
⟨298128, 349857, 126052781/10000000, 127652799/10000000, ⟨132481346828898, 132481346828898, 81293657/2500000, 325174631/10000000, 81293657/2500000, 84612657/2500000⟩⟩,
⟨349857, 410561, 31913199/2500000, 129252799/10000000, ⟨122295695775620, 122295695775620, 81093657/2500000, 324374631/10000000, 81093657/2500000, 84412657/2500000⟩⟩,
⟨410561, 481797, 32313199/2500000, 130852783/10000000, ⟨112893249203898, 112893249203898, 80893659/2500000, 323574639/10000000, 80893659/2500000, 84212659/2500000⟩⟩,
⟨481797, 565395, 6542639/500000, 82783/6250, ⟨104213513153753, 104213513153753, 80693657/2500000, 322774631/10000000, 80693657/2500000, 84012657/2500000⟩⟩,
⟨565395, 663497, 132452797/10000000, 67026399/5000000, ⟨96201210476386, 96201210476386, 321974629/10000000, 40246829/1250000, 321974629/10000000, 335250629/10000000⟩⟩,
⟨663497, 778621, 26810559/2000000, 67826399/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨778621, 989821, 27130559/2000000, 27610559/2000000, ⟨78762897911629, 78762897911629, 31997463/1000000, 319974633/10000000, 31997463/1000000, 33325063/1000000⟩⟩,
⟨989821, 1258309, 17256599/1250000, 28090559/2000000, ⟨69856426733602, 69856426733602, 318774631/10000000, 159387317/5000000, 318774631/10000000, 332050631/10000000⟩⟩,
⟨1258309, 1599625, 17556599/1250000, 142852799/10000000, ⟨61957077925146, 61957077925146, 79393657/2500000, 317574631/10000000, 79393657/2500000, 82712657/2500000⟩⟩,
⟨1599625, 2033522, 35713199/2500000, 90783/6250, ⟨54950997558328, 54950997558328, 79093657/2500000, 316374631/10000000, 79093657/2500000, 82412657/2500000⟩⟩,
⟨2033522, 2585113, 145252797/10000000, 147652799/10000000, ⟨48737163833318, 48737163833318, 78793657/2500000, 315174631/10000000, 78793657/2500000, 82112657/2500000⟩⟩,
⟨2585113, 3286323, 36913199/2500000, 93783/6250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3286323, 4177735, 150052797/10000000, 152452799/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4177735, 5310943, 38113199/2500000, 154852801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5310943, 6751531, 77426399/5000000, 98283/6250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6751531, 9297722, 157252797/10000000, 160452801/10000000, ⟨25698734647914, 25698734647914, 308774627/10000000, 30877463/1000000, 308774627/10000000, 322050627/10000000⟩⟩,
⟨9297722, 12804151, 80226399/5000000, 163652801/10000000, ⟨21899017209670, 21899017209670, 307174627/10000000, 30717463/1000000, 307174627/10000000, 320450627/10000000⟩⟩,
⟨12804151, 17632952, 81826399/5000000, 166852801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨17632952, 24282828, 83426399/5000000, 170052801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨24282828, 34195892, 85026399/5000000, 86738081/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨34195892, 63419376, 173476159/10000000, 179652801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨63419376, 228096649, 89826399/5000000, 192452801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨228096649, 1977857450, 96226399/5000000, 214052801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1977857450, 116981308199, 107026399/5000000, 254852801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨116981308199, 801024380410426, 127426399/5000000, 171584563/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨38900103/1000000,[]⟩,⟨173476161/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2657 bins2 (restrictWindow PackedActualS8Row222.row (223) (447/2)) (447/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨85422611905520832, 865091372301252, 389863871/10000000, 194931937/5000000, 343938561/10000000, 99585953/2500000⟩, ⟨35552178, 35552178, 86932559/5000000, 173865121/10000000, 86932559/5000000, 93570559/5000000⟩, 0, 1/20, 197320333900175795138355893047708478894573157472671375249039012103/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2705, 3439, 7902857/1000000, 40714681/5000000, ⟨1456655183084700, 865091372301253, 349149191/10000000, 174574597/5000000, 343938561/10000000, 362162397/10000000⟩⟩,
⟨3439, 4371, 81429359/10000000, 5239217/625000, ⟨1292059290421903, 865091372301253, 69590027/2000000, 173975069/5000000, 343938561/10000000, 180515141/5000000⟩⟩,
⟨4371, 5557, 83827469/10000000, 43114069/5000000, ⟨1145915642865982, 865091372301253, 346749803/10000000, 173374903/5000000, 343938561/10000000, 359893/10000⟩⟩,
⟨5557, 7065, 17245627/2000000, 22157271/2500000, ⟨1016287919758498, 865091372301253, 345549329/10000000, 86387333/2500000, 343938561/10000000, 71750321/2000000⟩⟩,
⟨7065, 8981, 88629081/10000000, 91028667/10000000, ⟨901385356018435, 865091372301253, 172174769/5000000, 344349541/10000000, 343938561/10000000, 35760687/1000000⟩⟩,
⟨8981, 11418, 11378583/1250000, 18685893/2000000, ⟨799425186773913, 799425186773913, 343149139/10000000, 171574571/5000000, 343149139/10000000, 356425139/10000000⟩⟩,
⟨11418, 14515, 46714731/5000000, 4791469/500000, ⟨709029534988017, 709029534988017, 341949181/10000000, 2671478/78125, 341949181/10000000, 355225181/10000000⟩⟩,
⟨14515, 18452, 95829377/10000000, 49114641/5000000, ⟨628855876195970, 628855876195970, 340749231/10000000, 170374617/5000000, 340749231/10000000, 354025231/10000000⟩⟩,
⟨18452, 23457, 98229279/10000000, 25157311/2500000, ⟨557746190263569, 557746190263569, 1358197/40000, 339549253/10000000, 1358197/40000, 1411301/40000⟩⟩,
⟨23457, 29820, 100629241/10000000, 103029347/10000000, ⟨494673934324196, 494673934324196, 169174599/5000000, 338349201/10000000, 169174599/5000000, 175812599/5000000⟩⟩,
⟨29820, 37909, 3219667/312500, 329467/31250, ⟨438734394559349, 438734394559349, 10535911/312500, 67429831/2000000, 10535911/312500, 5475393/156250⟩⟩,
⟨37909, 48192, 105429437/10000000, 21565897/2000000, ⟨389121628946572, 389121628946572, 335949129/10000000, 83987283/2500000, 335949129/10000000, 349225129/10000000⟩⟩,
⟨48192, 59868, 53914741/5000000, 859367/78125, ⟨349120596881016, 349120596881016, 2616128/78125, 334864387/10000000, 2616128/78125, 10879387/312500⟩⟩,
⟨59868, 71894, 109998973/10000000, 55914741/5000000, ⟨318585879377491, 318585879377491, 33394913/1000000, 333949133/10000000, 33394913/1000000, 34722513/1000000⟩⟩,
⟨71894, 89997, 111829479/10000000, 57037659/5000000, ⟨284746785504343, 284746785504343, 332826213/10000000, 41603277/1250000, 332826213/10000000, 346102213/10000000⟩⟩,
⟨89997, 107254, 22815063/2000000, 115829553/10000000, ⟨260835138652754, 260835138652754, 66389819/2000000, 165974549/5000000, 66389819/2000000, 69045019/2000000⟩⟩,
⟨107254, 136347, 2316591/200000, 23645917/2000000, ⟨231339638729957, 231339638729957, 330749079/10000000, 165374541/5000000, 330749079/10000000, 344025079/10000000⟩⟩,
⟨136347, 173331, 59114791/5000000, 24125917/2000000, ⟨205179858087490, 205179858087490, 329549079/10000000, 164774541/5000000, 329549079/10000000, 342825079/10000000⟩⟩,
⟨173331, 220347, 60314791/5000000, 12302959/1000000, ⟨181978162461745, 181978162461745, 328349077/10000000, 8208727/250000, 328349077/10000000, 341625077/10000000⟩⟩,
⟨220347, 280116, 123029587/10000000, 15678699/1250000, ⟨161400133036964, 161400133036964, 13085963/400000, 163574539/5000000, 13085963/400000, 13617003/400000⟩⟩,
⟨280116, 328719, 125429589/10000000, 127029587/10000000, ⟨148991139899507, 148991139899507, 163174539/5000000, 326349081/10000000, 163174539/5000000, 169812539/5000000⟩⟩,
⟨328719, 385755, 7939349/625000, 128629579/10000000, ⟨137536213754292, 137536213754292, 162774541/5000000, 65109817/2000000, 162774541/5000000, 169412541/5000000⟩⟩,
⟨385755, 452688, 16078697/1250000, 65114793/5000000, ⟨126961883109653, 126961883109653, 324749079/10000000, 162374541/5000000, 324749079/10000000, 338025079/10000000⟩⟩,
⟨452688, 531235, 130229583/10000000, 131829599/10000000, ⟨117200511254914, 117200511254914, 20246817/625000, 12957963/400000, 20246817/625000, 21076567/625000⟩⟩,
⟨531235, 623410, 32957399/2500000, 66714799/5000000, ⟨108189711870430, 108189711870430, 20196817/625000, 12925963/400000, 20196817/625000, 21026567/625000⟩⟩,
⟨623410, 792509, 26685919/2000000, 135829593/10000000, ⟨95955692701886, 95955692701886, 12877963/400000, 160974539/5000000, 12877963/400000, 13409003/400000⟩⟩,
⟨792509, 1007477, 13582959/1000000, 138229599/10000000, ⟨85105039233552, 85105039233552, 20046817/625000, 12829963/400000, 20046817/625000, 20876567/625000⟩⟩,
⟨1007477, 1280754, 34557399/2500000, 140629597/10000000, ⟨75481406821205, 75481406821205, 319549073/10000000, 79887269/2500000, 319549073/10000000, 332825073/10000000⟩⟩,
⟨1280754, 1628158, 70314797/5000000, 178787/12500, ⟨66945990671163, 66945990671163, 19896817/625000, 12733963/400000, 19896817/625000, 20726567/625000⟩⟩,
⟨1628158, 2069794, 143029597/10000000, 72714799/5000000, ⟨59375774082579, 59375774082579, 317149073/10000000, 79287269/2500000, 317149073/10000000, 330425073/10000000⟩⟩,
⟨2069794, 2631224, 29085919/2000000, 73914799/5000000, ⟨52661586117183, 52661586117183, 19746817/625000, 12637963/400000, 19746817/625000, 20576567/625000⟩⟩,
⟨2631224, 3344942, 29565919/2000000, 150229601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3344942, 4252255, 75114799/5000000, 152629601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4252255, 5405675, 76314799/5000000, 193787/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5405675, 6871960, 155029597/10000000, 157429601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6871960, 9463567, 78714799/5000000, 160629601/10000000, ⟨27768052119104, 27768052119104, 309549071/10000000, 154774537/5000000, 309549071/10000000, 322825071/10000000⟩⟩,
⟨9463567, 13032541, 80314799/5000000, 163829601/10000000, ⟨23662373022750, 23662373022750, 307949071/10000000, 153974537/5000000, 307949071/10000000, 321225071/10000000⟩⟩,
⟨13032541, 17947475, 81914799/5000000, 167029601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨17947475, 24715966, 83514799/5000000, 170229601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨24715966, 35552181, 85114799/5000000, 86932561/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨35552181, 64550601, 173865119/10000000, 179829601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨64550601, 232165259, 89914799/5000000, 192629601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨232165259, 2013136921, 96314799/5000000, 214229601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2013136921, 128984747772, 107114799/5000000, 255829601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨128984747772, 865091372301252, 127914799/5000000, 85984641/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨194931937/5000000,[]⟩,⟨173865121/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2705 bins3 (restrictWindow PackedActualS8Row222.row (447/2) (224)) (224) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1)) (.split (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job8 entry :=
  priceJob pe _ _ _ 224 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 32).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row222.row 222 224) 224 entry=true
    exact (windowNode PackedActualS8Row222.row (222) (223) (224) entry (.split (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1)) (.split (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3)) (by decide +kernel) (windowNode PackedActualS8Row222.row (222) (445/2) (223) entry (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row222.row (223) (447/2) (224) entry (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon222J8K60End65MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon222J8K66End71MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨953/3200, 959/3200, 481214347029/250000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨59176986050395056, 852739308946346, 38619309/1000000, 386193093/10000000, 85948687/2500000, 395232061/10000000⟩, ⟨31636560, 31636560, 86349119/5000000, 172698241/10000000, 86349119/5000000, 92987119/5000000⟩, 0, 1/20, 3289287517314046231568009713604809826073927834063495853969403928927/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2565, 3010, 4906071/625000, 16019391/2000000, ⟨1078622795768177, 852739308946347, 346144613/10000000, 43268077/1250000, 85948687/2500000, 359310941/10000000⟩⟩,
⟨3010, 3827, 10012119/1250000, 41249183/5000000, ⟨956585098375040, 852739308946347, 344943907/10000000, 34494391/1000000, 85948687/2500000, 71633563/2000000⟩⟩,
⟨3827, 4865, 82498363/10000000, 84898221/10000000, ⟨848421020337683, 848421020337683, 17187199/500000, 343743983/10000000, 17187199/500000, 17850999/500000⟩⟩,
⟨4865, 6002, 42449109/5000000, 43499241/5000000, ⟨763844308062174, 763844308062174, 342693849/10000000, 85673463/2500000, 342693849/10000000, 355969849/10000000⟩⟩,
⟨6002, 7258, 86998479/10000000, 88898597/10000000, ⟨694615324395499, 694615324395499, 21358987/625000, 68348759/2000000, 21358987/625000, 22188737/625000⟩⟩,
⟨7258, 9227, 44449297/5000000, 45649447/5000000, ⟨616059390694676, 616059390694676, 340543643/10000000, 170271823/5000000, 340543643/10000000, 353819643/10000000⟩⟩,
⟨9227, 11730, 91298891/10000000, 93699051/10000000, ⟨546391376269837, 546391376269837, 67868713/2000000, 21208973/625000, 67868713/2000000, 70523913/2000000⟩⟩,
⟨11730, 14911, 11712381/1250000, 48049273/5000000, ⟨484617906525111, 484617906525111, 338143817/10000000, 16907191/500000, 338143817/10000000, 351419817/10000000⟩⟩,
⟨14911, 18956, 96098543/10000000, 98498759/10000000, ⟨429812945937967, 429812945937967, 336943711/10000000, 168471857/5000000, 336943711/10000000, 350219711/10000000⟩⟩,
⟨18956, 24098, 24624689/2500000, 100898843/10000000, ⟨381208295047631, 381208295047631, 335743669/10000000, 41967959/1250000, 335743669/10000000, 349019669/10000000⟩⟩,
⟨24098, 30635, 2522471/250000, 51649493/5000000, ⟨338099010669113, 338099010669113, 334543597/10000000, 836359/25000, 334543597/10000000, 347819597/10000000⟩⟩,
⟨30635, 38945, 103298983/10000000, 52849529/5000000, ⟨299865835451402, 299865835451402, 333343561/10000000, 83335891/2500000, 333343561/10000000, 346619561/10000000⟩⟩,
⟨38945, 49509, 21139811/2000000, 108099099/10000000, ⟨265956595600972, 265956595600972, 332143541/10000000, 41517943/1250000, 332143541/10000000, 345419541/10000000⟩⟩,
⟨49509, 59868, 13512387/1250000, 859367/78125, ⟨241855221125570, 241855221125570, 331193603/10000000, 165596803/5000000, 331193603/10000000, 344469603/10000000⟩⟩,
⟨59868, 73859, 109998973/10000000, 112099133/10000000, ⟨217746473744699, 217746473744699, 82535881/2500000, 330143527/10000000, 82535881/2500000, 85854881/2500000⟩⟩,
⟨73859, 89997, 11209913/1000000, 57037659/5000000, ⟨197259907860487, 197259907860487, 41144429/1250000, 65831087/2000000, 41144429/1250000, 42803929/1250000⟩⟩,
⟨89997, 110185, 22815063/2000000, 58049581/5000000, ⟨178275475831658, 178275475831658, 328143509/10000000, 41017939/1250000, 328143509/10000000, 341419509/10000000⟩⟩,
⟨110185, 140073, 116099159/10000000, 118499191/10000000, ⟨158115930135146, 158115930135146, 65388699/2000000, 163471749/5000000, 65388699/2000000, 68043899/2000000⟩⟩,
⟨140073, 164377, 29624797/2500000, 6004959/500000, ⟨145959483302835, 145959483302835, 652287/20000, 326143503/10000000, 652287/20000, 678839/20000⟩⟩,
⟨164377, 192898, 120099177/10000000, 12169917/1000000, ⟨134737653553153, 134737653553153, 65068701/2000000, 81335877/2500000, 65068701/2000000, 67723901/2000000⟩⟩,
⟨192898, 226368, 121699167/10000000, 61649587/5000000, ⟨124378502994013, 124378502994013, 324543503/10000000, 162271753/5000000, 324543503/10000000, 337819503/10000000⟩⟩,
⟨226368, 265646, 123299171/10000000, 39031/3125, ⟨114815679889390, 114815679889390, 32374349/1000000, 323743493/10000000, 32374349/1000000, 33701949/1000000⟩⟩,
⟨265646, 311738, 124899197/10000000, 25299837/2000000, ⟨105988310627373, 105988310627373, 161471749/5000000, 322943501/10000000, 161471749/5000000, 168109749/5000000⟩⟩,
⟨311738, 396297, 63249591/5000000, 64449597/5000000, ⟨94003159327959, 94003159327959, 160871747/5000000, 321743497/10000000, 160871747/5000000, 167509747/5000000⟩⟩,
⟨396297, 503792, 128899191/10000000, 131299189/10000000, ⟨83373341702434, 83373341702434, 40067937/1250000, 320543499/10000000, 40067937/1250000, 41727437/1250000⟩⟩,
⟨503792, 640445, 65649593/5000000, 133699187/10000000, ⟨73945529404683, 73945529404683, 319343497/10000000, 638687/20000, 319343497/10000000, 332619497/10000000⟩⟩,
⟨640445, 814166, 8356199/625000, 136099197/10000000, ⟨65583767484144, 65583767484144, 79535873/2500000, 63628699/2000000, 79535873/2500000, 82854873/2500000⟩⟩,
⟨814166, 1035008, 68049597/5000000, 138499199/10000000, ⟨58167579082331, 58167579082331, 316943491/10000000, 158471747/5000000, 316943491/10000000, 330219491/10000000⟩⟩,
⟨1035008, 1315753, 34624799/2500000, 70449599/5000000, ⟨51590015437960, 51590015437960, 315743491/10000000, 157871747/5000000, 315743491/10000000, 329019491/10000000⟩⟩,
⟨1315753, 1672650, 28179839/2000000, 143299199/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1672650, 2126355, 35824799/2500000, 45531/3125, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2126355, 2703127, 145699197/10000000, 46281/3125, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2703127, 3722551, 148099197/10000000, 151299199/10000000, ⟨30671323318093, 30671323318093, 310543491/10000000, 155271747/5000000, 310543491/10000000, 323819491/10000000⟩⟩,
⟨3722551, 5126429, 37824799/2500000, 48281/3125, ⟨26136375972886, 26136375972886, 30894349/1000000, 308943493/10000000, 30894349/1000000, 32221949/1000000⟩⟩,
⟨5126429, 7059748, 154499197/10000000, 157699201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7059748, 9722175, 78849599/5000000, 160899201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9722175, 13388678, 80449599/5000000, 164099201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨13388678, 19973560, 82049599/5000000, 168099201/10000000, ⟨13241131633810, 13241131633810, 30214349/1000000, 302143493/10000000, 30214349/1000000, 31541949/1000000⟩⟩,
⟨19973560, 29797051, 84049599/5000000, 172099201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨29797051, 52164878, 86049599/5000000, 177699201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨52164878, 187618274, 88849599/5000000, 190499201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨187618274, 1762360604, 95249599/5000000, 212899201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1762360604, 112917127314, 106449599/5000000, 254499201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨112917127314, 852739308946346, 127249599/5000000, 343794751/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨386193093/10000000,[]⟩,⟨172698241/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2565 bins0 (restrictWindow PackedActualS8Row222.row (222) (445/2)) (445/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨64494073906277968, 921391598316470, 48381687/1250000, 387053499/10000000, 344569061/10000000, 198044137/5000000⟩, ⟨32891341, 32891341, 86543599/5000000, 173087201/10000000, 86543599/5000000, 93181599/5000000⟩, 0, 1/20, 276928657046664787806646715131896220609045140422821765279942047521/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2611, 3064, 19668721/2500000, 80274767/10000000, ⟨1165132805582007, 921391598316471, 346916113/10000000, 86729029/2500000, 344569061/10000000, 360082829/10000000⟩⟩,
⟨3064, 3895, 20068691/2500000, 82674491/10000000, ⟨1033394343323593, 921391598316471, 345716251/10000000, 172858127/5000000, 344569061/10000000, 358940371/10000000⟩⟩,
⟨3895, 4952, 10334311/1250000, 8507547/1000000, ⟨916493718952574, 916493718952574, 172257881/5000000, 68903153/2000000, 172257881/5000000, 178895881/5000000⟩⟩,
⟨4952, 6002, 85075467/10000000, 43499241/5000000, ⟨832476179423849, 832476179423849, 21472141/625000, 343554259/10000000, 21472141/625000, 22301891/625000⟩⟩,
⟨6002, 7387, 86998479/10000000, 89074771/10000000, ⟨750387794606376, 750387794606376, 342516111/10000000, 171258057/5000000, 342516111/10000000, 355792111/10000000⟩⟩,
⟨7387, 9391, 5567173/625000, 714649/78125, ⟨665524259183743, 665524259183743, 341315961/10000000, 85328991/2500000, 341315961/10000000, 354591961/10000000⟩⟩,
⟨9391, 11939, 91475069/10000000, 46937829/5000000, ⟨590249781313824, 590249781313824, 85028917/2500000, 340115671/10000000, 85028917/2500000, 88347917/2500000⟩⟩,
⟨11939, 15177, 18775131/2000000, 48137683/5000000, ⟨523512244467964, 523512244467964, 169457907/5000000, 338915817/10000000, 169457907/5000000, 176095907/5000000⟩⟩,
⟨15177, 19294, 96275363/10000000, 12334437/1250000, ⟨464310680531622, 464310680531622, 337715749/10000000, 42214469/1250000, 337715749/10000000, 350991749/10000000⟩⟩,
⟨19294, 24528, 98675493/10000000, 25268927/2500000, ⟨411802275609470, 411802275609470, 336515643/10000000, 168257823/5000000, 336515643/10000000, 349791643/10000000⟩⟩,
⟨24528, 31182, 20215141/2000000, 25868991/2500000, ⟨365231163955755, 365231163955755, 167657757/5000000, 335315517/10000000, 167657757/5000000, 174295757/5000000⟩⟩,
⟨31182, 39640, 103475961/10000000, 105875941/10000000, ⟨323931355277741, 323931355277741, 167057763/5000000, 334115529/10000000, 167057763/5000000, 173695763/5000000⟩⟩,
⟨39640, 50392, 52937969/5000000, 108275879/10000000, ⟨287302240806403, 287302240806403, 332915557/10000000, 8322889/250000, 332915557/10000000, 346191557/10000000⟩⟩,
⟨50392, 59874, 27068969/2500000, 54999989/5000000, ⟨263572851113811, 263572851113811, 83013377/2500000, 332053511/10000000, 83013377/2500000, 86332377/2500000⟩⟩,
⟨59874, 75176, 4399999/400000, 898207/80000, ⟨235223227166763, 235223227166763, 330915559/10000000, 165457781/5000000, 330915559/10000000, 344191559/10000000⟩⟩,
⟨75176, 89997, 3508621/312500, 57037659/5000000, ⟨214983829447916, 214983829447916, 165007919/5000000, 330015841/10000000, 165007919/5000000, 171645919/5000000⟩⟩,
⟨89997, 112150, 22815063/2000000, 116275927/10000000, ⟨192583986322924, 192583986322924, 328915533/10000000, 20557221/625000, 328915533/10000000, 342191533/10000000⟩⟩,
⟨112150, 142571, 29068981/2500000, 29668989/2500000, ⟨170806428977542, 170806428977542, 327715519/10000000, 163857761/5000000, 327715519/10000000, 340991519/10000000⟩⟩,
⟨142571, 167309, 118675953/10000000, 60137989/5000000, ⟨157674026838987, 157674026838987, 326915507/10000000, 32691551/1000000, 326915507/10000000, 340191507/10000000⟩⟩,
⟨167309, 196339, 4811039/400000, 60937991/5000000, ⟨145551445745888, 145551445745888, 163057753/5000000, 326115509/10000000, 163057753/5000000, 169695753/5000000⟩⟩,
⟨196339, 230406, 121875979/10000000, 7717249/625000, ⟨134360904491841, 134360904491841, 65063101/2000000, 81328877/2500000, 65063101/2000000, 67718301/2000000⟩⟩,
⟨230406, 270384, 123475981/10000000, 62537993/5000000, ⟨124030734807017, 124030734807017, 20282219/625000, 324515507/10000000, 20282219/625000, 21111969/625000⟩⟩,
⟨270384, 317299, 125075983/10000000, 31669/2500, ⟨114494719972453, 114494719972453, 323715497/10000000, 647431/20000, 323715497/10000000, 336991497/10000000⟩⟩,
⟨317299, 403366, 126675997/10000000, 64537999/5000000, ⟨101547717631917, 101547717631917, 161257749/5000000, 322515501/10000000, 161257749/5000000, 167895749/5000000⟩⟩,
⟨403366, 512778, 25815199/2000000, 8217249/625000, ⟨90064806206363, 90064806206363, 20082219/625000, 321315507/10000000, 20082219/625000, 20911969/625000⟩⟩,
⟨512778, 651869, 131475981/10000000, 133875991/10000000, ⟨79880292549451, 79880292549451, 320115501/10000000, 20007219/625000, 320115501/10000000, 333391501/10000000⟩⟩,
⟨651869, 828688, 33468997/2500000, 17034499/1250000, ⟨70847460207191, 70847460207191, 318915501/10000000, 19932219/625000, 318915501/10000000, 332191501/10000000⟩⟩,
⟨828688, 1053469, 136275989/10000000, 17334499/1250000, ⟨62836057838565, 62836057838565, 635431/20000, 317715503/10000000, 635431/20000, 661983/20000⟩⟩,
⟨1053469, 1339222, 138675989/10000000, 35268999/2500000, ⟨55730574936440, 55730574936440, 316515499/10000000, 158257751/5000000, 316515499/10000000, 329791499/10000000⟩⟩,
⟨1339222, 1702485, 141075993/10000000, 143475997/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1702485, 2164283, 71737997/5000000, 72937999/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2164283, 2751343, 29175199/2000000, 148275999/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2751343, 3788951, 37068999/2500000, 151475999/10000000, ⟨33132966127705, 33132966127705, 311315497/10000000, 622631/20000, 311315497/10000000, 324591497/10000000⟩⟩,
⟨3788951, 5217870, 37868999/2500000, 38669/2500, ⟨28234050267138, 28234050267138, 309715497/10000000, 619431/20000, 309715497/10000000, 322991497/10000000⟩⟩,
⟨5217870, 7185674, 154675997/10000000, 39469/2500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7185674, 9895592, 157875997/10000000, 161076001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9895592, 13627494, 80537999/5000000, 164276001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨13627494, 20329833, 82137999/5000000, 168276001/10000000, ⟨14303848623783, 14303848623783, 37864437/1250000, 302915499/10000000, 37864437/1250000, 39523937/1250000⟩⟩,
⟨20329833, 30328547, 84137999/5000000, 172276001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨30328547, 53095354, 86137999/5000000, 177876001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨53095354, 190964861, 88937999/5000000, 190676001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨190964861, 1793796212, 95337999/5000000, 213076001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1793796212, 114931254545, 106537999/5000000, 254676001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨114931254545, 921391598316470, 127337999/5000000, 43071133/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨387053499/10000000,[]⟩,⟨173087201/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2611 bins1 (restrictWindow PackedActualS8Row222.row (445/2) (223)) (223) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨70288905310017512, 995570942422212, 193956951/5000000, 77582781/2000000, 345343373/10000000, 99236121/2500000⟩, ⟨34195889, 34195889, 86738079/5000000, 173476161/10000000, 86738079/5000000, 93376079/5000000⟩, 0, 1/20, 2331492175432936681869883408172970494185846172995323340390631863319/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2657, 3378, 9856191/1250000, 10156299/1250000, ⟨1209363778550092, 995570942422213, 347288707/10000000, 34728871/1000000, 345343373/10000000, 360475289/10000000⟩⟩,
⟨3378, 4295, 81250389/10000000, 8365207/1000000, ⟨1072519496220930, 995570942422213, 86521967/2500000, 346087871/10000000, 345343373/10000000, 359330439/10000000⟩⟩,
⟨4295, 5460, 83652067/10000000, 43026021/5000000, ⟨951240775388534, 951240775388534, 172443941/5000000, 68977577/2000000, 172443941/5000000, 179081941/5000000⟩⟩,
⟨5460, 6941, 86052039/10000000, 88452013/10000000, ⟨843676121349363, 843676121349363, 42960987/1250000, 343687899/10000000, 42960987/1250000, 44620487/1250000⟩⟩,
⟨6941, 8824, 8845201/1000000, 90852307/10000000, ⟨748262584878603, 748262584878603, 342487749/10000000, 42810969/1250000, 342487749/10000000, 355763749/10000000⟩⟩,
⟨8824, 11218, 5678269/625000, 93252751/10000000, ⟨663634662584876, 663634662584876, 42660941/1250000, 341287531/10000000, 42660941/1250000, 44320441/1250000⟩⟩,
⟨11218, 14260, 23313187/2500000, 47826069/5000000, ⟨588609160663324, 588609160663324, 170043917/5000000, 340087837/10000000, 170043917/5000000, 176681917/5000000⟩⟩,
⟨14260, 18129, 19130427/2000000, 98052683/10000000, ⟨522035280950196, 522035280950196, 338887561/10000000, 84721891/2500000, 338887561/10000000, 352163561/10000000⟩⟩,
⟨18129, 23046, 2451317/250000, 25113119/2500000, ⟨463008539311591, 463008539311591, 67537533/2000000, 84421917/2500000, 67537533/2000000, 70192733/2000000⟩⟩,
⟨23046, 29298, 100452473/10000000, 102852747/10000000, ⟨410646184795726, 410646184795726, 336487529/10000000, 84121883/2500000, 336487529/10000000, 349763529/10000000⟩⟩,
⟨29298, 37245, 12856593/1250000, 105252731/10000000, ⟨364210775213793, 364210775213793, 335287537/10000000, 16764377/500000, 335287537/10000000, 348563537/10000000⟩⟩,
⟨37245, 47348, 13156591/1250000, 67283/6250, ⟨323024869819505, 323024869819505, 334087503/10000000, 167043753/5000000, 334087503/10000000, 347363503/10000000⟩⟩,
⟨47348, 59868, 107652797/10000000, 859367/78125, ⟨287269424670453, 287269424670453, 66582883/2000000, 166457209/5000000, 66582883/2000000, 69238083/2000000⟩⟩,
⟨59868, 70634, 109998973/10000000, 11165267/1000000, ⟨264472109380432, 264472109380432, 20755473/625000, 332087571/10000000, 20755473/625000, 21585223/625000⟩⟩,
⟨70634, 89794, 111652667/10000000, 891037/78125, ⟨234564951375961, 234564951375961, 66177507/2000000, 165443769/5000000, 66177507/2000000, 68832707/2000000⟩⟩,
⟨89794, 114151, 114052733/10000000, 14556597/1250000, ⟨208040035590352, 208040035590352, 65937503/2000000, 164843759/5000000, 65937503/2000000, 68592703/2000000⟩⟩,
⟨114151, 145114, 116452773/10000000, 118852751/10000000, ⟨184515189211296, 184515189211296, 41060941/1250000, 328487531/10000000, 41060941/1250000, 42720441/1250000⟩⟩,
⟨145114, 170293, 29713187/2500000, 120452759/10000000, ⟨170328915568948, 170328915568948, 327687523/10000000, 163843763/5000000, 327687523/10000000, 340963523/10000000⟩⟩,
⟨170293, 199841, 30113189/2500000, 4882111/400000, ⟨157233282994075, 157233282994075, 65377503/2000000, 163443759/5000000, 65377503/2000000, 68032703/2000000⟩⟩,
⟨199841, 234516, 30513193/2500000, 15456599/1250000, ⟨145144485603839, 145144485603839, 326087507/10000000, 32608751/1000000, 326087507/10000000, 339363507/10000000⟩⟩,
⟨234516, 275207, 123652789/10000000, 12525279/1000000, ⟨133985265608363, 133985265608363, 81321877/2500000, 325287511/10000000, 81321877/2500000, 84640877/2500000⟩⟩,
⟨275207, 322958, 125252787/10000000, 126852777/10000000, ⟨123684066653684, 123684066653684, 162243757/5000000, 324487517/10000000, 162243757/5000000, 168881757/5000000⟩⟩,
⟨322958, 410561, 63426387/5000000, 129252799/10000000, ⟨109697803916565, 109697803916565, 323287503/10000000, 161643753/5000000, 323287503/10000000, 336563503/10000000⟩⟩,
⟨410561, 521925, 32313199/2500000, 131652793/10000000, ⟨97293254206722, 97293254206722, 161043753/5000000, 322087509/10000000, 161043753/5000000, 167681753/5000000⟩⟩,
⟨521925, 663497, 13165279/1000000, 67026399/5000000, ⟨86291356833497, 86291356833497, 20055469/625000, 320887507/10000000, 20055469/625000, 20885219/625000⟩⟩,
⟨663497, 843470, 26810559/2000000, 68226399/5000000, ⟨76533567773843, 76533567773843, 19980469/625000, 319687507/10000000, 19980469/625000, 20810219/625000⟩⟩,
⟨843470, 1072260, 27290559/2000000, 138852793/10000000, ⟨67879201838746, 67879201838746, 159243753/5000000, 318487509/10000000, 159243753/5000000, 165881753/5000000⟩⟩,
⟨1072260, 1363110, 13885279/1000000, 35313199/2500000, ⟨60203442813060, 60203442813060, 63457501/2000000, 79321877/2500000, 63457501/2000000, 66112701/2000000⟩⟩,
⟨1363110, 1732853, 141252793/10000000, 143652799/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1732853, 2202888, 35913199/2500000, 146052799/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2202888, 2800420, 36513199/2500000, 148452801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2800420, 3856536, 74226399/5000000, 151652801/10000000, ⟨35792174550566, 35792174550566, 156043751/5000000, 62417501/2000000, 156043751/5000000, 162681751/5000000⟩⟩,
⟨3856536, 5310943, 75826399/5000000, 154852801/10000000, ⟨30500078661886, 30500078661886, 155243751/5000000, 62097501/2000000, 155243751/5000000, 161881751/5000000⟩⟩,
⟨5310943, 7313847, 77426399/5000000, 158052801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7313847, 10072102, 79026399/5000000, 161252801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨10072102, 13870571, 80626399/5000000, 164452801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨13870571, 20692461, 82226399/5000000, 168452801/10000000, ⟨15451857947900, 15451857947900, 151843751/5000000, 60737501/2000000, 151843751/5000000, 158481751/5000000⟩⟩,
⟨20692461, 30869524, 84226399/5000000, 172452801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨30869524, 58543463, 86226399/5000000, 178852801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨58543463, 210559746, 89426399/5000000, 191652801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨210559746, 1977857450, 95826399/5000000, 214052801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1977857450, 126724338331, 107026399/5000000, 255652801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨126724338331, 995570942422212, 127826399/5000000, 21583961/625000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨77582781/2000000,[]⟩,⟨173476161/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2657 bins2 (restrictWindow PackedActualS8Row222.row (223) (447/2)) (447/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨76604405807269872, 1075722313082148, 97193577/2500000, 388774311/10000000, 173058843/5000000, 198900347/5000000⟩, ⟨35552178, 35552178, 86932559/5000000, 173865121/10000000, 86932559/5000000, 93570559/5000000⟩, 0, 1/20, 1962908361336191041707664581689967277609384613714912584758398095931/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2705, 3439, 7902857/1000000, 40714681/5000000, ⟨1306284159160331, 1075722313082149, 87014907/2500000, 348059631/10000000, 173058843/5000000, 361246577/10000000⟩⟩,
⟨3439, 4371, 81429359/10000000, 5239217/625000, ⟨1158679558054297, 1075722313082149, 346860573/10000000, 10839393/312500, 173058843/5000000, 180051647/5000000⟩⟩,
⟨4371, 5557, 83827469/10000000, 43114069/5000000, ⟨1027622370340215, 1027622370340215, 4320753/125000, 345660243/10000000, 4320753/125000, 4486703/125000⟩⟩,
⟨5557, 7065, 17245627/2000000, 22157271/2500000, ⟨911376162418349, 911376162418349, 344459767/10000000, 34445977/1000000, 344459767/10000000, 357735767/10000000⟩⟩,
⟨7065, 8981, 88629081/10000000, 91028667/10000000, ⟨808335030513197, 808335030513197, 42907497/1250000, 343259979/10000000, 42907497/1250000, 44566997/1250000⟩⟩,
⟨8981, 11418, 11378583/1250000, 18685893/2000000, ⟨716900245194018, 716900245194018, 342059577/10000000, 17102979/500000, 342059577/10000000, 355335577/10000000⟩⟩,
⟨11418, 14515, 46714731/5000000, 4791469/500000, ⟨635836168152231, 635836168152231, 340859619/10000000, 170429811/5000000, 340859619/10000000, 354135619/10000000⟩⟩,
⟨14515, 18452, 95829377/10000000, 49114641/5000000, ⟨563938864193037, 563938864193037, 84914917/2500000, 339659671/10000000, 84914917/2500000, 88233917/2500000⟩⟩,
⟨18452, 23457, 98229279/10000000, 25157311/2500000, ⟨500169856005627, 500169856005627, 338459687/10000000, 33845969/1000000, 338459687/10000000, 351735687/10000000⟩⟩,
⟨23457, 29820, 100629241/10000000, 103029347/10000000, ⟨443608571102476, 443608571102476, 67451927/2000000, 168629819/5000000, 67451927/2000000, 70107127/2000000⟩⟩,
⟨29820, 37909, 3219667/312500, 329467/31250, ⟨393443689588928, 393443689588928, 336059589/10000000, 42007449/1250000, 336059589/10000000, 349335589/10000000⟩⟩,
⟨37909, 48192, 105429437/10000000, 21565897/2000000, ⟨348952467119334, 348952467119334, 334859567/10000000, 33485957/1000000, 334859567/10000000, 348135567/10000000⟩⟩,
⟨48192, 59868, 53914741/5000000, 859367/78125, ⟨313080755581778, 313080755581778, 333774821/10000000, 41721853/1250000, 333774821/10000000, 347050821/10000000⟩⟩,
⟨59868, 71894, 109998973/10000000, 55914741/5000000, ⟨285698147643762, 285698147643762, 20803723/625000, 332859571/10000000, 20803723/625000, 21633473/625000⟩⟩,
⟨71894, 89997, 111829479/10000000, 57037659/5000000, ⟨255352275264255, 255352275264255, 6634733/200000, 331736653/10000000, 6634733/200000, 6900253/200000⟩⟩,
⟨89997, 107254, 22815063/2000000, 115829553/10000000, ⟨233909036078768, 233909036078768, 330859533/10000000, 20678721/625000, 330859533/10000000, 344135533/10000000⟩⟩,
⟨107254, 125864, 2316591/200000, 58714787/5000000, ⟨215925027425547, 215925027425547, 165029761/5000000, 13202381/400000, 165029761/5000000, 171667761/5000000⟩⟩,
⟨125864, 147703, 117429571/10000000, 119029589/10000000, ⟨199323768748259, 199323768748259, 164629757/5000000, 329259517/10000000, 164629757/5000000, 171267757/5000000⟩⟩,
⟨147703, 173331, 59514793/5000000, 24125917/2000000, ⟨183999069588228, 183999069588228, 328459517/10000000, 513218/15625, 328459517/10000000, 341735517/10000000⟩⟩,
⟨173331, 203406, 60314791/5000000, 61114797/5000000, ⟨169852470688478, 169852470688478, 40957439/1250000, 65531903/2000000, 40957439/1250000, 42616939/1250000⟩⟩,
⟨203406, 238699, 122229591/10000000, 30957397/2500000, ⟨156793642162490, 156793642162490, 65371903/2000000, 163429759/5000000, 65371903/2000000, 68027103/2000000⟩⟩,
⟨238699, 280116, 24765917/2000000, 15678699/1250000, ⟨144738740863902, 144738740863902, 326059513/10000000, 81514879/2500000, 326059513/10000000, 339335513/10000000⟩⟩,
⟨280116, 328719, 125429589/10000000, 127029587/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨328719, 417884, 7939349/625000, 129429593/10000000, ⟨118502053628685, 118502053628685, 324059513/10000000, 81014879/2500000, 324059513/10000000, 337335513/10000000⟩⟩,
⟨417884, 531235, 12942959/1000000, 131829599/10000000, ⟨105101861494481, 105101861494481, 32285951/1000000, 322859513/10000000, 32285951/1000000, 33613551/1000000⟩⟩,
⟨531235, 675332, 32957399/2500000, 134229599/10000000, ⟨93216991820734, 93216991820734, 32165951/1000000, 321659513/10000000, 32165951/1000000, 33493551/1000000⟩⟩,
⟨675332, 858515, 33557399/2500000, 34157399/2500000, ⟨82676066226798, 82676066226798, 320459511/10000000, 160229757/5000000, 320459511/10000000, 333735511/10000000⟩⟩,
⟨858515, 1091387, 136629593/10000000, 139029601/10000000, ⟨73327074767473, 73327074767473, 319259509/10000000, 39907439/1250000, 319259509/10000000, 332535509/10000000⟩⟩,
⟨1091387, 1387424, 69514799/5000000, 28285919/2000000, ⟨65035299842029, 65035299842029, 39757439/1250000, 63611903/2000000, 39757439/1250000, 41416939/1250000⟩⟩,
⟨1387424, 1763762, 17678699/1250000, 143829597/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1763762, 2242181, 71914797/5000000, 73114799/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2242181, 2850371, 29245919/2000000, 148629599/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2850371, 3925326, 37157399/2500000, 151829601/10000000, ⟨38664810214956, 38664810214956, 312859509/10000000, 39107439/1250000, 312859509/10000000, 326135509/10000000⟩⟩,
⟨3925326, 5405675, 75914799/5000000, 193787/12500, ⟨32947979152143, 32947979152143, 311259509/10000000, 38907439/1250000, 311259509/10000000, 324535509/10000000⟩⟩,
⟨5405675, 7444305, 155029597/10000000, 197787/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7444305, 10251760, 158229597/10000000, 161429601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨10251760, 14117983, 80714799/5000000, 164629601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨14117983, 21061557, 82314799/5000000, 168629601/10000000, ⟨16692005201741, 16692005201741, 76114877/2500000, 304459511/10000000, 76114877/2500000, 79433877/2500000⟩⟩,
⟨21061557, 31420151, 84314799/5000000, 172629601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨31420151, 59587715, 86314799/5000000, 179029601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨59587715, 214315545, 89514799/5000000, 191829601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨214315545, 2013136921, 95914799/5000000, 214229601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2013136921, 128984747772, 107114799/5000000, 255829601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨128984747772, 1075722313082148, 127914799/5000000, 346117689/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨388774311/10000000,[]⟩,⟨173865121/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2705 bins3 (restrictWindow PackedActualS8Row222.row (447/2) (224)) (224) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1)) (.split (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job8 entry :=
  priceJob pe _ _ _ 224 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 32).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row222.row 222 224) 224 entry=true
    exact (windowNode PackedActualS8Row222.row (222) (223) (224) entry (.split (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1)) (.split (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3)) (by decide +kernel) (windowNode PackedActualS8Row222.row (222) (445/2) (223) entry (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row222.row (223) (447/2) (224) entry (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon222J8K66End71MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon222J8K6End11MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨893/3200, 899/3200, 1964048124679/1000000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨174649780972592704, 97900718053598, 39701559/1000000, 397015593/10000000, 80537437/2500000, 638559/16000⟩, ⟨333382154, 2565, 98123999/5000000, 196248001/10000000, 4906071/625000, 131301/10000⟩, 0, 1/20, 377634297435732550691644053674969766090130702514107020845603613289/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2565, 3827, 4906071/625000, 41249183/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3827, 5709, 82498363/10000000, 86497993/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5709, 8517, 8649799/1000000, 22624549/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨8517, 12707, 90498193/10000000, 18899817/2000000, ⟨1549339275696207, 97900718053599, 10930189/312500, 349766051/10000000, 80537437/2500000, 18033549/500000⟩⟩,
⟨12707, 18956, 47249541/5000000, 98498759/10000000, ⟨1268512336929834, 97900718053599, 347766211/10000000, 173883107/5000000, 80537437/2500000, 358914881/10000000⟩⟩,
⟨18956, 26105, 24624689/2500000, 101698823/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨26105, 35951, 5084941/500000, 104899123/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨35951, 49509, 1311239/125000, 108099099/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨49509, 68180, 13512387/1250000, 111299067/10000000, ⟨668866656948936, 97900718053599, 341366057/10000000, 17068303/500000, 80537437/2500000, 70644093/2000000⟩⟩,
⟨68180, 89997, 13912383/1250000, 57037659/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨89997, 119362, 22815063/2000000, 116899163/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨119362, 151739, 2922479/250000, 59649587/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨151739, 192898, 119299171/10000000, 12169917/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨192898, 245222, 121699167/10000000, 62049597/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨245222, 311738, 124099191/10000000, 25299837/2000000, ⟨312804630181098, 97900718053599, 166882999/5000000, 333766001/10000000, 80537437/2500000, 346309187/10000000⟩⟩,
⟨311738, 396297, 63249591/5000000, 64449597/5000000, ⟨277432702864907, 97900718053599, 166282997/5000000, 332565997/10000000, 80537437/2500000, 345202911/10000000⟩⟩,
⟨396297, 503792, 128899191/10000000, 131299189/10000000, ⟨246060788815487, 97900718053599, 82841499/2500000, 331365999/10000000, 80537437/2500000, 344092503/10000000⟩⟩,
⟨503792, 640445, 65649593/5000000, 133699187/10000000, ⟨218236368162317, 97900718053599, 330165997/10000000, 165083/5000, 80537437/2500000, 171488971/5000000⟩⟩,
⟨640445, 814166, 8356199/625000, 136099197/10000000, ⟨193558195355013, 97900718053599, 41120749/1250000, 65793199/2000000, 80537437/2500000, 34185921/1000000⟩⟩,
⟨814166, 1035008, 68049597/5000000, 138499199/10000000, ⟨171670705530420, 97900718053599, 327765991/10000000, 163882997/5000000, 80537437/2500000, 340736301/10000000⟩⟩,
⟨1035008, 1315753, 34624799/2500000, 70449599/5000000, ⟨152258259468291, 97900718053599, 326565991/10000000, 163282997/5000000, 80537437/2500000, 169804599/5000000⟩⟩,
⟨1315753, 1672650, 28179839/2000000, 143299199/10000000, ⟨135040957269846, 97900718053599, 325365991/10000000, 162682997/5000000, 80537437/2500000, 67695577/2000000⟩⟩,
⟨1672650, 2126355, 35824799/2500000, 45531/3125, ⟨119770581734698, 97900718053599, 324165991/10000000, 162082997/5000000, 80537437/2500000, 84335587/2500000⟩⟩,
⟨2126355, 2703127, 145699197/10000000, 46281/3125, ⟨106226976403193, 97900718053599, 322965991/10000000, 161482997/5000000, 80537437/2500000, 336202571/10000000⟩⟩,
⟨2703127, 3436348, 148099197/10000000, 47031/3125, ⟨94214874958686, 94214874958686, 32176599/1000000, 321765993/10000000, 32176599/1000000, 33504199/1000000⟩⟩,
⟨3436348, 4368455, 150499197/10000000, 152899201/10000000, ⟨83561093024428, 83561093024428, 32056599/1000000, 320565993/10000000, 32056599/1000000, 33384199/1000000⟩⟩,
⟨4368455, 5553394, 76449599/5000000, 48531/3125, ⟨74112045835155, 74112045835155, 31936599/1000000, 319365993/10000000, 31936599/1000000, 33264199/1000000⟩⟩,
⟨5553394, 7059748, 155299197/10000000, 157699201/10000000, ⟨65731485283051, 65731485283051, 31816599/1000000, 318165993/10000000, 31816599/1000000, 33144199/1000000⟩⟩,
⟨7059748, 8974699, 78849599/5000000, 160099201/10000000, ⟨58298596485109, 58298596485109, 31696599/1000000, 316965993/10000000, 31696599/1000000, 33024199/1000000⟩⟩,
⟨8974699, 11409079, 80049599/5000000, 162499201/10000000, ⟨51706215472030, 51706215472030, 31576599/1000000, 315765993/10000000, 31576599/1000000, 32904199/1000000⟩⟩,
⟨11409079, 14503781, 81249599/5000000, 164899201/10000000, ⟨45859300764198, 45859300764198, 31456599/1000000, 314565993/10000000, 31456599/1000000, 32784199/1000000⟩⟩,
⟨14503781, 18437920, 82449599/5000000, 167299201/10000000, ⟨40673550259122, 40673550259122, 31336599/1000000, 313365993/10000000, 31336599/1000000, 32664199/1000000⟩⟩,
⟨18437920, 23439190, 83649599/5000000, 169699201/10000000, ⟨36074203061539, 36074203061539, 31216599/1000000, 312165993/10000000, 31216599/1000000, 32544199/1000000⟩⟩,
⟨23439190, 27506145, 84849599/5000000, 171299201/10000000, ⟨33300686088442, 33300686088442, 31136599/1000000, 311365993/10000000, 31136599/1000000, 32464199/1000000⟩⟩,
⟨27506145, 34967163, 85649599/5000000, 173699201/10000000, ⟨29535059242756, 29535059242756, 31016599/1000000, 310165993/10000000, 31016599/1000000, 32344199/1000000⟩⟩,
⟨34967163, 44451977, 86849599/5000000, 176099201/10000000, ⟨26195247421922, 26195247421922, 30896599/1000000, 308965993/10000000, 30896599/1000000, 32224199/1000000⟩⟩,
⟨44451977, 56509538, 88049599/5000000, 178499201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨56509538, 84302324, 89249599/5000000, 182499201/10000000, ⟨19021653739599, 19021653739599, 30576599/1000000, 305765993/10000000, 30576599/1000000, 31904199/1000000⟩⟩,
⟨84302324, 147585761, 91249599/5000000, 188099201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨147585761, 417552148, 94049599/5000000, 198499201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨417552148, 2629133076, 99249599/5000000, 216899201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2629133076, 75690613979, 108449599/5000000, 250499201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨75690613979, 97900718053598, 125249599/5000000, 322149751/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨397015593/10000000,[]⟩,⟨196248001/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2565 bins0 (restrictWindow PackedActualS8Row222.row (222) (445/2)) (445/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨190806693981392640, 105268068924632, 397900371/10000000, 198950187/5000000, 322875311/10000000, 199984133/5000000⟩, ⟨348448151, 2611, 98344999/5000000, 196690001/10000000, 19668721/2500000, 65804729/5000000⟩, 0, 1/20, 79097055504031300955468020769321949403727296862508394625059574473/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2611, 3895, 19668721/2500000, 82674491/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3895, 5811, 10334311/1250000, 86675081/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5811, 8669, 43337539/5000000, 90675089/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨8669, 12933, 45337543/5000000, 5917211/625000, ⟨1677814595280714, 105268068924633, 87640671/2500000, 350562687/10000000, 322875311/10000000, 361463931/10000000⟩⟩,
⟨12933, 17811, 94675373/10000000, 97875717/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨17811, 24528, 48937857/5000000, 25268927/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨24528, 33779, 20215141/2000000, 104275947/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨33779, 46518, 13034493/1250000, 26868987/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨46518, 64061, 21495189/2000000, 13834489/1250000, ⟨753870501389691, 105268068924633, 21410151/625000, 342562419/10000000, 322875311/10000000, 14174881/400000⟩⟩,
⟨64061, 88220, 110675909/10000000, 113875891/10000000, ⟨642406727041606, 105268068924633, 170481213/5000000, 340962429/10000000, 322875311/10000000, 2823459/80000⟩⟩,
⟨88220, 121491, 7117243/625000, 29268989/2500000, ⟨547421125702155, 105268068924633, 169681197/5000000, 339362397/10000000, 322875311/10000000, 70297101/2000000⟩⟩,
⟨121491, 154446, 117075953/10000000, 119475999/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨154446, 196339, 29868999/2500000, 60937991/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨196339, 249596, 121875979/10000000, 12427599/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨249596, 317299, 124275987/10000000, 31669/2500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨317299, 403366, 126675997/10000000, 64537999/5000000, ⟨300430459872315, 105268068924633, 333362373/10000000, 41670297/1250000, 322875311/10000000, 86498827/2500000⟩⟩,
⟨403366, 512778, 25815199/2000000, 8217249/625000, ⟨266458092588228, 105268068924633, 332162379/10000000, 166081191/5000000, 322875311/10000000, 6897699/200000⟩⟩,
⟨512778, 651869, 131475981/10000000, 133875991/10000000, ⟨236327054758184, 105268068924633, 41370297/1250000, 330962379/10000000, 322875311/10000000, 171885221/5000000⟩⟩,
⟨651869, 828688, 33468997/2500000, 17034499/1250000, ⟨209603283532018, 105268068924633, 41220297/1250000, 329762379/10000000, 322875311/10000000, 342651781/10000000⟩⟩,
⟨828688, 1053469, 136275989/10000000, 17334499/1250000, ⟨185901428345545, 105268068924633, 2628499/80000, 164281189/5000000, 322875311/10000000, 85382237/2500000⟩⟩,
⟨1053469, 1339222, 138675989/10000000, 35268999/2500000, ⟨164879749614784, 105268068924633, 163681187/5000000, 327362377/10000000, 322875311/10000000, 340401929/10000000⟩⟩,
⟨1339222, 1702485, 141075993/10000000, 143475997/10000000, ⟨146235212215538, 105268068924633, 326162373/10000000, 40770297/1250000, 322875311/10000000, 339270711/10000000⟩⟩,
⟨1702485, 2164283, 71737997/5000000, 72937999/5000000, ⟨129698986586424, 105268068924633, 81240593/2500000, 2599699/80000, 322875311/10000000, 169067639/5000000⟩⟩,
⟨2164283, 2751343, 29175199/2000000, 148275999/10000000, ⟨115032680253067, 105268068924633, 80940593/2500000, 2590099/80000, 322875311/10000000, 10531113/312500⟩⟩,
⟨2751343, 3497643, 37068999/2500000, 37669/2500, ⟨102024826999634, 102024826999634, 80640593/2500000, 2580499/80000, 80640593/2500000, 83959593/2500000⟩⟩,
⟨3497643, 4446376, 150675997/10000000, 153076001/10000000, ⟨90487900983219, 90487900983219, 321362371/10000000, 160681187/5000000, 321362371/10000000, 334638371/10000000⟩⟩,
⟨4446376, 5652452, 76537999/5000000, 155476001/10000000, ⟨80255566613158, 80255566613158, 320162371/10000000, 160081187/5000000, 320162371/10000000, 333438371/10000000⟩⟩,
⟨5652452, 7185674, 77737999/5000000, 39469/2500, ⟨71180306162928, 71180306162928, 318962371/10000000, 159481187/5000000, 318962371/10000000, 332238371/10000000⟩⟩,
⟨7185674, 9134783, 157875997/10000000, 160276001/10000000, ⟨63131264658063, 63131264658063, 317762371/10000000, 158881187/5000000, 317762371/10000000, 331038371/10000000⟩⟩,
⟨9134783, 11612585, 80137999/5000000, 162676001/10000000, ⟨55992409127504, 55992409127504, 316562371/10000000, 158281187/5000000, 316562371/10000000, 329838371/10000000⟩⟩,
⟨11612585, 14762489, 81337999/5000000, 165076001/10000000, ⟨49660811643840, 49660811643840, 315362371/10000000, 157681187/5000000, 315362371/10000000, 328638371/10000000⟩⟩,
⟨14762489, 18766801, 82537999/5000000, 167476001/10000000, ⟨44045189452486, 44045189452486, 314162371/10000000, 157081187/5000000, 314162371/10000000, 327438371/10000000⟩⟩,
⟨18766801, 23857280, 83737999/5000000, 169876001/10000000, ⟨39064578521624, 39064578521624, 312962371/10000000, 156481187/5000000, 312962371/10000000, 326238371/10000000⟩⟩,
⟨23857280, 27996778, 84937999/5000000, 171476001/10000000, ⟨36061150632401, 36061150632401, 312162371/10000000, 156081187/5000000, 312162371/10000000, 325438371/10000000⟩⟩,
⟨27996778, 35590880, 85737999/5000000, 173876001/10000000, ⟨31983371577153, 31983371577153, 310962371/10000000, 155481187/5000000, 310962371/10000000, 324238371/10000000⟩⟩,
⟨35590880, 45244876, 86937999/5000000, 176276001/10000000, ⟨28366705874102, 28366705874102, 309762371/10000000, 154881187/5000000, 309762371/10000000, 323038371/10000000⟩⟩,
⟨45244876, 57517511, 88137999/5000000, 178676001/10000000, ⟨25159010980864, 25159010980864, 308562371/10000000, 154281187/5000000, 308562371/10000000, 321838371/10000000⟩⟩,
⟨57517511, 85806043, 89337999/5000000, 182676001/10000000, ⟨20598456061872, 20598456061872, 306562371/10000000, 153281187/5000000, 306562371/10000000, 319838371/10000000⟩⟩,
⟨85806043, 162729520, 91337999/5000000, 189076001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨162729520, 460397129, 94537999/5000000, 199476001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨460397129, 2676029491, 99737999/5000000, 217076001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2676029491, 83457219817, 108537999/5000000, 251476001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨83457219817, 105268068924632, 125737999/5000000, 161437657/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨198950187/5000000,[]⟩,⟨196690001/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2611 bins1 (restrictWindow PackedActualS8Row222.row (445/2) (223)) (223) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨208458288727094624, 113189837168041, 3115509/78125, 79757031/2000000, 323600873/10000000, 80167431/2000000⟩, ⟨364195001, 2657, 98565999/5000000, 197132001/10000000, 9856191/1250000, 26382417/2000000⟩, 0, 1/20, 53015050650986304347810984805960387809764633394222883115993002289/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2657, 3965, 9856191/1250000, 82852613/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3965, 5915, 8285261/1000000, 86852469/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5915, 8824, 43426233/5000000, 90852307/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨8824, 13164, 5678269/625000, 94852413/10000000, ⟨1816875762716911, 113189837168042, 351358947/10000000, 7027179/200000, 323600873/10000000, 362256557/10000000⟩⟩,
⟨13164, 18129, 9485241/1000000, 98052683/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨18129, 24966, 2451317/250000, 101252703/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨24966, 34381, 1012527/100000, 20890519/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨34381, 47348, 6528287/625000, 67283/6250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨47348, 65204, 107652797/10000000, 55426381/5000000, ⟨816360623807560, 113189837168042, 85839693/2500000, 13734351/400000, 323600873/10000000, 355164351/10000000⟩⟩,
⟨65204, 89794, 110852759/10000000, 891037/78125, ⟨695657559945220, 113189837168042, 68351757/2000000, 85439697/2500000, 323600873/10000000, 176862337/5000000⟩⟩,
⟨89794, 123658, 114052733/10000000, 117252751/10000000, ⟨592799814665403, 113189837168042, 340158777/10000000, 17007939/500000, 323600873/10000000, 352277813/10000000⟩⟩,
⟨123658, 157200, 29313187/2500000, 119652743/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨157200, 199841, 5982637/500000, 4882111/400000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨199841, 254048, 30513193/2500000, 124452787/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨254048, 322958, 7778299/625000, 126852777/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨322958, 410561, 63426387/5000000, 129252799/10000000, ⟨325334651047819, 113189837168042, 334158753/10000000, 83539689/2500000, 323600873/10000000, 86696927/2500000⟩⟩,
⟨410561, 521925, 32313199/2500000, 131652793/10000000, ⟨288546039907286, 113189837168042, 83239689/2500000, 332958759/10000000, 323600873/10000000, 69135479/2000000⟩⟩,
⟨521925, 663497, 13165279/1000000, 67026399/5000000, ⟨255917324336056, 113189837168042, 165879377/5000000, 331758757/10000000, 323600873/10000000, 68912589/2000000⟩⟩,
⟨663497, 843470, 26810559/2000000, 68226399/5000000, ⟨226978304726007, 113189837168042, 165279377/5000000, 330558757/10000000, 323600873/10000000, 343444349/10000000⟩⟩,
⟨843470, 1072260, 27290559/2000000, 138852793/10000000, ⟨201311746043790, 113189837168042, 82339689/2500000, 329358759/10000000, 323600873/10000000, 171160797/5000000⟩⟩,
⟨1072260, 1363110, 13885279/1000000, 35313199/2500000, ⟨178547476432266, 113189837168042, 65631751/2000000, 164079379/5000000, 323600873/10000000, 341194661/10000000⟩⟩,
⟨1363110, 1732853, 141252793/10000000, 143652799/10000000, ⟨158357379694989, 113189837168042, 326958753/10000000, 81739689/2500000, 323600873/10000000, 21253971/625000⟩⟩,
⟨1732853, 2202888, 35913199/2500000, 146052799/10000000, ⟨140450393292344, 113189837168042, 325758753/10000000, 81439689/2500000, 323600873/10000000, 338928209/10000000⟩⟩,
⟨2202888, 2800420, 36513199/2500000, 148452801/10000000, ⟨124568312996588, 113189837168042, 10142461/312500, 64911751/2000000, 323600873/10000000, 337788661/10000000⟩⟩,
⟨2800420, 3560031, 74226399/5000000, 94283/6250, ⟨110482191029259, 110482191029259, 323358753/10000000, 80839689/2500000, 323358753/10000000, 336634753/10000000⟩⟩,
⟨3560031, 4525687, 150852797/10000000, 153252801/10000000, ⟨97988906446978, 97988906446978, 10067461/312500, 64431751/2000000, 10067461/312500, 2620584/78125⟩⟩,
⟨4525687, 5753276, 76626399/5000000, 155652801/10000000, ⟨86908361836612, 86908361836612, 10029961/312500, 64191751/2000000, 10029961/312500, 2611209/78125⟩⟩,
⟨5753276, 7313847, 77826399/5000000, 158052801/10000000, ⟨77080803428385, 77080803428385, 9992461/312500, 63951751/2000000, 9992461/312500, 2601834/78125⟩⟩,
⟨7313847, 9297722, 79026399/5000000, 160452801/10000000, ⟨68364539046323, 68364539046323, 9954961/312500, 63711751/2000000, 9954961/312500, 2592459/78125⟩⟩,
⟨9297722, 11819721, 80226399/5000000, 162852801/10000000, ⟨60633907320491, 60633907320491, 9917461/312500, 63471751/2000000, 9917461/312500, 2583084/78125⟩⟩,
⟨11819721, 15025810, 81426399/5000000, 165252801/10000000, ⟨53777452058551, 53777452058551, 9879961/312500, 63231751/2000000, 9879961/312500, 2573709/78125⟩⟩,
⟨15025810, 19101549, 82626399/5000000, 167652801/10000000, ⟨47696320260757, 47696320260757, 9842461/312500, 62991751/2000000, 9842461/312500, 2564334/78125⟩⟩,
⟨19101549, 24282828, 83826399/5000000, 170052801/10000000, ⟨42302841139788, 42302841139788, 9804961/312500, 62751751/2000000, 9804961/312500, 2554959/78125⟩⟩,
⟨24282828, 28496162, 85026399/5000000, 171652801/10000000, ⟨39050444590806, 39050444590806, 9779961/312500, 62591751/2000000, 9779961/312500, 2548709/78125⟩⟩,
⟨28496162, 36225722, 85826399/5000000, 174052801/10000000, ⟨34634637241368, 34634637241368, 9742461/312500, 62351751/2000000, 9742461/312500, 2539334/78125⟩⟩,
⟨36225722, 46051919, 87026399/5000000, 176452801/10000000, ⟨30718167358288, 30718167358288, 9704961/312500, 62111751/2000000, 9704961/312500, 2529959/78125⟩⟩,
⟨46051919, 58543463, 88226399/5000000, 178852801/10000000, ⟨27244570385160, 27244570385160, 9667461/312500, 61871751/2000000, 9667461/312500, 2520584/78125⟩⟩,
⟨58543463, 87336584, 89426399/5000000, 182852801/10000000, ⟨22305967627304, 22305967627304, 9604961/312500, 61471751/2000000, 9604961/312500, 2504959/78125⟩⟩,
⟨87336584, 165632162, 91426399/5000000, 189252801/10000000, ⟨16197456894974, 16197456894974, 9504961/312500, 60831751/2000000, 9504961/312500, 2479959/78125⟩⟩,
⟨165632162, 468609332, 94626399/5000000, 199652801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨468609332, 2723762408, 99826399/5000000, 217252801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2723762408, 84945864304, 108626399/5000000, 251652801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨84945864304, 113189837168041, 125826399/5000000, 80900219/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨79757031/2000000,[]⟩,⟨197132001/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2657 bins2 (restrictWindow PackedActualS8Row222.row (223) (447/2)) (447/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨227742838745829024, 121707744513681, 399669933/10000000, 24979371/625000, 81081609/2500000, 200853021/5000000⟩, ⟨380653473, 2705, 98786999/5000000, 197574001/10000000, 7902857/1000000, 132222843/10000000⟩, 0, 1/20, 5552110113361311871500846720575470520038227150509886454745560041/250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2705, 4035, 7902857/1000000, 83027617/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4035, 6002, 41513807/5000000, 43499241/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6002, 8981, 86998479/10000000, 91028667/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨8981, 13399, 11378583/1250000, 19005871/2000000, ⟨1967471889947577, 121707744513682, 352155257/10000000, 17607763/500000, 81081609/2500000, 181524613/5000000⟩⟩,
⟨13399, 19989, 11878669/1250000, 773667/78125, ⟨1610828095090651, 121707744513682, 175077623/5000000, 350155249/10000000, 81081609/2500000, 18064629/500000⟩⟩,
⟨19989, 27528, 99029373/10000000, 102229591/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨27528, 37909, 25557397/2500000, 329467/31250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨37909, 52206, 105429437/10000000, 108629529/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨52206, 71894, 54314763/5000000, 55914741/5000000, ⟨849372911168002, 121707744513682, 343755193/10000000, 85938799/2500000, 81081609/2500000, 177798739/5000000⟩⟩,
⟨71894, 99008, 111829479/10000000, 115029561/10000000, ⟨723785012460922, 121707744513682, 171077577/5000000, 342155157/10000000, 81081609/2500000, 354155941/10000000⟩⟩,
⟨99008, 136347, 57514779/5000000, 23645917/2000000, ⟨616768146788425, 121707744513682, 340555141/10000000, 42569393/1250000, 81081609/2500000, 352707269/10000000⟩⟩,
⟨136347, 173331, 59114791/5000000, 24125917/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨173331, 220347, 60314791/5000000, 12302959/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨220347, 280116, 123029587/10000000, 15678699/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨280116, 356097, 125429589/10000000, 63914793/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨356097, 452688, 127829583/10000000, 65114793/5000000, ⟨338489529024106, 121707744513682, 334555141/10000000, 41819393/1250000, 81081609/2500000, 347210487/10000000⟩⟩,
⟨452688, 575480, 130229583/10000000, 132629599/10000000, ⟨300213081459740, 121707744513682, 66671027/2000000, 166677569/5000000, 81081609/2500000, 346098839/10000000⟩⟩,
⟨575480, 731578, 33157399/2500000, 135029593/10000000, ⟨266265201214145, 121707744513682, 166077569/5000000, 332155141/10000000, 81081609/2500000, 10780721/312500⟩⟩,
⟨731578, 930018, 13502959/1000000, 68714797/5000000, ⟨236156037230229, 121707744513682, 330955137/10000000, 16547757/500000, 81081609/2500000, 343863159/10000000⟩⟩,
⟨930018, 1182285, 137429591/10000000, 139829597/10000000, ⟨209451579558453, 121707744513682, 2576212/78125, 329755139/10000000, 81081609/2500000, 342739089/10000000⟩⟩,
⟨1182285, 1502979, 69914797/5000000, 71114799/5000000, ⟨185766874157469, 121707744513682, 65711027/2000000, 164277569/5000000, 81081609/2500000, 341610849/10000000⟩⟩,
⟨1502979, 1910661, 28445919/2000000, 180787/12500, ⟨164760427527541, 121707744513682, 163677567/5000000, 327355137/10000000, 81081609/2500000, 340478423/10000000⟩⟩,
⟨1910661, 2428926, 144629597/10000000, 147029599/10000000, ⟨146129395534509, 121707744513682, 65231027/2000000, 163077569/5000000, 81081609/2500000, 339341799/10000000⟩⟩,
⟨2428926, 3087770, 36757399/2500000, 149429599/10000000, ⟨129605149690752, 121707744513682, 64991027/2000000, 162477569/5000000, 81081609/2500000, 338200959/10000000⟩⟩,
⟨3087770, 3925326, 37357399/2500000, 151829601/10000000, ⟨114949441159783, 114949441159783, 161877567/5000000, 323755137/10000000, 161877567/5000000, 168515567/5000000⟩⟩,
⟨3925326, 4990067, 75914799/5000000, 192787/12500, ⟨101951012049889, 101951012049889, 161277567/5000000, 322555137/10000000, 161277567/5000000, 167915567/5000000⟩⟩,
⟨4990067, 6343619, 154229597/10000000, 156629601/10000000, ⟨90422432095692, 90422432095692, 321355133/10000000, 2510587/78125, 321355133/10000000, 334631133/10000000⟩⟩,
⟨6343619, 8064320, 78314799/5000000, 159029601/10000000, ⟨80197504274614, 80197504274614, 160077567/5000000, 320155137/10000000, 160077567/5000000, 166715567/5000000⟩⟩,
⟨8064320, 10251760, 79514799/5000000, 161429601/10000000, ⟨71128805334196, 71128805334196, 159477567/5000000, 318955137/10000000, 159477567/5000000, 166115567/5000000⟩⟩,
⟨10251760, 13032541, 80714799/5000000, 163829601/10000000, ⟨63085591548337, 63085591548337, 158877567/5000000, 317755137/10000000, 158877567/5000000, 165515567/5000000⟩⟩,
⟨13032541, 16567607, 81914799/5000000, 166229601/10000000, ⟨55951899854068, 55951899854068, 158277567/5000000, 316555137/10000000, 158277567/5000000, 164915567/5000000⟩⟩,
⟨16567607, 21061557, 83114799/5000000, 168629601/10000000, ⟨49624882654518, 49624882654518, 315355133/10000000, 2463712/78125, 315355133/10000000, 328631133/10000000⟩⟩,
⟨21061557, 26774486, 84314799/5000000, 171029601/10000000, ⟨44013322958202, 44013322958202, 314155133/10000000, 2454337/78125, 314155133/10000000, 327431133/10000000⟩⟩,
⟨26774486, 31420151, 85514799/5000000, 172629601/10000000, ⟨40629417484670, 40629417484670, 313355133/10000000, 2448087/78125, 313355133/10000000, 326631133/10000000⟩⟩,
⟨31420151, 39942840, 86314799/5000000, 175029601/10000000, ⟨36035060817124, 36035060817124, 312155133/10000000, 2438712/78125, 312155133/10000000, 325431133/10000000⟩⟩,
⟨39942840, 50777301, 87514799/5000000, 177429601/10000000, ⟨31960232006532, 31960232006532, 310955133/10000000, 2429337/78125, 310955133/10000000, 324231133/10000000⟩⟩,
⟨50777301, 64550601, 88714799/5000000, 179829601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨64550601, 96298182, 89914799/5000000, 183829601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨96298182, 168586579, 91914799/5000000, 189429601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨168586579, 476968018, 94714799/5000000, 199829601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨476968018, 3003247379, 99914799/5000000, 218229601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3003247379, 86461062065, 109114799/5000000, 251829601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨86461062065, 121707744513681, 125914799/5000000, 324326439/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨24979371/625000,[]⟩,⟨197574001/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2705 bins3 (restrictWindow PackedActualS8Row222.row (447/2) (224)) (224) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1)) (.split (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job8 entry :=
  priceJob pe _ _ _ 224 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 32).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row222.row 222 224) 224 entry=true
    exact (windowNode PackedActualS8Row222.row (222) (223) (224) entry (.split (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1)) (.split (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3)) (by decide +kernel) (windowNode PackedActualS8Row222.row (222) (445/2) (223) entry (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row222.row (223) (447/2) (224) entry (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon222J8K6End11MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon222J8K72End77MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨959/3200, 193/640, 960783867119/500000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨53106945345340168, 1058813143726622, 9627771/250000, 385110843/10000000, 21622453/625000, 394661303/10000000⟩, ⟨31636560, 31636560, 86349119/5000000, 172698241/10000000, 86349119/5000000, 92987119/5000000⟩, 0, 1/20, 4084180030508186384100583528535344088010045726697678770566506564327/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2565, 3010, 4906071/625000, 16019391/2000000, ⟨967983766769017, 967983766769017, 345062363/10000000, 172531183/5000000, 345062363/10000000, 358338363/10000000⟩⟩,
⟨3010, 3827, 10012119/1250000, 41249183/5000000, ⟨858464006502597, 858464006502597, 343861657/10000000, 17193083/500000, 343861657/10000000, 357137657/10000000⟩⟩,
⟨3827, 4865, 82498363/10000000, 84898221/10000000, ⟨761394788145185, 761394788145185, 34266173/1000000, 342661733/10000000, 34266173/1000000, 35593773/1000000⟩⟩,
⟨4865, 6002, 42449109/5000000, 43499241/5000000, ⟨685493476907760, 685493476907760, 341611599/10000000, 170805801/5000000, 341611599/10000000, 354887599/10000000⟩⟩,
⟨6002, 7258, 86998479/10000000, 88898597/10000000, ⟨623365611038271, 623365611038271, 170330771/5000000, 68132309/2000000, 170330771/5000000, 176968771/5000000⟩⟩,
⟨7258, 9227, 44449297/5000000, 45649447/5000000, ⟨552867500944441, 552867500944441, 339461393/10000000, 84865349/2500000, 339461393/10000000, 352737393/10000000⟩⟩,
⟨9227, 11730, 91298891/10000000, 93699051/10000000, ⟨490345637610145, 490345637610145, 67652263/2000000, 169130659/5000000, 67652263/2000000, 70307463/2000000⟩⟩,
⟨11730, 14911, 11712381/1250000, 48049273/5000000, ⟨434908541190067, 434908541190067, 337061567/10000000, 33706157/1000000, 337061567/10000000, 350337567/10000000⟩⟩,
⟨14911, 18956, 96098543/10000000, 98498759/10000000, ⟨385725163650761, 385725163650761, 335861461/10000000, 41982683/1250000, 335861461/10000000, 349137461/10000000⟩⟩,
⟨18956, 24098, 24624689/2500000, 100898843/10000000, ⟨342106103089544, 342106103089544, 334661419/10000000, 167330711/5000000, 334661419/10000000, 347937419/10000000⟩⟩,
⟨24098, 30635, 2522471/250000, 51649493/5000000, ⟨303418725408345, 303418725408345, 333461347/10000000, 6669227/200000, 333461347/10000000, 346737347/10000000⟩⟩,
⟨30635, 38945, 103298983/10000000, 52849529/5000000, ⟨269107293174591, 269107293174591, 332261311/10000000, 166130657/5000000, 332261311/10000000, 345537311/10000000⟩⟩,
⟨38945, 49509, 21139811/2000000, 108099099/10000000, ⟨238676271461095, 238676271461095, 331061291/10000000, 165530647/5000000, 331061291/10000000, 344337291/10000000⟩⟩,
⟨49509, 59868, 13512387/1250000, 859367/78125, ⟨217047079735740, 217047079735740, 330111353/10000000, 82527839/2500000, 330111353/10000000, 343387353/10000000⟩⟩,
⟨59868, 73859, 109998973/10000000, 112099133/10000000, ⟨195411271375879, 195411271375879, 164530637/5000000, 329061277/10000000, 164530637/5000000, 171168637/5000000⟩⟩,
⟨73859, 89997, 11209913/1000000, 57037659/5000000, ⟨177026101610727, 177026101610727, 164036591/5000000, 65614637/2000000, 164036591/5000000, 170674591/5000000⟩⟩,
⟨89997, 110185, 22815063/2000000, 58049581/5000000, ⟨159988985301545, 159988985301545, 327061259/10000000, 163530631/5000000, 327061259/10000000, 340337259/10000000⟩⟩,
⟨110185, 129303, 116099159/10000000, 117699139/10000000, ⟨147688616229312, 147688616229312, 326261271/10000000, 163130637/5000000, 326261271/10000000, 339537271/10000000⟩⟩,
⟨129303, 164377, 1839049/156250, 6004959/500000, ⟨130987784605938, 130987784605938, 260049/8000, 325061253/10000000, 260049/8000, 1353349/40000⟩⟩,
⟨164377, 208964, 120099177/10000000, 61249587/5000000, ⟨116175776924811, 116175776924811, 323861253/10000000, 40482657/1250000, 323861253/10000000, 337137253/10000000⟩⟩,
⟨208964, 265646, 122499171/10000000, 39031/3125, ⟨103038536492570, 103038536492570, 8066531/250000, 322661243/10000000, 8066531/250000, 8398431/250000⟩⟩,
⟨265646, 337702, 124899197/10000000, 127299193/10000000, ⟨91387017853162, 91387017853162, 80365311/2500000, 321461247/10000000, 80365311/2500000, 83684311/2500000⟩⟩,
⟨337702, 429303, 12729919/1000000, 8106199/625000, ⟨81053049709904, 81053049709904, 2502041/78125, 320261251/10000000, 2502041/78125, 10423039/312500⟩⟩,
⟨429303, 545752, 129699181/10000000, 132099201/10000000, ⟨71887545257313, 71887545257313, 7976531/250000, 319061243/10000000, 7976531/250000, 8308431/250000⟩⟩,
⟨545752, 693786, 66049599/5000000, 13449919/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨693786, 881975, 134499187/10000000, 136899191/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨881975, 1121211, 34224797/2500000, 139299201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1121211, 1544050, 69649599/5000000, 28499839/2000000, ⟨42738634479609, 42738634479609, 313861243/10000000, 156930623/5000000, 313861243/10000000, 327137243/10000000⟩⟩,
⟨1544050, 2126355, 17812399/1250000, 45531/3125, ⟨36419454423263, 36419454423263, 312261241/10000000, 78065311/2500000, 312261241/10000000, 325537241/10000000⟩⟩,
⟨2126355, 2928263, 145699197/10000000, 148899201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2928263, 4032592, 74449599/5000000, 152099201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4032592, 5553394, 76049599/5000000, 48531/3125, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5553394, 7647734, 155299197/10000000, 158499201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7647734, 11409079, 79249599/5000000, 162499201/10000000, ⟨15722660193421, 15722660193421, 7596531/250000, 303861243/10000000, 7596531/250000, 7928431/250000⟩⟩,
⟨11409079, 17020345, 81249599/5000000, 166499201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨17020345, 25391372, 83249599/5000000, 170499201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨25391372, 31636560, 85249599/5000000, 172698241/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨31636560, 48154252, 86349119/5000000, 176899201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨48154252, 173193495, 88449599/5000000, 189699201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨173193495, 1626863882, 94849599/5000000, 212099201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1626863882, 112917127314, 106049599/5000000, 254499201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨112917127314, 1058813143726622, 127249599/5000000, 345959251/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨385110843/10000000,[]⟩,⟨172698241/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2565 bins0 (restrictWindow PackedActualS8Row222.row (222) (445/2)) (445/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨57864530187792592, 1144613877324799, 48246101/1250000, 385968811/10000000, 86684609/2500000, 395515841/10000000⟩, ⟨32891341, 32891341, 86543599/5000000, 173087201/10000000, 86543599/5000000, 93181599/5000000⟩, 0, 1/20, 3440191819240577989252013958257267650994817570169597374478582693577/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2611, 3064, 19668721/2500000, 80274767/10000000, ⟨1045365229980079, 1045365229980079, 172915713/5000000, 345831429/10000000, 172915713/5000000, 179553713/5000000⟩⟩,
⟨3064, 3895, 20068691/2500000, 82674491/10000000, ⟨927168568418219, 927168568418219, 86157891/2500000, 344631567/10000000, 86157891/2500000, 89476891/2500000⟩⟩,
⟨3895, 4952, 10334311/1250000, 8507547/1000000, ⟨822284517866253, 822284517866253, 171715537/5000000, 343431077/10000000, 171715537/5000000, 178353537/5000000⟩⟩,
⟨4952, 6002, 85075467/10000000, 43499241/5000000, ⟨746903398983466, 746903398983466, 5351087/156250, 342469571/10000000, 5351087/156250, 11117049/312500⟩⟩,
⟨6002, 7387, 86998479/10000000, 89074771/10000000, ⟨673253131080705, 673253131080705, 341431423/10000000, 170715713/5000000, 341431423/10000000, 354707423/10000000⟩⟩,
⟨7387, 9391, 5567173/625000, 714649/78125, ⟨597112978817386, 597112978817386, 340231273/10000000, 85057819/2500000, 340231273/10000000, 353507273/10000000⟩⟩,
⟨9391, 11939, 91475069/10000000, 46937829/5000000, ⟨529576195462624, 529576195462624, 16951549/500000, 339030983/10000000, 16951549/500000, 17615349/500000⟩⟩,
⟨11939, 15177, 18775131/2000000, 48137683/5000000, ⟨469698814773542, 469698814773542, 168915563/5000000, 337831129/10000000, 168915563/5000000, 175553563/5000000⟩⟩,
⟨15177, 19294, 96275363/10000000, 12334437/1250000, ⟨416582761218957, 416582761218957, 336631061/10000000, 42078883/1250000, 336631061/10000000, 349907061/10000000⟩⟩,
⟨19294, 24528, 98675493/10000000, 25268927/2500000, ⟨369471856329524, 369471856329524, 67086191/2000000, 167715479/5000000, 67086191/2000000, 69741391/2000000⟩⟩,
⟨24528, 31182, 20215141/2000000, 25868991/2500000, ⟨327687932118417, 327687932118417, 334230827/10000000, 33423083/1000000, 334230827/10000000, 347506827/10000000⟩⟩,
⟨31182, 39640, 103475961/10000000, 105875941/10000000, ⟨290633457478284, 290633457478284, 166515419/5000000, 333030841/10000000, 166515419/5000000, 173153419/5000000⟩⟩,
⟨39640, 50392, 52937969/5000000, 108275879/10000000, ⟨257769562058079, 257769562058079, 33183087/1000000, 331830873/10000000, 33183087/1000000, 34510687/1000000⟩⟩,
⟨50392, 59874, 27068969/2500000, 54999989/5000000, ⟨236479389131490, 236479389131490, 16548441/500000, 330968823/10000000, 16548441/500000, 17212241/500000⟩⟩,
⟨59874, 75176, 4399999/400000, 898207/80000, ⟨211043910003899, 211043910003899, 41228859/1250000, 2638647/80000, 41228859/1250000, 42888359/1250000⟩⟩,
⟨75176, 89997, 3508621/312500, 57037659/5000000, ⟨192884982069110, 192884982069110, 6578623/200000, 328931153/10000000, 6578623/200000, 6844143/200000⟩⟩,
⟨89997, 112150, 22815063/2000000, 116275927/10000000, ⟨172787687539516, 172787687539516, 163915423/5000000, 327830849/10000000, 163915423/5000000, 170553423/5000000⟩⟩,
⟨112150, 131610, 29068981/2500000, 7367249/625000, ⟨159502680819037, 159502680819037, 327030817/10000000, 16351541/500000, 327030817/10000000, 340306817/10000000⟩⟩,
⟨131610, 167309, 117875981/10000000, 60137989/5000000, ⟨141466229891354, 141466229891354, 16291541/500000, 325830823/10000000, 16291541/500000, 16955341/500000⟩⟩,
⟨167309, 212691, 4811039/400000, 61337979/5000000, ⟨125469415484445, 125469415484445, 32463083/1000000, 324630833/10000000, 32463083/1000000, 33790683/1000000⟩⟩,
⟨212691, 270384, 24535191/2000000, 62537993/5000000, ⟨111281235061756, 111281235061756, 10107213/312500, 323430819/10000000, 10107213/312500, 2630522/78125⟩⟩,
⟨270384, 343725, 125075983/10000000, 127475973/10000000, ⟨98697663372132, 98697663372132, 161115411/5000000, 12889233/400000, 161115411/5000000, 167753411/5000000⟩⟩,
⟨343725, 436961, 12747597/1000000, 64937997/5000000, ⟨87536885973608, 87536885973608, 80257703/2500000, 64206163/2000000, 80257703/2500000, 83576703/2500000⟩⟩,
⟨436961, 555486, 129875991/10000000, 33068997/2500000, ⟨77638274099677, 77638274099677, 63966163/2000000, 159915409/5000000, 63966163/2000000, 66621363/2000000⟩⟩,
⟨555486, 706162, 26455197/2000000, 134676001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨706162, 897707, 67337999/5000000, 17134499/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨897707, 1141210, 137075989/10000000, 69737999/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1141210, 1571592, 27895199/2000000, 71337999/5000000, ⟨46157526388392, 46157526388392, 31463081/1000000, 314630813/10000000, 31463081/1000000, 32790681/1000000⟩⟩,
⟨1571592, 2164283, 28535199/2000000, 72937999/5000000, ⟨39332849220626, 39332849220626, 31303081/1000000, 313030813/10000000, 31303081/1000000, 32630681/1000000⟩⟩,
⟨2164283, 2980495, 29175199/2000000, 149076001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2980495, 4104522, 74537999/5000000, 38069/2500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4104522, 5652452, 152275997/10000000, 155476001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5652452, 8432467, 77737999/5000000, 159476001/10000000, ⟨19926687324911, 19926687324911, 306230809/10000000, 76557703/2500000, 306230809/10000000, 319506809/10000000⟩⟩,
⟨8432467, 12579763, 79737999/5000000, 163476001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨12579763, 18766801, 81737999/5000000, 167476001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨18766801, 27996778, 83737999/5000000, 171476001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨27996778, 53095354, 85737999/5000000, 177876001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨53095354, 190964861, 88937999/5000000, 190676001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨190964861, 1793796212, 95337999/5000000, 213076001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1793796212, 124503541720, 106537999/5000000, 255476001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨124503541720, 1144613877324799, 127737999/5000000, 346738439/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨385968811/10000000,[]⟩,⟨173087201/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2611 bins1 (restrictWindow PackedActualS8Row222.row (445/2) (223)) (223) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨63048323191643616, 1237367458013704, 386826777/10000000, 19341339/500000, 347517623/10000000, 198185189/5000000⟩, ⟨34195889, 34195889, 86738079/5000000, 173476161/10000000, 86738079/5000000, 93376079/5000000⟩, 0, 1/20, 1448873417034116785518443507099585085444318883197546254876393626561/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2657, 3378, 9856191/1250000, 10156299/1250000, ⟨1084785116939753, 1084785116939753, 173100791/5000000, 69240317/2000000, 173100791/5000000, 179738791/5000000⟩⟩,
⟨3378, 4295, 81250389/10000000, 8365207/1000000, ⟨962037401618770, 962037401618770, 345000743/10000000, 172500373/5000000, 345000743/10000000, 358276743/10000000⟩⟩,
⟨4295, 5460, 83652067/10000000, 43026021/5000000, ⟨853251812291624, 853251812291624, 343800757/10000000, 8595019/250000, 343800757/10000000, 357076757/10000000⟩⟩,
⟨5460, 6941, 86052039/10000000, 88452013/10000000, ⟨756767579937348, 756767579937348, 342600771/10000000, 171300387/5000000, 342600771/10000000, 355876771/10000000⟩⟩,
⟨6941, 8824, 8845201/1000000, 90852307/10000000, ⟨671182757443199, 671182757443199, 21337539/625000, 341400627/10000000, 21337539/625000, 22167289/625000⟩⟩,
⟨8824, 11218, 5678269/625000, 93252751/10000000, ⟨595272504291884, 595272504291884, 340200403/10000000, 170100203/5000000, 340200403/10000000, 353476403/10000000⟩⟩,
⟨11218, 14260, 23313187/2500000, 47826069/5000000, ⟨527975509525753, 527975509525753, 339000709/10000000, 42375089/1250000, 339000709/10000000, 352276709/10000000⟩⟩,
⟨14260, 18129, 19130427/2000000, 98052683/10000000, ⟨468259520697046, 468259520697046, 84450109/2500000, 337800439/10000000, 84450109/2500000, 87769109/2500000⟩⟩,
⟨18129, 23046, 2451317/250000, 25113119/2500000, ⟨415313226152180, 415313226152180, 16830027/500000, 336600543/10000000, 16830027/500000, 17493827/500000⟩⟩,
⟨23046, 29298, 100452473/10000000, 102852747/10000000, ⟨368344808646875, 368344808646875, 83850101/2500000, 335400407/10000000, 83850101/2500000, 87169101/2500000⟩⟩,
⟨29298, 37245, 12856593/1250000, 105252731/10000000, ⟨326692791191981, 326692791191981, 83550103/2500000, 66840083/2000000, 83550103/2500000, 86869103/2500000⟩⟩,
⟨37245, 47348, 13156591/1250000, 67283/6250, ⟨289749517388152, 289749517388152, 166500189/5000000, 333000381/10000000, 166500189/5000000, 173138189/5000000⟩⟩,
⟨47348, 59868, 107652797/10000000, 859367/78125, ⟨257677302695438, 257677302695438, 33182729/1000000, 331827293/10000000, 33182729/1000000, 34510329/1000000⟩⟩,
⟨59868, 70634, 109998973/10000000, 11165267/1000000, ⟨237228378416885, 237228378416885, 331000443/10000000, 165500223/5000000, 331000443/10000000, 344276443/10000000⟩⟩,
⟨70634, 89794, 111652667/10000000, 891037/78125, ⟨210402008660621, 210402008660621, 32980041/1000000, 329800413/10000000, 32980041/1000000, 34307641/1000000⟩⟩,
⟨89794, 114151, 114052733/10000000, 14556597/1250000, ⟨186609470482569, 186609470482569, 32860039/1000000, 328600393/10000000, 32860039/1000000, 34187639/1000000⟩⟩,
⟨114151, 133957, 116452773/10000000, 118052743/10000000, ⟨172262535138642, 172262535138642, 163900203/5000000, 327800409/10000000, 163900203/5000000, 170538203/5000000⟩⟩,
⟨133957, 170293, 5902637/500000, 120452759/10000000, ⟨152783038380068, 152783038380068, 163300199/5000000, 326600401/10000000, 163300199/5000000, 169938199/5000000⟩⟩,
⟨170293, 216485, 30113189/2500000, 122852767/10000000, ⟨135506346405083, 135506346405083, 162700197/5000000, 325400397/10000000, 162700197/5000000, 169338197/5000000⟩⟩,
⟨216485, 275207, 30713191/2500000, 12525279/1000000, ⟨120183210874255, 120183210874255, 324200383/10000000, 162100193/5000000, 324200383/10000000, 337476383/10000000⟩⟩,
⟨275207, 349857, 125252787/10000000, 127652799/10000000, ⟨106592894828134, 106592894828134, 161500189/5000000, 323000381/10000000, 161500189/5000000, 168138189/5000000⟩⟩,
⟨349857, 444755, 31913199/2500000, 13005279/1000000, ⟨94539460831191, 94539460831191, 321800383/10000000, 160900193/5000000, 321800383/10000000, 335076383/10000000⟩⟩,
⟨444755, 565395, 130052787/10000000, 82783/6250, ⟨83848936572294, 83848936572294, 160300189/5000000, 320600381/10000000, 160300189/5000000, 166938189/5000000⟩⟩,
⟨565395, 718757, 132452797/10000000, 33713197/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨718757, 913720, 26970557/2000000, 34313199/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨913720, 1161566, 137252793/10000000, 69826399/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1161566, 1599625, 27930559/2000000, 142852799/10000000, ⟨49849918114608, 49849918114608, 157700189/5000000, 315400381/10000000, 157700189/5000000, 164338189/5000000⟩⟩,
⟨1599625, 2202888, 35713199/2500000, 146052799/10000000, ⟨42479298102087, 42479298102087, 156900189/5000000, 313800381/10000000, 156900189/5000000, 163538189/5000000⟩⟩,
⟨2202888, 3033658, 36513199/2500000, 149252799/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3033658, 4177735, 37313199/2500000, 152452799/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4177735, 5753276, 38113199/2500000, 155652801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5753276, 8582879, 77826399/5000000, 159652801/10000000, ⟨21520732324374, 21520732324374, 307000377/10000000, 15350019/500000, 307000377/10000000, 320276377/10000000⟩⟩,
⟨8582879, 12804151, 79826399/5000000, 163652801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨12804151, 19101549, 81826399/5000000, 167652801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨19101549, 28496162, 83826399/5000000, 171652801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨28496162, 54042428, 85826399/5000000, 178052801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨54042428, 194371143, 89026399/5000000, 190852801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨194371143, 1825792543, 95426399/5000000, 213252801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1825792543, 126724338331, 106626399/5000000, 255652801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨126724338331, 1237367458013704, 127826399/5000000, 173758813/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨19341339/500000,[]⟩,⟨173476161/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2657 bins2 (restrictWindow PackedActualS8Row222.row (223) (447/2)) (447/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨68696506208159840, 1337637308512932, 193842373/5000000, 387684749/10000000, 348296811/10000000, 198612457/5000000⟩, ⟨35552178, 35552178, 86932559/5000000, 173865121/10000000, 86932559/5000000, 93570559/5000000⟩, 0, 1/20, 152552116923201366271971243680994274675888923417027012975250672011/625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2705, 3439, 7902857/1000000, 40714681/5000000, ⟨1171435988618595, 1171435988618595, 173485033/5000000, 346970069/10000000, 173485033/5000000, 180123033/5000000⟩⟩,
⟨3439, 4371, 81429359/10000000, 5239217/625000, ⟨1039068662100263, 1039068662100263, 34577101/1000000, 345771013/10000000, 34577101/1000000, 35904701/1000000⟩⟩,
⟨4371, 5557, 83827469/10000000, 43114069/5000000, ⟨921540553703003, 921540553703003, 172285339/5000000, 344570681/10000000, 172285339/5000000, 178923339/5000000⟩⟩,
⟨5557, 7065, 17245627/2000000, 22157271/2500000, ⟨817294482474790, 817294482474790, 85842551/2500000, 343370207/10000000, 85842551/2500000, 89161551/2500000⟩⟩,
⟨7065, 8981, 88629081/10000000, 91028667/10000000, ⟨724890322648432, 724890322648432, 342170413/10000000, 21385651/625000, 342170413/10000000, 355446413/10000000⟩⟩,
⟨8981, 11418, 11378583/1250000, 18685893/2000000, ⟨642894382191380, 642894382191380, 170485007/5000000, 340970017/10000000, 170485007/5000000, 177123007/5000000⟩⟩,
⟨11418, 14515, 46714731/5000000, 4791469/500000, ⟨570198578169734, 570198578169734, 42471257/1250000, 339770059/10000000, 42471257/1250000, 44130757/1250000⟩⟩,
⟨14515, 18452, 95829377/10000000, 49114641/5000000, ⟨505723258039857, 505723258039857, 169285053/5000000, 338570109/10000000, 169285053/5000000, 175923053/5000000⟩⟩,
⟨18452, 23457, 98229279/10000000, 25157311/2500000, ⟨448537146866876, 448537146866876, 2698961/80000, 21085633/625000, 2698961/80000, 2805169/80000⟩⟩,
⟨23457, 29820, 100629241/10000000, 103029347/10000000, ⟨397814703183069, 397814703183069, 336170073/10000000, 84042519/2500000, 336170073/10000000, 349446073/10000000⟩⟩,
⟨29820, 37909, 3219667/312500, 329467/31250, ⟨352828359930210, 352828359930210, 334970027/10000000, 33497003/1000000, 334970027/10000000, 348246027/10000000⟩⟩,
⟨37909, 48192, 105429437/10000000, 21565897/2000000, ⟨312929981914189, 312929981914189, 83442501/2500000, 333770007/10000000, 83442501/2500000, 86761501/2500000⟩⟩,
⟨48192, 59868, 53914741/5000000, 859367/78125, ⟨280761319702555, 280761319702555, 332685259/10000000, 166342631/5000000, 332685259/10000000, 345961259/10000000⟩⟩,
⟨59868, 71894, 109998973/10000000, 55914741/5000000, ⟨256205427957343, 256205427957343, 66354001/2000000, 41471251/1250000, 66354001/2000000, 69009201/2000000⟩⟩,
⟨71894, 89997, 111829479/10000000, 57037659/5000000, ⟨228992170595154, 228992170595154, 20665443/625000, 330647091/10000000, 20665443/625000, 21495193/625000⟩⟩,
⟨89997, 107254, 22815063/2000000, 115829553/10000000, ⟨209762524489224, 209762524489224, 32976997/1000000, 329769973/10000000, 32976997/1000000, 34304597/1000000⟩⟩,
⟨107254, 136347, 2316591/200000, 23645917/2000000, ⟨186042367163662, 186042367163662, 164284977/5000000, 328569957/10000000, 164284977/5000000, 170922977/5000000⟩⟩,
⟨136347, 173331, 59114791/5000000, 24125917/2000000, ⟨165004781292408, 165004781292408, 163684977/5000000, 327369957/10000000, 163684977/5000000, 170322977/5000000⟩⟩,
⟨173331, 220347, 60314791/5000000, 12302959/1000000, ⟨146346074984566, 146346074984566, 10192811/312500, 65233991/2000000, 10192811/312500, 5303843/156250⟩⟩,
⟨220347, 280116, 123029587/10000000, 15678699/1250000, ⟨129797310031151, 129797310031151, 6499399/200000, 324969953/10000000, 6499399/200000, 6764919/200000⟩⟩,
⟨280116, 356097, 125429589/10000000, 63914793/5000000, ⟨115119923588700, 115119923588700, 161884977/5000000, 323769957/10000000, 161884977/5000000, 168522977/5000000⟩⟩,
⟨356097, 452688, 127829583/10000000, 65114793/5000000, ⟨102102213883233, 102102213883233, 161284977/5000000, 322569957/10000000, 161284977/5000000, 167922977/5000000⟩⟩,
⟨452688, 575480, 130229583/10000000, 132629599/10000000, ⟨90556479965925, 90556479965925, 321369947/10000000, 6427399/200000, 321369947/10000000, 334645947/10000000⟩⟩,
⟨575480, 731578, 33157399/2500000, 135029593/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨731578, 930018, 13502959/1000000, 68714797/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨930018, 1182285, 137429591/10000000, 139829597/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1182285, 1628158, 69914797/5000000, 178787/12500, ⟨53837684907592, 53837684907592, 316169947/10000000, 6323399/200000, 316169947/10000000, 329445947/10000000⟩⟩,
⟨1628158, 2242181, 143029597/10000000, 73114799/5000000, ⟨45877454806799, 45877454806799, 78642487/2500000, 314569951/10000000, 78642487/2500000, 81961487/2500000⟩⟩,
⟨2242181, 3087770, 29245919/2000000, 149429599/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3087770, 4252255, 37357399/2500000, 152629601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨4252255, 5855898, 76314799/5000000, 155829601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨5855898, 8735973, 77914799/5000000, 199787/12500, ⟨23242294970478, 23242294970478, 153884973/5000000, 307769949/10000000, 153884973/5000000, 160522973/5000000⟩⟩,
⟨8735973, 13032541, 159829597/10000000, 163829601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨13032541, 19442267, 81914799/5000000, 167829601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨19442267, 29004455, 83914799/5000000, 171829601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨29004455, 55006394, 85914799/5000000, 178229601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨55006394, 214315545, 89114799/5000000, 191829601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨214315545, 2013136921, 95914799/5000000, 214229601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2013136921, 139727509189, 107114799/5000000, 256629601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨139727509189, 1337637308512932, 128314799/5000000, 174148407/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨387684749/10000000,[]⟩,⟨173865121/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2705 bins3 (restrictWindow PackedActualS8Row222.row (447/2) (224)) (224) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1)) (.split (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job8 entry :=
  priceJob pe _ _ _ 224 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 32).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row222.row 222 224) 224 entry=true
    exact (windowNode PackedActualS8Row222.row (222) (223) (224) entry (.split (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1)) (.split (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3)) (by decide +kernel) (windowNode PackedActualS8Row222.row (222) (445/2) (223) entry (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row222.row (223) (447/2) (224) entry (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon222J8K72End77MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon222J8K78End83MixedD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 S8CofactorTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
def entry := (⟨193/640, 971/3200, 239796861359/125000000000, 0, 0⟩ : AbelStep)
private def v0 : S8MixedCell.Cert := ⟨⟨47659535102229488, 1314686987648636, 38402859/1000000, 384028593/10000000, 87030937/2500000, 24628651/625000⟩, ⟨31636560, 31636560, 86349119/5000000, 172698241/10000000, 86349119/5000000, 92987119/5000000⟩, 0, 1/20, 5071167063930899613721257922308620657425016671436621540594006031421/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins0 : List S9Harmonic.FlexSlab := [⟨2565, 3010, 4906071/625000, 16019391/2000000, ⟨868693463928711, 868693463928711, 343980113/10000000, 85995029/2500000, 343980113/10000000, 357256113/10000000⟩⟩,
⟨3010, 3827, 10012119/1250000, 41249183/5000000, ⟨770407621561707, 770407621561707, 342779407/10000000, 34277941/1000000, 342779407/10000000, 356055407/10000000⟩⟩,
⟨3827, 4865, 82498363/10000000, 84898221/10000000, ⟨683295214896865, 683295214896865, 8539487/250000, 341579483/10000000, 8539487/250000, 8871387/250000⟩⟩,
⟨4865, 6002, 42449109/5000000, 43499241/5000000, ⟨615179431100557, 615179431100557, 340529349/10000000, 42566169/1250000, 340529349/10000000, 353805349/10000000⟩⟩,
⟨6002, 7258, 86998479/10000000, 88898597/10000000, ⟨559424290506816, 559424290506816, 84894823/2500000, 67915859/2000000, 84894823/2500000, 88213823/2500000⟩⟩,
⟨7258, 9227, 44449297/5000000, 45649447/5000000, ⟨496157478024774, 496157478024774, 338379143/10000000, 169189573/5000000, 338379143/10000000, 351655143/10000000⟩⟩,
⟨9227, 11730, 91298891/10000000, 93699051/10000000, ⟨440048753998922, 440048753998922, 67435813/2000000, 84294767/2500000, 67435813/2000000, 70091013/2000000⟩⟩,
⟨11730, 14911, 11712381/1250000, 48049273/5000000, ⟨390298081546998, 390298081546998, 335979317/10000000, 8399483/250000, 335979317/10000000, 349255317/10000000⟩⟩,
⟨14911, 18956, 96098543/10000000, 98498759/10000000, ⟨346159656844953, 346159656844953, 334779211/10000000, 167389607/5000000, 334779211/10000000, 348055211/10000000⟩⟩,
⟨18956, 24098, 24624689/2500000, 100898843/10000000, ⟨307014792940142, 307014792940142, 333579169/10000000, 83394793/2500000, 333579169/10000000, 346855169/10000000⟩⟩,
⟨24098, 30635, 2522471/250000, 51649493/5000000, ⟨272295747764028, 272295747764028, 332379097/10000000, 3323791/100000, 332379097/10000000, 345655097/10000000⟩⟩,
⟨30635, 38945, 103298983/10000000, 52849529/5000000, ⟨241503788288319, 241503788288319, 331179061/10000000, 41397383/1250000, 331179061/10000000, 344455061/10000000⟩⟩,
⟨38945, 49509, 21139811/2000000, 108099099/10000000, ⟨214194208757434, 214194208757434, 329979041/10000000, 82494761/2500000, 329979041/10000000, 343255041/10000000⟩⟩,
⟨49509, 59874, 13512387/1250000, 54999989/5000000, ⟨194773857330025, 194773857330025, 329028601/10000000, 82257151/2500000, 329028601/10000000, 342304601/10000000⟩⟩,
⟨59874, 73859, 4399999/400000, 112099133/10000000, ⟨175367087806476, 175367087806476, 20498689/625000, 327979027/10000000, 20498689/625000, 21328439/625000⟩⟩,
⟨73859, 89997, 11209913/1000000, 57037659/5000000, ⟨158867764825558, 158867764825558, 81747733/2500000, 65398187/2000000, 81747733/2500000, 85066733/2500000⟩⟩,
⟨89997, 110185, 22815063/2000000, 58049581/5000000, ⟨143578219597564, 143578219597564, 325979009/10000000, 81494753/2500000, 325979009/10000000, 339255009/10000000⟩⟩,
⟨110185, 140073, 116099159/10000000, 118499191/10000000, ⟨127342269781706, 127342269781706, 64955799/2000000, 162389499/5000000, 64955799/2000000, 67610999/2000000⟩⟩,
⟨140073, 178067, 29624797/2500000, 120899153/10000000, ⟨112942677886909, 112942677886909, 161789507/5000000, 323579017/10000000, 161789507/5000000, 168427507/5000000⟩⟩,
⟨178067, 226368, 2417983/200000, 61649587/5000000, ⟨100171063534021, 100171063534021, 322379003/10000000, 161189503/5000000, 322379003/10000000, 335655003/10000000⟩⟩,
⟨226368, 287770, 123299171/10000000, 12569917/1000000, ⟨88843783122360, 88843783122360, 64235801/2000000, 2509211/78125, 64235801/2000000, 66891001/2000000⟩⟩,
⟨287770, 365828, 125699167/10000000, 128099187/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨365828, 465059, 8006199/625000, 130499197/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨465059, 591206, 65249597/5000000, 132899199/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨591206, 814166, 33224799/2500000, 136099197/10000000, ⟨52819382620893, 52819382620893, 19748687/625000, 63195799/2000000, 19748687/625000, 20578437/625000⟩⟩,
⟨814166, 1121211, 68049597/5000000, 139299201/10000000, ⟨45009700876466, 45009700876466, 31437899/1000000, 314378993/10000000, 31437899/1000000, 32765499/1000000⟩⟩,
⟨1121211, 1544050, 69649599/5000000, 28499839/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1544050, 2126355, 17812399/1250000, 45531/3125, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2126355, 2928263, 145699197/10000000, 148899201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2928263, 4368455, 74449599/5000000, 152899201/10000000, ⟨22802678732264, 22802678732264, 30757899/1000000, 307578993/10000000, 30757899/1000000, 32085499/1000000⟩⟩,
⟨4368455, 6516969, 76449599/5000000, 156899201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6516969, 9722175, 78449599/5000000, 160899201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9722175, 14503781, 80449599/5000000, 164899201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨14503781, 23439190, 82449599/5000000, 169699201/10000000, ⟨9844156331156, 9844156331156, 29917899/1000000, 299178993/10000000, 29917899/1000000, 31245499/1000000⟩⟩,
⟨23439190, 31636560, 84849599/5000000, 172698241/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨31636560, 44451977, 86349119/5000000, 176099201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨44451977, 173193495, 88049599/5000000, 189699201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨173193495, 1626863882, 94849599/5000000, 212099201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1626863882, 122321663738, 106049599/5000000, 255299201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨122321663738, 1314686987648636, 127649599/5000000, 348123751/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints0 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules0 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints0.lookup s.lowN).getD (⟨384028593/10000000,[]⟩,⟨172698241/10000000,[]⟩)
private theorem ok0 : check rules0 v0 2565 bins0 (restrictWindow PackedActualS8Row222.row (222) (445/2)) (445/2) entry=true := by decide +kernel
private def v1 : S8MixedCell.Cert := ⟨⟨51916457606937656, 1421915427228059, 384884121/10000000, 96221031/2500000, 348907811/10000000, 39491121/1000000⟩, ⟨32891341, 32891341, 86543599/5000000, 173087201/10000000, 86543599/5000000, 93181599/5000000⟩, 0, 1/20, 2136817453163671081283781881192517568508375190135357821825102802977/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins1 : List S9Harmonic.FlexSlab := [⟨2611, 3064, 19668721/2500000, 80274767/10000000, ⟨937908930909748, 937908930909748, 172373369/5000000, 344746741/10000000, 172373369/5000000, 179011369/5000000⟩⟩,
⟨3064, 3895, 20068691/2500000, 82674491/10000000, ⟨831862066805900, 831862066805900, 85886719/2500000, 343546879/10000000, 85886719/2500000, 89205719/2500000⟩⟩,
⟨3895, 4952, 10334311/1250000, 8507547/1000000, ⟨737759369584420, 737759369584420, 342346387/10000000, 34234639/1000000, 342346387/10000000, 355622387/10000000⟩⟩,
⟨4952, 6002, 85075467/10000000, 43499241/5000000, ⟨670126907173672, 670126907173672, 341384881/10000000, 85346221/2500000, 341384881/10000000, 354660881/10000000⟩⟩,
⟨6002, 7387, 86998479/10000000, 89074771/10000000, ⟨604047376260618, 604047376260618, 21271671/625000, 340346739/10000000, 21271671/625000, 22101421/625000⟩⟩,
⟨7387, 9391, 5567173/625000, 714649/78125, ⟨535733903839161, 535733903839161, 169573293/5000000, 339146589/10000000, 169573293/5000000, 176211293/5000000⟩⟩,
⟨9391, 11939, 91475069/10000000, 46937829/5000000, ⟨475139433641835, 475139433641835, 337946293/10000000, 42243287/1250000, 337946293/10000000, 351222293/10000000⟩⟩,
⟨11939, 15177, 18775131/2000000, 48137683/5000000, ⟨421417032611868, 421417032611868, 336746439/10000000, 168373221/5000000, 336746439/10000000, 350022439/10000000⟩⟩,
⟨15177, 19294, 96275363/10000000, 12334437/1250000, ⟨373760941157139, 373760941157139, 167773187/5000000, 335546377/10000000, 167773187/5000000, 174411187/5000000⟩⟩,
⟨19294, 24528, 98675493/10000000, 25268927/2500000, ⟨331492710713046, 331492710713046, 83586567/2500000, 334346271/10000000, 83586567/2500000, 86905567/2500000⟩⟩,
⟨24528, 31182, 20215141/2000000, 25868991/2500000, ⟨294003884260688, 294003884260688, 333146139/10000000, 166573071/5000000, 333146139/10000000, 346422139/10000000⟩⟩,
⟨31182, 39640, 103475961/10000000, 105875941/10000000, ⟨260758352748403, 260758352748403, 331946151/10000000, 165973077/5000000, 331946151/10000000, 345222151/10000000⟩⟩,
⟨39640, 50392, 52937969/5000000, 108275879/10000000, ⟨231272637961733, 231272637961733, 165373091/5000000, 66149237/2000000, 165373091/5000000, 172011091/5000000⟩⟩,
⟨50392, 59874, 27068969/2500000, 54999989/5000000, ⟨212170947226485, 212170947226485, 329884133/10000000, 41235517/1250000, 329884133/10000000, 343160133/10000000⟩⟩,
⟨59874, 75176, 4399999/400000, 898207/80000, ⟨189350059032040, 189350059032040, 41093273/1250000, 328746187/10000000, 41093273/1250000, 42752773/1250000⟩⟩,
⟨75176, 89997, 3508621/312500, 57037659/5000000, ⟨173057743009524, 173057743009524, 327846463/10000000, 163923233/5000000, 327846463/10000000, 341122463/10000000⟩⟩,
⟨89997, 112150, 22815063/2000000, 116275927/10000000, ⟨155026311041208, 155026311041208, 163373079/5000000, 326746161/10000000, 163373079/5000000, 170011079/5000000⟩⟩,
⟨112150, 142571, 29068981/2500000, 29668989/2500000, ⟨137495806853378, 137495806853378, 10173317/312500, 325546147/10000000, 10173317/312500, 2647048/78125⟩⟩,
⟨142571, 181244, 118675953/10000000, 30268999/2500000, ⟨121947592989095, 121947592989095, 81086531/2500000, 324346127/10000000, 81086531/2500000, 84405531/2500000⟩⟩,
⟨181244, 230406, 121075993/10000000, 7717249/625000, ⟨108157878384568, 108157878384568, 32314613/1000000, 323146133/10000000, 32314613/1000000, 33642213/1000000⟩⟩,
⟨230406, 292903, 123475981/10000000, 125875969/10000000, ⟨95927503428085, 95927503428085, 321946137/10000000, 16097307/500000, 321946137/10000000, 335222137/10000000⟩⟩,
⟨292903, 372353, 62937983/5000000, 64137989/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨372353, 473354, 5131039/400000, 13067599/1000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨473354, 601751, 130675987/10000000, 16634499/1250000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨601751, 828688, 133075989/10000000, 17034499/1250000, ⟨57030808284043, 57030808284043, 158373063/5000000, 316746129/10000000, 158373063/5000000, 165011063/5000000⟩⟩,
⟨828688, 1141210, 136275989/10000000, 69737999/5000000, ⟨48598433148609, 48598433148609, 315146123/10000000, 157573063/5000000, 315146123/10000000, 328422123/10000000⟩⟩,
⟨1141210, 1571592, 27895199/2000000, 71337999/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1571592, 2164283, 28535199/2000000, 72937999/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2164283, 2980495, 29175199/2000000, 149076001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2980495, 4446376, 74537999/5000000, 153076001/10000000, ⟨24620788596621, 24620788596621, 308346121/10000000, 77086531/2500000, 308346121/10000000, 321622121/10000000⟩⟩,
⟨4446376, 6633213, 76537999/5000000, 39269/2500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨6633213, 9895592, 157075997/10000000, 161076001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨9895592, 14762489, 80537999/5000000, 165076001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨14762489, 23857280, 82537999/5000000, 169876001/10000000, ⟨10629053375604, 10629053375604, 299946121/10000000, 74986531/2500000, 299946121/10000000, 313222121/10000000⟩⟩,
⟨23857280, 32891341, 84937999/5000000, 173087201/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨32891341, 45244876, 86543599/5000000, 176276001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨45244876, 176282785, 88137999/5000000, 189876001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨176282785, 1655882605, 94937999/5000000, 212276001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1655882605, 124503541720, 106137999/5000000, 255476001/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨124503541720, 1421915427228059, 127737999/5000000, 174453907/5000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints1 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules1 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints1.lookup s.lowN).getD (⟨96221031/2500000,[]⟩,⟨173087201/10000000,[]⟩)
private theorem ok1 : check rules1 v1 2611 bins1 (restrictWindow PackedActualS8Row222.row (445/2) (223)) (223) entry=true := by decide +kernel
private def v2 : S8MixedCell.Cert := ⟨⟨56553606002901408, 1537889627861376, 96434913/2500000, 77147931/2000000, 349691873/10000000, 197882001/5000000⟩, ⟨34195889, 34195889, 86738079/5000000, 173476161/10000000, 86738079/5000000, 93376079/5000000⟩, 0, 1/20, 225095563337920006735572232555223356362746273342676176628861419079/625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins2 : List S9Harmonic.FlexSlab := [⟨2657, 3378, 9856191/1250000, 10156299/1250000, ⟨973039519461054, 973039519461054, 345114457/10000000, 17255723/500000, 345114457/10000000, 358390457/10000000⟩⟩,
⟨3378, 4295, 81250389/10000000, 8365207/1000000, ⟨862936259316948, 862936259316948, 171956809/5000000, 343913621/10000000, 171956809/5000000, 178594809/5000000⟩⟩,
⟨4295, 5460, 83652067/10000000, 43026021/5000000, ⟨765356862337581, 765356862337581, 10709801/312500, 68542727/2000000, 10709801/312500, 2781169/78125⟩⟩,
⟨5460, 6941, 86052039/10000000, 88452013/10000000, ⟨678811638201009, 678811638201009, 170756823/5000000, 341513649/10000000, 170756823/5000000, 177394823/5000000⟩⟩,
⟨6941, 8824, 8845201/1000000, 90852307/10000000, ⟨602043056799558, 602043056799558, 340313499/10000000, 170156751/5000000, 340313499/10000000, 353589499/10000000⟩⟩,
⟨8824, 11218, 5678269/625000, 93252751/10000000, ⟨533952450563278, 533952450563278, 169556639/5000000, 339113281/10000000, 169556639/5000000, 176194639/5000000⟩⟩,
⟨11218, 14260, 23313187/2500000, 47826069/5000000, ⟨473587836018104, 473587836018104, 21119599/625000, 337913587/10000000, 21119599/625000, 21949349/625000⟩⟩,
⟨14260, 18129, 19130427/2000000, 98052683/10000000, ⟨420023294832337, 420023294832337, 336713311/10000000, 168356657/5000000, 336713311/10000000, 349989311/10000000⟩⟩,
⟨18129, 23046, 2451317/250000, 25113119/2500000, ⟨372531089973816, 372531089973816, 67102683/2000000, 167756709/5000000, 67102683/2000000, 69757883/2000000⟩⟩,
⟨23046, 29298, 100452473/10000000, 102852747/10000000, ⟨330400970666744, 330400970666744, 334313279/10000000, 167156641/5000000, 334313279/10000000, 347589279/10000000⟩⟩,
⟨29298, 37245, 12856593/1250000, 105252731/10000000, ⟨293039599814580, 293039599814580, 333113287/10000000, 33311329/1000000, 333113287/10000000, 346389287/10000000⟩⟩,
⟨37245, 47348, 13156591/1250000, 67283/6250, ⟨259901916758227, 259901916758227, 331913253/10000000, 41489157/1250000, 331913253/10000000, 345189253/10000000⟩⟩,
⟨47348, 59868, 107652797/10000000, 859367/78125, ⟨231133516560512, 231133516560512, 66148033/2000000, 41342521/1250000, 66148033/2000000, 68803233/2000000⟩⟩,
⟨59868, 70634, 109998973/10000000, 11165267/1000000, ⟨212791071459833, 212791071459833, 164956659/5000000, 329913321/10000000, 164956659/5000000, 171594659/5000000⟩⟩,
⟨70634, 89794, 111652667/10000000, 891037/78125, ⟨188728132607799, 188728132607799, 65742657/2000000, 41089161/1250000, 65742657/2000000, 68397857/2000000⟩⟩,
⟨89794, 114151, 114052733/10000000, 14556597/1250000, ⟨167386505078061, 167386505078061, 65502653/2000000, 81878317/2500000, 65502653/2000000, 68157853/2000000⟩⟩,
⟨114151, 145114, 116452773/10000000, 118852751/10000000, ⟨148458697232256, 148458697232256, 163156639/5000000, 326313281/10000000, 163156639/5000000, 169794639/5000000⟩⟩,
⟨145114, 184476, 29713187/2500000, 30313187/2500000, ⟨131671070142023, 131671070142023, 325113279/10000000, 162556641/5000000, 325113279/10000000, 338389279/10000000⟩⟩,
⟨184476, 234516, 24250549/2000000, 15456599/1250000, ⟨116781503654511, 116781503654511, 323913257/10000000, 16195663/500000, 323913257/10000000, 337189257/10000000⟩⟩,
⟨234516, 298128, 123652789/10000000, 7878299/625000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨298128, 378995, 126052781/10000000, 8028299/625000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨378995, 481797, 128452781/10000000, 130852783/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨481797, 663497, 6542639/500000, 67026399/5000000, ⟨69428985617193, 69428985617193, 159356627/5000000, 318713257/10000000, 159356627/5000000, 165994627/5000000⟩⟩,
⟨663497, 913720, 26810559/2000000, 34313199/2500000, ⟨59163483408634, 59163483408634, 63422651/2000000, 158556629/5000000, 63422651/2000000, 66077851/2000000⟩⟩,
⟨913720, 1258309, 137252793/10000000, 28090559/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1258309, 1732853, 17556599/1250000, 143652799/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1732853, 2386360, 35913199/2500000, 146852799/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2386360, 3286323, 36713199/2500000, 93783/6250, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3286323, 4902618, 150052797/10000000, 154052801/10000000, ⟨25541492664521, 25541492664521, 308713253/10000000, 38589157/1250000, 308713253/10000000, 321989253/10000000⟩⟩,
⟨4902618, 7313847, 77026399/5000000, 158052801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7313847, 10910978, 79026399/5000000, 162052801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨10910978, 16277266, 81026399/5000000, 166052801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨16277266, 26305273, 83026399/5000000, 170852801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨26305273, 49887448, 85426399/5000000, 177252801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨49887448, 179427179, 88626399/5000000, 190052801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨179427179, 1825792543, 95026399/5000000, 213252801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1825792543, 137278836874, 106626399/5000000, 256452801/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨137278836874, 1537889627861376, 128226399/5000000, 87422969/2500000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints2 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules2 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints2.lookup s.lowN).getD (⟨77147931/2000000,[]⟩,⟨173476161/10000000,[]⟩)
private theorem ok2 : check rules2 v2 2657 bins2 (restrictWindow PackedActualS8Row222.row (223) (447/2)) (447/2) entry=true := by decide +kernel
private def v3 : S8MixedCell.Cert := ⟨⟨61604941849961888, 1663322910909164, 386595183/10000000, 193297593/5000000, 10952373/312500, 396616791/10000000⟩, ⟨35552178, 35552178, 86932559/5000000, 173865121/10000000, 86932559/5000000, 93570559/5000000⟩, 0, 1/20, 379390481367691141373363793539712569684690102377226568210899178019/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
private def bins3 : List S9Harmonic.FlexSlab := [⟨2705, 3439, 7902857/1000000, 40714681/5000000, ⟨1050508241876639, 1050508241876639, 345880503/10000000, 172940253/5000000, 345880503/10000000, 359156503/10000000⟩⟩,
⟨3439, 4371, 81429359/10000000, 5239217/625000, ⟨931805240762032, 931805240762032, 43085181/1250000, 344681451/10000000, 43085181/1250000, 44744681/1250000⟩⟩,
⟨4371, 5557, 83827469/10000000, 43114069/5000000, ⟨826409600092766, 826409600092766, 68696223/2000000, 171740559/5000000, 68696223/2000000, 71351423/2000000⟩⟩,
⟨5557, 7065, 17245627/2000000, 22157271/2500000, ⟨732924887251020, 732924887251020, 171140321/5000000, 68456129/2000000, 171140321/5000000, 177778321/5000000⟩⟩,
⟨7065, 8981, 88629081/10000000, 91028667/10000000, ⟨650059641156142, 650059641156142, 341080851/10000000, 170540427/5000000, 341080851/10000000, 354356851/10000000⟩⟩,
⟨8981, 11418, 11378583/1250000, 18685893/2000000, ⟨576528170305451, 576528170305451, 84970113/2500000, 67976091/2000000, 84970113/2500000, 88289113/2500000⟩⟩,
⟨11418, 14515, 46714731/5000000, 4791469/500000, ⟨511336779553794, 511336779553794, 169340247/5000000, 338680497/10000000, 169340247/5000000, 175978247/5000000⟩⟩,
⟨14515, 18452, 95829377/10000000, 49114641/5000000, ⟨453517269267156, 453517269267156, 337480543/10000000, 168740273/5000000, 337480543/10000000, 350756543/10000000⟩⟩,
⟨18452, 23457, 98229279/10000000, 25157311/2500000, ⟨402234500347847, 402234500347847, 168140281/5000000, 67256113/2000000, 168140281/5000000, 174778281/5000000⟩⟩,
⟨23457, 29820, 100629241/10000000, 103029347/10000000, ⟨356748152262538, 356748152262538, 33508051/1000000, 335080513/10000000, 33508051/1000000, 34835651/1000000⟩⟩,
⟨29820, 37909, 3219667/312500, 329467/31250, ⟨316405764954846, 316405764954846, 20867529/625000, 333880467/10000000, 20867529/625000, 21697279/625000⟩⟩,
⟨37909, 48192, 105429437/10000000, 21565897/2000000, ⟨280626110453395, 280626110453395, 166340221/5000000, 66536089/2000000, 166340221/5000000, 172978221/5000000⟩⟩,
⟨48192, 59868, 53914741/5000000, 859367/78125, ⟨251778230490856, 251778230490856, 20724731/625000, 331595699/10000000, 20724731/625000, 21554481/625000⟩⟩,
⟨59868, 71894, 109998973/10000000, 55914741/5000000, ⟨229757252037398, 229757252037398, 330680443/10000000, 165340223/5000000, 330680443/10000000, 343956443/10000000⟩⟩,
⟨71894, 91396, 111829479/10000000, 114229571/10000000, ⟨203775495327899, 203775495327899, 164740199/5000000, 329480401/10000000, 164740199/5000000, 171378199/5000000⟩⟩,
⟨91396, 116187, 1784837/156250, 29157391/2500000, ⟨180732719240723, 180732719240723, 164140201/5000000, 65656081/2000000, 164140201/5000000, 170778201/5000000⟩⟩,
⟨116187, 147703, 116629561/10000000, 119029589/10000000, ⟨160295338807870, 160295338807870, 327080389/10000000, 40885049/1250000, 327080389/10000000, 340356389/10000000⟩⟩,
⟨147703, 187767, 59514793/5000000, 121429573/10000000, ⟨142169330488932, 142169330488932, 162940199/5000000, 325880401/10000000, 162940199/5000000, 169578199/5000000⟩⟩,
⟨187767, 238699, 12142957/1000000, 30957397/2500000, ⟨126092789390808, 126092789390808, 32468039/1000000, 324680393/10000000, 32468039/1000000, 33795639/1000000⟩⟩,
⟨238699, 303446, 24765917/2000000, 126229591/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨303446, 385755, 31557397/2500000, 128629579/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨385755, 490391, 16078697/1250000, 26205917/2000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨490391, 675332, 65514791/5000000, 134229599/10000000, ⟨74964713844171, 74964713844171, 63896077/2000000, 79870097/2500000, 63896077/2000000, 66551277/2000000⟩⟩,
⟨675332, 930018, 33557399/2500000, 68714797/5000000, ⟨63880730657452, 63880730657452, 317880387/10000000, 31788039/1000000, 317880387/10000000, 331156387/10000000⟩⟩,
⟨930018, 1280754, 137429591/10000000, 140629597/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1280754, 1763762, 70314797/5000000, 143829597/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1763762, 2428926, 71914797/5000000, 147029599/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨2428926, 3344942, 36757399/2500000, 150229601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨3344942, 4990067, 75114799/5000000, 192787/12500, ⟨27577974365585, 27577974365585, 4835631/156250, 309480387/10000000, 4835631/156250, 10086137/312500⟩⟩,
⟨4990067, 7444305, 154229597/10000000, 197787/12500, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨7444305, 11105599, 158229597/10000000, 162229601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨11105599, 16567607, 81114799/5000000, 166229601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨16567607, 26774486, 83114799/5000000, 171029601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨26774486, 50777301, 85514799/5000000, 177429601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨50777301, 182627661, 88714799/5000000, 190229601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨182627661, 1858359599, 95114799/5000000, 213429601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨1858359599, 139727509189, 106714799/5000000, 256629601/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩,
⟨139727509189, 1663322910909164, 128314799/5000000, 350475939/10000000, ⟨3000, 3000, 40031837/5000000, 80063677/10000000, 40031837/5000000, 40031837/5000000⟩⟩]
private def hints3 : List (ℕ × S8CofactorBin.Rule × S8CofactorBin.Rule) := []
private def rules3 (s : S9Harmonic.FlexSlab) : S8CofactorBin.Rule × S8CofactorBin.Rule := (hints3.lookup s.lowN).getD (⟨193297593/5000000,[]⟩,⟨173865121/10000000,[]⟩)
private theorem ok3 : check rules3 v3 2705 bins3 (restrictWindow PackedActualS8Row222.row (447/2) (224)) (224) entry=true := by decide +kernel
def certificate : Tree := (.split (.split (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1)) (.split (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job8 entry :=
  priceJob pe _ _ _ 224 certificate rfl rfl (by decide +kernel) (S8RowBasis.geometry 32).2 (by decide +kernel) (by decide +kernel) (by
    change verify certificate (restrictWindow PackedActualS8Row222.row 222 224) 224 entry=true
    exact (windowNode PackedActualS8Row222.row (222) (223) (224) entry (.split (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1)) (.split (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3)) (by decide +kernel) (windowNode PackedActualS8Row222.row (222) (445/2) (223) entry (.leaf rules0 v0 2565 bins0) (.leaf rules1 v1 2611 bins1) (by decide +kernel) ok0 ok1) (windowNode PackedActualS8Row222.row (223) (447/2) (224) entry (.leaf rules2 v2 2657 bins2) (.leaf rules3 v3 2705 bins3) (by decide +kernel) ok2 ok3)))
end ClosedCusp.SimplifiedKeptCoupon222J8K78End83MixedD2

namespace ClosedCusp.SimplifiedKeptCoupon222J55K16End17PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 77842253530426612317598924549259297942264249063019842301919606614712922042850847056132332924025506607167511/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 76401323036993632157986290524723927499161730720264051688093114140852616004970423079193311244769211244159837/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 149974130939604710531935827346626758689402845651449658593612540364046886993727346470961837510784367185504063/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 294395948355487555666932372967073248310179505782192658751905525033847080225870949248610261742644287825115233/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 57789282635035838890894251089479587764831962887843318274165279083771497329968061439089178745501321897874539/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 283597753818221359553366916307653874174346167764469762521647122424298356060165609817162013136395673398125197/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 69587025745479397595256279378810368011699514497470966781286951771200045074273117277287009467892708750688131/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private def q7 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 273195627929032647849504520616568986177285622992954587992416729521195079686116641496286757720926309651832481/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base7 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s7 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3))) (.split (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7))))
private def physicalStep : AbelStep := (priorityStep (523/640) (2617/3200) 1550083077777000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (889/4)) (889/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (889/4) (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (445/2) (891/4)) (891/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (891/4) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row 223 (893/4)) (893/4) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (893/4) (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (447/2) (895/4)) (895/4) physicalStep = true := by decide +kernel
private theorem leafCheck7 : S8FlexTree.check base7 q7 s7 (H25.restrictWindow row (895/4) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job55 (priorityStep (523/640) (2617/3200) 1550083077777000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3))) (.split (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7))) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 222 (889/4) (445/2) physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row (445/2) (891/4) 223 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7)) (by decide +kernel) (S8FlexTree.windowNode row 223 (893/4) (447/2) physicalStep (.leaf base4 q4 s4) (.leaf base5 q5 s5) (by decide +kernel) leafCheck4 leafCheck5) (S8FlexTree.windowNode row (447/2) (895/4) 224 physicalStep (.leaf base6 q6 s6) (.leaf base7 q7 s7) (by decide +kernel) leafCheck6 leafCheck7))))
end ClosedCusp.SimplifiedKeptCoupon222J55K16End17PureD3

namespace ClosedCusp.SimplifiedKeptCoupon222J55K18End19PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 334664570922622864469128305473230856804873118272046393361502327184012871099333055897990889082374277366869303/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 12897669995015772954509512707055440166216558814683370165016892891305639851268270191082366956626867959766571/400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 79124694008101207252837941995393389989075454020145850866722636678779754418786389012854629982136908973975679/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 155332669030485379641431334622456697134517084143164974481891755919698039011283862870541260316204755272641823/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 304939417088474736438352509936919398061091864400685676614948732438025297285986596110552852643539317861122061/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 299319031452453346616527126224642338720424857259661162614825841061309290222303112213009016568524693701162817/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨6555, 18, 101204509/10000000, 17575967/2000000, 10984979/1250000, 0, 524288/524287, 29380223601477102820844513143127193714428834474736473706420919977496849978461112132352862897076465101270071/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 6555, 10984979/1250000, 17575967/2000000, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))))
private def physicalStep : AbelStep := (priorityStep (2617/3200) (2619/3200) 1548365376797000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (445/2) (891/4)) (891/4) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (891/4) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row 223 (893/4)) (893/4) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (893/4) (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (447/2) (895/4)) (895/4) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (895/4) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job55 (priorityStep (2617/3200) (2619/3200) 1548365376797000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2)) (by decide +kernel) leafCheck0 (S8FlexTree.windowNode row (445/2) (891/4) 223 physicalStep (.leaf base1 q1 s1) (.leaf base2 q2 s2) (by decide +kernel) leafCheck1 leafCheck2)) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6)) (by decide +kernel) (S8FlexTree.windowNode row 223 (893/4) (447/2) physicalStep (.leaf base3 q3 s3) (.leaf base4 q4 s4) (by decide +kernel) leafCheck3 leafCheck4) (S8FlexTree.windowNode row (447/2) (895/4) 224 physicalStep (.leaf base5 q5 s5) (.leaf base6 q6 s6) (by decide +kernel) leafCheck5 leafCheck6))))
end ClosedCusp.SimplifiedKeptCoupon222J55K18End19PureD3

namespace ClosedCusp.SimplifiedKeptCoupon222J55K20End21PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 179851510508757782059750981217028966495791837402054307842684407139246971011509234385538965164121612865469559/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 2166387825756409944636952680718754832221455828434648049946240998115594059655053085544904326135148042276033/62500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 20876049128793056960288871139878648412302205459614434930625503847962880145192497495798632421269487798780417/625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 327887110678110789528745425793474896778850797295892117355553784324469378591923539857405587424980116767610531/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 64373984683096579270985685329511893731489155376623941546468095555302820484322633650214336202023902409053311/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 39495394994801258508170908873935455445939330233592111089679191282187102171180379779495472229480007939619463/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5))))
private def physicalStep : AbelStep := (priorityStep (2619/3200) (2621/3200) 1547188975944000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (445/2) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 223 (893/4)) (893/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (893/4) (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (447/2) (895/4)) (895/4) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (895/4) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job55 (priorityStep (2619/3200) (2621/3200) 1547188975944000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5))) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (by decide +kernel) (S8FlexTree.windowNode row 223 (893/4) (447/2) physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3) (S8FlexTree.windowNode row (447/2) (895/4) 224 physicalStep (.leaf base4 q4 s4) (.leaf base5 q5 s5) (by decide +kernel) leafCheck4 leafCheck5))))
end ClosedCusp.SimplifiedKeptCoupon222J55K20End21PureD3

namespace ClosedCusp.SimplifiedKeptCoupon222J55K22End23PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 193307380838712074404132287881459633810351539193183085811106008796603477372393628300911322113328824586342197/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 189775338543298882560337545434543550446366540508865321895735475551130345267412266004801747064754835592878201/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 186307832442636561166539558902057875820541387572636947347599996747263522255273519732773521788338772438953797/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 365807366709600313570832899135448870139828241788596320553808706877316533844647456190156625120482453172106101/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 359123467286897651732253253312544654419768459931393425198808805399146840726951390601877908727037359840797583/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 35256169364830548513369165776664501169519730385305672065571634682957951609906247292247362731147288178958919/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 173059907177913058420974131841267957721436273496315677781075757606397843753603531141458848107286629301922647/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private def q7 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 339795638743486970029360256628008347231531877322769712113358530138544562344125955407823329838199657271730731/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base7 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s7 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3))) (.split (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7))))
private def physicalStep : AbelStep := (priorityStep (2621/3200) (2623/3200) 1544950162113000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (889/4)) (889/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (889/4) (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (445/2) (891/4)) (891/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (891/4) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row 223 (893/4)) (893/4) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (893/4) (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (447/2) (895/4)) (895/4) physicalStep = true := by decide +kernel
private theorem leafCheck7 : S8FlexTree.check base7 q7 s7 (H25.restrictWindow row (895/4) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job55 (priorityStep (2621/3200) (2623/3200) 1544950162113000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3))) (.split (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7))) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 222 (889/4) (445/2) physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row (445/2) (891/4) 223 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7)) (by decide +kernel) (S8FlexTree.windowNode row 223 (893/4) (447/2) physicalStep (.leaf base4 q4 s4) (.leaf base5 q5 s5) (by decide +kernel) leafCheck4 leafCheck5) (S8FlexTree.windowNode row (447/2) (895/4) 224 physicalStep (.leaf base6 q6 s6) (.leaf base7 q7 s7) (by decide +kernel) leafCheck6 leafCheck7))))
end ClosedCusp.SimplifiedKeptCoupon222J55K22End23PureD3

namespace ClosedCusp.SimplifiedKeptCoupon222J55K24End25PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 51942493255989731777804137782748662636307900592038734557533637424023648946841628060738045680446044663862829/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 400558570547659012134222456174310364225618427278018134546297919692674929570012820407648040620037373840841129/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 393271661766969730959988160707164658590896244796675215088940652283121816452749352653597406393207936055290209/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 386117315471475780860866520658691526568449805437980708644118884058470610619333006890506216474250098625579471/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 379093120101898729349957518468589481364750654815342114932058387360775464129576935091729826361782954990859713/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 46524588496216131039244798233247536050038298214710206815169701575018489519785977262552153556125289215317957/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 73085150891826972364105525422569857786984619579943954970576775266373756131266321443903706259764122459818021/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))))
private def physicalStep : AbelStep := (priorityStep (2623/3200) (105/128) 1543468928266000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (445/2) (891/4)) (891/4) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (891/4) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row 223 (893/4)) (893/4) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (893/4) (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (447/2) (895/4)) (895/4) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (895/4) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job55 (priorityStep (2623/3200) (105/128) 1543468928266000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2)) (by decide +kernel) leafCheck0 (S8FlexTree.windowNode row (445/2) (891/4) 223 physicalStep (.leaf base1 q1 s1) (.leaf base2 q2 s2) (by decide +kernel) leafCheck1 leafCheck2)) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6)) (by decide +kernel) (S8FlexTree.windowNode row 223 (893/4) (447/2) physicalStep (.leaf base3 q3 s3) (.leaf base4 q4 s4) (by decide +kernel) leafCheck3 leafCheck4) (S8FlexTree.windowNode row (447/2) (895/4) 224 physicalStep (.leaf base5 q5 s5) (.leaf base6 q6 s6) (by decide +kernel) leafCheck5 leafCheck6))))
end ClosedCusp.SimplifiedKeptCoupon222J55K24End25PureD3

namespace ClosedCusp.SimplifiedKeptCoupon222J55K26End27PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 446629213050013562526786967600266428456890759044655407357711213886508238775037572386878294041983532903027353/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 215298474486553018218732402590353321880024218756007196464274083135437922895221515133604442130782415861657947/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 422797936903589580812123601262902140438818211662495000722105287727627694515116124134228392505410441451600569/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 415140181267509356547633022632092222015648706756498152499035573159676004577060865987000554933330240047566499/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 101905280903794624220037286797985251266118461438900134731133134060841513792295557218768382412493866331439651/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 400238251835789299679473822908580863905700576943653620703337018559028952949577693993501907337651317075895983/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 392989099318119129442294714586216661112833785661478820384024360893777009079044688887183124172388025778924857/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))))
private def physicalStep : AbelStep := (priorityStep (105/128) (2627/3200) 1541717041025000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (445/2) (891/4)) (891/4) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (891/4) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row 223 (893/4)) (893/4) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (893/4) (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (447/2) (895/4)) (895/4) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (895/4) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job55 (priorityStep (105/128) (2627/3200) 1541717041025000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2)) (by decide +kernel) leafCheck0 (S8FlexTree.windowNode row (445/2) (891/4) 223 physicalStep (.leaf base1 q1 s1) (.leaf base2 q2 s2) (by decide +kernel) leafCheck1 leafCheck2)) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6)) (by decide +kernel) (S8FlexTree.windowNode row 223 (893/4) (447/2) physicalStep (.leaf base3 q3 s3) (.leaf base4 q4 s4) (by decide +kernel) leafCheck3 leafCheck4) (S8FlexTree.windowNode row (447/2) (895/4) 224 physicalStep (.leaf base5 q5 s5) (.leaf base6 q6 s6) (by decide +kernel) leafCheck5 leafCheck6))))
end ClosedCusp.SimplifiedKeptCoupon222J55K26End27PureD3

namespace ClosedCusp.SimplifiedKeptCoupon222J55K28End29PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 96008894377953118710276994578416629310204898382006773038069938250947676257813620518554006152993891220453677/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 231443971116936705130726639483184091146090739613655889037695391978740292966352002077996339763128032087350423/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 227270501320603080440920974408805579971977569408183776907215216929715876855150048246091441890822910056003929/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 223172288831931658039828916335490817982799767018499532268056379069450194607087359387473354258222498682916913/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 438295953175406707364335172128168833947312194310178671178412248818396657183052529351736724114158282434668967/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 430392463991371718037443514781009481860476282149583439240842408087277454360194458287865401817467005183504087/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 211315746493365183823113627426049354153926442050263041611807855547251887007031674952887964152864671546891041/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))))
private def physicalStep : AbelStep := (priorityStep (2627/3200) (2629/3200) 1539720001132000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (445/2) (891/4)) (891/4) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (891/4) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row 223 (893/4)) (893/4) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (893/4) (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (447/2) (895/4)) (895/4) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (895/4) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job55 (priorityStep (2627/3200) (2629/3200) 1539720001132000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2)) (by decide +kernel) leafCheck0 (S8FlexTree.windowNode row (445/2) (891/4) 223 physicalStep (.leaf base1 q1 s1) (.leaf base2 q2 s2) (by decide +kernel) leafCheck1 leafCheck2)) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6)) (by decide +kernel) (S8FlexTree.windowNode row 223 (893/4) (447/2) physicalStep (.leaf base3 q3 s3) (.leaf base4 q4 s4) (by decide +kernel) leafCheck3 leafCheck4) (S8FlexTree.windowNode row (447/2) (895/4) 224 physicalStep (.leaf base5 q5 s5) (.leaf base6 q6 s6) (by decide +kernel) leafCheck5 leafCheck6))))
end ClosedCusp.SimplifiedKeptCoupon222J55K28End29PureD3

namespace ClosedCusp.SimplifiedKeptCoupon222J55K30End31PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 103191949052431988353532532259794219202805255391330076007541820645360465996675285492157728630112589398313337/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 248800238339464157757630042542264838056982263444996037529843722430452675395038288116747231017350452673343861/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 119973620357382519998772273733163579533712571734770128512003310725015217130694476587418577196793628286071867/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 235639582250031617503246101125688317218382031642233439567231343866695495925301755513735079268871685294269413/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 57852314281220914389470045353552518135987930054016214886607347945585469742350664318687249251166403742527603/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 11362743850536454755239988724160369613201006467157288938285654280423793211641049642570806801054972941897309/250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5))))
private def physicalStep : AbelStep := (priorityStep (2629/3200) (2631/3200) 1538526984026000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (445/2) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 223 (893/4)) (893/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (893/4) (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (447/2) (895/4)) (895/4) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (895/4) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job55 (priorityStep (2629/3200) (2631/3200) 1538526984026000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5))) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (by decide +kernel) (S8FlexTree.windowNode row 223 (893/4) (447/2) physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3) (S8FlexTree.windowNode row (447/2) (895/4) 224 physicalStep (.leaf base4 q4 s4) (.leaf base5 q5 s5) (by decide +kernel) leafCheck4 leafCheck5))))
end ClosedCusp.SimplifiedKeptCoupon222J55K30End31PureD3

namespace ClosedCusp.SimplifiedKeptCoupon222J55K32End33PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 554562075640618583872658091314557042610482378574661068417639318775070621364466289443231056360460403225648071/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 21786021521356513790104282846893718531213284840164393967279782069954994245215480937085535590988839996700649/400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 106983229330261546859253962153268288430853907886899885491524549791307953274038448915602819362889230277121439/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 262677867703186823775901845498848494709849490791008909904857272715667542518138665033160035099988286775311747/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 515966194799285241786333100630016210007470682214083123438682257712028056696239706873821034611987435167138587/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 162158230689748608684723394839875193173784743640126027813656321749519131026801181861377475897981768482449/3200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 99537512876459783464173050878634763972031515014094904179945706067910934063231737182662138840724416498518851/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private def q7 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 488792529493613803081386737747271893452674424065344669701756582171601743547048005180304153117088641391075333/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base7 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s7 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3))) (.split (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7))))
private def physicalStep : AbelStep := (priorityStep (2631/3200) (2633/3200) 1536136022374000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (889/4)) (889/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (889/4) (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (445/2) (891/4)) (891/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (891/4) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row 223 (893/4)) (893/4) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (893/4) (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (447/2) (895/4)) (895/4) physicalStep = true := by decide +kernel
private theorem leafCheck7 : S8FlexTree.check base7 q7 s7 (H25.restrictWindow row (895/4) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job55 (priorityStep (2631/3200) (2633/3200) 1536136022374000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3))) (.split (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7))) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 222 (889/4) (445/2) physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row (445/2) (891/4) 223 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7)) (by decide +kernel) (S8FlexTree.windowNode row 223 (893/4) (447/2) physicalStep (.leaf base4 q4 s4) (.leaf base5 q5 s5) (by decide +kernel) leafCheck4 leafCheck5) (S8FlexTree.windowNode row (447/2) (895/4) 224 physicalStep (.leaf base6 q6 s6) (.leaf base7 q7 s7) (by decide +kernel) leafCheck6 leafCheck7))))
end ClosedCusp.SimplifiedKeptCoupon222J55K32End33PureD3

namespace ClosedCusp.SimplifiedKeptCoupon222J55K34End35PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 119210499874393047527042057823215172344903073923680791941040415498404156055818598230968841119828904476599479/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 575030164476532473272636790315150799631821072256352709445529969464013006756290178998306081852058935248052629/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 56479869429773327323994866822497991507383830525077407421652203929616917320891161918644579344918687664861957/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 554749271928744010616682009487389275452549144248927681762367132302700219268152999717932120012315565003419917/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 544878658206042148457758225574071848507178390508457298612368908338906866865621442471176040230150677466396921/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 267591835800148598858802588690210050337791379809165675931626945413336656710369668048656726308632910378423599/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 525661187190903699471580432614790590944712245567679694282263017132823257257898694229114405871654447472711561/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))))
private def physicalStep : AbelStep := (priorityStep (2633/3200) (527/640) 1534415222586000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (445/2) (891/4)) (891/4) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (891/4) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row 223 (893/4)) (893/4) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (893/4) (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (447/2) (895/4)) (895/4) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (895/4) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job55 (priorityStep (2633/3200) (527/640) 1534415222586000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2)) (by decide +kernel) leafCheck0 (S8FlexTree.windowNode row (445/2) (891/4) 223 physicalStep (.leaf base1 q1 s1) (.leaf base2 q2 s2) (by decide +kernel) leafCheck1 leafCheck2)) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6)) (by decide +kernel) (S8FlexTree.windowNode row 223 (893/4) (447/2) physicalStep (.leaf base3 q3 s3) (.leaf base4 q4 s4) (by decide +kernel) leafCheck3 leafCheck4) (S8FlexTree.windowNode row (447/2) (895/4) 224 physicalStep (.leaf base5 q5 s5) (.leaf base6 q6 s6) (by decide +kernel) leafCheck5 leafCheck6))))
end ClosedCusp.SimplifiedKeptCoupon222J55K34End35PureD3

namespace ClosedCusp.SimplifiedKeptCoupon222J55K36End37PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 640647093649802723597462791968669098150017237351689858606821462583967739837098793618481768918872270363024831/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 618152381691799455113623700201353547328621689668364804845007854110947841562429738834277107150449525015264859/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 596447514987273828056824209897031632912566722673810560523031152406006178432364979928165534898020985280986589/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 36617660528925314326239602087281122216338540884636421856057356025517833262249575139436283208148587912003579/625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 575504760106004291944424394487797177407737158482121684453598992711927475778616524318717160425770453911719271/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 565310775116014172191366262911748815485475618415107073207344992046188858674643637178709948644679692621996509/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5))))
private def physicalStep : AbelStep := (priorityStep (527/640) (2637/3200) 1533017704418000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (445/2) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 223 (893/4)) (893/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (893/4) (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (447/2) (895/4)) (895/4) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (895/4) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job55 (priorityStep (527/640) (2637/3200) 1533017704418000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5))) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (by decide +kernel) (S8FlexTree.windowNode row 223 (893/4) (447/2) physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3) (S8FlexTree.windowNode row (447/2) (895/4) 224 physicalStep (.leaf base4 q4 s4) (.leaf base5 q5 s5) (by decide +kernel) leafCheck4 leafCheck5))))
end ClosedCusp.SimplifiedKeptCoupon222J55K36End37PureD3

namespace ClosedCusp.SimplifiedKeptCoupon222J55K38End39PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 172144525454716705947642315742366870265554997567303176629220337646205539349030971307111741168468596698642001/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 676436193343985694526420265573561031703975061715220488010869870839812253102366210491320679488899637572907759/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 664508386858440225568072559784094372203630926392285740073983284709348751574327573345168663371051383819018881/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 326395453518152984718180783541106709623011126835709835550397601164850795575027291163751726834747500356821811/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 160320011280784076447716966490796121022084960485757731457306708169559670718629464650299992464914654805691381/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 125994431552417438460963889143063784431211661690388478407368987964010680272613577261162555826341416661982709/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 618863665840741217185161246283030761828462787885170655079042679252544444101787589255494356849446246589575233/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private def q7 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 607951053358265956214872012911574538935528879329241892845193914852748507071208626773394527210527554230793157/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base7 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s7 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3))) (.split (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7))))
private def physicalStep : AbelStep := (priorityStep (2637/3200) (2639/3200) 1530768525754000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (889/4)) (889/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (889/4) (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (445/2) (891/4)) (891/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (891/4) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row 223 (893/4)) (893/4) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (893/4) (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (447/2) (895/4)) (895/4) physicalStep = true := by decide +kernel
private theorem leafCheck7 : S8FlexTree.check base7 q7 s7 (H25.restrictWindow row (895/4) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job55 (priorityStep (2637/3200) (2639/3200) 1530768525754000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3))) (.split (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7))) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 222 (889/4) (445/2) physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row (445/2) (891/4) 223 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7)) (by decide +kernel) (S8FlexTree.windowNode row 223 (893/4) (447/2) physicalStep (.leaf base4 q4 s4) (.leaf base5 q5 s5) (by decide +kernel) leafCheck4 leafCheck5) (S8FlexTree.windowNode row (447/2) (895/4) 224 physicalStep (.leaf base6 q6 s6) (.leaf base7 q7 s7) (by decide +kernel) leafCheck6 leafCheck7))))
end ClosedCusp.SimplifiedKeptCoupon222J55K38End39PureD3

namespace ClosedCusp.SimplifiedKeptCoupon222J55K40End41PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 37004757143536895868228216758928324205270435111984062917848003450055058301313542349844992879245384149092373/500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 714340685700644402042407238581814955808469763158205609699083035303897299975827686563108628732393843482499099/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 701801516753866678399801788170640887678868023867107155425071036164621589046715712903368256251565789072196559/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 689482453928752206743198788839932803257155053500688067896440347664869278034620324409111184078846894252579677/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 338689816797830896259471389813747479301484990663432691376788034115462224290885192014342239122573899227913979/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 665489259945123513490030524802598217537482148225382807529637606732550514081614828784612886320724040824644151/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 32690380189867619474137455403150322836174523460126235069529758800138186630844718580957644838151741607505037/500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))))
private def physicalStep : AbelStep := (priorityStep (2639/3200) (2641/3200) 1529306122821000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (445/2) (891/4)) (891/4) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (891/4) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row 223 (893/4)) (893/4) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (893/4) (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (447/2) (895/4)) (895/4) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (895/4) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job55 (priorityStep (2639/3200) (2641/3200) 1529306122821000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2)) (by decide +kernel) leafCheck0 (S8FlexTree.windowNode row (445/2) (891/4) 223 physicalStep (.leaf base1 q1 s1) (.leaf base2 q2 s2) (by decide +kernel) leafCheck1 leafCheck2)) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6)) (by decide +kernel) (S8FlexTree.windowNode row 223 (893/4) (447/2) physicalStep (.leaf base3 q3 s3) (.leaf base4 q4 s4) (by decide +kernel) leafCheck3 leafCheck4) (S8FlexTree.windowNode row (447/2) (895/4) 224 physicalStep (.leaf base5 q5 s5) (.leaf base6 q6 s6) (by decide +kernel) leafCheck5 leafCheck6))))
end ClosedCusp.SimplifiedKeptCoupon222J55K40End41PureD3

namespace ClosedCusp.SimplifiedKeptCoupon222J55K42End43PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 159093302285974636777112974094647938229267634390097070627413876701956463228893531405395406814761669673366449/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 390783400595739223492026952618017711535411195670673366169422111206938886094147673455466359194595451193091673/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 767909969744252494763629882815214147031473685101000300584502726656644166109841202694816853017807914589867861/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 754491773107120335914742900680986079944428535967855536979704057019977457430579390577406395976618754341483449/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 741308041456883334695133925380173640921885987276525341897186742942465837885604557426751198149763945968771283/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 728354677832409797929833029413473185164809480987339018657019783833794920785648578584442797921285079904765631/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 357813828430734046644096197885660877938612777460045344041050667451132325141028672741627394559740497298781451/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private def q7 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 703123023509806650976865819773658577150257767433892745569135653381037031221977631249800454170298271690812041/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base7 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s7 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3))) (.split (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7))))
private def physicalStep : AbelStep := (priorityStep (2641/3200) (2643/3200) 1527373191453000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (889/4)) (889/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (889/4) (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (445/2) (891/4)) (891/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (891/4) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row 223 (893/4)) (893/4) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (893/4) (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (447/2) (895/4)) (895/4) physicalStep = true := by decide +kernel
private theorem leafCheck7 : S8FlexTree.check base7 q7 s7 (H25.restrictWindow row (895/4) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job55 (priorityStep (2641/3200) (2643/3200) 1527373191453000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3))) (.split (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7))) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 222 (889/4) (445/2) physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row (445/2) (891/4) 223 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (.split (.leaf base6 q6 s6) (.leaf base7 q7 s7)) (by decide +kernel) (S8FlexTree.windowNode row 223 (893/4) (447/2) physicalStep (.leaf base4 q4 s4) (.leaf base5 q5 s5) (by decide +kernel) leafCheck4 leafCheck5) (S8FlexTree.windowNode row (447/2) (895/4) 224 physicalStep (.leaf base6 q6 s6) (.leaf base7 q7 s7) (by decide +kernel) leafCheck6 leafCheck7))))
end ClosedCusp.SimplifiedKeptCoupon222J55K42End43PureD3

namespace ClosedCusp.SimplifiedKeptCoupon222J55K44End45PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨3700, 15, 95480767/10000000, 41080441/5000000, 82160879/10000000, 0, 524288/524287, 106872571875013841110041330100423649801677344835696227325929709763268989499171388601979717745938960899223979/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3700, 82160879/10000000, 41080441/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨3700, 15, 95480767/10000000, 41080441/5000000, 82160879/10000000, 0, 524288/524287, 4127482400461618207518491944238151145618060708048220358449397985701133264694098489659673419685463016595881/50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3700, 82160879/10000000, 41080441/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 811137938714336616174301940759101829897032061226832274017482509672503521647490712499615862670037750889117089/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 797029147293466682566865060192890227735250218083513833030775918391005262964417595111230902110695771268440619/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 783165761722646279072309433301783433165174271229126541671337339872032952262277512399106940322519674045734303/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 769543513455446301333378343547520761424510826972249053259363272046581623510218969117203978691773834667382509/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private def q6 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 756158208191787574067942530191367504252896884614064861881659301251280526714686537653899482090201217706778679/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base6 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s6 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))))
private def physicalStep : AbelStep := (priorityStep (2643/3200) (529/640) 1525369395692000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (445/2) (891/4)) (891/4) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (891/4) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row 223 (893/4)) (893/4) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (893/4) (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (447/2) (895/4)) (895/4) physicalStep = true := by decide +kernel
private theorem leafCheck6 : S8FlexTree.check base6 q6 s6 (H25.restrictWindow row (895/4) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job55 (priorityStep (2643/3200) (529/640) 1525369395692000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2))) (.split (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6))) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2)) (by decide +kernel) leafCheck0 (S8FlexTree.windowNode row (445/2) (891/4) 223 physicalStep (.leaf base1 q1 s1) (.leaf base2 q2 s2) (by decide +kernel) leafCheck1 leafCheck2)) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.split (.leaf base3 q3 s3) (.leaf base4 q4 s4)) (.split (.leaf base5 q5 s5) (.leaf base6 q6 s6)) (by decide +kernel) (S8FlexTree.windowNode row 223 (893/4) (447/2) physicalStep (.leaf base3 q3 s3) (.leaf base4 q4 s4) (by decide +kernel) leafCheck3 leafCheck4) (S8FlexTree.windowNode row (447/2) (895/4) 224 physicalStep (.leaf base5 q5 s5) (.leaf base6 q6 s6) (by decide +kernel) leafCheck5 leafCheck6))))
end ClosedCusp.SimplifiedKeptCoupon222J55K44End45PureD3

namespace ClosedCusp.SimplifiedKeptCoupon222J55K46End47PureD3
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨3700, 15, 95480767/10000000, 41080441/5000000, 82160879/10000000, 0, 524288/524287, 459473637874171436803146072553381511021418673588991168475900333103153985954139454080999604118704196725506443/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3700, 82160879/10000000, 41080441/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨3700, 15, 95480767/10000000, 41080441/5000000, 82160879/10000000, 0, 524288/524287, 887401473471905616131647659264053833266063884209336618669315514238943424360304141954517340731820485972924461/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3700, 82160879/10000000, 41080441/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨3700, 15, 95480767/10000000, 41080441/5000000, 82160879/10000000, 0, 524288/524287, 428469290840883845573065156386614628074031906411875421848878199864725547264433781842735168181544983106031723/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3700, 82160879/10000000, 41080441/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨3700, 15, 95480767/10000000, 41080441/5000000, 82160879/10000000, 0, 524288/524287, 421050779930420642186073470512660329939846682016048253169280794863573390033218861592540702647554981731942467/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3700, 82160879/10000000, 41080441/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private def q4 : ResidualQuote := ⟨⟨3700, 15, 95480767/10000000, 41080441/5000000, 82160879/10000000, 0, 524288/524287, 413760713007204822957139928734419468642542401134390884935669498589008866725330548974841110315113506690594113/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 3700, 82160879/10000000, 41080441/5000000, 0⟩
private def base4 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s4 : List S9Harmonic.FlexSlab := [
]
private def q5 : ResidualQuote := ⟨⟨4070, 15, 96434513/10000000, 649328/78125, 83113981/10000000, 0, 524288/524287, 813193732387914179026078638738639435377372970084525366957686594102977993481721596010380105210415000609177437/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4070, 83113981/10000000, 649328/78125, 0⟩
private def base5 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s5 : List S9Harmonic.FlexSlab := [
]
private abbrev row := PackedActualS8Row222.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5))))
private def physicalStep : AbelStep := (priorityStep (529/640) (2647/3200) 1524199957850000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 222 (445/2)) (445/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (445/2) 223) 223 physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row 223 (893/4)) (893/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (893/4) (447/2)) (447/2) physicalStep = true := by decide +kernel
private theorem leafCheck4 : S8FlexTree.check base4 q4 s4 (H25.restrictWindow row (447/2) (895/4)) (895/4) physicalStep = true := by decide +kernel
private theorem leafCheck5 : S8FlexTree.check base5 q5 s5 (H25.restrictWindow row (895/4) 224) 224 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob PackedActualS8Row222.row PackedActualS8Row222.job55 (priorityStep (529/640) (2647/3200) 1524199957850000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 224 certificate rfl rfl (S8RowBasis.geometry 32).1 (S8RowBasis.geometry 32).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 222 224) 224 physicalStep=true
      exact (S8FlexTree.windowNode row 222 223 224 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5))) (by decide +kernel) (S8FlexTree.windowNode row 222 (445/2) 223 physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row 223 (447/2) 224 physicalStep (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (.split (.leaf base4 q4 s4) (.leaf base5 q5 s5)) (by decide +kernel) (S8FlexTree.windowNode row 223 (893/4) (447/2) physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3) (S8FlexTree.windowNode row (447/2) (895/4) 224 physicalStep (.leaf base4 q4 s4) (.leaf base5 q5 s5) (by decide +kernel) leafCheck4 leafCheck5))))
end ClosedCusp.SimplifiedKeptCoupon222J55K46End47PureD3
