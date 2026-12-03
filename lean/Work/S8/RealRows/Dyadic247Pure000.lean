import FlexWindowJoin
import S8.RealRows.ActualS8Row247
import S8.S8RawGeometry
import S9High.FlexTree

section
namespace ClosedCusp.DyadicPure247J71K12End15PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨17002, 25, 110737871/10000000, 6088179/625000, 97410861/10000000, 0, 524288/524287, 116486031659911825522175408806504944291247076016492183069081166445347998252354134440505903200780648554361/31250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 17002, 97410861/10000000, 6088179/625000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨17002, 25, 110737871/10000000, 6088179/625000, 97410861/10000000, 0, 524288/524287, 17608203513203939852431519777934573884507381073370785177502172406013804078647821356653075963470290588851169/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 17002, 97410861/10000000, 6088179/625000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨18702, 26, 2233903/200000, 98363859/10000000, 6147741/625000, 0, 524288/524287, 33271031142559470286124130019078569217351609429657123120013753348105192171241054570281919073427445572760527/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 18702, 6147741/625000, 98363859/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨18702, 26, 2233903/200000, 98363859/10000000, 6147741/625000, 0, 524288/524287, 3929139876688300957427878792751658549057777241152415816504294628655826166542005121899671310008071358042461/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 18702, 6147741/625000, 98363859/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := ActualS8Row247.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (391/480) (979/1200) 1599119193085000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 247 (991/4)) (991/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (991/4) (497/2)) (497/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (497/2) (997/4)) (997/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (997/4) 250) 250 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job71 (priorityStep (391/480) (979/1200) 1599119193085000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 250 certificate rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 247 250) 250 physicalStep=true
      exact (S8FlexTree.windowNode row 247 (497/2) 250 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 247 (991/4) (497/2) physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row (497/2) (997/4) 250 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
#print axioms paid
end ClosedCusp.DyadicPure247J71K12End15PureD2
end

section
namespace ClosedCusp.DyadicPure247J71K16End19PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨15456, 24, 27445609/2500000, 96457527/10000000, 24114381/2500000, 0, 524288/524287, 21883652615098973115761412742789715864957334453629194382041802336780243054908143294613748694170911004891573/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 15456, 24114381/2500000, 96457527/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨15456, 24, 27445609/2500000, 96457527/10000000, 24114381/2500000, 0, 524288/524287, 41369735325539447157526336384500607212856943960565231628614687264090236429505836417957166197665980331386857/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 15456, 24114381/2500000, 96457527/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨17002, 25, 110737871/10000000, 6088179/625000, 97410861/10000000, 0, 524288/524287, 3910350413176319957051201354042617856333782076112301102017781641704514454261258719335685919415851525747963/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 17002, 97410861/10000000, 6088179/625000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨17002, 25, 110737871/10000000, 6088179/625000, 97410861/10000000, 0, 524288/524287, 36961416923517214746735627664552332622885721369339884807182375099890386585877404604443856093111152206497911/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 17002, 97410861/10000000, 6088179/625000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := ActualS8Row247.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (979/1200) (1961/2400) 1596226594503000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 247 (991/4)) (991/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (991/4) (497/2)) (497/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (497/2) (997/4)) (997/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (997/4) 250) 250 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job71 (priorityStep (979/1200) (1961/2400) 1596226594503000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 250 certificate rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 247 250) 250 physicalStep=true
      exact (S8FlexTree.windowNode row 247 (497/2) 250 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 247 (991/4) (497/2) physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row (497/2) (997/4) 250 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
#print axioms paid
end ClosedCusp.DyadicPure247J71K16End19PureD2
end

section
namespace ClosedCusp.DyadicPure247J71K20End23PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨14051, 24, 54410817/5000000, 9550449/1000000, 95504487/10000000, 0, 524288/524287, 51389665026156273245542152946233517155604590303116572515605730260562962743989254208430623592471335994704327/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 14051, 95504487/10000000, 9550449/1000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨15456, 24, 27445609/2500000, 96457527/10000000, 24114381/2500000, 0, 524288/524287, 6074778581265440845112924499882267699122387260402696541801832444341787114501513616038826437512709647026533/1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 15456, 24114381/2500000, 96457527/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨15456, 24, 27445609/2500000, 96457527/10000000, 24114381/2500000, 0, 524288/524287, 2872401273105674863796902802029018923664931407914079823118259506237256588011430486546041507587315872116407/625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 15456, 24114381/2500000, 96457527/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨15456, 24, 27445609/2500000, 96457527/10000000, 24114381/2500000, 0, 524288/524287, 43462003894906185904746702345677279775864074784746133748884508743770294660210250658135653224302740614837951/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 15456, 24114381/2500000, 96457527/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := ActualS8Row247.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (1961/2400) (491/600) 1593371405015000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 247 (991/4)) (991/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (991/4) (497/2)) (497/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (497/2) (997/4)) (997/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (997/4) 250) 250 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job71 (priorityStep (1961/2400) (491/600) 1593371405015000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 250 certificate rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 247 250) 250 physicalStep=true
      exact (S8FlexTree.windowNode row 247 (497/2) 250 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 247 (991/4) (497/2) physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row (497/2) (997/4) 250 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
#print axioms paid
end ClosedCusp.DyadicPure247J71K20End23PureD2
end

section
namespace ClosedCusp.DyadicPure247J71K24End27PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨12774, 23, 53934029/5000000, 94551673/10000000, 9455167/1000000, 0, 524288/524287, 60339508169637563749404053215754425300666096655125644100056081193177142275279465137485250437705960616769153/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 12774, 9455167/1000000, 94551673/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨14051, 24, 54410817/5000000, 9550449/1000000, 95504487/10000000, 0, 524288/524287, 11417949906349278073083223683009996360915013800704308603876332307596206554250493081843041584092135012224411/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 14051, 95504487/10000000, 9550449/1000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨14051, 24, 54410817/5000000, 9550449/1000000, 95504487/10000000, 0, 524288/524287, 54015016039483808082954033381173586943079621430637868194238660734017228727043267856372935116552825209524877/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 14051, 95504487/10000000, 9550449/1000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨14051, 24, 54410817/5000000, 9550449/1000000, 95504487/10000000, 0, 524288/524287, 12776470301920250475395707342242031470425259849383884589115568084574892170288119099736049874910349588425689/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 14051, 95504487/10000000, 9550449/1000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := ActualS8Row247.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (491/600) (1967/2400) 1590665008982000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 247 (991/4)) (991/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (991/4) (497/2)) (497/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (497/2) (997/4)) (997/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (997/4) 250) 250 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job71 (priorityStep (491/600) (1967/2400) 1590665008982000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 250 certificate rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 247 250) 250 physicalStep=true
      exact (S8FlexTree.windowNode row 247 (497/2) 250 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 247 (991/4) (497/2) physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row (497/2) (997/4) 250 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
#print axioms paid
end ClosedCusp.DyadicPure247J71K24End27PureD2
end

section
namespace ClosedCusp.DyadicPure247J71K28End31PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨12774, 23, 53934029/5000000, 94551673/10000000, 9455167/1000000, 0, 524288/524287, 70848024487037203991387654989512228405103146007459703101524116472123534072825364815939142343397226195804111/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 12774, 9455167/1000000, 94551673/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨12774, 23, 53934029/5000000, 94551673/10000000, 9455167/1000000, 0, 524288/524287, 67064985538094372016016456058193374671955262783660318829810091907611436888762278395909944200091628027978029/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 12774, 9455167/1000000, 94551673/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨12774, 23, 53934029/5000000, 94551673/10000000, 9455167/1000000, 0, 524288/524287, 31741973878521742189757803592691631690688073611384981653631323084910758273427289549028688690543542052719203/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 12774, 9455167/1000000, 94551673/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨12774, 23, 53934029/5000000, 94551673/10000000, 9455167/1000000, 0, 524288/524287, 60094124981653482810537775664386837522551147784913100936055997454855715619131210632008428195214519240717141/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 12774, 9455167/1000000, 94551673/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := ActualS8Row247.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (1967/2400) (197/240) 1587913723147000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 247 (991/4)) (991/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (991/4) (497/2)) (497/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (497/2) (997/4)) (997/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (997/4) 250) 250 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job71 (priorityStep (1967/2400) (197/240) 1587913723147000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 250 certificate rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 247 250) 250 physicalStep=true
      exact (S8FlexTree.windowNode row 247 (497/2) 250 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 247 (991/4) (497/2) physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row (497/2) (997/4) 250 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
#print axioms paid
end ClosedCusp.DyadicPure247J71K28End31PureD2
end

section
namespace ClosedCusp.DyadicPure247J71K32End35PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨11613, 22, 53462059/5000000, 46799403/5000000, 93598803/10000000, 0, 524288/524287, 41593333505505800077538721249920190289776537536438468329029877356853890576564787228987287538923087419893243/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 11613, 93598803/10000000, 46799403/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨11613, 22, 53462059/5000000, 46799403/5000000, 93598803/10000000, 0, 524288/524287, 19695796189838578027069480016274102568088399419897615781093143883074971876599947998131162410887394267618289/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 11613, 93598803/10000000, 46799403/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨11613, 22, 53462059/5000000, 46799403/5000000, 93598803/10000000, 0, 524288/524287, 18653200157679439330190193242328502692355734275281017689528157380467343953761642240005611852073102006779443/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 11613, 93598803/10000000, 46799403/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨12774, 23, 53934029/5000000, 94551673/10000000, 9455167/1000000, 0, 524288/524287, 70663175587075602051011535654534319463748475521949508718301028837855120703123901183766876722508236733700557/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 12774, 9455167/1000000, 94551673/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := ActualS8Row247.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (197/240) (1973/2400) 1584524096835000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 247 (991/4)) (991/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (991/4) (497/2)) (497/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (497/2) (997/4)) (997/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (997/4) 250) 250 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job71 (priorityStep (197/240) (1973/2400) 1584524096835000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 250 certificate rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 247 250) 250 physicalStep=true
      exact (S8FlexTree.windowNode row 247 (497/2) 250 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 247 (991/4) (497/2) physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row (497/2) (997/4) 250 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
#print axioms paid
end ClosedCusp.DyadicPure247J71K32End35PureD2
end

section
namespace ClosedCusp.DyadicPure247J71K36End39PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨9597, 21, 105020169/10000000, 4584603/500000, 91692057/10000000, 0, 524288/524287, 763079406865091717798353869831468976549323874136055829750435928207199637892625157281513711767519060092633/78125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 9597, 91692057/10000000, 4584603/500000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨10557, 21, 105972897/10000000, 46322723/5000000, 92645443/10000000, 0, 524288/524287, 46274446725265582109573142865946779411972292834559476975121833710327051366916340761130876796881158181285343/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 10557, 92645443/10000000, 46322723/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨10557, 21, 105972897/10000000, 46322723/5000000, 92645443/10000000, 0, 524288/524287, 87692561893988491857749726951443991349089708677993276498989121034748854979544847365469881448554405704250031/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 10557, 92645443/10000000, 46322723/5000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨11613, 22, 53462059/5000000, 46799403/5000000, 93598803/10000000, 0, 524288/524287, 16618211466010494606639823886844306711809138817896718745130065803382945221582799324774146707716952394674151/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 11613, 93598803/10000000, 46799403/5000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := ActualS8Row247.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (1973/2400) (247/300) 1580965190610000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 247 (991/4)) (991/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (991/4) (497/2)) (497/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (497/2) (997/4)) (997/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (997/4) 250) 250 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job71 (priorityStep (1973/2400) (247/300) 1580965190610000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 250 certificate rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 247 250) 250 physicalStep=true
      exact (S8FlexTree.windowNode row 247 (497/2) 250 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 247 (991/4) (497/2) physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row (497/2) (997/4) 250 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
#print axioms paid
end ClosedCusp.DyadicPure247J71K36End39PureD2
end

section
namespace ClosedCusp.DyadicPure247J71K40End43PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨9597, 21, 105020169/10000000, 4584603/500000, 91692057/10000000, 0, 524288/524287, 114684752632487969637111672757898317561493743478542793969557711317738501896148213021645878403204849585311487/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 9597, 91692057/10000000, 4584603/500000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨9597, 21, 105020169/10000000, 4584603/500000, 91692057/10000000, 0, 524288/524287, 51532614688939974165552608192019609195018196329794997712635705798997411093868599752943688720094241519145103/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 9597, 91692057/10000000, 4584603/500000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨9597, 21, 105020169/10000000, 4584603/500000, 91692057/10000000, 0, 524288/524287, 48852346012374735692857958793489168357559245879566663230482755863654168771463577490753513670694768140660493/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 9597, 91692057/10000000, 4584603/500000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private abbrev row := ActualS8Row247.row
def certificate : S8FlexTree.Tree := (.split (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2)))
private def physicalStep : AbelStep := (priorityStep (247/300) (1979/2400) 1576492392285000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 247 (497/2)) (497/2) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (497/2) (997/4)) (997/4) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (997/4) 250) 250 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job71 (priorityStep (247/300) (1979/2400) 1576492392285000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 250 certificate rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 247 250) 250 physicalStep=true
      exact (S8FlexTree.windowNode row 247 (497/2) 250 physicalStep (.leaf base0 q0 s0) (.split (.leaf base1 q1 s1) (.leaf base2 q2 s2)) (by decide +kernel) leafCheck0 (S8FlexTree.windowNode row (497/2) (997/4) 250 physicalStep (.leaf base1 q1 s1) (.leaf base2 q2 s2) (by decide +kernel) leafCheck1 leafCheck2)))
#print axioms paid
end ClosedCusp.DyadicPure247J71K40End43PureD2
end
