import Mertens.Range106000001Input
namespace DusartWork.Range106000001
open LegendreP2.Primes DusartWork.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
private theorem edge0 : Span 10296 mask 102000001 102051643 3575914121594499 3575945274609291 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2914548431505/1000000000000) (2914575879763/1000000000000) (18440989547044/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge1 : Span 10296 mask 102051643 102103427 3575945274609291 3575976180297408 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2914575879758/1000000000000) (2914603388790/1000000000000) (18441496847706/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge2 : Span 10296 mask 102103427 102155237 3575976180297408 3576007147360562 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2914603388785/1000000000000) (2914630896914/1000000000000) (18442004145660/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge3 : Span 10296 mask 102155237 102206119 3576007147360562 3576038120963759 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2914630896909/1000000000000) (2914657898012/1000000000000) (18442502106743/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge4 : Span 10296 mask 102206119 102257291 3576038120963759 3576068517357923 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2914657898007/1000000000000) (2914685038713/1000000000000) (18443002655971/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge5 : Span 10296 mask 102257291 102307661 3576068517357923 3576099074858366 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2914685038708/1000000000000) (2914711740068/1000000000000) (18443495115706/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge6 : Span 10296 mask 102307661 102357433 3576099074858366 3576129133314564 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2914711740063/1000000000000) (2914738110811/1000000000000) (18443981490788/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge7 : Span 10296 mask 102357433 102407857 3576129133314564 3576158814233426 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2914738110806/1000000000000) (2914764813222/1000000000000) (18444473996144/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge8 : Span 10296 mask 102407857 102457867 3576158814233426 3576188876259685 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2914764813217/1000000000000) (2914791282710/1000000000000) (18444962218381/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge9 : Span 10296 mask 102457867 102507707 3576188876259685 3576218681871532 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2914791282705/1000000000000) (2914817648671/1000000000000) (18445448543962/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge10 : Span 10296 mask 102507707 102557569 3576218681871532 3576248363220534 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2914817648666/1000000000000) (2914844012752/1000000000000) (18445934847660/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge11 : Span 10296 mask 102557569 102606899 3576248363220534 3576278041105221 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2914844012747/1000000000000) (2914870082248/1000000000000) (18446415730158/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge12 : Span 10296 mask 102606899 102656947 3576278041105221 3576307386568757 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2914870082243/1000000000000) (2914896517688/1000000000000) (18446903375713/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge13 : Span 10296 mask 102656947 102707191 3576307386568757 3576337156273940 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2914896517683/1000000000000) (2914923042992/1000000000000) (18447392691924/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge14 : Span 10296 mask 102707191 102756943 3576337156273940 3576367010103020 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2914923042987/1000000000000) (2914949295079/1000000000000) (18447876980836/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge15 : Span 10296 mask 102756943 102807629 3576367010103020 3576396564550186 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2914949295074/1000000000000) (2914976026223/1000000000000) (18448370120297/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge16 : Span 10296 mask 102807629 102858061 3576396564550186 3576426662966267 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2914976026218/1000000000000) (2915002609626/1000000000000) (18448860547271/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge17 : Span 10296 mask 102858061 102908053 3576426662966267 3576456593434727 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2915002609621/1000000000000) (2915028947541/1000000000000) (18449346458192/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge18 : Span 10296 mask 102908053 102958633 3576456593434727 3576486235818738 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2915028947536/1000000000000) (2915055581516/1000000000000) (18449837844166/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge19 : Span 10296 mask 102958633 103009411 3576486235818738 3576516224361943 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2915055581511/1000000000000) (2915082305881/1000000000000) (18450330910955/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge20 : Span 10296 mask 103009411 103059973 3576516224361943 3576546307433043 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2915082305876/1000000000000) (2915108902770/1000000000000) (18450821638884/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge21 : Span 10296 mask 103059973 103110467 3576546307433043 3576576255736000 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2915108902765/1000000000000) (2915135450165/1000000000000) (18451311466630/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge22 : Span 10296 mask 103110467 103161269 3576576255736000 3576606134636574 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2915135450160/1000000000000) (2915162145665/1000000000000) (18451804040184/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge23 : Span 10296 mask 103161269 103212787 3576606134636574 3576636195196811 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2915162145660/1000000000000) (2915189203259/1000000000000) (18452303308377/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge24 : Span 10296 mask 103212787 103264949 3576636195196811 3576666655062974 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2915189203254/1000000000000) (2915216584586/1000000000000) (18452808563831/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge25 : Span 10296 mask 103264949 103316047 3576666655062974 3576697481239688 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2915216584581/1000000000000) (2915243393254/1000000000000) (18453303265687/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge26 : Span 10296 mask 103316047 103366843 3576697481239688 3576727660139655 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2915243393249/1000000000000) (2915270029627/1000000000000) (18453794801305/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge27 : Span 10296 mask 103366843 103417417 3576727660139655 3576757650060520 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2915270029622/1000000000000) (2915296535883/1000000000000) (18454283948796/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge28 : Span 10296 mask 103417417 103468121 3576757650060520 3576787483912651 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2915296535878/1000000000000) (2915323096559/1000000000000) (18454774113566/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge29 : Span 10296 mask 103468121 103518461 3576787483912651 3576817390218378 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2915323096554/1000000000000) (2915349452988/1000000000000) (18455260521916/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge30 : Span 10296 mask 103518461 103569061 3576817390218378 3576847064361359 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2915349452983/1000000000000) (2915375931932/1000000000000) (18455749204195/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge31 : Span 10296 mask 103569061 103620467 3576847064361359 3576876876038584 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2915375931927/1000000000000) (2915402818694/1000000000000) (18456245426195/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge32 : Span 10296 mask 103620467 103672537 3576876876038584 3576907140026537 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2915402818689/1000000000000) (2915430038415/1000000000000) (18456747806884/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge33 : Span 10296 mask 103672537 103723957 3576907140026537 3576937779817105 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2915430038410/1000000000000) (2915456904207/1000000000000) (18457243668700/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge34 : Span 10296 mask 103723957 103775809 3576937779817105 3576968024528974 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2915456904202/1000000000000) (2915483981496/1000000000000) (18457743447587/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge35 : Span 10296 mask 103775809 103828261 3576968024528974 3576998514460535 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2915483981491/1000000000000) (2915511357600/1000000000000) (18458248755611/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge36 : Span 10296 mask 103828261 103880137 3576998514460535 3577029335833048 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2915511357595/1000000000000) (2915538418738/1000000000000) (18458748263590/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge37 : Span 10296 mask 103880137 103932313 3577029335833048 3577059795066789 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2915538418733/1000000000000) (2915565622006/1000000000000) (18459250408684/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge38 : Span 10296 mask 103932313 103984157 3577059795066789 3577090423185394 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2915565622001/1000000000000) (2915592637921/1000000000000) (18459749108965/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge39 : Span 10296 mask 103984157 104034857 3577090423185394 3577120841352704 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2915592637916/1000000000000) (2915619043969/1000000000000) (18460236564415/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge40 : Span 10296 mask 104034857 104085001 3577120841352704 3577150563149909 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2915619043964/1000000000000) (2915645147095/1000000000000) (18460718440594/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge41 : Span 10296 mask 104085001 104134729 3577150563149909 3577179956918016 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2915645147090/1000000000000) (2915671020578/1000000000000) (18461196089863/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge42 : Span 10296 mask 104134729 104184841 3577179956918016 3577209077328724 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2915671020573/1000000000000) (2915697080684/1000000000000) (18461677196856/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge43 : Span 10296 mask 104184841 104233979 3577209077328724 3577238421492694 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2915697080679/1000000000000) (2915722621446/1000000000000) (18462148728179/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge44 : Span 10296 mask 104233979 104282377 3577238421492694 3577267168853260 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2915722621441/1000000000000) (2915747765169/1000000000000) (18462612941172/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge45 : Span 10296 mask 104282377 104331541 3577267168853260 3577295481810373 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2915747765164/1000000000000) (2915773294253/1000000000000) (18463084280778/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge46 : Span 10296 mask 104331541 104380741 3577295481810373 3577324223732098 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2915773294248/1000000000000) (2915798829338/1000000000000) (18463555743218/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge47 : Span 10296 mask 104380741 104429999 3577324223732098 3577352962877667 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2915798829333/1000000000000) (2915824381818/1000000000000) (18464027538882/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge48 : Span 10296 mask 104429999 104479237 3577352962877667 3577381731639337 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2915824381813/1000000000000) (2915849911228/1000000000000) (18464498920635/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge49 : Span 10296 mask 104479237 104528483 3577381731639337 3577410476055107 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2915849911223/1000000000000) (2915875432103/1000000000000) (18464970156826/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge50 : Span 10296 mask 104528483 104577887 3577410476055107 3577439206881645 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2915875432098/1000000000000) (2915901022127/1000000000000) (18465442681895/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge51 : Span 10296 mask 104577887 104626943 3577439206881645 3577468010302268 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2915901022122/1000000000000) (2915926419289/1000000000000) (18465911657691/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge52 : Span 10296 mask 104626943 104676907 3577468010302268 3577496606524244 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2915926419284/1000000000000) (2915952273639/1000000000000) (18466389088001/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge53 : Span 10296 mask 104676907 104727307 3577496606524244 3577525715948140 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2915952273634/1000000000000) (2915978340424/1000000000000) (18466870453681/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge54 : Span 10296 mask 104727307 104778019 3577525715948140 3577555058528281 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2915978340419/1000000000000) (2916004555232/1000000000000) (18467354565488/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge55 : Span 10296 mask 104778019 104828167 3577555058528281 3577584569495081 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2916004555227/1000000000000) (2916030465340/1000000000000) (18467833062826/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge56 : Span 10296 mask 104828167 104878211 3577584569495081 3577613744352788 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2916030465335/1000000000000) (2916056308691/1000000000000) (18468310339687/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge57 : Span 10296 mask 104878211 104928713 3577613744352788 3577642830057940 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2916056308686/1000000000000) (2916082375384/1000000000000) (18468791753742/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge58 : Span 10296 mask 104928713 104978941 3577642830057940 3577672180672491 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2916082375379/1000000000000) (2916108287537/1000000000000) (18469270326104/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge59 : Span 10296 mask 104978941 105029633 3577672180672491 3577701356406522 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2916108287532/1000000000000) (2916134425816/1000000000000) (18469753087356/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge60 : Span 10296 mask 105029633 105080149 3577701356406522 3577730775327915 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2916134425811/1000000000000) (2916160460119/1000000000000) (18470233940750/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge61 : Span 10296 mask 105080149 105130351 3577730775327915 3577760083617215 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2916160460114/1000000000000) (2916186319528/1000000000000) (18470711576272/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge62 : Span 10296 mask 105130351 105180721 3577760083617215 3577789195970218 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2916186319523/1000000000000) (2916212252397/1000000000000) (18471190581020/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge63 : Span 10296 mask 105180721 105230171 3577789195970218 3577818390848502 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2916212252392/1000000000000) (2916237698874/1000000000000) (18471660613730/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge64 : Span 10296 mask 105230171 105280723 3577818390848502 3577847036983824 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2916237698869/1000000000000) (2916263699403/1000000000000) (18472140892921/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge65 : Span 10296 mask 105280723 105331453 3577847036983824 3577876310855089 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2916263699398/1000000000000) (2916289778257/1000000000000) (18472622631460/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge66 : Span 10296 mask 105331453 105381421 3577876310855089 3577905666845750 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2916289778252/1000000000000) (2916315452448/1000000000000) (18473096907189/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge67 : Span 10296 mask 105381421 105431453 3577905666845750 3577934570940333 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2916315452443/1000000000000) (2916341146668/1000000000000) (18473571565117/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge68 : Span 10296 mask 105431453 105481639 3577934570940333 3577963504046103 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2916341146663/1000000000000) (2916366907067/1000000000000) (18474047457822/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge69 : Span 10296 mask 105481639 105532201 3577963504046103 3577992498022235 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2916366907062/1000000000000) (2916392847405/1000000000000) (18474526687061/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge70 : Span 10296 mask 105532201 105583217 3577992498022235 3578021702008170 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2916392847400/1000000000000) (2916419007388/1000000000000) (18475009986684/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge71 : Span 10296 mask 105583217 105634219 3578021702008170 3578051158478908 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2916419007383/1000000000000) (2916445146876/1000000000000) (18475492920309/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge72 : Span 10296 mask 105634219 105686057 3578051158478908 3578080579319664 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2916445146871/1000000000000) (2916471701202/1000000000000) (18475983531073/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge73 : Span 10296 mask 105686057 105737659 3578080579319664 3578110475697456 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2916471701197/1000000000000) (2916498121002/1000000000000) (18476471669320/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge74 : Span 10296 mask 105737659 105789239 3578110475697456 3578140219162888 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2916498120997/1000000000000) (2916524515960/1000000000000) (18476959361443/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge75 : Span 10296 mask 105789239 105840143 3578140219162888 3578169937574896 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2916524515955/1000000000000) (2916550551692/1000000000000) (18477440428869/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge76 : Span 10296 mask 105840143 105891529 3578169937574896 3578199248061889 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2916550551687/1000000000000) (2916576820567/1000000000000) (18477925816818/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge77 : Span 10296 mask 105891529 105943283 3578199248061889 3578228820742340 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2916576820562/1000000000000) (2916603263987/1000000000000) (18478414442842/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge78 : Span 10296 mask 105943283 105994909 3578228820742340 3578258591426536 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2916603263982/1000000000000) (2916629628444/1000000000000) (18478901622624/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge79 : Span 10296 mask 105994909 106000001 3578258591426536 3578261395622407 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2916629628439/1000000000000) (2916632228102/1000000000000) (18478949661513/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

theorem part000 : Span 10296 mask 102000001 106000001 3575914121594499 3578261395622407 :=
  (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join edge0 edge1) (Grid.join edge2 (Grid.join edge3 edge4))) (Grid.join (Grid.join edge5 edge6) (Grid.join edge7 (Grid.join edge8 edge9)))) (Grid.join (Grid.join (Grid.join edge10 edge11) (Grid.join edge12 (Grid.join edge13 edge14))) (Grid.join (Grid.join edge15 edge16) (Grid.join edge17 (Grid.join edge18 edge19))))) (Grid.join (Grid.join (Grid.join (Grid.join edge20 edge21) (Grid.join edge22 (Grid.join edge23 edge24))) (Grid.join (Grid.join edge25 edge26) (Grid.join edge27 (Grid.join edge28 edge29)))) (Grid.join (Grid.join (Grid.join edge30 edge31) (Grid.join edge32 (Grid.join edge33 edge34))) (Grid.join (Grid.join edge35 edge36) (Grid.join edge37 (Grid.join edge38 edge39)))))) (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join edge40 edge41) (Grid.join edge42 (Grid.join edge43 edge44))) (Grid.join (Grid.join edge45 edge46) (Grid.join edge47 (Grid.join edge48 edge49)))) (Grid.join (Grid.join (Grid.join edge50 edge51) (Grid.join edge52 (Grid.join edge53 edge54))) (Grid.join (Grid.join edge55 edge56) (Grid.join edge57 (Grid.join edge58 edge59))))) (Grid.join (Grid.join (Grid.join (Grid.join edge60 edge61) (Grid.join edge62 (Grid.join edge63 edge64))) (Grid.join (Grid.join edge65 edge66) (Grid.join edge67 (Grid.join edge68 edge69)))) (Grid.join (Grid.join (Grid.join edge70 edge71) (Grid.join edge72 (Grid.join edge73 edge74))) (Grid.join (Grid.join edge75 edge76) (Grid.join edge77 (Grid.join edge78 edge79)))))))
end DusartWork.Range106000001
