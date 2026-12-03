import Mertens.Range10000001Input
namespace DusartWork.Range10000001
open LegendreP2.Primes DusartWork.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
private theorem edge384 : Span 3163 mask 9522167 9526901 3420951314692194 3420985595739719 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2776900227259/1000000000000) (2776931157652/1000000000000) (16069630039119/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge385 : Span 3163 mask 9526901 9531707 3420985595739719 3421020450118008 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2776931157647/1000000000000) (2776962541768/1000000000000) (16070134378166/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge386 : Span 3163 mask 9531707 9536453 3421020450118008 3421055760061512 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2776962541763/1000000000000) (2776993517581/1000000000000) (16070632171356/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge387 : Span 3163 mask 9536453 9541223 3421055760061512 3421090579778995 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2776993517576/1000000000000) (2777024633541/1000000000000) (16071132232275/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge388 : Span 3163 mask 9541223 9545969 3421090579778995 3421125618323444 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2777024633536/1000000000000) (2777055576547/1000000000000) (16071629529112/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge389 : Span 3163 mask 9545969 9550763 3421125618323444 3421160403850145 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2777055576542/1000000000000) (2777086815918/1000000000000) (16072131604556/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge390 : Span 3163 mask 9550763 9555439 3421160403850145 3421195642919731 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2777086815913/1000000000000) (2777117270318/1000000000000) (16072621079135/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge391 : Span 3163 mask 9555439 9559993 3421195642919731 3421229922797426 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2777117270313/1000000000000) (2777146914930/1000000000000) (16073097552812/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge392 : Span 3163 mask 9559993 9564943 3421229922797426 3421263243907781 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2777146914925/1000000000000) (2777179120326/1000000000000) (16073615201615/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge393 : Span 3163 mask 9564943 9569753 3421263243907781 3421299489693898 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2777179120321/1000000000000) (2777210397907/1000000000000) (16074117953276/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge394 : Span 3163 mask 9569753 9574549 3421299489693898 3421334776457988 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2777210397902/1000000000000) (2777241567829/1000000000000) (16074618990096/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge395 : Span 3163 mask 9574549 9579209 3421334776457988 3421369810646599 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2777241567824/1000000000000) (2777271837986/1000000000000) (16075105578691/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge396 : Span 3163 mask 9579209 9583403 3421369810646599 3421403888256197 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2777271837981/1000000000000) (2777299067756/1000000000000) (16075543306081/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge397 : Span 3163 mask 9583403 9587359 3421403888256197 3421434545246191 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2777299067751/1000000000000) (2777324740700/1000000000000) (16075956017903/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge398 : Span 3163 mask 9587359 9591419 3421434545246191 3421463428261960 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2777324740695/1000000000000) (2777351076867/1000000000000) (16076379402548/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge399 : Span 3163 mask 9591419 9595373 3421463428261960 3421493120847942 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2777351076862/1000000000000) (2777376714061/1000000000000) (16076791561085/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge400 : Span 3163 mask 9595373 9599437 3421493120847942 3421521979698645 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2777376714056/1000000000000) (2777403052788/1000000000000) (16077215008887/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge401 : Span 3163 mask 9599437 9603667 3421521979698645 3421551647169328 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2777403052783/1000000000000) (2777430454782/1000000000000) (16077655562672/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge402 : Span 3163 mask 9603667 9607957 3421551647169328 3421582473622855 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2777430454777/1000000000000) (2777458232366/1000000000000) (16078102167297/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge403 : Span 3163 mask 9607957 9612523 3421582473622855 3421613754575824 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2777458232361/1000000000000) (2777487782570/1000000000000) (16078577285513/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge404 : Span 3163 mask 9612523 9616699 3421613754575824 3421647011776035 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2777487782565/1000000000000) (2777514795724/1000000000000) (16079011624465/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge405 : Span 3163 mask 9616699 9620993 3421647011776035 3421677445176092 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2777514795719/1000000000000) (2777542559191/1000000000000) (16079458039771/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge406 : Span 3163 mask 9620993 9625169 3421677445176092 3421708683977032 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2777542559186/1000000000000) (2777569547091/1000000000000) (16079891996428/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge407 : Span 3163 mask 9625169 9629401 3421708683977032 3421739090755616 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2777569547086/1000000000000) (2777596884211/1000000000000) (16080331580388/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge408 : Span 3163 mask 9629401 9633721 3421739090755616 3421769834789798 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2777596884206/1000000000000) (2777624776620/1000000000000) (16080780105822/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge409 : Span 3163 mask 9633721 9638053 3421769834789798 3421801265902604 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2777624776615/1000000000000) (2777652733170/1000000000000) (16081229675236/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge410 : Span 3163 mask 9638053 9642541 3421801265902604 3421832682745832 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2777652733165/1000000000000) (2777681682392/1000000000000) (16081695221067/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge411 : Span 3163 mask 9642541 9646733 3421832682745832 3421865252702227 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2777681682387/1000000000000) (2777708709383/1000000000000) (16082129866774/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge412 : Span 3163 mask 9646733 9650831 3421865252702227 3421895708444718 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2777708709378/1000000000000) (2777735118274/1000000000000) (16082554583600/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge413 : Span 3163 mask 9650831 9654989 3421895708444718 3421925451110173 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2777735118269/1000000000000) (2777761901655/1000000000000) (16082985334541/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge414 : Span 3163 mask 9654989 9659203 3421925451110173 3421955647441072 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2777761901650/1000000000000) (2777789033256/1000000000000) (16083421697611/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge415 : Span 3163 mask 9659203 9663469 3421955647441072 3421986180221111 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2777789033251/1000000000000) (2777816486854/1000000000000) (16083863251458/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge416 : Span 3163 mask 9663469 9667597 3421986180221111 3422017049138855 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2777816486849/1000000000000) (2777843040108/1000000000000) (16084290336034/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge417 : Span 3163 mask 9667597 9671593 3422017049138855 3422046973784891 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2777843040103/1000000000000) (2777868732806/1000000000000) (16084703590162/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge418 : Span 3163 mask 9671593 9675697 3422046973784891 3422075838273697 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2777868732801/1000000000000) (2777895108168/1000000000000) (16085127835631/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge419 : Span 3163 mask 9675697 9679673 3422075838273697 3422105504735680 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2777895108163/1000000000000) (2777920649576/1000000000000) (16085538677693/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge420 : Span 3163 mask 9679673 9683657 3422105504735680 3422134345316003 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2777920649571/1000000000000) (2777946231200/1000000000000) (16085950177167/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge421 : Span 3163 mask 9683657 9687709 3422134345316003 3422163057582197 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2777946231195/1000000000000) (2777972237995/1000000000000) (16086368526607/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge422 : Span 3163 mask 9687709 9691909 3422163057582197 3422192338865095 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2777972237990/1000000000000) (2777999182500/1000000000000) (16086801971690/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge423 : Span 3163 mask 9691909 9696077 3422192338865095 3422222768825189 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2777999182495/1000000000000) (2778025909456/1000000000000) (16087231928681/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge424 : Span 3163 mask 9696077 9700487 3422222768825189 3422252836820600 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2778025909451/1000000000000) (2778054174934/1000000000000) (16087686648401/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge425 : Span 3163 mask 9700487 9704923 3422252836820600 3422284631635266 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2778054174929/1000000000000) (2778082593289/1000000000000) (16088143840502/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge426 : Span 3163 mask 9704923 9709283 3422284631635266 3422316644095055 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2778082593284/1000000000000) (2778110511325/1000000000000) (16088592996143/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge427 : Span 3163 mask 9709283 9713623 3422316644095055 3422348062671465 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2778110511320/1000000000000) (2778138288075/1000000000000) (16089039891172/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge428 : Span 3163 mask 9713623 9718187 3422348062671465 3422379350884236 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2778138288070/1000000000000) (2778167484247/1000000000000) (16089509636408/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge429 : Span 3163 mask 9718187 9722789 3422379350884236 3422412129860418 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2778167484242/1000000000000) (2778196908765/1000000000000) (16089983069438/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge430 : Span 3163 mask 9722789 9727231 3422412129860418 3422445356879361 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2778196908760/1000000000000) (2778225296239/1000000000000) (16090439829901/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge431 : Span 3163 mask 9727231 9731417 3422445356879361 3422477296129480 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2778225296234/1000000000000) (2778252035096/1000000000000) (16090870075627/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge432 : Span 3163 mask 9731417 9735653 3422477296129480 3422507370697941 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2778252035091/1000000000000) (2778279080904/1000000000000) (16091305272097/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge433 : Span 3163 mask 9735653 9739871 3422507370697941 3422537779657086 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2778279080899/1000000000000) (2778305999370/1000000000000) (16091738431180/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge434 : Span 3163 mask 9739871 9744023 3422537779657086 3422568059566996 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2778305999365/1000000000000) (2778332484547/1000000000000) (16092164629358/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge435 : Span 3163 mask 9744023 9748169 3422568059566996 3422597980293737 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2778332484542/1000000000000) (2778358919492/1000000000000) (16092590030469/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge436 : Span 3163 mask 9748169 9752363 3422597980293737 3422627657156550 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2778358919487/1000000000000) (2778385648339/1000000000000) (16093020172587/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge437 : Span 3163 mask 9752363 9756757 3422627657156550 3422657782772967 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2778385648334/1000000000000) (2778413638715/1000000000000) (16093470628586/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge438 : Span 3163 mask 9756757 9760967 3422657782772967 3422689279388342 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2778413638710/1000000000000) (2778440444430/1000000000000) (16093902031353/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge439 : Span 3163 mask 9760967 9765337 3422689279388342 3422719493728275 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2778440444425/1000000000000) (2778468255904/1000000000000) (16094349632709/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge440 : Span 3163 mask 9765337 9769909 3422719493728275 3422750731494777 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2778468255899/1000000000000) (2778497338796/1000000000000) (16094817709751/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge441 : Span 3163 mask 9769909 9774491 3422750731494777 3422783452468152 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2778497338791/1000000000000) (2778526470800/1000000000000) (16095286590871/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge442 : Span 3163 mask 9774491 9779141 3422783452468152 3422816273253170 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2778526470795/1000000000000) (2778556020317/1000000000000) (16095762205845/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge443 : Span 3163 mask 9779141 9783821 3422816273253170 3422849538681397 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2778556020312/1000000000000) (2778585745411/1000000000000) (16096240661008/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge444 : Span 3163 mask 9783821 9788521 3422849538681397 3422883018170020 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2778585745406/1000000000000) (2778615582341/1000000000000) (16096720930574/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge445 : Span 3163 mask 9788521 9793163 3422883018170020 3422916596806240 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2778615582336/1000000000000) (2778645036138/1000000000000) (16097195047109/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge446 : Span 3163 mask 9793163 9797657 3422916596806240 3422949815133509 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2778645036133/1000000000000) (2778673536742/1000000000000) (16097653833426/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge447 : Span 3163 mask 9797657 9802027 3422949815133509 3422981869237959 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2778673536737/1000000000000) (2778701237635/1000000000000) (16098099758990/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge448 : Span 3163 mask 9802027 9806231 3422981869237959 3423012990681711 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2778701237630/1000000000000) (2778727873898/1000000000000) (16098528557924/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge449 : Span 3163 mask 9806231 9810571 3423012990681711 3423043065537778 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2778727873893/1000000000000) (2778755359128/1000000000000) (16098971035762/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge450 : Span 3163 mask 9810571 9815149 3423043065537778 3423073929758250 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2778755359123/1000000000000) (2778784337620/1000000000000) (16099437566426/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge451 : Span 3163 mask 9815149 9819451 3423073929758250 3423106615143216 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2778784337615/1000000000000) (2778811555967/1000000000000) (16099875772457/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge452 : Span 3163 mask 9819451 9823613 3423106615143216 3423137223161275 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2778811555962/1000000000000) (2778837876495/1000000000000) (16100299535273/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge453 : Span 3163 mask 9823613 9827981 3423137223161275 3423166900738744 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2778837876490/1000000000000) (2778865487035/1000000000000) (16100744079372/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge454 : Span 3163 mask 9827981 9832133 3423166900738744 3423197940212195 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2778865487030/1000000000000) (2778891720138/1000000000000) (16101166457397/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge455 : Span 3163 mask 9832133 9836441 3423197940212195 3423227477928587 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2778891720133/1000000000000) (2778918926444/1000000000000) (16101604516615/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge456 : Span 3163 mask 9836441 9840781 3423227477928587 3423258146968581 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2778918926439/1000000000000) (2778946322046/1000000000000) (16102045635800/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge457 : Span 3163 mask 9840781 9845609 3423258146968581 3423288916129737 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2778946322041/1000000000000) (2778976783001/1000000000000) (16102536126956/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge458 : Span 3163 mask 9845609 9850387 3423288916129737 3423323215045274 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2778976782996/1000000000000) (2779006912879/1000000000000) (16103021301719/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge459 : Span 3163 mask 9850387 9855259 3423323215045274 3423357153792364 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2779006912874/1000000000000) (2779037619538/1000000000000) (16103515779302/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge460 : Span 3163 mask 9855259 9860057 3423357153792364 3423391761091734 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2779037619533/1000000000000) (2779067844046/1000000000000) (16104002507498/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge461 : Span 3163 mask 9860057 9864817 3423391761091734 3423425781187762 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2779067844041/1000000000000) (2779097813745/1000000000000) (16104485146838/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge462 : Span 3163 mask 9864817 9869633 3423425781187762 3423459442407809 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2779097813740/1000000000000) (2779128120402/1000000000000) (16104973227337/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge463 : Span 3163 mask 9869633 9874441 3423459442407809 3423493657203522 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2779128120397/1000000000000) (2779158361052/1000000000000) (16105460259557/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge464 : Span 3163 mask 9874441 9879371 3423493657203522 3423527627042993 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2779158361047/1000000000000) (2779189352805/1000000000000) (16105959403732/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge465 : Span 3163 mask 9879371 9884467 3423527627042993 3423562491512725 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2779189352800/1000000000000) (2779221370833/1000000000000) (16106475093055/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge466 : Span 3163 mask 9884467 9889463 3423562491512725 3423598590585521 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2779221370828/1000000000000) (2779252743549/1000000000000) (16106980404857/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge467 : Span 3163 mask 9889463 9894461 3423598590585521 3423633874760128 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2779252743544/1000000000000) (2779284111986/1000000000000) (16107485663582/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge468 : Span 3163 mask 9894461 9899429 3423633874760128 3423669255314066 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2779284111981/1000000000000) (2779315275464/1000000000000) (16107987636676/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge469 : Span 3163 mask 9899429 9904397 3423669255314066 3423704276552730 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2779315275459/1000000000000) (2779346422336/1000000000000) (16108489357920/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge470 : Span 3163 mask 9904397 9909563 3423704276552730 3423739393506424 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2779346422331/1000000000000) (2779378792976/1000000000000) (16109010808465/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge471 : Span 3163 mask 9909563 9914929 3423739393506424 3423775741535320 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2779378792971/1000000000000) (2779412397863/1000000000000) (16109552159046/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge472 : Span 3163 mask 9914929 9920177 3423775741535320 3423813659695814 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2779412397858/1000000000000) (2779445245089/1000000000000) (16110081321846/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge473 : Span 3163 mask 9920177 9925589 3423813659695814 3423850649471279 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2779445245084/1000000000000) (2779479099468/1000000000000) (16110626727867/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge474 : Span 3163 mask 9925589 9931037 3423850649471279 3423888752956414 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2779479099463/1000000000000) (2779513159246/1000000000000) (16111175461588/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge475 : Span 3163 mask 9931037 9936193 3423888752956414 3423927062830906 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2779513159241/1000000000000) (2779545375228/1000000000000) (16111694507285/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge476 : Span 3163 mask 9936193 9941293 3423927062830906 3423963313521059 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2779545375223/1000000000000) (2779577223846/1000000000000) (16112207650658/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge477 : Span 3163 mask 9941293 9946609 3423963313521059 3423999205955315 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2779577223841/1000000000000) (2779610402881/1000000000000) (16112742247030/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge478 : Span 3163 mask 9946609 9951793 3423999205955315 3424036550082280 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2779610402876/1000000000000) (2779642739925/1000000000000) (16113263293908/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge479 : Span 3163 mask 9951793 9957191 3424036550082280 3424072969660676 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2779642739920/1000000000000) (2779676392862/1000000000000) (16113805561673/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

theorem part004 : Span 3163 mask 9522167 9957191 3420951314692194 3424072969660676 :=
  (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join edge384 (Grid.join edge385 edge386)) (Grid.join edge387 (Grid.join edge388 edge389))) (Grid.join (Grid.join edge390 (Grid.join edge391 edge392)) (Grid.join edge393 (Grid.join edge394 edge395)))) (Grid.join (Grid.join (Grid.join edge396 (Grid.join edge397 edge398)) (Grid.join edge399 (Grid.join edge400 edge401))) (Grid.join (Grid.join edge402 (Grid.join edge403 edge404)) (Grid.join edge405 (Grid.join edge406 edge407))))) (Grid.join (Grid.join (Grid.join (Grid.join edge408 (Grid.join edge409 edge410)) (Grid.join edge411 (Grid.join edge412 edge413))) (Grid.join (Grid.join edge414 (Grid.join edge415 edge416)) (Grid.join edge417 (Grid.join edge418 edge419)))) (Grid.join (Grid.join (Grid.join edge420 (Grid.join edge421 edge422)) (Grid.join edge423 (Grid.join edge424 edge425))) (Grid.join (Grid.join edge426 (Grid.join edge427 edge428)) (Grid.join edge429 (Grid.join edge430 edge431)))))) (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join edge432 (Grid.join edge433 edge434)) (Grid.join edge435 (Grid.join edge436 edge437))) (Grid.join (Grid.join edge438 (Grid.join edge439 edge440)) (Grid.join edge441 (Grid.join edge442 edge443)))) (Grid.join (Grid.join (Grid.join edge444 (Grid.join edge445 edge446)) (Grid.join edge447 (Grid.join edge448 edge449))) (Grid.join (Grid.join edge450 (Grid.join edge451 edge452)) (Grid.join edge453 (Grid.join edge454 edge455))))) (Grid.join (Grid.join (Grid.join (Grid.join edge456 (Grid.join edge457 edge458)) (Grid.join edge459 (Grid.join edge460 edge461))) (Grid.join (Grid.join edge462 (Grid.join edge463 edge464)) (Grid.join edge465 (Grid.join edge466 edge467)))) (Grid.join (Grid.join (Grid.join edge468 (Grid.join edge469 edge470)) (Grid.join edge471 (Grid.join edge472 edge473))) (Grid.join (Grid.join edge474 (Grid.join edge475 edge476)) (Grid.join edge477 (Grid.join edge478 edge479)))))))
end DusartWork.Range10000001
