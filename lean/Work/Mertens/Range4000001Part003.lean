import Mertens.Range4000001Input
namespace DusartWork.Range4000001
open LegendreP2.Primes DusartWork.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
private theorem edge288 : Span 2001 mask 3267317 3267727 3343431269318152 3343440572834583 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708015514951/1000000000000) (2708023880368/1000000000000) (14999605194143/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge289 : Span 2001 mask 3267727 3268141 3343440572834583 3343450219699328 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708023880363/1000000000000) (2708032326257/1000000000000) (14999731879689/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge290 : Span 2001 mask 3268141 3268519 3343450219699328 3343459520887264 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708032326252/1000000000000) (2708040036725/1000000000000) (14999847535085/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge291 : Span 2001 mask 3268519 3268861 3343459520887264 3343468132104658 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708040036720/1000000000000) (2708047012043/1000000000000) (14999952164156/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge292 : Span 2001 mask 3268861 3269267 3343468132104658 3343476053621485 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708047012038/1000000000000) (2708055291673/1000000000000) (15000076358727/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge293 : Span 2001 mask 3269267 3269701 3343476053621485 3343485351516770 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708055291668/1000000000000) (2708064141100/1000000000000) (15000209101386/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge294 : Span 2001 mask 3269701 3270139 3343485351516770 3343495336848962 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708064141095/1000000000000) (2708073070818/1000000000000) (15000343049618/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge295 : Span 2001 mask 3270139 3270581 3343495336848962 3343505320834127 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708073070813/1000000000000) (2708082080792/1000000000000) (15000478202934/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge296 : Span 2001 mask 3270581 3270979 3343505320834127 3343515647760192 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708082080787/1000000000000) (2708090192735/1000000000000) (15000599886447/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge297 : Span 2001 mask 3270979 3271487 3343515647760192 3343524596546227 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708090192730/1000000000000) (2708100545142/1000000000000) (15000755179574/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge298 : Span 2001 mask 3271487 3272011 3343524596546227 3343536296980631 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708100545137/1000000000000) (2708111221813/1000000000000) (15000915338560/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge299 : Span 2001 mask 3272011 3272527 3343536296980631 3343548339675528 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708111221808/1000000000000) (2708121733700/1000000000000) (15001073027308/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge300 : Span 2001 mask 3272527 3273019 3343548339675528 3343560380401691 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708121733695/1000000000000) (2708131755015/1000000000000) (15001223358541/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge301 : Span 2001 mask 3273019 3273533 3343560380401691 3343571387423381 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708131755010/1000000000000) (2708142222722/1000000000000) (15001380387768/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge302 : Span 2001 mask 3273533 3274121 3343571387423381 3343583424128526 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708142222717/1000000000000) (2708154195302/1000000000000) (15001559994083/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge303 : Span 2001 mask 3274121 3274657 3343583424128526 3343596834450306 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708154195297/1000000000000) (2708165107086/1000000000000) (15001723688745/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge304 : Span 2001 mask 3274657 3275189 3343596834450306 3343608867277977 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708165107081/1000000000000) (2708175935554/1000000000000) (15001886135312/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge305 : Span 2001 mask 3275189 3275687 3343608867277977 3343621241919125 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708175935549/1000000000000) (2708186070277/1000000000000) (15002038176047/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge306 : Span 2001 mask 3275687 3276103 3343621241919125 3343632583796908 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708186070272/1000000000000) (2708194534971/1000000000000) (15002165164245/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge307 : Span 2001 mask 3276103 3276503 3343632583796908 3343642206038029 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708194534966/1000000000000) (2708202673018/1000000000000) (15002287253075/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge308 : Span 2001 mask 3276503 3276883 3343642206038029 3343651483518987 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708202673013/1000000000000) (2708210403182/1000000000000) (15002403223659/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge309 : Span 2001 mask 3276883 3277217 3343651483518987 3343660072810736 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708210403177/1000000000000) (2708217196800/1000000000000) (15002505144594/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge310 : Span 2001 mask 3277217 3277541 3343660072810736 3343667630596139 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708217196795/1000000000000) (2708223786310/1000000000000) (15002604004079/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge311 : Span 2001 mask 3277541 3277817 3343667630596139 3343675187759172 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708223786305/1000000000000) (2708229399048/1000000000000) (15002688210006/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge312 : Span 2001 mask 3277817 3278063 3343675187759172 3343681370339349 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 1) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708229399043/1000000000000) (2708234401281/1000000000000) (15002763257140/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge313 : Span 2001 mask 3278063 3278267 3343681370339349 3343687209095137 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 1) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708234401276/1000000000000) (2708238549171/1000000000000) (15002825487076/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge314 : Span 2001 mask 3278267 3278413 3343687209095137 3343691673774904 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 1) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708238549166/1000000000000) (2708241517590/1000000000000) (15002870021810/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge315 : Span 2001 mask 3278413 3278573 3343691673774904 3343695107978605 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 1) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708241517585/1000000000000) (2708244770489/1000000000000) (15002918824721/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge316 : Span 2001 mask 3278573 3278753 3343695107978605 3343698542008010 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 1) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708244770484/1000000000000) (2708248429799/1000000000000) (15002973725148/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge317 : Span 2001 mask 3278753 3278867 3343698542008010 3343702662664282 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 0) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708248429794/1000000000000) (2708250747251/1000000000000) (15003008493860/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge318 : Span 2001 mask 3278867 3278987 3343702662664282 3343705409647053 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 0) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708250747246/1000000000000) (2708253186581/1000000000000) (15003045091198/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge319 : Span 2001 mask 3278987 3279193 3343705409647053 3343708156514010 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 1) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708253186576/1000000000000) (2708257373876/1000000000000) (15003107913505/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge320 : Span 2001 mask 3279193 3279439 3343708156514010 3343712963198851 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 1) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708257373871/1000000000000) (2708262373871/1000000000000) (15003182929149/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge321 : Span 2001 mask 3279439 3279767 3343712963198851 3343718456062331 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708262373866/1000000000000) (2708269039908/1000000000000) (15003282941254/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge322 : Span 2001 mask 3279767 3280213 3343718456062331 3343726007850302 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708269039903/1000000000000) (2708278102952/1000000000000) (15003418917279/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge323 : Span 2001 mask 3280213 3280591 3343726007850302 3343736304421320 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708278102947/1000000000000) (2708285783157/1000000000000) (15003534147059/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge324 : Span 2001 mask 3280591 3280967 3343736304421320 3343744884001658 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708285783152/1000000000000) (2708293421790/1000000000000) (15003648753986/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge325 : Span 2001 mask 3280967 3281303 3343744884001658 3343753462608650 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708293421785/1000000000000) (2708300247012/1000000000000) (15003751157575/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge326 : Span 2001 mask 3281303 3281657 3343753462608650 3343761011000874 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708300247007/1000000000000) (2708307437065/1000000000000) (15003859035728/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge327 : Span 2001 mask 3281657 3282121 3343761011000874 3343769244620049 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708307437060/1000000000000) (2708316860062/1000000000000) (15004000417719/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge328 : Span 2001 mask 3282121 3282667 3343769244620049 3343779877985221 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708316860057/1000000000000) (2708327946511/1000000000000) (15004166759724/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge329 : Span 2001 mask 3282667 3283129 3343779877985221 3343792224567899 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708327946506/1000000000000) (2708337325817/1000000000000) (15004307489044/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge330 : Span 2001 mask 3283129 3283531 3343792224567899 3343802854916785 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708337325812/1000000000000) (2708345485885/1000000000000) (15004429925716/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge331 : Span 2001 mask 3283531 3283909 3343802854916785 3343812112489675 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708345485880/1000000000000) (2708353157813/1000000000000) (15004545039063/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge332 : Span 2001 mask 3283909 3284269 3343812112489675 3343820683430611 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708353157808/1000000000000) (2708360463535/1000000000000) (15004654658504/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge333 : Span 2001 mask 3284269 3284713 3343820683430611 3343828910464995 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708360463530/1000000000000) (2708369472750/1000000000000) (15004789839268/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge334 : Span 2001 mask 3284713 3285169 3343828910464995 3343839192966647 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708369472745/1000000000000) (2708378724105/1000000000000) (15004928654547/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge335 : Span 2001 mask 3285169 3285677 3343839192966647 3343849473974770 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708378724100/1000000000000) (2708389028826/1000000000000) (15005083276950/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge336 : Span 2001 mask 3285677 3286141 3343849473974770 3343861123896651 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708389028821/1000000000000) (2708398439527/1000000000000) (15005224485974/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge337 : Span 2001 mask 3286141 3286603 3343861123896651 3343871744303897 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708398439522/1000000000000) (2708407808257/1000000000000) (15005365066529/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge338 : Span 2001 mask 3286603 3287029 3343871744303897 3343882363371541 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708407808252/1000000000000) (2708416445712/1000000000000) (15005494675245/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge339 : Span 2001 mask 3287029 3287491 3343882363371541 3343891953567421 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708416445707/1000000000000) (2708425811742/1000000000000) (15005635217824/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge340 : Span 2001 mask 3287491 3287897 3343891953567421 3343902569801670 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708425811737/1000000000000) (2708434041338/1000000000000) (15005758708636/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge341 : Span 2001 mask 3287897 3288359 3343902569801670 3343911815001335 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708434041333/1000000000000) (2708443404731/1000000000000) (15005899214115/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge342 : Span 2001 mask 3288359 3288787 3343911815001335 3343922428416408 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708443404726/1000000000000) (2708452077791/1000000000000) (15006029361751/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge343 : Span 2001 mask 3288787 3289229 3343922428416408 3343932013558452 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708452077786/1000000000000) (2708461033287/1000000000000) (15006163748776/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge344 : Span 2001 mask 3289229 3289651 3343932013558452 3343942281900095 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708461033282/1000000000000) (2708469582358/1000000000000) (15006292038090/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge345 : Span 2001 mask 3289651 3290029 3343942281900095 3343951864504843 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708469582353/1000000000000) (2708477239064/1000000000000) (15006406937295/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge346 : Span 2001 mask 3290029 3290321 3343951864504843 3343960419575117 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708477239059/1000000000000) (2708483153126/1000000000000) (15006495686374/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge347 : Span 2001 mask 3290321 3290647 3343960419575117 3343966920816467 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708483153121/1000000000000) (2708489755149/1000000000000) (15006594759945/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge348 : Span 2001 mask 3290647 3290887 3343966920816467 3343974447906205 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 1) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708489755144/1000000000000) (2708494615089/1000000000000) (15006667691270/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge349 : Span 2001 mask 3290887 3291259 3343974447906205 3343979921625190 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708494615084/1000000000000) (2708502147249/1000000000000) (15006780724315/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge350 : Span 2001 mask 3291259 3291593 3343979921625190 3343988473448729 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708502147244/1000000000000) (2708508909221/1000000000000) (15006882200089/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge351 : Span 2001 mask 3291593 3291881 3343988473448729 3343995998315410 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708508909216/1000000000000) (2708514739316/1000000000000) (15006969691890/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge352 : Span 2001 mask 3291881 3292087 3343995998315410 3344002496579055 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 1) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708514739311/1000000000000) (2708518909120/1000000000000) (15007032268136/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge353 : Span 2001 mask 3292087 3292343 3344002496579055 3344007284414904 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 1) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708518909115/1000000000000) (2708524090623/1000000000000) (15007110027335/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge354 : Span 2001 mask 3292343 3292579 3344007284414904 3344013097820307 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 1) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708524090618/1000000000000) (2708528866942/1000000000000) (15007181706240/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge355 : Span 2001 mask 3292579 3292843 3344013097820307 3344018568832105 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708528866937/1000000000000) (2708534209509/1000000000000) (15007261883334/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge356 : Span 2001 mask 3292843 3293183 3344018568832105 3344024381225638 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708534209504/1000000000000) (2708541089415/1000000000000) (15007365132243/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge357 : Span 2001 mask 3293183 3293561 3344024381225638 3344032244230714 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708541089410/1000000000000) (2708548737363/1000000000000) (15007479908224/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge358 : Span 2001 mask 3293561 3293989 3344032244230714 3344040789837785 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708548737358/1000000000000) (2708557395814/1000000000000) (15007609850312/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge359 : Span 2001 mask 3293989 3294461 3344040789837785 3344050701493415 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708557395809/1000000000000) (2708566942994/1000000000000) (15007753131357/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge360 : Span 2001 mask 3294461 3294901 3344050701493415 3344061295214204 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708566942989/1000000000000) (2708575841594/1000000000000) (15007886679946/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge361 : Span 2001 mask 3294901 3295361 3344061295214204 3344071545765007 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708575841589/1000000000000) (2708585143321/1000000000000) (15008026279859/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge362 : Span 2001 mask 3295361 3295771 3344071545765007 3344081794945982 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708585143316/1000000000000) (2708593432824/1000000000000) (15008150689445/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge363 : Span 2001 mask 3295771 3296281 3344081794945982 3344091359520632 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708593432819/1000000000000) (2708603742621/1000000000000) (15008305421234/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge364 : Span 2001 mask 3296281 3296771 3344091359520632 3344102971916658 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708603742616/1000000000000) (2708613646510/1000000000000) (15008454062562/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge365 : Span 2001 mask 3296771 3297199 3344102971916658 3344113899716113 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708613646505/1000000000000) (2708622295969/1000000000000) (15008583878136/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge366 : Span 2001 mask 3297199 3297587 3344113899716113 3344123801783334 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708622295964/1000000000000) (2708630136033/1000000000000) (15008701546852/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge367 : Span 2001 mask 3297587 3297937 3344123801783334 3344132678492234 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708630136028/1000000000000) (2708637207412/1000000000000) (15008807679435/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge368 : Span 2001 mask 3297937 3298367 3344132678492234 3344140530105167 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708637207407/1000000000000) (2708645894009/1000000000000) (15008938055476/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge369 : Span 2001 mask 3298367 3298811 3344140530105167 3344150087324955 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708645894004/1000000000000) (2708654862159/1000000000000) (15009072658484/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge370 : Span 2001 mask 3298811 3299269 3344150087324955 3344160325829116 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 2) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708654862154/1000000000000) (2708664111739/1000000000000) (15009211486750/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge371 : Span 2001 mask 3299269 3299851 3344160325829116 3344170903976065 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708664111734/1000000000000) (2708675863597/1000000000000) (15009387873905/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge372 : Span 2001 mask 3299851 3300449 3344170903976065 3344183868265240 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708675863592/1000000000000) (2708687936228/1000000000000) (15009569077790/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge373 : Span 2001 mask 3300449 3301093 3344183868265240 3344197512186862 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708687936223/1000000000000) (2708700934913/1000000000000) (15009764183722/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge374 : Span 2001 mask 3301093 3301819 3344197512186862 3344212176394223 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708700934908/1000000000000) (2708715585467/1000000000000) (15009984086699/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge375 : Span 2001 mask 3301819 3302527 3344212176394223 3344228542330215 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708715585462/1000000000000) (2708729869476/1000000000000) (15010198490972/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge376 : Span 2001 mask 3302527 3303343 3344228542330215 3344244904410278 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708729869471/1000000000000) (2708746328350/1000000000000) (15010445543973/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge377 : Span 2001 mask 3303343 3304153 3344244904410278 3344263307541150 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708746328345/1000000000000) (2708762661915/1000000000000) (15010690720059/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge378 : Span 2001 mask 3304153 3304943 3344263307541150 3344281705873395 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708762661910/1000000000000) (2708778588068/1000000000000) (15010929784526/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge379 : Span 2001 mask 3304943 3305693 3344281705873395 3344299759639318 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708778588063/1000000000000) (2708793704077/1000000000000) (15011156691590/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge380 : Span 2001 mask 3305693 3306427 3344299759639318 3344316787585053 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708793704072/1000000000000) (2708808494070/1000000000000) (15011378708130/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge381 : Span 2001 mask 3306427 3306991 3344316787585053 3344333131263120 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708808494065/1000000000000) (2708819856208/1000000000000) (15011549270463/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge382 : Span 2001 mask 3306991 3307643 3344333131263120 3344346067309949 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708819856203/1000000000000) (2708832988587/1000000000000) (15011746409111/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge383 : Span 2001 mask 3307643 3308399 3344346067309949 3344360702562067 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2708832988582/1000000000000) (2708848212245/1000000000000) (15011974944541/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

theorem part003 : Span 2001 mask 3267317 3308399 3343431269318152 3344360702562067 :=
  (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join edge288 (Grid.join edge289 edge290)) (Grid.join edge291 (Grid.join edge292 edge293))) (Grid.join (Grid.join edge294 (Grid.join edge295 edge296)) (Grid.join edge297 (Grid.join edge298 edge299)))) (Grid.join (Grid.join (Grid.join edge300 (Grid.join edge301 edge302)) (Grid.join edge303 (Grid.join edge304 edge305))) (Grid.join (Grid.join edge306 (Grid.join edge307 edge308)) (Grid.join edge309 (Grid.join edge310 edge311))))) (Grid.join (Grid.join (Grid.join (Grid.join edge312 (Grid.join edge313 edge314)) (Grid.join edge315 (Grid.join edge316 edge317))) (Grid.join (Grid.join edge318 (Grid.join edge319 edge320)) (Grid.join edge321 (Grid.join edge322 edge323)))) (Grid.join (Grid.join (Grid.join edge324 (Grid.join edge325 edge326)) (Grid.join edge327 (Grid.join edge328 edge329))) (Grid.join (Grid.join edge330 (Grid.join edge331 edge332)) (Grid.join edge333 (Grid.join edge334 edge335)))))) (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join edge336 (Grid.join edge337 edge338)) (Grid.join edge339 (Grid.join edge340 edge341))) (Grid.join (Grid.join edge342 (Grid.join edge343 edge344)) (Grid.join edge345 (Grid.join edge346 edge347)))) (Grid.join (Grid.join (Grid.join edge348 (Grid.join edge349 edge350)) (Grid.join edge351 (Grid.join edge352 edge353))) (Grid.join (Grid.join edge354 (Grid.join edge355 edge356)) (Grid.join edge357 (Grid.join edge358 edge359))))) (Grid.join (Grid.join (Grid.join (Grid.join edge360 (Grid.join edge361 edge362)) (Grid.join edge363 (Grid.join edge364 edge365))) (Grid.join (Grid.join edge366 (Grid.join edge367 edge368)) (Grid.join edge369 (Grid.join edge370 edge371)))) (Grid.join (Grid.join (Grid.join edge372 (Grid.join edge373 edge374)) (Grid.join edge375 (Grid.join edge376 edge377))) (Grid.join (Grid.join edge378 (Grid.join edge379 edge380)) (Grid.join edge381 (Grid.join edge382 edge383)))))))
end DusartWork.Range4000001
