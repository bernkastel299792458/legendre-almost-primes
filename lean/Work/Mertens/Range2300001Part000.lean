import Mertens.Range2300001Input
namespace DusartWork.Range2300001
open LegendreP2.Primes DusartWork.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
private theorem edge0 : Span 1517 mask 2278383 2278421 3316055052661415 3316055052661415 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683687597535/1000000000000) (2683688736851/1000000000000) (14638993217154/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge1 : Span 1517 mask 2278421 2278453 3316055052661415 3316056040975628 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683688736846/1000000000000) (2683689696255/1000000000000) (14639007261870/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge2 : Span 1517 mask 2278453 2278481 3316056040975628 3316057029272491 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683689696250/1000000000000) (2683690535721/1000000000000) (14639019550834/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge3 : Span 1517 mask 2278481 2278517 3316057029272491 3316058017561112 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683690535716/1000000000000) (2683691615020/1000000000000) (14639035350710/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge4 : Span 1517 mask 2278517 2278553 3316058017561112 3316059499966501 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683691615015/1000000000000) (2683692694300/1000000000000) (14639051150335/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge5 : Span 1517 mask 2278553 2278637 3316059499966501 3316060488208280 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683692694295/1000000000000) (2683695212549/1000000000000) (14639088015158/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge6 : Span 1517 mask 2278637 2278709 3316060488208280 3316063452837770 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683695212544/1000000000000) (2683697370969/1000000000000) (14639119612495/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge7 : Span 1517 mask 2278709 2278807 3316063452837770 3316065923280237 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683697370964/1000000000000) (2683700308701/1000000000000) (14639162618378/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge8 : Span 1517 mask 2278807 2278877 3316065923280237 3316068887706345 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683700308696/1000000000000) (2683702406999/1000000000000) (14639193335734/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge9 : Span 1517 mask 2278877 2278963 3316068887706345 3316071357950652 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683702406994/1000000000000) (2683704984814/1000000000000) (14639231072908/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge10 : Span 1517 mask 2278963 2279041 3316071357950652 3316074322159968 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683704984809/1000000000000) (2683707322742/1000000000000) (14639265298415/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge11 : Span 1517 mask 2279041 2279113 3316074322159968 3316076792251662 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683707322737/1000000000000) (2683709480753/1000000000000) (14639296890152/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge12 : Span 1517 mask 2279113 2279161 3316076792251662 3316079262274429 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683709480748/1000000000000) (2683710919387/1000000000000) (14639317950755/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge13 : Span 1517 mask 2279161 2279261 3316079262274429 3316081238209067 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683710919382/1000000000000) (2683713916437/1000000000000) (14639361825587/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge14 : Span 1517 mask 2279261 2279353 3316081238209067 3316084202004394 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683713916432/1000000000000) (2683716673599/1000000000000) (14639402188732/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge15 : Span 1517 mask 2279353 2279447 3316084202004394 3316087659632117 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683716673594/1000000000000) (2683719490576/1000000000000) (14639443427655/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

theorem part000 : Span 1517 mask 2278383 2279447 3316055052661415 3316087659632117 :=
  (Grid.join (Grid.join (Grid.join (Grid.join edge0 edge1) (Grid.join edge2 edge3)) (Grid.join (Grid.join edge4 edge5) (Grid.join edge6 edge7))) (Grid.join (Grid.join (Grid.join edge8 edge9) (Grid.join edge10 edge11)) (Grid.join (Grid.join edge12 edge13) (Grid.join edge14 edge15))))
end DusartWork.Range2300001
