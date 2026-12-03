import Mertens.Range3000001Input
namespace DusartWork.Range3000001
open LegendreP2.Primes DusartWork.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
private theorem edge384 : Span 1733 mask 2855557 2855893 3333276850810589 3333285524541450 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2698994486834/1000000000000) (2699002402055/1000000000000) (14864895136756/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge385 : Span 1733 mask 2855893 2856353 3333285524541450 3333294591359308 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2699002402050/1000000000000) (2699013236751/1000000000000) (14865056194246/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge386 : Span 1733 mask 2856353 2856923 3333294591359308 3333306809692187 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2699013236746/1000000000000) (2699026659769/1000000000000) (14865255729505/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge387 : Span 1733 mask 2856923 2857469 3333306809692187 3333321783814324 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2699026659764/1000000000000) (2699039514928/1000000000000) (14865446825951/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge388 : Span 1733 mask 2857469 2857937 3333321783814324 3333336361454510 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2699039514923/1000000000000) (2699050531549/1000000000000) (14865610593845/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge389 : Span 1733 mask 2857937 2858459 3333336361454510 3333348572972732 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2699050531544/1000000000000) (2699062817047/1000000000000) (14865793226399/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge390 : Span 1733 mask 2858459 2859029 3333348572972732 3333362751476783 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2699062817042/1000000000000) (2699076229511/1000000000000) (14865992614662/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge391 : Span 1733 mask 2859029 2859673 3333362751476783 3333377714540423 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2699076229506/1000000000000) (2699091379810/1000000000000) (14866217840597/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge392 : Span 1733 mask 2859673 2860309 3333377714540423 3333394642543441 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2699091379805/1000000000000) (2699106338333/1000000000000) (14866440218920/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge393 : Span 1733 mask 2860309 2860903 3333394642543441 3333411566655706 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2699106338328/1000000000000) (2699120305823/1000000000000) (14866647867231/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge394 : Span 1733 mask 2860903 2861483 3333411566655706 3333427306869441 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2699120305818/1000000000000) (2699133941127/1000000000000) (14866850579876/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge395 : Span 1733 mask 2861483 2862049 3333427306869441 3333442650616377 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2699133941122/1000000000000) (2699147244460/1000000000000) (14867048359849/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge396 : Span 1733 mask 2862049 2862611 3333442650616377 3333457597772115 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2699147244455/1000000000000) (2699160450998/1000000000000) (14867244703388/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge397 : Span 1733 mask 2862611 2863277 3333457597772115 3333472541981881 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2699160450993/1000000000000) (2699176097869/1000000000000) (14867477331062/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge398 : Span 1733 mask 2863277 2863909 3333472541981881 3333490234974775 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2699176097864/1000000000000) (2699190942359/1000000000000) (14867698032817/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge399 : Span 1733 mask 2863909 2864473 3333490234974775 3333506745026525 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2699190942354/1000000000000) (2699204186705/1000000000000) (14867894947060/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

theorem part024 : Span 1733 mask 2855557 2864473 3333276850810589 3333506745026525 :=
  (Grid.join (Grid.join (Grid.join (Grid.join edge384 edge385) (Grid.join edge386 edge387)) (Grid.join (Grid.join edge388 edge389) (Grid.join edge390 edge391))) (Grid.join (Grid.join (Grid.join edge392 edge393) (Grid.join edge394 edge395)) (Grid.join (Grid.join edge396 edge397) (Grid.join edge398 edge399))))
end DusartWork.Range3000001
