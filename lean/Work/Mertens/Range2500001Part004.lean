import Mertens.Range2500001Input
namespace DusartWork.Range2500001
open LegendreP2.Primes DusartWork.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
private theorem edge64 : Span 1582 mask 2332597 2333497 3317830288869791 3317861657041356 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2685292722732/1000000000000) (2685319031807/1000000000000) (14662878558751/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge65 : Span 1582 mask 2333497 2334263 3317861657041356 3317891084438632 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2685319031802/1000000000000) (2685341415212/1000000000000) (14663206767574/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge66 : Span 1582 mask 2334263 2335111 3317891084438632 3317916643808183 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2685341415207/1000000000000) (2685366185603/1000000000000) (14663569985431/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge67 : Span 1582 mask 2335111 2335913 3317916643808183 3317944604586478 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2685366185598/1000000000000) (2685389603477/1000000000000) (14663913379089/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge68 : Span 1582 mask 2335913 2336671 3317944604586478 3317970628214488 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2685389603472/1000000000000) (2685411728687/1000000000000) (14664237824837/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge69 : Span 1582 mask 2336671 2337479 3317970628214488 3317995679625669 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2685411728682/1000000000000) (2685435304903/1000000000000) (14664583556150/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge70 : Span 1582 mask 2337479 2338291 3317995679625669 3318022167318330 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2685435304898/1000000000000) (2685458989064/1000000000000) (14664930878626/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge71 : Span 1582 mask 2338291 2339179 3318022167318330 3318048645053473 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2685458989059/1000000000000) (2685484879914/1000000000000) (14665310571072/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge72 : Span 1582 mask 2339179 2340133 3318048645053473 3318077999761873 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2685484879909/1000000000000) (2685512683389/1000000000000) (14665718323328/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge73 : Span 1582 mask 2340133 2340979 3318077999761873 3318109267316440 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2685512683384/1000000000000) (2685537329173/1000000000000) (14666079775910/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge74 : Span 1582 mask 2340979 2341873 3318109267316440 3318137157114812 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2685537329168/1000000000000) (2685563362963/1000000000000) (14666461594516/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge75 : Span 1582 mask 2341873 2342723 3318137157114812 3318166479257523 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2685563362958/1000000000000) (2685588105604/1000000000000) (14666824486005/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge76 : Span 1582 mask 2342723 2343547 3318166479257523 3318194348967208 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2685588105599/1000000000000) (2685612082260/1000000000000) (14667176151619/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge77 : Span 1582 mask 2343547 2344387 3318194348967208 3318221247909923 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2685612082255/1000000000000) (2685636515214/1000000000000) (14667534518443/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge78 : Span 1582 mask 2344387 2345261 3318221247909923 3318248617303162 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2685636515209/1000000000000) (2685661927197/1000000000000) (14667907254311/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge79 : Span 1582 mask 2345261 2346269 3318248617303162 3318277415949378 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2685661927192/1000000000000) (2685691222737/1000000000000) (14668336964881/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

theorem part004 : Span 1582 mask 2332597 2346269 3317830288869791 3318277415949378 :=
  (Grid.join (Grid.join (Grid.join (Grid.join edge64 edge65) (Grid.join edge66 edge67)) (Grid.join (Grid.join edge68 edge69) (Grid.join edge70 edge71))) (Grid.join (Grid.join (Grid.join edge72 edge73) (Grid.join edge74 edge75)) (Grid.join (Grid.join edge76 edge77) (Grid.join edge78 edge79))))
end DusartWork.Range2500001
