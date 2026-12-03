import Mertens.Range2300001Input
namespace DusartWork.Range2300001
open LegendreP2.Primes DusartWork.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
private theorem edge32 : Span 1517 mask 2282023 2282281 3316169606907373 3316177500575050 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683796639475/1000000000000) (2683804361224/1000000000000) (14640685939424/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge33 : Span 1517 mask 2282281 2282521 3316177500575050 3316186379905805 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683804361219/1000000000000) (2683811543404/1000000000000) (14640791091850/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge34 : Span 1517 mask 2282521 2282807 3316186379905805 3316194271757549 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683811543399/1000000000000) (2683820101116/1000000000000) (14640916384052/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge35 : Span 1517 mask 2282807 2283191 3316194271757549 3316204135132042 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683820101111/1000000000000) (2683831589389/1000000000000) (14641084583863/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge36 : Span 1517 mask 2283191 2283649 3316204135132042 3316216954962130 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683831589384/1000000000000) (2683845288849/1000000000000) (14641285160193/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge37 : Span 1517 mask 2283649 2284043 3316216954962130 3316232237434704 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683845288844/1000000000000) (2683857071626/1000000000000) (14641457676203/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge38 : Span 1517 mask 2284043 2284493 3316232237434704 3316245545478826 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683857071621/1000000000000) (2683870526456/1000000000000) (14641654675855/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge39 : Span 1517 mask 2284493 2285057 3316245545478826 3316260821798997 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683870526451/1000000000000) (2683887385845/1000000000000) (14641901527297/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge40 : Span 1517 mask 2285057 2285513 3316260821798997 3316279543407172 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683887385840/1000000000000) (2683901013592/1000000000000) (14642101064774/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge41 : Span 1517 mask 2285513 2285953 3316279543407172 3316294813253117 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683901013587/1000000000000) (2683914160418/1000000000000) (14642293563198/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge42 : Span 1517 mask 2285953 2286481 3316294813253117 3316310080035302 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683914160413/1000000000000) (2683929933041/1000000000000) (14642524512405/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge43 : Span 1517 mask 2286481 2286989 3316310080035302 3316327805128833 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683929933036/1000000000000) (2683945104545/1000000000000) (14642746663201/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge44 : Span 1517 mask 2286989 2287421 3316327805128833 3316344542045011 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683945104540/1000000000000) (2683958003464/1000000000000) (14642935540019/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge45 : Span 1517 mask 2287421 2287921 3316344542045011 3316359307057305 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683958003459/1000000000000) (2683972929519/1000000000000) (14643154102916/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge46 : Span 1517 mask 2287921 2288359 3316359307057305 3316376037148037 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683972929514/1000000000000) (2683986001880/1000000000000) (14643345524770/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge47 : Span 1517 mask 2288359 2288821 3316376037148037 3316390795849472 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683986001875/1000000000000) (2683999787639/1000000000000) (14643547395792/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

theorem part002 : Span 1517 mask 2282023 2288821 3316169606907373 3316390795849472 :=
  (Grid.join (Grid.join (Grid.join (Grid.join edge32 edge33) (Grid.join edge34 edge35)) (Grid.join (Grid.join edge36 edge37) (Grid.join edge38 edge39))) (Grid.join (Grid.join (Grid.join edge40 edge41) (Grid.join edge42 edge43)) (Grid.join (Grid.join edge44 edge45) (Grid.join edge46 edge47))))
end DusartWork.Range2300001
