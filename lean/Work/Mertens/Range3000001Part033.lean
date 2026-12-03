import Mertens.Range3000001Input
namespace DusartWork.Range3000001
open LegendreP2.Primes DusartWork.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
private theorem edge528 : Span 1733 mask 2988443 2989633 3336696113489975 3336725117810660 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2702049772747/1000000000000) (2702076473561/1000000000000) (14910661195361/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge529 : Span 1733 mask 2989633 2990957 3336725117810660 3336755238549392 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2702076473556/1000000000000) (2702106167691/1000000000000) (14911103961049/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge530 : Span 1733 mask 2990957 2992219 3336755238549392 3336788357786094 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2702106167686/1000000000000) (2702134458257/1000000000000) (14911525810588/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge531 : Span 1733 mask 2992219 2993443 3336788357786094 3336820334823980 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2702134458252/1000000000000) (2702161884808/1000000000000) (14911934787913/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge532 : Span 1733 mask 2993443 2994701 3336820334823980 3336851170483470 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2702161884803/1000000000000) (2702190060740/1000000000000) (14912354951495/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge533 : Span 1733 mask 2994701 2995981 3336851170483470 3336882744960261 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2702190060735/1000000000000) (2702218716455/1000000000000) (14912782281813/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge534 : Span 1733 mask 2995981 2997271 3336882744960261 3336915057680737 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2702218716450/1000000000000) (2702247582829/1000000000000) (14913212765970/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge535 : Span 1733 mask 2997271 2998313 3336915057680737 3336947732699556 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2702247582824/1000000000000) (2702270890021/1000000000000) (14913560355133/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge536 : Span 1733 mask 2998313 2999417 3336947732699556 3336974013660633 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2702270890016/1000000000000) (2702295574585/1000000000000) (14913928494416/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge537 : Span 1733 mask 2999417 3000001 3336974013660633 3336989027051409 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2702295574580/1000000000000) (2702308628441/1000000000000) (14914123179968/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

theorem part033 : Span 1733 mask 2988443 3000001 3336696113489975 3336989027051409 :=
  (Grid.join (Grid.join (Grid.join edge528 edge529) (Grid.join edge530 (Grid.join edge531 edge532))) (Grid.join (Grid.join edge533 edge534) (Grid.join edge535 (Grid.join edge536 edge537))))
end DusartWork.Range3000001
