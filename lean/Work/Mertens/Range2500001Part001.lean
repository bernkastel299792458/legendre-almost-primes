import Mertens.Range2500001Input
namespace DusartWork.Range2500001
open LegendreP2.Primes DusartWork.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
private theorem edge16 : Span 1582 mask 2305291 2305747 3316942714508606 3316957365163226 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684489308578/1000000000000) (2684502808600/1000000000000) (14650915260005/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge17 : Span 1582 mask 2305747 2306197 3316957365163226 3316972500889414 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684502808595/1000000000000) (2684516128189/1000000000000) (14651110405480/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge18 : Span 1582 mask 2306197 2306663 3316972500889414 3316987633680321 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684516128184/1000000000000) (2684529918438/1000000000000) (14651312449332/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge19 : Span 1582 mask 2306663 2307167 3316987633680321 3317002763095357 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684529918433/1000000000000) (2684544829864/1000000000000) (14651530922922/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge20 : Span 1582 mask 2307167 2307611 3317002763095357 3317019841425215 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684544829859/1000000000000) (2684557963237/1000000000000) (14651723348213/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge21 : Span 1582 mask 2307611 2308069 3317019841425215 3317034477131126 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684557963232/1000000000000) (2684571507898/1000000000000) (14651921802180/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge22 : Span 1582 mask 2308069 2308507 3317034477131126 3317049597949243 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684571507893/1000000000000) (2684584458403/1000000000000) (14652111553199/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge23 : Span 1582 mask 2308507 2308871 3317049597949243 3317064228445792 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684584458398/1000000000000) (2684595218927/1000000000000) (14652269218437/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge24 : Span 1582 mask 2308871 2309233 3317064228445792 3317076418663823 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684595218922/1000000000000) (2684605918529/1000000000000) (14652425992733/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge25 : Span 1582 mask 2309233 2309543 3317076418663823 3317088607010698 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684605918524/1000000000000) (2684615079748/1000000000000) (14652560227431/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge26 : Span 1582 mask 2309543 2309869 3317088607010698 3317098843738766 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684615079743/1000000000000) (2684624712387/1000000000000) (14652701370936/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge27 : Span 1582 mask 2309869 2310223 3317098843738766 3317109566459158 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684624712382/1000000000000) (2684635170725/1000000000000) (14652854614638/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge28 : Span 1582 mask 2310223 2310551 3317109566459158 3317121262136238 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684635170720/1000000000000) (2684644859409/1000000000000) (14652996582196/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge29 : Span 1582 mask 2310551 2310857 3317121262136238 3317132468990807 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684644859404/1000000000000) (2684653896917/1000000000000) (14653129009370/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge30 : Span 1582 mask 2310857 2311159 3317132468990807 3317142700057028 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684653896912/1000000000000) (2684662815034/1000000000000) (14653259688277/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge31 : Span 1582 mask 2311159 2311471 3317142700057028 3317152442598368 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684662815029/1000000000000) (2684672027146/1000000000000) (14653394676368/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

theorem part001 : Span 1582 mask 2305291 2311471 3316942714508606 3317152442598368 :=
  (Grid.join (Grid.join (Grid.join (Grid.join edge16 edge17) (Grid.join edge18 edge19)) (Grid.join (Grid.join edge20 edge21) (Grid.join edge22 edge23))) (Grid.join (Grid.join (Grid.join edge24 edge25) (Grid.join edge26 edge27)) (Grid.join (Grid.join edge28 edge29) (Grid.join edge30 edge31))))
end DusartWork.Range2500001
