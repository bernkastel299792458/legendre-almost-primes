import Mertens.Range3000001Input
namespace DusartWork.Range3000001
open LegendreP2.Primes DusartWork.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
private theorem edge64 : Span 1733 mask 2579443 2580547 3325527775968639 3325557886964058 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2692129743287/1000000000000) (2692158727859/1000000000000) (14763511949932/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge65 : Span 1733 mask 2580547 2581477 3325557886964058 3325590604158816 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2692158727854/1000000000000) (2692183133935/1000000000000) (14763872273716/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge66 : Span 1733 mask 2581477 2582329 3325590604158816 3325618076999952 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2692183133930/1000000000000) (2692205484811/1000000000000) (14764202262878/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge67 : Span 1733 mask 2582329 2583181 3325618076999952 3325643360683304 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2692205484806/1000000000000) (2692227827814/1000000000000) (14764532143183/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge68 : Span 1733 mask 2583181 2583979 3325643360683304 3325668636698467 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2692227827809/1000000000000) (2692248747576/1000000000000) (14764841016919/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge69 : Span 1733 mask 2583979 2584871 3325668636698467 3325692161928063 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2692248747571/1000000000000) (2692272123408/1000000000000) (14765186161394/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge70 : Span 1733 mask 2584871 2585783 3325692161928063 3325718292324171 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2692272123403/1000000000000) (2692296014459/1000000000000) (14765538921416/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge71 : Span 1733 mask 2585783 2586709 3325718292324171 3325745283640929 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2692296014454/1000000000000) (2692320263054/1000000000000) (14765896969339/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge72 : Span 1733 mask 2586709 2587639 3325745283640929 3325772700943504 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2692320263049/1000000000000) (2692344607069/1000000000000) (14766256434922/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge73 : Span 1733 mask 2587639 2588501 3325772700943504 3325800108078437 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2692344607064/1000000000000) (2692367162750/1000000000000) (14766589501651/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge74 : Span 1733 mask 2588501 2589343 3325800108078437 3325825331465243 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2692367162745/1000000000000) (2692389187356/1000000000000) (14766914733545/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge75 : Span 1733 mask 2589343 2590157 3325825331465243 3325850112428958 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2692389187351/1000000000000) (2692410472283/1000000000000) (14767229049602/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge76 : Span 1733 mask 2590157 2591053 3325850112428958 3325874015953155 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2692410472278/1000000000000) (2692433893137/1000000000000) (14767574914760/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge77 : Span 1733 mask 2591053 2591969 3325874015953155 3325900517631512 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2692433893132/1000000000000) (2692457827840/1000000000000) (14767928376509/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge78 : Span 1733 mask 2591969 2592913 3325900517631512 3325927444110658 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2692457827835/1000000000000) (2692482484723/1000000000000) (14768292512090/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge79 : Span 1733 mask 2592913 2593933 3325927444110658 3325955228645998 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2692482484718/1000000000000) (2692509115924/1000000000000) (14768685814692/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

theorem part004 : Span 1733 mask 2579443 2593933 3325527775968639 3325955228645998 :=
  (Grid.join (Grid.join (Grid.join (Grid.join edge64 edge65) (Grid.join edge66 edge67)) (Grid.join (Grid.join edge68 edge69) (Grid.join edge70 edge71))) (Grid.join (Grid.join (Grid.join edge72 edge73) (Grid.join edge74 edge75)) (Grid.join (Grid.join edge76 edge77) (Grid.join edge78 edge79))))
end DusartWork.Range3000001
