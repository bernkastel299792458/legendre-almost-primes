import Mertens.Range2300001Input
namespace DusartWork.Range2300001
open LegendreP2.Primes DusartWork.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
private theorem edge16 : Span 1517 mask 2279447 2279539 3316087659632117 3316090623199907 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683719490571/1000000000000) (2683722247498/1000000000000) (14639483787507/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge17 : Span 1517 mask 2279539 2279633 3316090623199907 3316093586637259 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683722247493/1000000000000) (2683725064229/1000000000000) (14639525023065/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge18 : Span 1517 mask 2279633 2279743 3316093586637259 3316097043836833 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683725064224/1000000000000) (2683728360247/1000000000000) (14639573275282/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge19 : Span 1517 mask 2279743 2279843 3316097043836833 3316100500875663 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683728360242/1000000000000) (2683731356480/1000000000000) (14639617138913/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge20 : Span 1517 mask 2279843 2279993 3316100500875663 3316103957757227 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683731356475/1000000000000) (2683735850566/1000000000000) (14639682930753/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge21 : Span 1517 mask 2279993 2280127 3316103957757227 3316108895794723 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683735850561/1000000000000) (2683739865015/1000000000000) (14639741701136/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge22 : Span 1517 mask 2280127 2280293 3316108895794723 3316113833505214 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683739865010/1000000000000) (2683744837789/1000000000000) (14639814501449/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge23 : Span 1517 mask 2280293 2280451 3316113833505214 3316119264598598 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683744837784/1000000000000) (2683749570552/1000000000000) (14639883788389/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge24 : Span 1517 mask 2280451 2280631 3316119264598598 3316124695329560 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683749570547/1000000000000) (2683754961881/1000000000000) (14639962717030/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge25 : Span 1517 mask 2280631 2280833 3316124695329560 3316130619291554 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683754961876/1000000000000) (2683761011609/1000000000000) (14640051285086/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge26 : Span 1517 mask 2280833 2281033 3316130619291554 3316137529899294 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683761011604/1000000000000) (2683767000875/1000000000000) (14640138968503/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge27 : Span 1517 mask 2281033 2281219 3316137529899294 3316144439934461 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683767000870/1000000000000) (2683772570388/1000000000000) (14640220507182/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge28 : Span 1517 mask 2281219 2281373 3316144439934461 3316150362410665 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683772570383/1000000000000) (2683777181339/1000000000000) (14640288012670/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge29 : Span 1517 mask 2281373 2281607 3316150362410665 3316155790880720 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683777181334/1000000000000) (2683784186952/1000000000000) (14640390577222/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge30 : Span 1517 mask 2281607 2281793 3316155790880720 3316163686032108 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683784186947/1000000000000) (2683789754968/1000000000000) (14640472095389/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge31 : Span 1517 mask 2281793 2282023 3316163686032108 3316169606907373 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2683789754963/1000000000000) (2683796639480/1000000000000) (14640572888234/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

theorem part001 : Span 1517 mask 2279447 2282023 3316087659632117 3316169606907373 :=
  (Grid.join (Grid.join (Grid.join (Grid.join edge16 edge17) (Grid.join edge18 edge19)) (Grid.join (Grid.join edge20 edge21) (Grid.join edge22 edge23))) (Grid.join (Grid.join (Grid.join edge24 edge25) (Grid.join edge26 edge27)) (Grid.join (Grid.join edge28 edge29) (Grid.join edge30 edge31))))
end DusartWork.Range2300001
