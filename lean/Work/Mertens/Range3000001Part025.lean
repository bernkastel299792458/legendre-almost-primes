import Mertens.Range3000001Input
namespace DusartWork.Range3000001
open LegendreP2.Primes DusartWork.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
private theorem edge400 : Span 1733 mask 2864473 2865131 3333506745026525 3333521679613683 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2699204186700/1000000000000) (2699219634925/1000000000000) (14868124631346/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge401 : Span 1733 mask 2865131 2865679 3333521679613683 3333538968341723 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2699219634920/1000000000000) (2699232497726/1000000000000) (14868315878309/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge402 : Span 1733 mask 2865679 2866163 3333538968341723 3333553504112688 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2699232497721/1000000000000) (2699243856119/1000000000000) (14868484759447/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge403 : Span 1733 mask 2866163 2866613 3333553504112688 3333566466228984 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2699243856114/1000000000000) (2699254414773/1000000000000) (14868641751453/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge404 : Span 1733 mask 2866613 2867021 3333566466228984 3333578248234143 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2699254414768/1000000000000) (2699263986423/1000000000000) (14868784069571/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge405 : Span 1733 mask 2867021 2867471 3333578248234143 3333588850474463 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2699263986418/1000000000000) (2699274541704/1000000000000) (14868941014598/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge406 : Span 1733 mask 2867471 2867933 3333588850474463 3333601021438017 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2699274541699/1000000000000) (2699285376621/1000000000000) (14869102119204/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge407 : Span 1733 mask 2867933 2868343 3333601021438017 3333613190735904 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2699285376616/1000000000000) (2699294990463/1000000000000) (14869245069090/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge408 : Span 1733 mask 2868343 2868809 3333613190735904 3333623788105171 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2699294990458/1000000000000) (2699305915634/1000000000000) (14869407519031/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge409 : Span 1733 mask 2868809 2869351 3333623788105171 3333636345723361 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2699305915629/1000000000000) (2699318620211/1000000000000) (14869596429762/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge410 : Span 1733 mask 2869351 2869981 3333636345723361 3333650470015617 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2699318620206/1000000000000) (2699333384305/1000000000000) (14869815967507/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge411 : Span 1733 mask 2869981 2870627 3333650470015617 3333667336995839 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2699333384301/1000000000000) (2699348519770/1000000000000) (14870041030777/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge412 : Span 1733 mask 2870627 2871287 3333667336995839 3333684200384876 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2699348519765/1000000000000) (2699363979493/1000000000000) (14870270919278/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge413 : Span 1733 mask 2871287 2872003 3333684200384876 3333701451646400 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2699363979488/1000000000000) (2699380746663/1000000000000) (14870520253720/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge414 : Span 1733 mask 2872003 2872703 3333701451646400 3333720658566604 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2699380746658/1000000000000) (2699397134835/1000000000000) (14870763956358/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge415 : Span 1733 mask 2872703 2873347 3333720658566604 3333739077237811 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2699397134830/1000000000000) (2699412208189/1000000000000) (14870988110343/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

theorem part025 : Span 1733 mask 2864473 2873347 3333506745026525 3333739077237811 :=
  (Grid.join (Grid.join (Grid.join (Grid.join edge400 edge401) (Grid.join edge402 edge403)) (Grid.join (Grid.join edge404 edge405) (Grid.join edge406 edge407))) (Grid.join (Grid.join (Grid.join edge408 edge409) (Grid.join edge410 edge411)) (Grid.join (Grid.join edge412 edge413) (Grid.join edge414 edge415))))
end DusartWork.Range3000001
