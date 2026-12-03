import Mertens.Range3000001Input
namespace DusartWork.Range3000001
open LegendreP2.Primes DusartWork.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
private theorem edge0 : Span 1733 mask 2500001 2501333 3323131984436817 3323170254454167 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2690008537306/1000000000000) (2690044693667/1000000000000) (14732334347740/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge1 : Span 1733 mask 2501333 2502559 3323170254454167 3323210754890773 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2690044693662/1000000000000) (2690077954549/1000000000000) (14732824366320/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge2 : Span 1733 mask 2502559 2503859 3323210754890773 3323248537063738 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2690077954544/1000000000000) (2690113204018/1000000000000) (14733343699715/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge3 : Span 1733 mask 2503859 2505077 3323248537063738 3323288098164494 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2690113204013/1000000000000) (2690146212331/1000000000000) (14733830030554/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge4 : Span 1733 mask 2505077 2506337 3323288098164494 3323325393736431 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2690146212326/1000000000000) (2690180340831/1000000000000) (14734332882654/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge5 : Span 1733 mask 2506337 2507629 3323325393736431 3323363569015683 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2690180340826/1000000000000) (2690215317066/1000000000000) (14734848243160/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge6 : Span 1733 mask 2507629 2508871 3323363569015683 3323403070935087 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2690215317061/1000000000000) (2690248921596/1000000000000) (14735343409123/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge7 : Span 1733 mask 2508871 2510141 3323403070935087 3323440757633414 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2690248921591/1000000000000) (2690283265350/1000000000000) (14735849484831/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge8 : Span 1733 mask 2510141 2511389 3323440757633414 3323479322168252 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2690283265345/1000000000000) (2690316996102/1000000000000) (14736346544503/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge9 : Span 1733 mask 2511389 2512597 3323479322168252 3323517420048886 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2690316996097/1000000000000) (2690349628697/1000000000000) (14736827437572/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge10 : Span 1733 mask 2512597 2513761 3323517420048886 3323554155979939 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2690349628692/1000000000000) (2690381056842/1000000000000) (14737290595994/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge11 : Span 1733 mask 2513761 2514947 3323554155979939 3323589531398981 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2690381056837/1000000000000) (2690413063009/1000000000000) (14737762287738/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge12 : Span 1733 mask 2514947 2516077 3323589531398981 3323625786322160 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2690413063004/1000000000000) (2690443542934/1000000000000) (14738211500470/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge13 : Span 1733 mask 2516077 2517401 3323625786322160 3323659785758550 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2690443542929/1000000000000) (2690479237104/1000000000000) (14738737578077/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge14 : Span 1733 mask 2517401 2518829 3323659785758550 3323700026734600 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2690479237099/1000000000000) (2690517712581/1000000000000) (14739304668952/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge15 : Span 1733 mask 2518829 2520211 3323700026734600 3323743373865301 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2690517712576/1000000000000) (2690554926479/1000000000000) (14739853186144/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

theorem part000 : Span 1733 mask 2500001 2520211 3323131984436817 3323743373865301 :=
  (Grid.join (Grid.join (Grid.join (Grid.join edge0 edge1) (Grid.join edge2 edge3)) (Grid.join (Grid.join edge4 edge5) (Grid.join edge6 edge7))) (Grid.join (Grid.join (Grid.join edge8 edge9) (Grid.join edge10 edge11)) (Grid.join (Grid.join edge12 edge13) (Grid.join edge14 edge15))))
end DusartWork.Range3000001
