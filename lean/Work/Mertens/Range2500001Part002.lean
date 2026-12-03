import Mertens.Range2500001Input
namespace DusartWork.Range2500001
open LegendreP2.Primes DusartWork.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
private theorem edge32 : Span 1582 mask 2311471 2311747 3317152442598368 3317163158029732 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684672027141/1000000000000) (2684680175215/1000000000000) (14653514073723/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge33 : Span 1582 mask 2311747 2312027 3317163158029732 3317171924180196 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684680175210/1000000000000) (2684688440310/1000000000000) (14653635186909/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge34 : Span 1582 mask 2312027 2312407 3317171924180196 3317181662845971 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684688440305/1000000000000) (2684699655515/1000000000000) (14653799531346/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge35 : Span 1582 mask 2312407 2312897 3317181662845971 3317194320725788 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684699655510/1000000000000) (2684714114320/1000000000000) (14654011409312/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge36 : Span 1582 mask 2312897 2313413 3317194320725788 3317210383126145 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684714114315/1000000000000) (2684729336790/1000000000000) (14654234481265/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge37 : Span 1582 mask 2313413 2313931 3317210383126145 3317227415373850 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684729336785/1000000000000) (2684744614615/1000000000000) (14654458367798/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge38 : Span 1582 mask 2313931 2314439 3317227415373850 3317244930349941 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684744614610/1000000000000) (2684759593953/1000000000000) (14654677883524/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge39 : Span 1582 mask 2314439 2314957 3317244930349941 3317261468067422 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684759593948/1000000000000) (2684774864543/1000000000000) (14654901670818/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge40 : Span 1582 mask 2314957 2315471 3317261468067422 3317278975357595 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684774864538/1000000000000) (2684790013606/1000000000000) (14655123680534/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge41 : Span 1582 mask 2315471 2316011 3317278975357595 3317295992162765 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684790013601/1000000000000) (2684805925096/1000000000000) (14655356867234/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge42 : Span 1582 mask 2316011 2316511 3317295992162765 3317313491042604 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684805925091/1000000000000) (2684820654423/1000000000000) (14655572732373/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge43 : Span 1582 mask 2316511 2317121 3317313491042604 3317330500032783 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684820654418/1000000000000) (2684838619604/1000000000000) (14655836024755/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge44 : Span 1582 mask 2317121 2317807 3317330500032783 3317350419052602 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684838619599/1000000000000) (2684858817036/1000000000000) (14656132037986/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge45 : Span 1582 mask 2317807 2318489 3317350419052602 3317373246578712 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684858817031/1000000000000) (2684878890369/1000000000000) (14656426238358/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge46 : Span 1582 mask 2318489 2319169 3317373246578712 3317396067642142 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684878890364/1000000000000) (2684898898557/1000000000000) (14656719489825/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge47 : Span 1582 mask 2319169 2319809 3317396067642142 3317418396675554 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2684898898552/1000000000000) (2684917724069/1000000000000) (14656995412670/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

theorem part002 : Span 1582 mask 2311471 2319809 3317152442598368 3317418396675554 :=
  (Grid.join (Grid.join (Grid.join (Grid.join edge32 edge33) (Grid.join edge34 edge35)) (Grid.join (Grid.join edge36 edge37) (Grid.join edge38 edge39))) (Grid.join (Grid.join (Grid.join edge40 edge41) (Grid.join edge42 edge43)) (Grid.join (Grid.join edge44 edge45) (Grid.join edge46 edge47))))
end DusartWork.Range2500001
