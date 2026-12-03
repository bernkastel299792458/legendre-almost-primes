import Mertens.Range15000001Input
namespace DusartWork.Range15000001
open LegendreP2.Primes DusartWork.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
private theorem edge480 : Span 3873 mask 14963983 14971787 3452180533982034 3452215511706036 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2804641786123/1000000000000) (2804673344132/1000000000000) (16521678121352/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge481 : Span 3873 mask 14971787 14979667 3452215511706036 3452250997412129 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2804673344127/1000000000000) (2804705191771/1000000000000) (16522204306169/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge482 : Span 3873 mask 14979667 14987759 3452250997412129 3452286839981439 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2804705191766/1000000000000) (2804737877739/1000000000000) (16522744359239/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge483 : Span 3873 mask 14987759 14995507 3452286839981439 3452323639937322 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2804737877734/1000000000000) (2804769156656/1000000000000) (16523261180867/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge484 : Span 3873 mask 14995507 15000001 3452323639937322 3452343383698318 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2804769156651/1000000000000) (2804787291220/1000000000000) (16523560825736/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

theorem part005 : Span 3873 mask 14963983 15000001 3452180533982034 3452343383698318 :=
  (Grid.join (Grid.join edge480 edge481) (Grid.join edge482 (Grid.join edge483 edge484)))
end DusartWork.Range15000001
