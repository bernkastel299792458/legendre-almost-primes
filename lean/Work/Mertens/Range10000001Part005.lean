import Mertens.Range10000001Input
namespace DusartWork.Range10000001
open LegendreP2.Primes DusartWork.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
private theorem edge480 : Span 3163 mask 9957191 9962683 3424072969660676 3424110838920411 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2779676392857/1000000000000) (2779710611948/1000000000000) (16114356970798/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge481 : Span 3163 mask 9962683 9968209 3424110838920411 3424149365239067 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2779710611943/1000000000000) (2779745022663/1000000000000) (16114911486887/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge482 : Span 3163 mask 9968209 9973837 3424149365239067 3424188096080853 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2779745022658/1000000000000) (2779780047720/1000000000000) (16115475922467/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge483 : Span 3163 mask 9973837 9979469 3424188096080853 3424227482234788 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2779780047715/1000000000000) (2779815076664/1000000000000) (16116040440462/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge484 : Span 3163 mask 9979469 9985229 3424227482234788 3424266958221959 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2779815076659/1000000000000) (2779850880011/1000000000000) (16116617458973/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge485 : Span 3163 mask 9985229 9991301 3424266958221959 3424307200052671 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2779850880006/1000000000000) (2779888598964/1000000000000) (16117225372378/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge486 : Span 3163 mask 9991301 9997397 3424307200052671 3424349670479227 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 6) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2779888598959/1000000000000) (2779926442523/1000000000000) (16117835317077/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge487 : Span 3163 mask 9997397 10000001 3424349670479227 3424367574717467 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2779926442518/1000000000000) (2779942600510/1000000000000) (16118095750961/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

theorem part005 : Span 3163 mask 9957191 10000001 3424072969660676 3424367574717467 :=
  (Grid.join (Grid.join (Grid.join edge480 edge481) (Grid.join edge482 edge483)) (Grid.join (Grid.join edge484 edge485) (Grid.join edge486 edge487)))
end DusartWork.Range10000001
