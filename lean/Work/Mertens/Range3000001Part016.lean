import Mertens.Range3000001Input
namespace DusartWork.Range3000001
open LegendreP2.Primes DusartWork.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
private theorem edge256 : Span 1733 mask 2763331 2764441 3330766032776405 3330796585287554 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2696783462028/1000000000000) (2696810538924/1000000000000) (14832349002520/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge257 : Span 1733 mask 2764441 2765579 3330796585287554 3330827124636753 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2696810538919/1000000000000) (2696838286791/1000000000000) (14832760574274/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge258 : Span 1733 mask 2765579 2766727 3330827124636753 3330858465755864 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2696838286786/1000000000000) (2696866266141/1000000000000) (14833175591092/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge259 : Span 1733 mask 2766727 2767771 3330858465755864 3330889794403949 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2696866266136/1000000000000) (2696891700021/1000000000000) (14833552861086/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge260 : Span 1733 mask 2767771 2768863 3330889794403949 3330918670522801 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2696891700016/1000000000000) (2696918292319/1000000000000) (14833947324586/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge261 : Span 1733 mask 2768863 2769967 3330918670522801 3330948349152223 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2696918292314/1000000000000) (2696945165462/1000000000000) (14834345964738/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge262 : Span 1733 mask 2769967 2771159 3330948349152223 3330978826876137 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2696945165457/1000000000000) (2696974167835/1000000000000) (14834776202209/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge263 : Span 1733 mask 2771159 2772239 3330978826876137 3331011323949205 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2696974167830/1000000000000) (2697000433657/1000000000000) (14835165854914/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge264 : Span 1733 mask 2772239 2773321 3331011323949205 3331040965385210 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2697000433652/1000000000000) (2697026737168/1000000000000) (14835556077007/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge265 : Span 1733 mask 2773321 2774477 3331040965385210 3331070595314782 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2697026737163/1000000000000) (2697054827526/1000000000000) (14835972818934/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge266 : Span 1733 mask 2774477 2775593 3331070595314782 3331102242175046 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2697054827521/1000000000000) (2697081934049/1000000000000) (14836374976030/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge267 : Span 1733 mask 2775593 2776843 3331102242175046 3331132658847451 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2697081934044/1000000000000) (2697112281490/1000000000000) (14836825228863/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge268 : Span 1733 mask 2776843 2778019 3331132658847451 3331166710532178 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2697112281485/1000000000000) (2697140819052/1000000000000) (14837248641728/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge269 : Span 1733 mask 2778019 2779261 3331166710532178 3331199126737868 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2697140819047/1000000000000) (2697170944215/1000000000000) (14837695622993/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge270 : Span 1733 mask 2779261 2780521 3331199126737868 3331232743176886 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2697170944210/1000000000000) (2697201491294/1000000000000) (14838148878182/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge271 : Span 1733 mask 2780521 2781803 3331232743176886 3331267153977271 := by
  apply Grid.edge (by decide) maskEq (by decide) (by decide +kernel) (2697201491289/1000000000000) (2697232556574/1000000000000) (14838609836596/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

theorem part016 : Span 1733 mask 2763331 2781803 3330766032776405 3331267153977271 :=
  (Grid.join (Grid.join (Grid.join (Grid.join edge256 edge257) (Grid.join edge258 edge259)) (Grid.join (Grid.join edge260 edge261) (Grid.join edge262 edge263))) (Grid.join (Grid.join (Grid.join edge264 edge265) (Grid.join edge266 edge267)) (Grid.join (Grid.join edge268 edge269) (Grid.join edge270 edge271))))
end DusartWork.Range3000001
