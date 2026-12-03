import Mertens.Range82000001Input
namespace DusartWork.Range82000001
open LegendreP2.Primes DusartWork.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
private theorem edge96 : Span 9056 mask 81853831 81892973 3562401852624044 3562431226169242 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2902544351784/1000000000000) (2902570590076/1000000000000) (18220923745389/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge97 : Span 9056 mask 81892973 81932111 3562431226169242 3562460764456669 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2902570590071/1000000000000) (2902596812459/1000000000000) (18221401547686/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge98 : Span 9056 mask 81932111 81971507 3562460764456669 3562490288669932 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 9) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2902596812454/1000000000000) (2902623194360/1000000000000) (18221882269238/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge99 : Span 9056 mask 81971507 82000001 3562490288669932 3562512316162146 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 8) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2902623194355/1000000000000) (2902642267300/1000000000000) (18222229817426/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

theorem part001 : Span 9056 mask 81853831 82000001 3562401852624044 3562512316162146 :=
  (Grid.join (Grid.join edge96 edge97) (Grid.join edge98 edge99))
end DusartWork.Range82000001
