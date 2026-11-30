import LegendreP2.Proofs.G28.RestrictedSlab

/-! S7-00 block 53. The two half-row Gram witnesses for the last square
whose residual singleton charge needs a second Selberg square. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton
abbrev rad53 : ℚ := 2908437722222222222222227279/8911952592592592592592608000
abbrev cut53 : ℚ := 8064667314814814814814828601/26735857777777777777777824000
private def left53 : GramWitness :=
  ⟨1574718004673/20000000000000,19176471/1000000,469641/100000000000000,21/50⟩
private def right53 : GramWitness :=
  ⟨1574718004673/20000000000000,9602377/500000,14267/3125000000000,21/50⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem tight53_slope (h : LegendreInputs.PrimeEstimates) (sq : SelbergAPI) (ell : ℝ)
    (lo : 339*(13/25) ≤ ell) (hi : ell ≤ 340*(13/25)) :
    ((rad53:ℝ)+(0.005889:ℚ))*ell ≤ gram
      (gramSupport (Real.exp ((rad53:ℝ)*ell)) (Real.exp ((cut53:ℝ)*ell))) := by
  by_cases hm : ell ≤ ((8827/50:ℚ):ℝ)
  · exact restrictedSlab_lower h sq rad53 cut53 (4407/25) (8827/50) 0.005889 left53
      (by decide +kernel) ell (by norm_num at lo ⊢; exact lo) hm
  · exact restrictedSlab_lower h sq rad53 cut53 (8827/50) (884/5) 0.005889 right53
      (by decide +kernel) ell (le_of_not_ge hm) (by norm_num at hi ⊢; exact hi)
end LegendreP2.Proofs.G28