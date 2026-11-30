import LegendreP2.Proofs.G28.RestrictedSlab

/-! S7-00 block 54. The small remaining singleton charge uses a separate estimate. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton

abbrev rad54 : ℚ := 17258364425925925925925955949/53471715555555555555555648000
abbrev cut54 : ℚ := 1393293240740740740740743121/4455976296296296296296304000
private def first54 : GramWitness := ⟨(634401751123/20000000000000), (9482597/500000), (290063/50000000000000), (21/50)⟩
private def second54 : GramWitness := ⟨(634401751123/20000000000000), (9496583/500000), (564123/100000000000000), (21/50)⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem tight54_slope (h : LegendreInputs.PrimeEstimates) (sq : SelbergAPI) (ell : ℝ)
    (ha : 339*(13/25) ≤ ell) (hb : ell ≤ 340*(13/25)) :
    ((rad54:ℝ)+(7107/1000000:ℚ))*ell ≤ gram
      (gramSupport (Real.exp ((rad54:ℝ)*ell)) (Real.exp ((cut54:ℝ)*ell))) := by
  by_cases hm : ell ≤ ((8827/50:ℚ):ℝ)
  · exact restrictedSlab_lower h sq rad54 cut54 (4407/25) (8827/50) (7107/1000000) first54
      (by decide +kernel) ell (by norm_num at ha ⊢; exact ha) hm
  · exact restrictedSlab_lower h sq rad54 cut54 (8827/50) (884/5) (7107/1000000) second54
      (by decide +kernel) ell (le_of_not_ge hm) (by norm_num at hb ⊢; exact hb)

end LegendreP2.Proofs.G28
