import RepricedPay
import LegendreP2.Interval.Tactic
namespace K1Phase
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
open G25 Q7 Q5.PhaseUniform
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section

theorem phase_scalar (r : BandRow) (n d : ℕ) (R C Gl F : ℝ) (K N0 : ℕ)
    (hn : 0 < n) (hd : 0 < d) (hδ : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2) (hR : 1 < R)
    (hGl : 0 < Gl) (hG : Gl ≤ gram (gramSupport R C)) (hF : 0 ≤ F)
    (hsize : R^2*d ≤ 2*n*F) (h1 : 1 ≤ N0) (hN0 : (N0:ℝ) ≤ R)
    (hK : R+1 ≤ (10000:ℝ)^(K+1)) :
    squarePhase r n d (gramSupport R C) ≤ ((1-(r.delta:ℝ))*(2*n)/d) *
      (F^2*(phaseConst K N0:ℝ)/(4*r.delta*(1-r.delta)*Gl^2)) := by
  set G := gram (gramSupport R C)
  have hG0 : 0 < G := hGl.trans_le hG
  have ph := phase_ceil_le R K N0 h1 hN0 hK
  set Ph : ℝ := (phaseConst K N0 : ℝ)
  have hPh : 0 ≤ Ph := by
    have : 0 ≤ phaseConst K N0 := by unfold phaseConst rho c0 c1 c2; positivity
    have h' : (0:ℝ) ≤ (phaseConst K N0 : ℝ) := by exact_mod_cast this
    exact h'
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hδ1 : 0 < 1 - (r.delta:ℝ) := by linarith [hδ.2]
  -- R^4 ≤ (2nF)²/d²
  have hR4 : R^4 ≤ (2*n*F)^2 / (d:ℝ)^2 := by
    rw [le_div_iff₀ (by positivity)]
    have h0 : 0 ≤ R^2 * d := by positivity
    have := pow_le_pow_left₀ h0 hsize 2
    nlinarith
  have t2 : ((d:ℝ)/(4*r.delta*(2*n))) * ((phaseCostU ⌈R⌉₊ : ℝ) * ((⌈R⌉₊:ℕ):ℝ)^4) / G^2 ≤
      ((1-(r.delta:ℝ))*(2*n)/d) * (F^2 * Ph / (4*r.delta*(1-r.delta)*Gl^2)) := by
    have hδ0 : (0:ℝ) < r.delta := hδ.1
    have hA : 0 ≤ (d:ℝ)/(4*r.delta*(2*n)) := by positivity
    have e1 : ((d:ℝ)/(4*r.delta*(2*n))) * ((phaseCostU ⌈R⌉₊ : ℝ) * ((⌈R⌉₊:ℕ):ℝ)^4) / G^2 ≤
        ((d:ℝ)/(4*r.delta*(2*n))) * (Ph * ((2*n*F)^2 / (d:ℝ)^2)) / Gl^2 := by
      apply div_le_div₀ (mul_nonneg hA (mul_nonneg hPh (by positivity))) _ (by positivity)
        (pow_le_pow_left₀ hGl.le hG 2)
      apply mul_le_mul_of_nonneg_left _ hA
      exact ph.trans (mul_le_mul_of_nonneg_left hR4 hPh)
    refine e1.trans (le_of_eq ?_)
    field_simp
  refine le_trans ?_ t2
  rw [le_div_iff₀ (pow_pos hG0 2), mul_comm]
  exact phase_uniform_real R C hR r n d hn hd hδ

#print axioms phase_scalar
end
end K1Phase
