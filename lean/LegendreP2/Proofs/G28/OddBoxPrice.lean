import LegendreP2.Skeleton.Oscillation

/-! S2 PRIME and S7 FOURIER_PROOF. Convert the four G19 odd-axis terms
to a G20 majorant uniform in the phase and both reweighted coefficients.
The decreasing square-root term uses the lower endpoint. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton Finset
noncomputable section

def oddFrequencyRate (U V a b η L low high : ℝ) : ℝ :=
  let P := 4 + 3/Real.pi * Real.log (2 + 12*high/(U^2*V))
  Real.sqrt (a*η*b)*U*Real.sqrt V + b*Real.sqrt (a*P)*Real.sqrt U*V +
    Real.sqrt (a*b*L/(2*Real.pi))*(U*V)^(3/2 : ℝ)/Real.sqrt low +
    4*(2/Real.pi)^(1/4 : ℝ)*Real.sqrt a*b*U^(1/4 : ℝ)*V^(3/4 : ℝ)*high^(1/4 : ℝ)

theorem oddBox_majorant (f : FourierAPI) (U V a b η L X H α β : ℝ)
    (I J : Finset ℕ) (A B : ℕ → ℝ) (hu : 2 ≤ U) (hv : 2 ≤ V) (hx : 0 < X)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (heta : 0 ≤ η)
    (hi : I ⊆ oddAxis U) (hj : J ⊆ oddAxis V) (ci : (I.card:ℝ) ≤ a*U) (cj : (J.card:ℝ) ≤ b*V)
    (cu : ((oddAxis U).card:ℝ) ≤ η*U) (cl : 1+Real.log V ≤ L)
    (pa : 0 < α) (pb : 0 < β) (aw : ∀ q ∈ I, A q ≤ α) (bw : ∀ d ∈ J, B d ≤ β) :
    FrequencyMajorant I J A B X H
      (fun k => α*β*oddFrequencyRate U V a b η L (k*X) (k*(X+H))) := by
  intro k hK y hy c d ch dh
  let c' := fun q => c q / (α:ℂ)
  let d' := fun j => d j / (β:ℂ)
  have hα : (α:ℂ) ≠ 0 := by exact_mod_cast pa.ne'
  have hβ : (β:ℂ) ≠ 0 := by exact_mod_cast pb.ne'
  have ca (q : ℕ) (hq : q ∈ I) : ‖c' q‖ ≤ 1 := by
    rw [show ‖c' q‖ = ‖c q‖/α by simp [c', norm_div, abs_of_pos pa]]
    exact (div_le_one pa).mpr ((ch _ hq).trans (aw _ hq))
  have cb (j : ℕ) (hj : j ∈ J) : ‖d' j‖ ≤ 1 := by
    rw [show ‖d' j‖ = ‖d j‖/β by simp [d', norm_div, abs_of_pos pb]]
    exact (div_le_one pb).mpr ((dh _ hj).trans (bw _ hj))
  have scaled : singleSum I J c d (k*y) = (α:ℂ)*β*singleSum I J c' d' (k*y) := by
    simp only [singleSum, Finset.mul_sum]
    apply sum_congr rfl; intro q _
    apply sum_congr rfl; intro j _
    dsimp only [c',d']
    field_simp
  have kp : (0:ℝ) < k := by exact_mod_cast hK
  have yp := hx.trans_le hy.1
  have up : 0 < U := by linarith
  have vp : 0 < V := by linarith
  have low := mul_le_mul_of_nonneg_left hy.1 kp.le
  have high := mul_le_mul_of_nonneg_left hy.2 kp.le
  have y0 := mul_pos kp yp
  have p0 := mul_pos kp hx
  have one := f.odd U V (k*y) a b η L I J c' d' hu hv y0 ha hb heta hi hj ci cj cu cl ca cb
  rw [scaled, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos pa, abs_of_pos pb]
  apply mul_le_mul_of_nonneg_left _ (mul_pos pa pb).le
  apply one.trans
  unfold oddFrequencyRate
  dsimp only
  have logs : Real.log (2+12*(k*y)/(U^2*V)) ≤ Real.log (2+12*(k*(X+H))/(U^2*V)) := by
    apply Real.log_le_log (by positivity)
    gcongr
  have power : (k*y)^(1/4:ℝ) ≤ (k*(X+H))^(1/4:ℝ) := Real.rpow_le_rpow y0.le high (by norm_num)
  apply add_le_add
  · apply add_le_add
    · apply add_le_add le_rfl
      gcongr
    · exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 p0) (Real.sqrt_le_sqrt low)
  · exact mul_le_mul_of_nonneg_left power (by positivity)

end
end LegendreP2.Proofs.G28
