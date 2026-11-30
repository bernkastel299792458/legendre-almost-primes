import LegendreP2.Skeleton.Oscillation

/-! B4b, S2/PRIME.md P1. Taking square roots of the four second-moment costs. -/
namespace LegendreP2.Proofs.G18

private lemma quarter_sq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1/4 : ℝ))^2 = Real.sqrt x := by
  rw [← Real.rpow_mul_natCast hx, Real.sqrt_eq_rpow]
  norm_num

private lemma three_quarters_sq {x : ℝ} (hx : 0 < x) :
    (x ^ (3/4 : ℝ))^2 = x * Real.sqrt x := by
  rw [← Real.rpow_mul_natCast hx.le, Real.sqrt_eq_rpow,
    show (3/4 : ℝ) * (2 : ℕ) = 1 + 1/2 by norm_num, Real.rpow_add hx, Real.rpow_one]

private lemma three_halves_sq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (3/2 : ℝ))^2 = x^3 := by
  rw [← Real.rpow_mul_natCast hx, show (3/2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num,
    Real.rpow_natCast]

/-- The four costs are the diagonal, truncation error, zero mode and positive modes. -/
theorem oddSingle_four_roots {N a η b U V Y L P : ℝ} (hN : 0 ≤ N)
    (ha : 0 ≤ a) (hη : 0 ≤ η) (hb : 0 ≤ b) (hU : 0 < U) (hV : 0 < V)
    (hY : 0 < Y) (hL : 0 ≤ L) (hP : 0 ≤ P)
    (h : N^2 ≤ a*U * ((b*V)*(η*U) + (b*V)^2*P +
      (b*V)*(U^2*V^2/(2*Real.pi*Y))*L +
      (b*V)^2*(16*Real.sqrt (2/Real.pi)*Real.sqrt (Y/(U*V))))) :
    N ≤ Real.sqrt (a*η*b)*U*Real.sqrt V +
      b*Real.sqrt (a*P)*Real.sqrt U*V +
      Real.sqrt (a*b*L/(2*Real.pi))*(U*V)^(3/2 : ℝ)/Real.sqrt Y +
      4*(2/Real.pi)^(1/4 : ℝ)*Real.sqrt a*b*U^(1/4 : ℝ)*V^(3/4 : ℝ)*Y^(1/4 : ℝ) := by
  let t₁ := Real.sqrt (a*η*b)*U*Real.sqrt V
  let t₂ := b*Real.sqrt (a*P)*Real.sqrt U*V
  let t₃ := Real.sqrt (a*b*L/(2*Real.pi))*(U*V)^(3/2 : ℝ)/Real.sqrt Y
  let t₄ := 4*(2/Real.pi)^(1/4 : ℝ)*Real.sqrt a*b*U^(1/4 : ℝ)*V^(3/4 : ℝ)*Y^(1/4 : ℝ)
  have h₁ : t₁^2 = a*U*((b*V)*(η*U)) := by
    simp only [t₁, mul_pow, Real.sq_sqrt (show 0 ≤ a*η*b by positivity), Real.sq_sqrt hV.le]
    ring
  have h₂ : t₂^2 = a*U*((b*V)^2*P) := by
    simp only [t₂, mul_pow, Real.sq_sqrt (show 0 ≤ a*P by positivity), Real.sq_sqrt hU.le]
    ring
  have h₃ : t₃^2 = a*U*((b*V)*(U^2*V^2/(2*Real.pi*Y))*L) := by
    simp only [t₃, div_pow, mul_pow, Real.sq_sqrt (show 0 ≤ a*b*L/(2*Real.pi) by positivity),
      Real.sq_sqrt hY.le, three_halves_sq (show 0 ≤ U*V by positivity)]
    ring
  have h₄ : t₄^2 = a*U*((b*V)^2*(16*Real.sqrt (2/Real.pi)*Real.sqrt (Y/(U*V)))) := by
    simp only [t₄, mul_pow, quarter_sq (show 0 ≤ 2/Real.pi by positivity), quarter_sq hU.le,
      three_quarters_sq hV, quarter_sq hY.le, Real.sq_sqrt ha,
      Real.sqrt_div hY.le, Real.sqrt_mul hU.le]
    have hu := (Real.sqrt_pos.mpr hU).ne'
    have hv := (Real.sqrt_pos.mpr hV).ne'
    field_simp
    ring_nf
    simp only [Real.sq_sqrt hU.le, Real.sq_sqrt hV.le]
    ring
  change N ≤ t₁ + t₂ + t₃ + t₄
  have hn₁ : 0 ≤ t₁ := by dsimp [t₁]; positivity
  have hn₂ : 0 ≤ t₂ := by dsimp [t₂]; positivity
  have hn₃ : 0 ≤ t₃ := by dsimp [t₃]; positivity
  have hn₄ : 0 ≤ t₄ := by dsimp [t₄]; positivity
  apply (sq_le_sq₀ hN (by positivity)).mp
  calc
    _ ≤ t₁^2+t₂^2+t₃^2+t₄^2 := by rw [h₁,h₂,h₃,h₄]; convert h using 1; ring
    _ ≤ _ := by apply sub_nonneg.mp; ring_nf; positivity

end LegendreP2.Proofs.G18
