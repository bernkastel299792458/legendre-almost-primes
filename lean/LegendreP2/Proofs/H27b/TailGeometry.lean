import LegendreP2.Proofs.H27b.TailShapes
import LegendreP2.Proofs.H27b.TailAxis
import LegendreP2.Proofs.G27.SlabScaling

/-! S5 Fourier shells, ASSEMBLY §4. Normalize the finite prime-axis sum
with the divisor-axis geometric factor and the specified phase exponent. -/
noncomputable section
namespace LegendreP2.Proofs.H27b.Tail
open LegendreP2.Proofs.G27 LegendreP2.Skeleton Finset

theorem spatial_sum (n : ℕ) (hn : 0 < n) (tag t₀ t₁ σ d p phase : ℝ)
    (htag : 0 ≤ tag) (h₀₁ : t₀ ≤ t₁) (hd : 0 < d) (hp : 0 < p)
    (E : Finset ℕ) (hE : ∀ j ∈ E,
      Real.exp (t₀*logX n) ≤ denTop (Real.exp (t₁*logX n)) j) (hL : 0 ≤ logX n) :
    (∑ j ∈ E, shellGeometric (tag*Real.exp (σ*logX n)) d *
      (denTop (Real.exp (t₁*logX n)) j)^p * Real.exp (phase*logX n)) ≤
      n*space tag t₀ t₁ σ d p phase (logX n) := by
  let L := logX n
  let Q := Real.exp (t₁*L)
  let W := Real.exp (t₀*L)
  let cap := tag*Real.exp (σ*L)
  let A := shellGeometric cap d
  have hg : 0 < 1-(2:ℝ)^(-d) := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hA : 0 ≤ A := div_nonneg (Real.rpow_nonneg (by dsimp [cap]; positivity) _) hg.le
  have bound := finite_shell_powers (Real.exp_pos _).le
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h₀₁ hL)) hp E hE
  change (∑ j ∈ E, A*(denTop Q j)^p*Real.exp (phase*L)) ≤ _
  rw [← sum_mul, ← mul_sum]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound hA)
    (Real.exp_pos _).le).trans_eq
  dsimp only [A,cap,shellGeometric,space]
  rw [Real.mul_rpow htag (Real.exp_pos _).le, ← Real.exp_mul, ← Real.exp_mul,
    ← Real.exp_mul, ← slabHalf hn]
  have eq₀ : Real.exp ((t₀*L)*p) =
      Real.exp ((t₁*L)*p)*Real.exp (-(p*(t₁-t₀))*L) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [eq₀]
  have eq₁ : Real.exp ((σ*L)*d)*Real.exp ((t₁*L)*p)*Real.exp (phase*L) =
      Real.exp (logX n/2)*Real.exp (-(1/2-p*t₁-d*σ-phase)*logX n) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; dsimp [L]; ring
  dsimp [L] at eq₀ eq₁ ⊢
  linear_combination (tag^d / (1-(2:ℝ)^(-d)) / (1-(2:ℝ)^(-p)) *
    (1-(2:ℝ)^(-p)*Real.exp (-(p*(t₁-t₀))*logX n))) * eq₁

end LegendreP2.Proofs.H27b.Tail
