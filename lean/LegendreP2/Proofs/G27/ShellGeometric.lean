import LegendreP2.Proofs.G27.RosserHardShells

/-! S7 FOURIER_PROOF §4. Sum the separate spatial powers of the
DC, diagonal, Poisson, zero-mode and stationary terms over the dyadic
denominator axis. Both root and marked prime cells use this geometry. -/

noncomputable section
namespace LegendreP2.Proofs.G27
open Finset

def shellGeometric (cap p : ℝ) := cap^p / (1-(2:ℝ)^(-p))

theorem denTop_sum (cap p : ℝ) (hc : 0 ≤ cap) (hp : 0 < p) :
    (∑ j ∈ largeShells cap, (denTop cap j)^p) ≤ shellGeometric cap p := by
  let z := (2:ℝ)^(-p)
  have z0 : 0 ≤ z := Real.rpow_nonneg (by norm_num) _
  have z1 : z < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h (j : ℕ) : (denTop cap j)^p = cap^p*z^j := by
    unfold denTop z
    rw [Real.div_rpow hc (by positivity), ← Real.rpow_pow_comm (by norm_num : (0:ℝ)≤2) p j,
      Real.rpow_neg (by norm_num), inv_pow, div_eq_mul_inv]
  simp_rw [h, ← mul_sum]
  change cap^p * _ ≤ cap^p / (1-z)
  rw [div_eq_mul_inv, ← tsum_geometric_of_lt_one z0 z1]
  exact mul_le_mul_of_nonneg_left
    ((summable_geometric_of_lt_one z0 z1).sum_le_tsum _ (fun _ _ => pow_nonneg z0 _))
    (Real.rpow_nonneg hc p)

structure ShellTerms where
  dc : ℝ
  diagonal : ℝ
  poisson : ℝ
  zero : ℝ
  stationary : ℝ

def ShellTerms.atTop (c : ShellTerms) (U : ℝ) :=
  c.dc*U + c.diagonal*U + c.poisson*U^(1/2:ℝ) + c.zero*U^(3/2:ℝ) +
    c.stationary*U^(1/4:ℝ)

def ShellTerms.bound (c : ShellTerms) (cap : ℝ) :=
  c.dc*shellGeometric cap 1 + c.diagonal*shellGeometric cap 1 +
  c.poisson*shellGeometric cap (1/2) + c.zero*shellGeometric cap (3/2) +
  c.stationary*shellGeometric cap (1/4)

theorem shellTerms_sum (c : ShellTerms) (cap : ℝ) (hc : 0 ≤ cap) (h₁ : 0 ≤ c.dc)
    (h₂ : 0 ≤ c.diagonal) (h₃ : 0 ≤ c.poisson) (h₄ : 0 ≤ c.zero)
    (h₅ : 0 ≤ c.stationary) :
    (∑ j ∈ largeShells cap, c.atTop (denTop cap j)) ≤ c.bound cap := by
  have h1 := denTop_sum cap 1 hc (by norm_num)
  simp only [Real.rpow_one] at h1
  have h2 := denTop_sum cap (1/2) hc (by norm_num)
  have h3 := denTop_sum cap (3/2) hc (by norm_num)
  have h4 := denTop_sum cap (1/4) hc (by norm_num)
  simp only [ShellTerms.atTop,ShellTerms.bound,sum_add_distrib,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left h1 h₁,mul_le_mul_of_nonneg_left h1 h₂,
    mul_le_mul_of_nonneg_left h2 h₃,mul_le_mul_of_nonneg_left h3 h₄,
    mul_le_mul_of_nonneg_left h4 h₅]

end LegendreP2.Proofs.G27
