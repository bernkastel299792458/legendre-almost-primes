import LegendreP2.Proofs.G27.ShellGeometric
import LegendreP2.Proofs.G27.SlabCharge

/-! S7 FOURIER_PROOF §4. Uniformly bound each spatial monomial on
the full logarithmic row, summing the selected half-open prime boxes. -/

noncomputable section
namespace LegendreP2.Proofs.G27
open LegendreP2.Skeleton Finset

def slabSpace (n : ℕ) (σ t d p s : ℝ) (j : ℕ) : ℝ :=
  shellGeometric ((10331/100000)*Real.exp (σ*logX n)) d *
    (denTop (Real.exp (t*logX n)) j)^p * Real.exp (s*logX n)

theorem slabSpace_sum (n : ℕ) (hn : 0 < n) (hc : tightRow.Contains (logX n))
    (σ t d p s : ℝ) (hd : 0 < d) (E : Finset ℕ) (boxes : ℕ) (hE : E ⊆ range boxes) :
    (∑ j ∈ E, slabSpace n σ t d p s j) ≤ (n:ℝ)*slabGeo t σ d p s boxes := by
  let z := (2:ℝ)^(-p)
  let D := 1-(2:ℝ)^(-d)
  have hD : 0 < D := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hz : 0 ≤ z := Real.rpow_nonneg (by norm_num) _
  have single (j : ℕ) :
      slabSpace n σ t d p s j ≤ z^j * ((n:ℝ)*((10331/100000:ℝ)^d*slabExp (d*σ+p*t+s-1/2)))/D := by
    have power : (denTop (Real.exp (t*logX n)) j)^p = (Real.exp (t*logX n))^p*z^j := by
      unfold denTop z
      rw [Real.div_rpow (Real.exp_pos _).le (by positivity),
        ← Real.rpow_pow_comm (by norm_num : (0:ℝ) ≤ 2) p j,
        Real.rpow_neg (by norm_num), inv_pow, div_eq_mul_inv]
    rw [slabSpace,power,shellGeometric]
    apply (le_of_eq ?_).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (slabSpace_bound hn hc (10331/100000) σ t d p s (by norm_num))
        (pow_nonneg hz j)) hD.le)
    dsimp only [D]
    ring
  let A := (n:ℝ)*((10331/100000:ℝ)^d*slabExp (d*σ+p*t+s-1/2))
  have hA : 0 ≤ A := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
    (Real.rpow_nonneg (by norm_num) _) (Real.exp_pos _).le)
  calc
    _ ≤ ∑ j ∈ E, z^j*A/D := sum_le_sum fun j _ => single j
    _ ≤ ∑ j ∈ range boxes, z^j*A/D := sum_le_sum_of_subset_of_nonneg hE
      (fun j _ _ => div_nonneg (mul_nonneg (pow_nonneg hz j) hA) hD.le)
    _ = _ := by rw [← sum_div, ← sum_mul]; unfold slabGeo; dsimp only [A,D,z]; ring

theorem slabZeroPhase (n : ℕ) (hn : 0 < n) {a b H : ℝ}
    (ha : 0 ≤ a*b*H) :
    Real.sqrt (a*b*H/(2*Real.pi)) / Real.sqrt ((n:ℝ)^2/2) =
      Real.sqrt (a*b*H/Real.pi) * Real.exp ((-1/2)*logX n) := by
  rw [show (-1/2:ℝ)*logX n = -(logX n/2) by ring, Real.exp_neg, slabHalf hn,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  have h := Real.sqrt_mul (div_nonneg ha (by positivity) : 0 ≤ a*b*H/(2*Real.pi)) (2:ℝ)
  rw [show a*b*H/(2*Real.pi)*2 = a*b*H/Real.pi by ring] at h
  rw [h]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem slabHighPhase (n K : ℕ) (hn : 0 < n) (hc : tightRow.Contains (logX n)) :
    ((K:ℝ)*((n:ℝ)^2/2+n))^(1/4:ℝ) ≤
      (K:ℝ)^(1/4:ℝ)*slabXmax^(1/4:ℝ)*Real.exp ((1/4)*logX n) := by
  have hx : 0 ≤ slabXmax := by unfold slabXmax; positivity
  have h := mul_le_mul_of_nonneg_left (slabUpperPhase hn hc) (Nat.cast_nonneg (α:=ℝ) K)
  apply (Real.rpow_le_rpow (by positivity) h (by norm_num : 0 ≤ (1/4:ℝ))).trans_eq
  rw [Real.mul_rpow (Nat.cast_nonneg _) (mul_nonneg (Real.exp_pos _).le hx),
    Real.mul_rpow (Real.exp_pos _).le hx, ← Real.exp_mul, mul_comm (logX n)]
  ring

end LegendreP2.Proofs.G27
