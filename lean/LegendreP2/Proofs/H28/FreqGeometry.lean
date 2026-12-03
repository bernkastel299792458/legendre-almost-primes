import LegendreP2.Proofs.G28.OddDyadic
import Mathlib.Analysis.SpecificLimits.Basic

/-! S7 F-ROS. Sum powers of the two dyadic sides. Only the prime axis
uses a depth bound. The odd-modulus axis is bounded by the full positive
geometric series, so the estimate is independent of the modulus cutoff. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Proofs.G28 Finset
noncomputable section

def dyadicRatio (p : ℝ) := (2:ℝ)^(-p)

def primeGeom (p : ℝ) (depth : ℕ) :=
  (1 - dyadicRatio p ^ depth) / (1 - dyadicRatio p)

def modulusGeom (p : ℝ) := (1 - dyadicRatio p)⁻¹

theorem dyadic_monomial (U : ℝ) (j : ℕ) (p : ℝ) (hu : 0 ≤ U) :
    oddBoxTop U j ^ p = U^p * dyadicRatio p ^ j := by
  rw [oddBoxTop, Real.div_rpow hu (by positivity), dyadicRatio,
    Real.rpow_neg (by norm_num), inv_pow,div_eq_mul_inv,
    ← Real.rpow_natCast_mul (by norm_num), mul_comm (j:ℝ) p,
    Real.rpow_mul_natCast (by norm_num)]

theorem dyadic_depth (Q : Finset ℕ) (T lo : ℝ) (depth : ℕ)
    (width : T < lo*2^depth) (mem : ∀ q ∈ Q, 0 < q ∧ lo ≤ q ∧ (q:ℝ) ≤ T) :
    Q.image (oddBin T) ⊆ range depth := by
  intro j hj
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
  obtain ⟨pos,left,right⟩ := mem q hq
  have top := (oddBin_mem T q pos right).2
  rw [oddBoxTop,le_div_iff₀ (by positivity)] at top
  apply mem_range.mpr
  by_contra! ge
  have power : (2:ℝ)^depth ≤ 2^oddBin T q := pow_le_pow_right₀ (by norm_num) ge
  exact width.not_ge ((mul_le_mul_of_nonneg_right left (by positivity)).trans
    ((mul_le_mul_of_nonneg_left power (Nat.cast_nonneg q)).trans top))

theorem dyadic_grid_sum (Q D : Finset ℕ) (T B p q : ℝ) (depth : ℕ)
    (hq : Q ⊆ range depth) (ht : 0 ≤ T) (hb : 0 ≤ B) (pp : 0 < p) (qp : 0 < q) :
    (∑ ij ∈ Q ×ˢ D, oddBoxTop T ij.1 ^ p * oddBoxTop B ij.2 ^ q) ≤
      T^p * B^q * primeGeom p depth * modulusGeom q := by
  have ok (a : ℝ) (ha : 0 < a) : 0 ≤ dyadicRatio a ∧ dyadicRatio a < 1 :=
    ⟨Real.rpow_nonneg (by norm_num) _, Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)⟩
  have qp0 := (ok q qp).1
  have sumP : (∑ j ∈ Q, dyadicRatio p ^ j) ≤ primeGeom p depth := by
    apply (sum_le_sum_of_subset_of_nonneg hq
      (fun i _ _ => pow_nonneg (ok p pp).1 i)).trans_eq
    exact (eq_div_iff (sub_pos.mpr (ok p pp).2).ne').mpr (geom_sum_mul_neg _ _)
  have sumD : (∑ j ∈ D, dyadicRatio q ^ j) ≤ modulusGeom q := by
    apply ((summable_geometric_of_lt_one qp0 (ok q qp).2).sum_le_tsum D
      (fun i _ => pow_nonneg qp0 i)).trans_eq
    exact tsum_geometric_of_lt_one qp0 (ok q qp).2
  have eq : (∑ ij ∈ Q ×ˢ D, oddBoxTop T ij.1 ^ p * oddBoxTop B ij.2 ^ q) =
      (T^p * B^q) * ((∑ j ∈ Q, dyadicRatio p ^ j) * (∑ k ∈ D, dyadicRatio q ^ k)) := by
    rw [sum_mul_sum]
    simp only [sum_product, dyadic_monomial T _ _ ht, dyadic_monomial B _ _ hb, mul_sum]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    ring
  rw [eq, mul_assoc (T^p*B^q)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul sumP sumD
    (sum_nonneg fun k _ => pow_nonneg qp0 k) ((sum_nonneg (fun k _ => pow_nonneg (ok p pp).1 k)).trans sumP))
    (mul_nonneg (Real.rpow_nonneg ht p) (Real.rpow_nonneg hb q))

#print axioms dyadic_grid_sum
#print axioms dyadic_depth
end
end LegendreP2.Proofs.H28
