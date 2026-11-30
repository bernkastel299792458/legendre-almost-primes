import LegendreP2.Proofs.G15.Common
import LegendreP2.Selberg.Quadratic

/-! S7 JOINT_PROOF (1) and S8 SMOOTH_PROOF, first lcm moment.
Expand the Gram-normalized coefficients on both divisor axes, group by the
two squarefree multiples, and take the triangle inequality after grouping. -/

noncomputable section
namespace LegendreP2.Proofs.G15
open Finset ArithmeticFunction LegendreP2.Skeleton
open scoped ArithmeticFunction.Moebius

private theorem moebius_quotient_mul {d u : ℕ} (hu : Squarefree u) (hd : d ∣ u) :
    (μ (u / d) : ℝ) * (μ u : ℝ) = μ d := by
  have h := Nat.mul_div_cancel' hd
  have hc : d.Coprime (u / d) := Nat.coprime_of_squarefree_mul (by rwa [h])
  have hprod : μ u = μ d * μ (u / d) := (congrArg (fun n : ℕ => μ n) h.symm).trans (isMultiplicative_moebius.map_mul_of_coprime hc)
  have hsq : (μ (u / d) : ℝ)^2 = 1 := by
    exact_mod_cast moebius_sq_eq_one_of_squarefree
      (hu.squarefree_of_dvd (Nat.div_dvd_of_dvd hd))
  rw [hprod, Int.cast_mul]
  linear_combination (μ d : ℝ) * hsq

private def entry (d u : ℕ) : ℝ :=
  if d ∣ u then signedDivisor d / (u.totient : ℝ) else 0

private theorem gram_mul_coeff (S : Finset ℕ) (hS : divClosed S) (d : ℕ) :
    gram S * selbergCoeff S d = ∑ u ∈ S, entry d u := by
  have hg : 0 < gram S := by
    apply sum_pos' (fun k _ => by positivity)
    exact ⟨1, hS.1, by simp⟩
  unfold entry selbergCoeff
  rw [← sum_filter, mul_left_comm, mul_sum, mul_sum]
  apply sum_congr rfl
  intro u hu
  rcases mem_filter.mp hu with ⟨hu, hd⟩
  rw [moebius_quotient_mul (hS.2.1 u hu).2 hd]
  simp only [signedDivisor, div_eq_mul_inv, mul_inv]
  field_simp [hg.ne']

private theorem sum_comm_three (T U V : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ t ∈ T, ∑ u ∈ U, ∑ v ∈ V, f t u v) =
      ∑ u ∈ U, ∑ v ∈ V, ∑ t ∈ T, f t u v := by
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_comm

private theorem divisor_entries (S : Finset ℕ) (hS : divClosed S) {u v : ℕ}
    (hu : u ∈ S) (hv : v ∈ S) (m : ℕ) :
    (∑ d ∈ S, ∑ e ∈ S, if Nat.lcm d e = m then entry d u * entry e v else 0) =
      localFiber u v m / ((u.totient : ℝ) * v.totient) := by
  have hfilt (k : ℕ) (hk : k ∈ S) := LegendreP2.Selberg.filter_dvd_eq_divisors
    S hS.2.2 hk (hS.2.1 k hk).1.ne'
  simp only [localFiber, ← hfilt _ hu, ← hfilt _ hv, sum_filter, sum_div]
  apply sum_congr rfl
  intro d hd
  by_cases hdu : d ∣ u
  · simp only [hdu, ite_true, sum_div]
    apply sum_congr rfl
    intro e he
    by_cases hev : e ∣ v <;> by_cases hm : Nat.lcm d e = m <;>
      simp [entry, hdu, hev, hm, div_mul_div_comm]
  · simp [entry, hdu]

private theorem scaled_lcm_coeff (S : Finset ℕ) (hS : divClosed S) (m : ℕ) :
    (gram S)^2 * lcmCoeff S (selbergCoeff S) m =
      ∑ u ∈ S, ∑ v ∈ S, localFiber u v m / ((u.totient : ℝ) * v.totient) := by
  classical
  let term (d e u v : ℕ) := if Nat.lcm d e = m then entry d u * entry e v else 0
  calc
    _ = ∑ d ∈ S, ∑ e ∈ S, ∑ u ∈ S, ∑ v ∈ S, term d e u v := by
      simp only [lcmCoeff, sum_filter, mul_sum]
      apply sum_congr rfl
      intro d hd
      apply sum_congr rfl
      intro e he
      by_cases hl : Nat.lcm d e = m
      · simp only [term, hl, ite_true]
        rw [show (gram S)^2 * (selbergCoeff S d * selbergCoeff S e) =
              (gram S * selbergCoeff S d) * (gram S * selbergCoeff S e) by ring,
          gram_mul_coeff S hS, gram_mul_coeff S hS, sum_mul]
        simp only [mul_sum]
      · simp [term, hl]
    _ = ∑ d ∈ S, ∑ u ∈ S, ∑ v ∈ S, ∑ e ∈ S, term d e u v :=
      sum_congr rfl fun d _ => sum_comm_three S S S _
    _ = ∑ u ∈ S, ∑ v ∈ S, ∑ d ∈ S, ∑ e ∈ S, term d e u v :=
      sum_comm_three S S S _
    _ = _ := sum_congr rfl fun u hu => sum_congr rfl fun v hv =>
      divisor_entries S hS hu hv m

/-- The lcm-fiber triangle bound, before evaluating the prime-local factors. -/
theorem moment_expansion_le (S : Finset ℕ) (hS : divClosed S) (j : ℕ) :
    (gram S)^2 * (∑ m ∈ lcmSupport S, (m : ℝ)^j * |lcmCoeff S (selbergCoeff S) m|) ≤
      ∑ u ∈ S, ∑ v ∈ S, (∑ m ∈ lcmSupport S, (m : ℝ)^j * |localFiber u v m|) /
        ((u.totient : ℝ) * v.totient) := by
  classical
  rw [mul_sum]
  calc
    _ ≤ ∑ m ∈ lcmSupport S, ∑ u ∈ S, ∑ v ∈ S,
          ((m : ℝ)^j * |localFiber u v m| / ((u.totient : ℝ) * v.totient)) := by
      apply sum_le_sum
      intro m hm
      rw [mul_left_comm, ← abs_of_nonneg (sq_nonneg (gram S)), ← abs_mul,
        scaled_lcm_coeff S hS]
      apply le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity))
      rw [mul_sum]
      apply sum_le_sum
      intro u hu
      apply le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity))
      rw [mul_sum]
      apply le_of_eq
      apply sum_congr rfl
      intro v hv
      rw [abs_div, abs_of_nonneg (show 0 ≤ (u.totient : ℝ) * v.totient by positivity),
        mul_div_assoc]
    _ = _ := by
      rw [sum_comm_three]
      simp only [sum_div]

end LegendreP2.Proofs.G15
