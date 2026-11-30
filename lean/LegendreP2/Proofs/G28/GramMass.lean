import LegendreP2.Proofs.G28.SpectrumMass

/-! R3 selberg_proof §2, S7 FOURIER_PROOF. The constant frequency of the
g-e layout uses the absolute primary coefficients on the original square.
Its exact mass after Gram normalization is a one-dimensional divisor sum
also on supports with a restricted prime cutoff. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section

private theorem quotientSign {u d : ℕ} (hs : Squarefree u) (hd : d ∣ u) :
    (μ (u/d):ℝ)*(μ u:ℝ) = (μ d:ℝ) := by
  have mul := Nat.mul_div_cancel' hd
  have cop := Nat.coprime_of_squarefree_mul (mul.symm ▸ hs)
  have factor := (congrArg (fun n : ℕ => μ n) mul.symm).trans
    (isMultiplicative_moebius.map_mul_of_coprime cop)
  have square : (μ (u/d):ℝ)^2 = 1 := by
    exact_mod_cast moebius_sq_eq_one_of_squarefree (hs.squarefree_of_dvd (Nat.div_dvd_of_dvd hd))
  rw [factor,Int.cast_mul]
  linear_combination (μ d:ℝ)*square

theorem coeffMass_sigma (S : Finset ℕ) (hS : divClosed S) :
    gram S * (∑ d ∈ S, |selbergCoeff S d|) =
      ∑ u ∈ S, (∑ d ∈ u.divisors, (d:ℝ)) / u.totient := by
  have gp : 0 < gram S := by
    apply sum_pos' (fun _ _ => by positivity)
    exact ⟨1,hS.1,by simp⟩
  have each (d : ℕ) (hd : d ∈ S) : gram S * |selbergCoeff S d| =
      ∑ u ∈ S, if d ∣ u then (d:ℝ)/u.totient else 0 := by
    let T := S.filter (d ∣ ·)
    have value : gram S * selbergCoeff S d =
        (μ d:ℝ)*((d:ℝ)* ∑ u ∈ T, (u.totient:ℝ)⁻¹) := by
      simp only [selbergCoeff,mul_left_comm (gram S) (d:ℝ),mul_sum]
      apply sum_congr rfl
      intro u hu
      obtain ⟨hu',dvd⟩ := mem_filter.mp hu
      rw [quotientSign (hS.2.1 u hu').2 dvd]
      field_simp [gp.ne'] <;> ring
    have sign : |(μ d:ℝ)|=1 := by
      rw [← Int.cast_abs,abs_moebius_eq_one_of_squarefree (hS.2.1 d hd).2,Int.cast_one]
    rw [← abs_of_pos gp, ← abs_mul, value, abs_mul, sign,one_mul,
      abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)*∑ u ∈ T, (u.totient:ℝ)⁻¹)]
    rw [← sum_filter]
    simp only [T,mul_sum,div_eq_mul_inv]
  rw [mul_sum,sum_congr rfl each,sum_comm]
  apply sum_congr rfl
  intro u hu
  have filterEq : S.filter (· ∣ u) = u.divisors := by
    ext d
    simp only [mem_filter,Nat.mem_divisors]
    exact ⟨fun a => ⟨a.2,(hS.2.1 u hu).1.ne'⟩, fun a => ⟨hS.2.2 u hu d a.1,a.1⟩⟩
  rw [← sum_filter,filterEq,sum_div]

theorem tripleSignal_dc_gram (Q S : Finset ℕ) (w : ℕ → ℝ) (K : ℕ)
    (hS : divClosed S) :
    (gram S)^2 * (tripleSignal Q S w).dc K =
      (∑ q ∈ Q, |w q|)*(∑ u ∈ S, (∑ d ∈ u.divisors, (d:ℝ))/u.totient)^2/(K+1:ℝ) := by
  rw [tripleSignal_dc,← coeffMass_sigma S hS]
  ring

#print axioms coeffMass_sigma
#print axioms tripleSignal_dc_gram
end
end LegendreP2.Proofs.G28
