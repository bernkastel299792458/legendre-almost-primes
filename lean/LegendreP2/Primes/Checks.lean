import LegendreP2.Primes.Endpoints

/-! F8 / P3. The literal journal input and strict/inclusive endpoint checks. -/
namespace LegendreP2.Primes

theorem dusart56_statement : Dusart56 ↔ ∀ x : ℝ, 2278383 ≤ x →
    |primeH x - Real.log (Real.log x) - mertensConstant| ≤ (1/5 : ℝ)/(Real.log x)^3 := Iff.rfl

theorem threshold_prime_jump :
    primeH 2278421 - primeH 2278420 = (2278421 : ℝ)⁻¹ :=
  prime_jump (n := 2278420) (by norm_num)

theorem cell_mass {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∑ p ∈ primesLT b \ primesLT a, (p : ℝ)⁻¹ = Hleft b - Hleft a := by
  classical
  apply Finset.sum_sdiff_eq_sub
  intro p hp
  obtain ⟨h₁,h₂⟩ := (mem_primesLT_real ha).mp hp
  exact (mem_primesLT_real (ha.trans hab)).mpr ⟨h₁.trans_le hab,h₂⟩

end LegendreP2.Primes
