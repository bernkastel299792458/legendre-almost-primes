import LegendreP2.Skeleton.Low

/-! S9 §2, S8 SMOOTH_PROOF, odd quotient lattice. A summand with divisor
product v = p*d is one residue v modulo 2*v. This applies also at p = 1.
Transfer a signed finite lower polynomial to the actual trapezoidal window,
paying the absolute error once per modulus. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton
noncomputable section

structure OddPolynomial where
  support : Finset ℕ
  coeff : ℕ → ℝ
  pos : ∀ v ∈ support, 0 < v

def oddClass (v m : ℕ) : ℝ := if m % (2*v) = v then 1 else 0

theorem oddClass_eq_one_iff (m v : ℕ) (hv : 0 < v) :
    oddClass v m = 1 ↔ ∃ k : ℕ, m = (2*k+1)*v := by
  simp only [oddClass, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
  constructor
  · intro h
    refine ⟨m / (2*v), ?_⟩
    have hdiv := Nat.mod_add_div m (2*v)
    rw [h] at hdiv
    calc
      m = v + 2*v*(m/(2*v)) := hdiv.symm
      _ = (2*(m/(2*v))+1)*v := by ring
  · rintro ⟨k, rfl⟩
    rw [show (2*k+1)*v = v + (2*v)*k by ring, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)

def OddPolynomial.value (P : OddPolynomial) (m : ℕ) : ℝ :=
  ∑ v ∈ P.support, P.coeff v * oddClass v m

def OddPolynomial.main (P : OddPolynomial) (n : ℕ) (δ : ℝ) : ℝ :=
  ∑ v ∈ P.support, P.coeff v * ((1-δ)*(2*n)/((2*v : ℕ) : ℝ))

def OddPolynomial.fee (P : OddPolynomial) (n : ℕ) (δ : ℝ) : ℝ :=
  ∑ v ∈ P.support, |P.coeff v| * min 1 (((2*v : ℕ) : ℝ)/(4*δ*(2*n)))

theorem windowWeight_nonnegative (n m : ℕ) (δ : ℝ) : 0 ≤ windowWeight n δ m := by
  unfold windowWeight
  split
  · split
    · norm_num
    · exact le_max_left _ _
  · rfl

/-- F2a supplies the mass of the actual residue class. F2b controls the very
same signed error; its phase is -v/(2*v), including when the cell meets a knot. -/
theorem oddPolynomial_lower (residue : type_of% residue_mass) (smooth : type_of% lattice_smooth)
    (P : OddPolynomial) (n : ℕ) (δ : ℝ) (hn : 0 < n) (hδ : 0 < δ ∧ δ ≤ 1/2) :
    P.main n δ - P.fee n δ ≤ weightedTotal n δ P.value := by
  classical
  have expand : weightedTotal n δ P.value =
      ∑ v ∈ P.support, P.coeff v * weightedTotal n δ (oddClass v) := by
    unfold weightedTotal OddPolynomial.value
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro m _
    ring
  rw [expand, OddPolynomial.main, OddPolynomial.fee, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro v hv
  have hvpos := P.pos v hv
  have step : 0 < 2*v := by omega
  have hm := residue n (2*v) v δ hn step (by omega) ⟨hδ.1.le,hδ.2⟩
  change weightedTotal n δ (oddClass v) = _ at hm
  have he := smooth ((n:ℝ)^2) (2*n) ((2*v : ℕ) : ℝ) (-(v:ℝ)/((2*v : ℕ) : ℝ))
    δ (by positivity) (by exact_mod_cast step) hδ
  rw [hm, mul_add]
  have neg := neg_abs_le (P.coeff v *
    latticeError ((n:ℝ)^2) (2*n) ((2*v : ℕ) : ℝ) (-(v:ℝ)/((2*v : ℕ) : ℝ)) δ)
  rw [abs_mul] at neg
  linarith only [neg, mul_le_mul_of_nonneg_left he (abs_nonneg (P.coeff v))]

end
end LegendreP2.Proofs.G25
