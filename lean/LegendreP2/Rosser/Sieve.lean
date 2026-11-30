module

public import LegendreP2.Rosser.Boundary
public import LegendreP2.Rosser.Divisors
public import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Pointwise Rosser bounds and the arithmetic first-failure formula

Manuscript §4.1, Lemma 4.1; R1, hybrid audit §1; V2, §§1–2.
For each fixed integer the prime divisibility indicators specialize the same
polynomial identity as the multiplicative density. The strict Euler cut in
the arithmetic formula is at the least *actual* prime factor.
-/

@[expose] public section

namespace LegendreP2.Rosser

open Finset Classical

private def hit (a p : ℕ) : ℝ := if p ∣ a then 1 else 0

private theorem euler_hit (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (a : ℕ) :
    (∏ p ∈ P, (1 - hit a p)) = (if Nat.gcd a (∏ p ∈ P, p) = 1 then 1 else 0) := by
  have hc : (Nat.gcd a (∏ p ∈ P, p) = 1) ↔ ∀ p ∈ P, ¬ p ∣ a := by
    rw [← Nat.coprime_iff_gcd_eq_one, Nat.coprime_comm, Nat.coprime_prod_left_iff]
    exact forall₂_congr fun p hp ↦ (hP p hp).coprime_iff_not_dvd
  calc
    _ = ∏ p ∈ P, (if ¬ p ∣ a then (1 : ℝ) else 0) := by
      apply prod_congr rfl
      intro p _
      by_cases h : p ∣ a <;> simp [hit, h]
    _ = _ := by
      rw [prod_boole]
      by_cases h : ∀ p ∈ P, ¬ p ∣ a
      · rw [ite_eq_left h, ite_eq_left (hc.mpr h)]
      · rw [ite_eq_right h, ite_eq_right (hc.not.mpr h)]

private theorem divisor_sum_hit (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (a : ℕ)
    (upper : Bool) (t : ℕ → ℝ) (L : ℝ) :
    (∑ d ∈ (∏ p ∈ P, p).divisors.filter (· ∣ a), rosserWeight P upper t L d) =
      ∑ s ∈ P.powerset, weight upper t L s * ∏ p ∈ s, hit a p := by
  rw [sum_filter, sum_divisors_eq_powerset P hP]
  apply sum_congr rfl
  intro s hs
  have hsub := mem_powerset.mp hs
  rw [rosserWeight_prod P hP upper t L hsub]
  simp only [hit, prod_boole]
  have hdiv := prod_dvd_iff s (fun p hp ↦ hP p (hsub hp)) a
  by_cases h : ∀ p ∈ s, p ∣ a
  · rw [ite_eq_left (hdiv.mpr h), ite_eq_left h, mul_one]
  · rw [ite_eq_right (hdiv.not.mpr h), ite_eq_right h, mul_zero]

/-- For every integer input, in particular every positive input, the two
truncated divisor sums bound the indicator of coprimality to the sieve product. -/
theorem pointwise_sieve (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (t : ℕ → ℝ) (D : ℝ) (a : ℕ) :
    (∑ d ∈ (∏ p ∈ P, p).divisors.filter (· ∣ a), rosserWeight P false t (Real.log D) d) ≤
      (if Nat.gcd a (∏ p ∈ P, p) = 1 then (1 : ℝ) else 0) ∧
    (if Nat.gcd a (∏ p ∈ P, p) = 1 then (1 : ℝ) else 0) ≤
      ∑ d ∈ (∏ p ∈ P, p).divisors.filter (· ∣ a), rosserWeight P true t (Real.log D) d := by
  have hpos (upper : Bool) :
      0 ≤ ∑ b ∈ P.powerset.filter (boundary upper t (Real.log D)), boundaryMass P b (hit a) := by
    apply sum_nonneg
    intro b hb
    apply boundaryMass_nonneg (mem_powerset.mp (mem_filter.mp hb).1)
    · intro p _
      by_cases hp : p ∣ a <;> simp [hit, hp]
    · intro p _
      by_cases hp : p ∣ a <;> simp [hit, hp]
  rw [divisor_sum_hit P hP a false, divisor_sum_hit P hP a true,
    first_failure false, first_failure true, euler_hit P hP a]
  simpa using And.intro (hpos false) (hpos true)

private theorem tail_eq_minFac {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (hne : s.Nonempty) (P : Finset ℕ) :
    P.filter (fun p => ∀ q ∈ s, p < q) = P.filter (· < (∏ q ∈ s, q).minFac) := by
  let d := ∏ q ∈ s, q
  have hf : d.primeFactors = s := Nat.primeFactors_prod hs
  have hd : d ≠ 1 := by
    intro h
    exact hne.ne_empty (by simpa [h] using hf.symm)
  have hd0 : d ≠ 0 := (squarefree_prime_prod s hs).ne_zero
  have hm : d.minFac ∈ s := by
    rw [← hf]
    exact (Nat.minFac_prime hd).mem_primeFactors d.minFac_dvd hd0
  ext p
  simp only [mem_filter]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ h _ hm, fun h q hq ↦ ?_⟩
  exact lt_of_lt_of_le h (Nat.minFac_le_of_dvd (hs q hq).two_le (dvd_prod_of_mem (fun r : ℕ ↦ r) hq))

/-- For a multiplicative arithmetic density, the sum over divisors has one
signed correction per first failure. The residual Euler product stops strictly
before its least prime factor. -/
theorem first_failure_divisors (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (upper : Bool) (t : ℕ → ℝ) (D : ℝ) (g : ArithmeticFunction ℝ) (hg : g.IsMultiplicative) :
    (∑ d ∈ (∏ p ∈ P, p).divisors, rosserWeight P upper t (Real.log D) d * g d) =
      (∏ p ∈ P, (1 - g p)) + (if upper then 1 else -1) *
        ∑ b ∈ (∏ p ∈ P, p).divisors.filter (fun b => boundary upper t (Real.log D) b.primeFactors),
          g b * ∏ p ∈ P.filter (· < b.minFac), (1 - g p) := by
  calc
    _ = ∑ s ∈ P.powerset, weight upper t (Real.log D) s * ∏ p ∈ s, g p := by
      rw [sum_divisors_eq_powerset P hP]
      apply sum_congr rfl
      intro s hs
      have hsub := mem_powerset.mp hs
      rw [rosserWeight_prod P hP upper t _ hsub, hg.map_prod_of_prime s (fun p hp ↦ hP p (hsub hp))]
    _ = _ := by
      rw [first_failure]
      congr 2
      rw [sum_filter, sum_filter, sum_divisors_eq_powerset P hP]
      apply sum_congr rfl
      intro s hs
      have hprime : ∀ p ∈ s, Nat.Prime p := fun p hp ↦ hP p (mem_powerset.mp hs hp)
      rw [Nat.primeFactors_prod hprime]
      by_cases hb : boundary upper t (Real.log D) s
      · have hne : s.Nonempty := ⟨hb.choose, hb.choose_spec.1⟩
        simp only [ite_eq_left hb, boundaryMass,
          hg.map_prod_of_prime s hprime, tail_eq_minFac hprime hne P]
      · simp only [ite_eq_right hb]

end LegendreP2.Rosser
