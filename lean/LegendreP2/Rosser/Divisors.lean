module

public import LegendreP2.Rosser.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# The arithmetic weights of the tagged Rosser sieve

Manuscript §4.1, Lemma 4.1. The subsets of the sieving primes index the
divisors of their product, and the Möbius function gives the sign of a node.
-/

@[expose] public section

namespace LegendreP2.Rosser

open Finset

theorem squarefree_prime_prod (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    Squarefree (∏ p ∈ s, p) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq ↦ ?_)
    fun p hp ↦ (hs p hp).squarefree
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hpq)

theorem prod_dvd_iff (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (a : ℕ) :
    (∏ p ∈ s, p) ∣ a ↔ ∀ p ∈ s, p ∣ a := by
  constructor
  · exact fun h p hp ↦ (Finset.dvd_prod_of_mem (fun q : ℕ ↦ q) hp).trans h
  intro h
  by_cases ha : a = 0
  · simp [ha]
  apply dvd_trans _ a.prod_primeFactors_dvd
  apply Finset.prod_dvd_prod_of_subset
  exact fun p hp ↦ (Nat.mem_primeFactors_of_ne_zero ha).mpr ⟨hs p hp, h p hp⟩

theorem sum_divisors_eq_powerset (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (f : ℕ → ℝ) :
    (∑ d ∈ (∏ p ∈ P, p).divisors, f d) = ∑ s ∈ P.powerset, f (∏ p ∈ s, p) := by
  have hsq := squarefree_prime_prod P hP
  rw [← Nat.divisors_filter_squarefree_of_squarefree hsq,
    Nat.sum_divisors_filter_squarefree hsq.ne_zero, Nat.factors_eq,
    List.toFinset_coe, Nat.toFinset_factors, Nat.primeFactors_prod hP]
  simp only [Finset.prod_val, id_eq]

theorem moebius_prime_prod (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    (ArithmeticFunction.moebius (∏ p ∈ s, p) : ℝ) = (-1 : ℝ) ^ s.card := by
  have hm : ArithmeticFunction.moebius (∏ p ∈ s, p) = (-1 : ℤ) ^ s.card := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_prod_of_prime s hs, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun p hp ↦ ArithmeticFunction.moebius_apply_prime (hs p hp)
  exact_mod_cast hm

/-- The arithmetic weight is zero outside the sieving primes. On squarefree
divisors of the sieve product it is the Möbius function on accepted nodes. -/
noncomputable def rosserWeight (P : Finset ℕ) (upper : Bool) (t : ℕ → ℝ) (L : ℝ)
    (d : ℕ) : ℝ :=
  open Classical in
  if d.primeFactors ⊆ P ∧ supported upper t L d.primeFactors then
    (ArithmeticFunction.moebius d : ℝ)
  else 0

theorem rosserWeight_prod (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (upper : Bool) (t : ℕ → ℝ) (L : ℝ) {s : Finset ℕ} (hs : s ⊆ P) :
    rosserWeight P upper t L (∏ p ∈ s, p) = weight upper t L s := by
  have hprime := fun (p : ℕ) (hp : p ∈ s) ↦ hP p (hs hp)
  unfold rosserWeight weight
  rw [Nat.primeFactors_prod hprime, moebius_prime_prod s hprime]
  by_cases h : supported upper t L s
  · rw [ite_eq_left ⟨hs, h⟩, ite_eq_left h]
  · rw [ite_eq_right (fun hBoth ↦ h hBoth.2), ite_eq_right h]

theorem rosserWeight_values (P : Finset ℕ) (upper : Bool) (t : ℕ → ℝ) (L : ℝ) (d : ℕ) :
    rosserWeight P upper t L d = 0 ∨ rosserWeight P upper t L d = 1 ∨
    rosserWeight P upper t L d = -1 := by
  classical
  unfold rosserWeight
  split_ifs with h
  · have hμ := abs_le.mp (ArithmeticFunction.abs_moebius_le_one (n := d))
    have hcases : ArithmeticFunction.moebius d = 0 ∨
        ArithmeticFunction.moebius d = 1 ∨ ArithmeticFunction.moebius d = -1 := by omega
    rcases hcases with hz | hp | hn
    · exact Or.inl (by simp [hz])
    · exact Or.inr (Or.inl (by simp [hp]))
    · exact Or.inr (Or.inr (by simp [hn]))
  · exact Or.inl rfl

end LegendreP2.Rosser
