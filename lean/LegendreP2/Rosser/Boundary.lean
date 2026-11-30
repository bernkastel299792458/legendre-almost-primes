module

public import LegendreP2.Rosser.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Tagged Rosser first-failure expansion

Manuscript §4.1, Lemma 4.1 and (4.2), and R1's hybrid audit §1.
After a boundary prefix the unconstrained tail ranges over all smaller
primes. Its alternating density sum is the Euler product below the prefix.
-/

@[expose] public section

namespace LegendreP2.Rosser

open Finset Classical

/-- The positive-form boundary summand. For nonempty `b` the second
product runs precisely over the sieve primes smaller than its minimum. -/
noncomputable def boundaryMass (S b : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
  (∏ q ∈ b, g q) * ∏ p ∈ S.filter (fun p => ∀ q ∈ b, p < q), (1 - g p)

theorem boundaryMass_eq_min (S b : Finset ℕ) (g : ℕ → ℝ) (hb : b.Nonempty) :
    boundaryMass S b g = (∏ q ∈ b, g q) *
      ∏ p ∈ S.filter (· < b.min' hb), (1 - g p) := by
  have he : S.filter (fun p => ∀ q ∈ b, p < q) = S.filter (· < b.min' hb) := by
    ext p
    simp only [mem_filter]
    exact and_congr_right fun _ => ⟨fun h => h _ (b.min'_mem hb),
      fun h q hq => h.trans_le (b.min'_le q hq)⟩
  unfold boundaryMass
  rw [he]

theorem boundaryMass_nonneg {S b : Finset ℕ} {g : ℕ → ℝ} (hb : b ⊆ S)
    (h0 : ∀ p ∈ S, 0 ≤ g p) (h1 : ∀ p ∈ S, g p ≤ 1) :
    0 ≤ boundaryMass S b g := by
  exact mul_nonneg (prod_nonneg fun p hp => h0 p (hb hp))
    (prod_nonneg fun p hp => sub_nonneg.mpr (h1 p (mem_filter.mp hp).1))

private theorem boundary_insert_min {u : Bool} {t : ℕ → ℝ} {L : ℝ}
    {q : ℕ} {b : Finset ℕ} (hq : ∀ p ∈ b, q < p) :
    boundary u t L (insert q b) ↔ supported u t L b ∧ ¬ supported u t L (insert q b) := by
  have hn : q ∉ b := fun h => lt_irrefl q (hq q h)
  have hm : ∀ p ∈ insert q b, q ≤ p := by
    intro p hp
    rcases mem_insert.mp hp with rfl | h
    · exact le_rfl
    · exact (hq _ h).le
  constructor
  · rintro ⟨r, hr, hmin, hs, hf⟩
    have he : r = q := le_antisymm (hmin q (mem_insert_self ..)) (hm r hr)
    subst r
    simpa [hn] using And.intro hs hf
  · rintro ⟨hs, hf⟩
    exact ⟨q, mem_insert_self .., hm, by simpa [hn] using hs, hf⟩

private theorem mass_old_prefix {S b : Finset ℕ} {q : ℕ} (g : ℕ → ℝ)
    (hq : ∀ p ∈ S, q < p) (hb : b ⊆ S) :
    boundaryMass (insert q S) b g = (1 - g q) * boundaryMass S b g := by
  have hn : q ∉ S := fun h => lt_irrefl q (hq q h)
  have hall : ∀ p ∈ b, q < p := fun p hp => hq p (hb hp)
  have hfilter : q ∉ S.filter (fun p => ∀ r ∈ b, p < r) :=
    fun h => hn (mem_filter.mp h).1
  unfold boundaryMass
  rw [filter_insert, ite_eq_left hall, prod_insert hfilter]
  ring

private theorem mass_new_prefix {S b : Finset ℕ} {q : ℕ} (g : ℕ → ℝ)
    (hq : ∀ p ∈ S, q < p) (hb : b ⊆ S) :
    boundaryMass (insert q S) (insert q b) g = g q * ∏ p ∈ b, g p := by
  have hn : q ∉ b := fun h => lt_irrefl q (hq q (hb h))
  have he : (insert q S).filter (fun p => ∀ r ∈ insert q b, p < r) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hin, ht⟩ := mem_filter.mp hp
    have hpq := ht q (mem_insert_self ..)
    rcases mem_insert.mp hin with rfl | h
    · exact lt_irrefl _ hpq
    · exact (hq _ h).asymm hpq
  unfold boundaryMass
  rw [he, prod_empty, mul_one, prod_insert hn]

/-- An accepted node contributes its weight. Each first failure contributes
its whole alternating tail in one term. -/
private noncomputable def contribution (u : Bool) (t : ℕ → ℝ) (L : ℝ)
    (S b : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
  weight u t L b * (∏ p ∈ b, g p) +
    if boundary u t L b then (-1 : ℝ) ^ b.card * boundaryMass S b g else 0

private theorem contribution_insert {u : Bool} {t : ℕ → ℝ} {L : ℝ}
    {S b : Finset ℕ} {q : ℕ} (g : ℕ → ℝ)
    (hq : ∀ p ∈ S, q < p) (hb : b ⊆ S) :
    contribution u t L (insert q S) b g + contribution u t L (insert q S) (insert q b) g =
    (1 - g q) * contribution u t L S b g := by
  have hm : ∀ p ∈ b, q < p := fun p hp => hq p (hb hp)
  have hn : q ∉ b := fun h => lt_irrefl q (hm q h)
  simp only [contribution, weight, mass_old_prefix g hq hb, mass_new_prefix g hq hb,
    prod_insert hn, card_insert_of_notMem hn, pow_succ, boundary_insert_min hm]
  by_cases hs : supported u t L b
  · have hnB : ¬ boundary u t L b := by
      rintro ⟨_, _, _, _, h⟩
      exact h hs
    by_cases hi : supported u t L (insert q b) <;> simp [hs, hi, hnB] <;> ring
  · have hi : ¬ supported u t L (insert q b) := fun h => hs (supported_of_insert_min hm h)
    by_cases hB : boundary u t L b
    · simp [hs, hi, hB]
      ring
    · simp [hs, hi, hB]

private theorem full_expansion (u : Bool) (t : ℕ → ℝ) (L : ℝ) (S : Finset ℕ) (g : ℕ → ℝ) :
    (∑ b ∈ S.powerset, contribution u t L S b g) = ∏ p ∈ S, (1 - g p) := by
  induction S using Finset.induction_on_min with
  | empty => simp [contribution, weight, supported_empty, boundary]
  | insert q S hq ih =>
    have hn : q ∉ S := fun h => lt_irrefl q (hq q h)
    rw [sum_powerset_insert hn, ← sum_add_distrib, prod_insert hn, ← ih, mul_sum]
    exact sum_congr rfl fun b hb => contribution_insert g hq (mem_powerset.mp hb)

/-- The truncated Möbius sum equals the full Euler product with a positive
upper or negative lower correction. The identity is polynomial in `g`. -/
theorem first_failure (upper : Bool) (t : ℕ → ℝ) (L : ℝ) (S : Finset ℕ) (g : ℕ → ℝ) :
    (∑ b ∈ S.powerset, weight upper t L b * ∏ p ∈ b, g p) =
      (∏ p ∈ S, (1 - g p)) + (if upper then 1 else -1) *
        ∑ b ∈ S.powerset.filter (boundary upper t L), boundaryMass S b g := by
  have h := full_expansion upper t L S g
  unfold contribution at h
  rw [sum_add_distrib] at h
  have he : (∑ b ∈ S.powerset, if boundary upper t L b then
        (-1 : ℝ) ^ b.card * boundaryMass S b g else 0) =
      -(if upper then 1 else -1) *
        ∑ b ∈ S.powerset.filter (boundary upper t L), boundaryMass S b g := by
    rw [← sum_filter, mul_sum]
    apply sum_congr rfl
    intro b hb
    rw [boundary_sign (mem_filter.mp hb).2]
    cases upper <;> simp
  rw [he] at h
  linarith

end LegendreP2.Rosser
