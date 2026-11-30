module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic

/-!
# Tagged Rosser supports

Manuscript §4.1, (4.1) and Lemma 4.1. A finite set is read in decreasing
order. Keeping an initial segment preserves the ranks and all tests on it.
The first rejected element therefore has the parity tested by its tree.
-/

@[expose] public section

namespace LegendreP2.Rosser

open Finset

/-- The predecessors of a prime in decreasing order. -/
def above (s : Finset ℕ) (p : ℕ) : Finset ℕ := s.filter (p < ·)

/-- The upper tree tests odd positions, the lower tree even positions. -/
def checked (upper : Bool) (i : ℕ) : Prop := i % 2 = (if upper then 1 else 0)

/-- The tag test at every constrained position, with logarithmic level `L`. -/
def supported (upper : Bool) (t : ℕ → ℝ) (L : ℝ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, checked upper ((above s p).card + 1) → (∑ r ∈ above s p, t r) + 3 * t p < L

/-- Deleting a final segment of the decreasing enumeration of `s` gives `b`. -/
def IsPrefix (b s : Finset ℕ) : Prop :=
  b ⊆ s ∧ ∀ p ∈ b, ∀ r ∈ s, p < r → r ∈ b

/-- An immediate child outside the support of an accepted parent. -/
def boundary (upper : Bool) (t : ℕ → ℝ) (L : ℝ) (b : Finset ℕ) : Prop :=
  ∃ q ∈ b, (∀ p ∈ b, q ≤ p) ∧ supported upper t L (b.erase q) ∧ ¬ supported upper t L b

/-- The truncated Möbius sign on squarefree prime sets. -/
noncomputable def weight (upper : Bool) (t : ℕ → ℝ) (L : ℝ) (s : Finset ℕ) : ℝ :=
  open Classical in if supported upper t L s then (-1 : ℝ) ^ s.card else 0

section
variable {u : Bool} {t : ℕ → ℝ} {L : ℝ} {s b : Finset ℕ} {q : ℕ}

theorem supported_empty (u : Bool) (t : ℕ → ℝ) (L : ℝ) : supported u t L ∅ := by
  simp [supported]

theorem IsPrefix.above_eq (h : IsPrefix b s) {p : ℕ} (hp : p ∈ b) :
    above b p = above s p := by
  ext r
  simp only [above, mem_filter]
  exact ⟨fun ⟨hr, hpr⟩ ↦ ⟨h.1 hr, hpr⟩, fun ⟨hr, hpr⟩ ↦ ⟨h.2 p hp r hr hpr, hpr⟩⟩

/-- Every decreasing prefix of an accepted set is accepted with the same tags. -/
theorem supported_prefix (h : IsPrefix b s) (hs : supported u t L s) :
    supported u t L b := by
  intro p hp
  rw [h.above_eq hp]
  exact hs p (h.1 hp)

theorem supported_of_insert_min (h : ∀ p ∈ b, q < p)
    (hs : supported u t L (insert q b)) : supported u t L b := by
  apply supported_prefix ⟨subset_insert _ _, ?_⟩ hs
  intro p hp r hr hpr
  rcases mem_insert.mp hr with rfl | hr
  · exact (not_lt_of_ge (h p hp).le hpr).elim
  · exact hr

/-- At first failure, every earlier test passed, so the last rank was tested. -/
theorem boundary_parity (hb : boundary u t L b) : checked u b.card := by
  obtain ⟨q, hq, hmin, hparent, hbad⟩ := hb
  have hpref : IsPrefix (b.erase q) b := by
    refine ⟨erase_subset _ _, ?_⟩
    intro p hp r hr hpr
    exact mem_erase.mpr ⟨(lt_of_le_of_lt (hmin p (mem_erase.mp hp).2) hpr).ne', hr⟩
  by_contra hpar
  apply hbad
  intro p hp htest
  by_cases he : p = q
  · subst p
    have ha : above b q = b.erase q := by
      ext r
      simp only [above, mem_filter, mem_erase]
      exact ⟨fun ⟨hr, hqr⟩ ↦ ⟨hqr.ne', hr⟩,
        fun ⟨hne, hr⟩ ↦ ⟨hr, lt_of_le_of_ne (hmin r hr) (Ne.symm hne)⟩⟩
    rw [ha, card_erase_add_one hq] at htest
    exact (hpar htest).elim
  · have hmem := mem_erase.mpr ⟨he, hp⟩
    rw [← hpref.above_eq hmem] at htest ⊢
    exact hparent p hmem htest

theorem boundary_sign (hb : boundary u t L b) :
    (-1 : ℝ) ^ b.card = (if u then -1 else 1) := by
  have h := boundary_parity hb
  cases u
  · exact (Nat.even_iff.mpr h).neg_one_pow
  · exact (Nat.odd_iff.mpr h).neg_one_pow

end
end LegendreP2.Rosser
