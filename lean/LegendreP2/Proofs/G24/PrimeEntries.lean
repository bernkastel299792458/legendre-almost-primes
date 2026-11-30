import LegendreP2.Skeleton.Low

/-! S9 PROOF §§5–6. A possibly redundant certificate list can majorize a
finite sum, provided every source index is witnessed by its key. -/

namespace LegendreP2.Proofs.G24
open Finset

theorem sum_le_entries {α : Type*} (S : Finset ℕ) (es : List α) (key : α → ℕ)
    (f : ℕ → ℚ) (g : α → ℚ)
    (cover : ∀ p ∈ S, ∃ e ∈ es, key e = p ∧ f p ≤ g e)
    (hg : ∀ e ∈ es, 0 ≤ g e) :
    (∑ p ∈ S, f p) ≤ (es.map g).sum := by
  classical
  have bound (p : ℕ) (hp : p ∈ S) :
      ∃ i : Fin es.length, key (es.get i) = p ∧ f p ≤ g (es.get i) :=
    List.exists_mem_iff_get.mp (cover p hp)
  by_cases hS : S.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hS, sum_empty]
    exact List.sum_nonneg (fun x hx => by
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
      exact hg e he)
  obtain ⟨p₀,hp₀⟩ := hS
  let idx (p : ℕ) := if h : p ∈ S then (bound p h).choose else (bound p₀ hp₀).choose
  have spec (p : ℕ) (h : p ∈ S) : key (es.get (idx p)) = p ∧ f p ≤ g (es.get (idx p)) := by
    simpa only [idx, dite_eq_left h] using (bound p h).choose_spec
  calc
    _ ≤ ∑ i : Fin es.length, g (es.get i) := by
      apply sum_le_sum_of_injOn idx
      · intro p hp q hq eq
        exact (spec p hp).1.symm.trans ((congrArg (fun i => key (es.get i)) eq).trans (spec q hq).1)
      · exact fun _ _ => mem_univ _
      · exact fun p hp => (spec p hp).2
      · exact fun i _ _ => hg _ (List.get_mem ..)
    _ = _ := by
      rw [← List.sum_ofFn]
      change (List.ofFn (g ∘ es.get)).sum = _
      rw [← List.map_ofFn]
      simp

end LegendreP2.Proofs.G24
