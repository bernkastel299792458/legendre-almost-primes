import LegendreP2.Finite.SmallRange
import LegendreP2.Skeleton.Prefix

/-! Blueprint §5 (F2): the direct certificate array and the finite prefix. -/

namespace LegendreP2.Proofs.G02
open LegendreP2.Skeleton

theorem directPrefixData :
    ∃ ws : Array DirectWitness, ws.size = 11789 ∧
      ∀ i : Fin 11789, directCheck (i.val + 1) (ws[i.val]?.getD default) = true := by
  have row (i : Fin 11789) : ∃ p : ℕ,
      (i.val + 1) ^ 2 < p ∧ p < ((i.val + 1) + 1) ^ 2 ∧ p.Prime :=
    Finite.prime_range (i.val + 1) (by omega) (by omega)
  let entry (i : Fin 11789) : DirectWitness := ⟨(row i).choose, 1⟩
  refine ⟨Array.ofFn entry, Array.size_ofFn, ?_⟩
  intro i
  obtain ⟨hl, hu, hp⟩ := (row i).choose_spec
  rw [Array.getElem?_ofFn, dite_eq_left i.isLt]
  change directCheck (i.val + 1) ⟨(row i).choose, 1⟩ = true
  simp [directCheck, hp, hl, hu]

theorem prefixWitness (n : ℕ) (hn : 1 ≤ n) (hs : n < 11790) : Good n :=
  Finite.small_range n hn hs

end LegendreP2.Proofs.G02
