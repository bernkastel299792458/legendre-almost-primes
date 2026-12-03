import RowExtension
namespace S9FrozenTable
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25

structure Entry (i : Fin 38) where
  j : ℕ
  paid : H25.PaidIndex i j

theorem suffix (i : Fin 38) (start : ℕ) (table : List (Entry i))
    (cover : table.map Entry.j = List.range' start ((packedRow i).codes.length-start))
    (j : ℕ) (lo : start ≤ j) (hi : j < (packedRow i).codes.length) : H25.PaidIndex i j := by
  have mem : j ∈ table.map Entry.j := by
    rw [cover]
    exact List.mem_range'_1.mpr ⟨lo,by omega⟩
  obtain ⟨a,_,eq⟩ := List.mem_map.mp mem
  exact eq ▸ a.paid

theorem complete (i : Fin 38) (hi : 23 ≤ i.val) (pe : LegendreInputs.PrimeEstimates)
    (all : ∀ j < (packedRow i).codes.length, H25.PaidIndex i j) : Extension.RowGoal i :=
  Extension.frozenRowGoal pe i hi ⟨∅,by simp⟩ (fun j hj _ => all j hj)

#print axioms complete
end S9FrozenTable
