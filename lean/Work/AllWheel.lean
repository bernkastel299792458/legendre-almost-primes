import AllWheelCoverage

namespace LegendreP2.Proofs.H25.WheelAssembly
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false
theorem paid_all (i : Fin 38) (hi : 23 ≤ i.val) (j : ℕ) (hj : j ∈ remainingWheel i) : PaidIndex i j := by
  apply (paidBatch i).paid j
  have eq : (remainingWheel i).toFinset = (paidBatch i).indices := by
    fin_cases i
    · exact False.elim ((by decide : ¬ 23 ≤ (0 : ℕ)) hi)
    · exact False.elim ((by decide : ¬ 23 ≤ (1 : ℕ)) hi)
    · exact False.elim ((by decide : ¬ 23 ≤ (2 : ℕ)) hi)
    · exact False.elim ((by decide : ¬ 23 ≤ (3 : ℕ)) hi)
    · exact False.elim ((by decide : ¬ 23 ≤ (4 : ℕ)) hi)
    · exact False.elim ((by decide : ¬ 23 ≤ (5 : ℕ)) hi)
    · exact False.elim ((by decide : ¬ 23 ≤ (6 : ℕ)) hi)
    · exact False.elim ((by decide : ¬ 23 ≤ (7 : ℕ)) hi)
    · exact False.elim ((by decide : ¬ 23 ≤ (8 : ℕ)) hi)
    · exact False.elim ((by decide : ¬ 23 ≤ (9 : ℕ)) hi)
    · exact False.elim ((by decide : ¬ 23 ≤ (10 : ℕ)) hi)
    · exact False.elim ((by decide : ¬ 23 ≤ (11 : ℕ)) hi)
    · exact False.elim ((by decide : ¬ 23 ≤ (12 : ℕ)) hi)
    · exact False.elim ((by decide : ¬ 23 ≤ (13 : ℕ)) hi)
    · exact False.elim ((by decide : ¬ 23 ≤ (14 : ℕ)) hi)
    · exact False.elim ((by decide : ¬ 23 ≤ (15 : ℕ)) hi)
    · exact False.elim ((by decide : ¬ 23 ≤ (16 : ℕ)) hi)
    · exact False.elim ((by decide : ¬ 23 ≤ (17 : ℕ)) hi)
    · exact False.elim ((by decide : ¬ 23 ≤ (18 : ℕ)) hi)
    · exact False.elim ((by decide : ¬ 23 ≤ (19 : ℕ)) hi)
    · exact False.elim ((by decide : ¬ 23 ≤ (20 : ℕ)) hi)
    · exact False.elim ((by decide : ¬ 23 ≤ (21 : ℕ)) hi)
    · exact False.elim ((by decide : ¬ 23 ≤ (22 : ℕ)) hi)
    · exact covered23
    · exact covered24
    · exact covered25
    · exact covered26
    · exact covered27
    · exact covered28
    · exact covered29
    · exact covered30
    · exact covered31
    · exact covered32
    · exact covered33
    · exact covered34
    · exact covered35
    · exact covered36
    · exact covered37
  rw [← eq]
  exact List.mem_toFinset.mpr hj
/-- Total number of proved (row, slot) pairs, summing distinct indices within each row. -/
theorem certified_count :
    Wheel23.batch.indices.card +
    Wheel24.batch.indices.card +
    Wheel25.batch.indices.card +
    Wheel26.batch.indices.card +
    Wheel27.batch.indices.card +
    Wheel28.batch.indices.card +
    Wheel29.batch.indices.card +
    Wheel30.batch.indices.card +
    Wheel31.batch.indices.card +
    Wheel32.batch.indices.card +
    Wheel33.batch.indices.card +
    Wheel34.batch.indices.card +
    Wheel35.batch.indices.card +
    Wheel36.batch.indices.card +
    Wheel37.batch.indices.card = 2814 := by
  rw [Wheel23.count, Wheel24.count, Wheel25.count, Wheel26.count, Wheel27.count, Wheel28.count, Wheel29.count, Wheel30.count, Wheel31.count, Wheel32.count, Wheel33.count, Wheel34.count, Wheel35.count, Wheel36.count, Wheel37.count]
#print axioms paid_all
#print axioms certified_count
end LegendreP2.Proofs.H25.WheelAssembly
