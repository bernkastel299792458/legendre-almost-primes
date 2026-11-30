import LegendreP2.Skeleton.Low

/-! S9 PROOF §§5–6. The residue class of the starting offset is one of
the candidates for the maximum defining the wheel cap (L3). -/

namespace LegendreP2.Proofs.G24

open LegendreP2.Skeleton

theorem wheelCap_sound (M B s : ℕ) (hM : 0 < M) :
    ((Finset.range B).filter fun i => (i+s).Coprime M).card ≤ wheelCap M B := by
  have periodic (i : ℕ) : (i+s).Coprime M ↔ (i + s%M).Coprime M := by
    calc
      (i+s).Coprime M ↔ (i + s%M + M*(s/M)).Coprime M := by
        rw [Nat.add_assoc, Nat.mod_add_div]
      _ ↔ _ := Nat.coprime_add_mul_left_left _ _ _
  simp_rw [periodic]
  exact Finset.le_sup (f := fun j => ((Finset.range B).filter fun i => (i+j).Coprime M).card)
    (Finset.mem_range.mpr (Nat.mod_lt s hM))

end LegendreP2.Proofs.G24
