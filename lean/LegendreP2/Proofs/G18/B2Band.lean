import LegendreP2.Skeleton.Oscillation

/-! B2, S2/PRIME.md (P). Reindex the strictly open translated frequency
band by the positive natural modes after removing its center. -/
namespace LegendreP2.Proofs.G18
open LegendreP2.Skeleton
open scoped BigOperators
noncomputable section

private theorem band_iff {A B : ℝ} {k : ℤ} :
    k ∈ freqBand A B ↔ A-1/2 < (k:ℝ) ∧ (k:ℝ) < B+1/2 := by
  simp only [freqBand, Finset.mem_Icc, ← Int.floor_lt, ← Int.lt_ceil]
  omega

/-- The strict inequalities also handle a half-integral endpoint. -/
theorem poissonBand_sum {α β : ℝ} (m : ℤ) (hle : -(1/2:ℝ) ≤ α-m)
    (hlt : α-m < 1/2) (F : ℤ → ℂ) :
    (∑ k ∈ (freqBand α β).erase m, F k) =
    ∑ j ∈ Finset.range ⌈β-m+1/2⌉₊,
      if (j+1:ℝ) < β-m+1/2 then F (m+(j:ℤ)+1) else 0 := by
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun (j : ℕ) _ => m+(j:ℤ)+1)
  · intro j hj
    obtain ⟨_,hj⟩ := Finset.mem_filter.mp hj
    apply Finset.mem_erase.mpr
    constructor
    · omega
    · apply band_iff.mpr
      push_cast
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j]
  · intro i _ j _ h
    omega
  · intro k hk
    obtain ⟨hne,hk⟩ := Finset.mem_erase.mp hk
    obtain ⟨hkl,hkr⟩ := band_iff.mp hk
    have hmi : m-1 < k := by exact_mod_cast (show (m:ℝ)-1 < k by linarith)
    have hk' : m < k := by omega
    let j := (k-m-1).toNat
    have hcast : (j:ℤ) = k-m-1 := Int.toNat_of_nonneg (by omega)
    have hreal : (j:ℝ) = (k:ℝ)-m-1 := by exact_mod_cast hcast
    have hcut : (j+1:ℝ) < β-m+1/2 := by linarith
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hcut⟩, ?_⟩
    · exact_mod_cast (show (j:ℝ) < ⌈β-m+1/2⌉₊ by linarith [Nat.le_ceil (β-m+1/2)])
    · omega
  · intro j _
    rfl

end
end LegendreP2.Proofs.G18
