import LegendreP2.Skeleton.Inputs
import LegendreP2.Inputs

/-! G03, L0b §2. Identify the inclusive and strict real cutoffs in the
skeleton and F8, including integer endpoints and nonpositive arguments. -/
namespace LegendreP2.Proofs.G03

theorem primesLE_eq (n : ℕ) : Nat.primesLE n = LegendreP2.primesLE n := rfl

theorem primesLT_eq (x : ℝ) : LegendreInputs.primesLT x = LegendreP2.primesLT x := by
  ext p
  simp only [LegendreInputs.primesLT, Nat.mem_primesBelow, Nat.lt_ceil,
    LegendreP2.primesLT, LegendreP2.primesLE, Finset.mem_filter, Finset.mem_range,
    Nat.lt_succ_iff]
  exact ⟨fun ⟨hlt, hp⟩ => ⟨⟨Nat.le_floor hlt.le, hp⟩, hlt⟩,
    fun ⟨⟨_, hp⟩, hlt⟩ => ⟨hlt, hp⟩⟩

theorem primeH_eq (x : ℝ) : LegendreInputs.primeH x = LegendreP2.primeH x := rfl

theorem Hleft_eq (x : ℝ) : LegendreInputs.Hleft x = LegendreP2.Hleft x := by
  simp only [LegendreInputs.Hleft, LegendreP2.Hleft, primesLT_eq]

theorem V_eq (x : ℝ) : LegendreInputs.V x = LegendreP2.V x := by
  simp only [LegendreInputs.V, LegendreP2.V, primesLT_eq]

theorem mertensConstant_eq : LegendreInputs.mertensConstant = LegendreP2.mertensConstant := rfl

theorem error_eq (x : ℝ) : LegendreInputs.Hleft x - LegendreInputs.center x =
    LegendreP2.Hleft x - Real.log (Real.log x) - LegendreP2.mertensConstant := by
  rw [Hleft_eq, LegendreInputs.center, mertensConstant_eq, sub_add_eq_sub_sub]

theorem productNorm_eq (x : ℝ) : LegendreInputs.productNorm x = LegendreP2.productNorm x := by
  simp only [LegendreInputs.productNorm, LegendreP2.productNorm, V_eq]

theorem reciprocalBound_iff (c x : ℝ) :
    LegendreInputs.reciprocalBound c x ↔ LegendreP2.reciprocalBound c x := by
  simp only [LegendreInputs.reciprocalBound, LegendreP2.reciprocalBound,
    primeH_eq, LegendreInputs.center, mertensConstant_eq, sub_add_eq_sub_sub]

theorem dusart56_iff : LegendreInputs.Dusart56 ↔ LegendreP2.Dusart56 := by
  simp only [LegendreInputs.Dusart56, LegendreP2.Dusart56, reciprocalBound_iff]

theorem endpointBudget_iff (s c : ℝ) :
    LegendreInputs.endpointBudget s c ↔ LegendreP2.endpointBudget s c := by
  simp only [LegendreInputs.endpointBudget, LegendreP2.endpointBudget, error_eq]

theorem productUpper_iff : LegendreInputs.productUpper ↔ LegendreP2.productUpper := by
  simp only [LegendreInputs.productUpper, LegendreP2.productUpper, productNorm_eq]

theorem productLower_iff : LegendreInputs.productLower ↔ LegendreP2.productLower := by
  simp only [LegendreInputs.productLower, LegendreP2.productLower, productNorm_eq]

theorem dimension_iff (vMin K : ℝ) :
    LegendreInputs.dimension vMin K ↔ LegendreP2.dimension vMin K := by
  simp only [LegendreInputs.dimension, LegendreP2.dimension, productNorm_eq]

theorem countUpper_iff : LegendreInputs.countUpper ↔ LegendreP2.countUpper := Iff.rfl

end LegendreP2.Proofs.G03
