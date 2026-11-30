import LegendreP2.Proofs.G27.VaalerHalfMoment
import Mathlib.NumberTheory.Harmonic.Bounds

/-! S7 FOURIER_PROOF §1. Price all three moments used by the 46 q-inner
blocks on [339,340]. Reflection bounds the Vaaler part by the harmonic
sum to K/2. The triangular Fejér part is summed exactly. -/
noncomputable section
namespace LegendreP2.Proofs.G27
open LegendreP2.Skeleton Finset

def slabFlatCap (m : ℕ) : ℝ :=
  (1 + Real.log m) / Real.pi + (m:ℝ)/(2*m+1)

def slabFlatTerm (K k : ℕ) : ℝ :=
  vaalerW (k/(K+1:ℝ)) / (Real.pi*k) + (1-k/(K+1:ℝ))/(K+1:ℝ)

private theorem triangleSum (K : ℕ) :
    ∑ k ∈ Icc 1 K, (k:ℝ) = (K:ℝ)*(K+1)/2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_Icc_succ_top (by omega),ih]
    push_cast
    ring

private theorem fejerMass (K : ℕ) :
    ∑ k ∈ Icc 1 K, (1-k/(K+1:ℝ))/(K+1:ℝ) = (K:ℝ)/(2*(K+1)) := by
  simp only [← sum_div, sum_sub_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, mul_one]
  rw [triangleSum]
  field_simp
  <;> ring

theorem slabFlatSum (m : ℕ) :
    ∑ k ∈ Icc 1 (2*m), slabFlatTerm (2*m) k ≤ slabFlatCap m := by
  have hdec : AntitoneOn (fun k : ℕ => (k:ℝ)⁻¹) (Icc 1 (2*m) : Finset ℕ) := by
    intro a ha b hb hab
    apply inv_anti₀ (by exact_mod_cast (mem_Icc.mp ha).1) (by exact_mod_cast hab)
  have h := vaalerHalfMoment m _ hdec
  have hh : (∑ k ∈ Icc 1 m, (k:ℝ)⁻¹) ≤ 1+Real.log m := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_le_one_add_log m
  have hs := div_le_div_of_nonneg_right (h.trans hh) Real.pi_pos.le
  simp only [slabFlatTerm, sum_add_distrib, fejerMass]
  have he : (∑ k ∈ Icc 1 (2*m),
      vaalerW ((k:ℝ)/((2*m:ℕ)+1:ℝ))/(Real.pi*k)) =
      (∑ k ∈ Icc 1 (2*m), vaalerW ((k:ℝ)/((2*m:ℕ)+1:ℝ))*(k:ℝ)⁻¹)/Real.pi := by
    rw [sum_div]
    apply sum_congr rfl
    intro k _
    ring
  rw [he]
  unfold slabFlatCap
  apply add_le_add hs
  apply le_of_eq
  push_cast
  field_simp
  <;> ring

theorem slabFlatTerm_bounds (K k : ℕ) (hk : k ∈ Icc 1 K) (l d : ℝ) :
    hardPrice K k l d ≤ slabFlatTerm K k ∧ 0 ≤ slabFlatTerm K k := by
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hk
  have hpos : 0 < (k:ℝ) := by exact_mod_cast hlo
  have hJ : (k:ℝ)<K+1 := by exact_mod_cast (show k<K+1 by omega)
  have hx : 0< (k:ℝ)/(K+1) := div_pos hpos (by positivity)
  have hy : (k:ℝ)/(K+1)<1 := (div_lt_one (by positivity)).mpr hJ
  have hw : 0 ≤ vaalerW ((k:ℝ)/(K+1)) := by
    rw [show vaalerW ((k:ℝ)/(K+1)) = LegendreP2.Vaaler.weight ((k:ℝ)/(K+1)) from add_comm _ _]
    exact (LegendreP2.Vaaler.weight_bounds hx hy).1
  have hw' := div_nonneg hw (mul_nonneg Real.pi_pos.le hpos.le)
  constructor
  · unfold hardPrice slabFlatTerm
    dsimp only
    exact add_le_add (mul_le_of_le_one_right hw' (min_le_left _ _)) le_rfl
  · unfold slabFlatTerm
    exact add_nonneg hw' (div_nonneg (sub_nonneg.mpr hy.le) (by positivity))

/-- Supports nonnegative weights bounded by B, in particular 1, k^(-1/2)
and k^(1/4) on the original finite frequency range. -/
theorem slabMoment_bound (m : ℕ) (v : ℕ → ℝ) (B l d : ℝ) (hB : 0 ≤ B)
    (hv : ∀ k ∈ Icc 1 (2*m), 0 ≤ v k ∧ v k ≤ B) :
    (∑ k ∈ Icc 1 (2*m), v k * hardPrice (2*m) k l d) ≤ B * slabFlatCap m := by
  calc
    _ ≤ ∑ k ∈ Icc 1 (2*m), B * slabFlatTerm (2*m) k := by
      apply sum_le_sum
      intro k hk
      have h := slabFlatTerm_bounds _ _ hk l d
      exact (mul_le_mul_of_nonneg_left h.1 (hv k hk).1).trans
        (mul_le_mul_of_nonneg_right (hv k hk).2 h.2)
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (slabFlatSum m) hB

end LegendreP2.Proofs.G27
