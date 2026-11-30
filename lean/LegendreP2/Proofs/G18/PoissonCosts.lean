import LegendreP2.Skeleton.Oscillation
import Mathlib.NumberTheory.Harmonic.Bounds

/-! B2, S2/PRIME.md P1 (P). Finite harmonic estimates for both tails of the
centered derivative band. All bounds are uniform in the Fourier cutoff. -/

namespace LegendreP2.Proofs.G18
open Finset
noncomputable section

/-- Endpoint contribution at the negative frequency of magnitude m. -/
def poissonEndpointCost (A m : ℝ) : ℝ := |A| / (m * |m + A|)

private theorem halfEndpoint (A : ℝ) (hA : |A| ≤ 1/2) (N : ℕ) :
    ∑ j ∈ range N, poissonEndpointCost A (j+1) ≤ 2 := by
  let f (j : ℕ) := ((j:ℝ)+1/2)⁻¹
  have hterm (j : ℕ) : poissonEndpointCost A (j+1) ≤ f j - f (j+1) := by
    have hj : 0 ≤ (j:ℝ) := by positivity
    have ha := (abs_le.mp hA).1
    have hpos : 0 < (j:ℝ)+1+A := by linarith
    rw [poissonEndpointCost, abs_of_pos hpos]
    simp only [f, Nat.cast_add, Nat.cast_one]
    have h1 : 0 < (j:ℝ)+1/2 := by linarith
    have h2 : 0 < (j:ℝ)+1+1/2 := by linarith
    calc
      _ ≤ (1/2) / (((j:ℝ)+1)*((j:ℝ)+1/2)) := by
        apply div_le_div₀ (by positivity) hA (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := by
        field_simp
        linarith
  calc
    _ ≤ ∑ j ∈ range N, (f j - f (j+1)) := sum_le_sum fun j _ => hterm j
    _ = f 0 - f N := sum_range_sub' f _
    _ ≤ 2 := by
      dsimp [f]
      have : 0 ≤ ((N:ℝ)+1/2)⁻¹ := by positivity
      norm_num
      linarith

private theorem harmonicSum (M : ℕ) :
    ∑ j ∈ range M, 1/((j:ℝ)+1) = (harmonic M : ℝ) := by
  simp [harmonic, one_div]

/-- Bounding a real shift by its ceiling turns the bilinear denominator
into a telescoping difference of two translated harmonic sums. -/
private theorem positiveEndpoint {B : ℝ} (hB : 0 ≤ B) (N : ℕ) :
    ∑ j ∈ range N, poissonEndpointCost B (j+1) ≤ (harmonic ⌈B⌉₊ : ℝ) := by
  let M := ⌈B⌉₊
  let f (j : ℕ) := 1/((j:ℝ)+1)
  have hshift : B ≤ (M : ℝ) := Nat.le_ceil _
  have hterm (j : ℕ) : poissonEndpointCost B (j+1) ≤ f j - f (M+j) := by
    have hj : 0 < (j:ℝ)+1 := by positivity
    have hden : 0 < (j:ℝ)+1+B := by linarith
    rw [poissonEndpointCost, abs_of_nonneg hB, abs_of_pos hden]
    simp only [f, Nat.cast_add]
    calc
      _ = 1 / ((j:ℝ)+1) - 1/((j:ℝ)+1+B) := by field_simp; ring
      _ ≤ _ := sub_le_sub_left (one_div_le_one_div_of_le hden (by linarith)) _
  have hid : (∑ j ∈ range N, (f j - f (M+j))) =
      (∑ j ∈ range M, f j) - (∑ j ∈ range M, f (N+j)) := by
    have hMN := sum_range_add f M N
    have hNM := sum_range_add f N M
    rw [Nat.add_comm N M] at hNM
    rw [sum_sub_distrib]
    linarith
  calc
    _ ≤ ∑ j ∈ range N, (f j - f (M+j)) := sum_le_sum fun j _ => hterm j
    _ = _ := hid
    _ ≤ ∑ j ∈ range M, f j := sub_le_self _ (sum_nonneg fun j _ => by dsimp [f]; positivity)
    _ = _ := harmonicSum M

private theorem hlog {D : ℝ} (hD : 1 ≤ D) (n : ℕ) (hn : (n:ℝ) ≤ D) :
    (harmonic n : ℝ) ≤ 1+Real.log D := by
  by_cases h : n = 0
  · simp [h]
    linarith [Real.log_nonneg hD]
  · refine (harmonic_le_one_add_log n).trans ?_
    gcongr

private theorem upperTail {B : ℝ} (hB : 0 ≤ B) (m₀ n : ℕ)
    (hm : B+1/2 ≤ (m₀:ℝ)) :
    ∑ j ∈ range (n+1), poissonEndpointCost (-B) (m₀+j) ≤ 2+(harmonic ⌈B⌉₊ : ℝ) := by
  have hm' : 0 < (m₀:ℝ) := by linarith
  have hd : 0 < (m₀:ℝ)-B := by linarith
  have h₀ : poissonEndpointCost (-B) m₀ ≤ 2 := by
    rw [poissonEndpointCost, abs_neg, abs_of_nonneg hB, abs_of_pos (by linarith)]
    apply (div_le_iff₀ (mul_pos hm' (by linarith))).mpr
    nlinarith [mul_nonneg hm'.le (show 0 ≤ (m₀:ℝ)-B-1/2 by linarith)]
  have ht (j : ℕ) : poissonEndpointCost (-B) ((m₀:ℝ)+(j+1)) ≤
      poissonEndpointCost B (j+1) := by
    have hj : 0 < (j:ℝ)+1 := by positivity
    simp only [poissonEndpointCost, abs_neg, abs_of_nonneg hB, abs_of_pos (by linarith :
      0 < (m₀:ℝ)+(j+1)+ -B), abs_of_pos (by linarith : 0 < (j:ℝ)+1+B)]
    apply div_le_div_of_nonneg_left hB (by positivity)
    rw [mul_comm ((j:ℝ)+1)]
    exact mul_le_mul (by linarith) (by linarith) hj.le (by positivity)
  rw [sum_range_succ', Nat.cast_zero, add_zero]
  rw [add_comm]
  apply add_le_add h₀
  refine (sum_le_sum (fun j _ => ?_)).trans (positiveEndpoint hB n)
  simpa only [Nat.cast_add, Nat.cast_one] using ht j

/-- Sum of the two residual mode bounds. In the open positive band the
integral after extracting its main term costs 1/m. -/
theorem poissonPrice (A B : ℝ) (hA : |A| ≤ 1/2) (hAB : A ≤ B) (N : ℕ) :
    ∑ j ∈ range N, (poissonEndpointCost A (j+1) + poissonEndpointCost B (j+1) +
      (if (j+1:ℝ) < B+1/2 then 1/(j+1:ℝ)
       else poissonEndpointCost (-A) (j+1) + poissonEndpointCost (-B) (j+1))) ≤
        3*Real.pi + 3*Real.log (B-A+2) := by
  let D := B-A+2
  have hD : 1 ≤ D := by dsimp [D]; linarith
  have hl := Real.log_nonneg hD
  have hAn : |-A| ≤ 1/2 := by simpa using hA
  let inner (j : ℕ) : ℝ := if (j+1:ℝ) < B+1/2 then 1/(j+1:ℝ) else 0
  let outer (j : ℕ) : ℝ := if (j+1:ℝ) < B+1/2 then 0 else poissonEndpointCost (-B) (j+1)
  have hs : (∑ j ∈ range N, (poissonEndpointCost A (j+1) + poissonEndpointCost B (j+1) +
      (if (j+1:ℝ) < B+1/2 then 1/(j+1:ℝ)
       else poissonEndpointCost (-A) (j+1) + poissonEndpointCost (-B) (j+1)))) ≤
      (∑ j ∈ range N, poissonEndpointCost A (j+1)) + (∑ j ∈ range N, poissonEndpointCost B (j+1)) +
      (∑ j ∈ range N, poissonEndpointCost (-A) (j+1)) + (∑ j ∈ range N, inner j) +
      (∑ j ∈ range N, outer j) := by
    simp only [← sum_add_distrib]
    apply sum_le_sum
    intro j _
    dsimp [inner, outer]
    split_ifs
    · have hz : 0 ≤ poissonEndpointCost (-A) (j+1) := by unfold poissonEndpointCost; positivity
      linarith
    · linarith
  refine hs.trans ?_
  change _ ≤ 3*Real.pi+3*Real.log D
  by_cases hB : 0 ≤ B
  · let M := ⌈B+1/2⌉₊
    have hM : B+1/2 ≤ (M:ℝ) := Nat.le_ceil _
    have hM' : (M:ℝ) < B+1/2+1 := Nat.ceil_lt_add_one (by linarith)
    have hMpos : 1 ≤ M := by
      by_contra! h
      have hz : M = 0 := by omega
      rw [hz] at hM
      norm_num at hM
      linarith
    have hc := hlog hD ⌈B⌉₊ (by dsimp [D]; linarith [(abs_le.mp hA).2, Nat.ceil_lt_add_one hB])
    have hi : ∑ j ∈ range N, inner j ≤ 1+Real.log D := by
      have leM (j : ℕ) (hj : (j+1:ℝ)<B+1/2) : j < M := by
        exact_mod_cast (show (j:ℝ) < M by linarith)
      calc
        _ = ∑ j ∈ (range N).filter (fun j : ℕ => (j+1:ℝ)<B+1/2), 1/(j+1:ℝ) := by
          simp [inner, sum_filter]
        _ ≤ ∑ j ∈ range M, 1/(j+1:ℝ) := sum_le_sum_of_subset_of_nonneg
          (fun j hj => mem_range.mpr (leM _ (mem_filter.mp hj).2)) (by intros; positivity)
        _ = _ := harmonicSum M
        _ ≤ _ := hlog hD M (by dsimp [D]; linarith [(abs_le.mp hA).2])
    have ho : ∑ j ∈ range N, outer j ≤ 2+(harmonic ⌈B⌉₊ : ℝ) := by
      let m := M-1
      have hm : m+1=M := by dsimp [m]; omega
      have helm (j : ℕ) (hj : j < m) : (j+1:ℝ)<B+1/2 := by
        have : j+1+1 ≤ M := by omega
        have h := (show (j:ℝ)+1+1 ≤ M by exact_mod_cast this)
        linarith
      have hzero : ∑ j ∈ range m, outer j = 0 := sum_eq_zero (fun j hj =>
        ite_eq_left (helm j (mem_range.mp hj)))
      have enlarge : ∑ j ∈ range N, outer j ≤ ∑ j ∈ range (m+(N+1)), outer j :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by
          intro j _ _
          dsimp [outer]
          split_ifs
          · exact le_rfl
          · exact div_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (abs_nonneg _)))
      refine enlarge.trans ?_
      rw [sum_range_add, hzero, zero_add]
      refine (sum_le_sum (fun j _ => ?_)).trans (upperTail hB M N hM)
      have hj : ((m+j:ℕ):ℝ)+1 = (M:ℝ)+j := by exact_mod_cast (show m+j+1=M+j by omega)
      simp only [outer, hj]
      rw [ite_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) j])]
    linarith [halfEndpoint A hA N, halfEndpoint (-A) hAn N, positiveEndpoint hB N, Real.pi_gt_three]
  · have hb : |B| ≤ 1/2 := abs_le.mpr ⟨(abs_le.mp hA).1.trans hAB, by linarith⟩
    have hbn : |-B| ≤ 1/2 := by simpa using hb
    have hn (j : ℕ) : ¬(j+1:ℝ)<B+1/2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    simp only [inner, outer, ite_eq_right (hn _), sum_const_zero, add_zero]
    linarith [halfEndpoint A hA N, halfEndpoint (-A) hAn N, halfEndpoint B hb N,
      halfEndpoint (-B) hbn N, Real.pi_gt_three]

end
end LegendreP2.Proofs.G18
