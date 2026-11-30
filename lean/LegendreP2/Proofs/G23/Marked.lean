import LegendreP2.Proofs.G23.OddLattice
import LegendreP2.Proofs.G23.Rows

/-! S9 §4. A finite selection of actual band primes contributes to the
marked column. Each quotient retains its full sift, including the marked
prime itself when it divides the quotient. -/

namespace LegendreP2.Proofs.G23
open LegendreP2.Skeleton Finset
noncomputable section

theorem low_weight_nonneg (s : LowRow) (hs : s ∈ lowRows) (n : ℕ)
    (hc : s.band.Contains (logX n)) (p : ℕ) (hp : (s.band.kernel n).z ≤ (p:ℝ)) :
    0 ≤ (s.band.kernel n).w p := by
  obtain ⟨hlo, hτ, _, hcurve, hva, hvu, hU⟩ := low_row_signs s hs
  have hℓ : 0 < (s.band.tau:ℝ) * logX n :=
    mul_pos (Rat.cast_pos.mpr hτ) ((Rat.cast_pos.mpr hlo).trans_le hc.1)
  have hpos : 0 < (s.band.kernel n).D := Real.exp_pos _
  have hzpos : 0 < (s.band.kernel n).z := Real.rpow_pos_of_pos hpos _
  have ht := Real.log_le_log hzpos hp
  change Real.log ((s.band.kernel n).D ^ (s.band.a:ℝ)) ≤ _ at ht
  rw [Real.log_rpow hpos] at ht
  have hlog : 0 < Real.log (s.band.kernel n).D := by
    change 0 < Real.log (Real.exp _)
    rwa [Real.log_exp]
  have hfrac := (le_div_iff₀ hlog).mpr ht
  change 0 ≤ min ((s.band.U:ℝ) - (s.band.V:ℝ)) (min
    (Real.log p / Real.log (s.band.kernel n).D - (s.band.V:ℝ))
    ((s.band.curve:ℝ) * 9 * ((s.band.U:ℝ)-1/3) *
      (Real.log p / Real.log (s.band.kernel n).D)^2))
  have hcurve' : 0 ≤ (s.band.curve:ℝ) := by exact_mod_cast hcurve
  have hU' : ((1/3:ℚ):ℝ) < (s.band.U:ℝ) := Rat.cast_lt.mpr hU
  push_cast at hU'
  refine le_min (sub_nonneg.mpr (Rat.cast_le.mpr hvu)) (le_min ?_ ?_)
  · exact sub_nonneg.mpr ((Rat.cast_le.mpr hva).trans hfrac)
  · exact mul_nonneg (mul_nonneg (mul_nonneg hcurve' (by norm_num))
      (sub_nonneg.mpr hU'.le)) (sq_nonneg _)

private theorem sift_nonneg (m : ℕ) (Z : ℝ) : 0 ≤ siftIndicator m Z := by
  unfold siftIndicator
  split <;> norm_num

theorem marked_subsum_lower (n : ℕ) (δ : ℝ) (k : Greaves) (P : Finset ℕ)
    (v f : ℕ → ℝ) (hP : ∀ p ∈ P, p.Prime ∧ k.z ≤ (p:ℝ) ∧ (p:ℝ) < k.Z)
    (hw : ∀ p : ℕ, k.z ≤ (p:ℝ) → 0 ≤ k.w p)
    (hv : ∀ p ∈ P, 0 ≤ v p ∧ v p ≤ k.w p)
    (hf : ∀ p ∈ P, f p ≤ weightedTotal n δ (divisorTarget p k.Z)) :
    (∑ p ∈ P, v p * f p) ≤ weightedTotal n δ (markedPart k) := by
  classical
  calc
    _ ≤ ∑ p ∈ P, v p * weightedTotal n δ (divisorTarget p k.Z) := by
      exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hf p hp) (hv p hp).1
    _ = weightedTotal n δ (fun m => ∑ p ∈ P, v p * divisorTarget p k.Z m) := by
      simp only [weightedTotal, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun m _ => sum_congr rfl fun p _ => by ring
    _ ≤ _ := by
      apply weighted_mono
      intro m hm
      have hm0 : m ≠ 0 := by
        have h := (mem_Ioo.mp hm).1
        omega
      have hfilter : P.filter (· ∣ m) ⊆ primeBand m k.z k.Z := by
        intro p hp
        obtain ⟨hpP, hd⟩ := mem_filter.mp hp
        obtain ⟨hpp, hz, hZ⟩ := hP p hpP
        exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpp, hd, hm0⟩, hz, hZ⟩
      simp only [divisorTarget, mul_ite, mul_zero, ← sum_filter]
      apply le_trans (sum_le_sum (g := fun p => k.w p * siftIndicator (m / p) k.Z) ?_)
      · apply sum_le_sum_of_subset_of_nonneg hfilter
        intro p hp _
        exact mul_nonneg (hw p (mem_filter.mp hp).2.1) (sift_nonneg _ _)
      · intro p hp
        exact mul_le_mul_of_nonneg_right (hv p (mem_filter.mp hp).1).2 (sift_nonneg _ _)

theorem zero_marked (s : LowRow) (hs : s ∈ lowRows) (n : ℕ)
    (hc : s.band.Contains (logX n)) :
    0 ≤ weightedTotal n s.band.delta (markedPart (s.band.kernel n)) := by
  simpa using marked_subsum_lower n s.band.delta (s.band.kernel n) ∅
    (fun _ => 0) (fun _ => 0) (by simp) (low_weight_nonneg s hs n hc) (by simp) (by simp)

end
end LegendreP2.Proofs.G23
