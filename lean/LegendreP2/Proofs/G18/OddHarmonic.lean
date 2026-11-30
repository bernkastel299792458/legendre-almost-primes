import LegendreP2.Skeleton.Oscillation

/-! S2, PRIME §P1, B4b. The zero frequency costs one harmonic sum per row:
the positive distances on either side of an odd index are distinct even integers. -/

namespace LegendreP2.Proofs.G18

open LegendreP2.Skeleton

private theorem halfHarmonic {S : Finset ℕ} {N : ℕ} (d : ℕ → ℕ)
    (hinj : Set.InjOn d S) (hN : ∀ w ∈ S, d w ≤ N) :
    ∑ w ∈ S, (1 / (2 * (d w : ℝ))) ≤ (harmonic N : ℝ) / 2 := by
  classical
  have hsub : S.image d ⊆ Finset.Icc 0 N := by
    intro i hi
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, hN w hw⟩
  have hle : ∑ w ∈ S, (d w : ℝ)⁻¹ ≤ ∑ i ∈ Finset.Icc 0 N, (i : ℝ)⁻¹ := by
    rw [← Finset.sum_image (f := fun i : ℕ => (i : ℝ)⁻¹) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
  have hdel : (Finset.Icc 0 N).erase 0 = Finset.Icc 1 N := by
    ext w
    simp only [Finset.mem_erase, Finset.mem_Icc]
    omega
  rw [← Finset.sum_erase_add _ _ (Finset.left_mem_Icc.mpr (Nat.zero_le N)), hdel] at hle
  simp only [Nat.cast_zero, inv_zero, add_zero] at hle
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  calc
    _ = (∑ w ∈ S, (d w : ℝ)⁻¹) / 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro w _
      simp [div_eq_mul_inv, mul_comm]
    _ ≤ _ := by linarith

theorem oddRowHarmonic {V : ℝ} {J : Finset ℕ} (hV : 2 ≤ V) (hJ : J ⊆ oddAxis V)
    {v : ℕ} (hv : v ∈ J) :
    ∑ w ∈ J, (1 / |(v : ℝ) - (w : ℝ)|) ≤ 1 + Real.log V := by
  classical
  have prop (w : ℕ) (hw : w ∈ J) : w ≤ ⌊V⌋₊ ∧ Odd w := by
    obtain ⟨hs, ho⟩ := Finset.mem_filter.mp (hJ hw)
    exact ⟨(Finset.mem_Ioc.mp hs).2, ho⟩
  have oddRep (w : ℕ) (hw : w ∈ J) : w = 2 * (w / 2) + 1 := by
    obtain ⟨k, hk⟩ := (prop w hw).2
    omega
  let left := J.filter (fun w => w ≤ v)
  let right := J.filter (fun w => ¬ w ≤ v)
  have hleft : ∑ w ∈ left, 1 / |(v : ℝ) - w| ≤ (harmonic ⌊V⌋₊ : ℝ) / 2 := by
    let d := fun w => v / 2 - w / 2
    have hd (w : ℕ) (hw : w ∈ left) : 2 * d w + w = v := by
      obtain ⟨hJw, hle⟩ := Finset.mem_filter.mp hw
      have := oddRep w hJw
      have := oddRep v hv
      dsimp [d]
      omega
    calc
      _ = ∑ w ∈ left, 1 / (2 * (d w : ℝ)) := by
        apply Finset.sum_congr rfl
        intro w hw
        have H : 2 * (d w : ℝ) + w = v := by exact_mod_cast hd w hw
        rw [abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (d w)] : 0 ≤ (v : ℝ) - w)]
        congr 1
        linarith
      _ ≤ _ := halfHarmonic d (by intro w hw z hz eq; have := hd w hw; have := hd z hz; omega)
        (by intro w hw; have := hd w hw; have := (prop v hv).1; omega)
  have hright : ∑ w ∈ right, 1 / |(v : ℝ) - w| ≤ (harmonic ⌊V⌋₊ : ℝ) / 2 := by
    let d := fun w => w / 2 - v / 2
    have hd (w : ℕ) (hw : w ∈ right) : 2 * d w + v = w := by
      obtain ⟨hJw, hlt⟩ := Finset.mem_filter.mp hw
      have := oddRep w hJw
      have := oddRep v hv
      dsimp [d]
      omega
    calc
      _ = ∑ w ∈ right, 1 / (2 * (d w : ℝ)) := by
        apply Finset.sum_congr rfl
        intro w hw
        have H : 2 * (d w : ℝ) + v = w := by exact_mod_cast hd w hw
        rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) (d w)] : (v : ℝ) - w ≤ 0)]
        congr 1
        linarith
      _ ≤ _ := halfHarmonic d (by intro w hw z hz eq; have := hd w hw; have := hd z hz; omega)
        (by intro w hw; have := hd w hw; have := (prop w (Finset.mem_filter.mp hw).1).1; omega)
  have htotal := Finset.sum_filter_add_sum_filter_not J (fun w => w ≤ v)
    (fun w => 1 / |(v : ℝ) - w|)
  change (∑ w ∈ left, _) + (∑ w ∈ right, _) = _ at htotal
  linarith [harmonic_floor_le_one_add_log V (by linarith)]

end LegendreP2.Proofs.G18

