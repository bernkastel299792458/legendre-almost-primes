import LegendreP2.Skeleton.SieveSquare

/-! F2a. Residue counts in a square window, averaged over translations.
This formalizes the odd-lattice count of S5 MAIN_S5 and the opening
trapezoid construction in S8 SMOOTH_PROOF. -/
noncomputable section

open Finset MeasureTheory LegendreP2.Skeleton

namespace LegendreP2.Proofs.G16

private theorem translate_count (n d r : ℕ) (hd : 0 < d) (hr : r < d)
    {u v : ℝ} (hleft : (n : ℝ)^2 ≤ u) (huv : u ≤ v)
    (hright : v ≤ (n : ℝ)^2 + 2*n) :
    (∑ m ∈ (squareWindow n).filter (fun m => m % d = r),
      if u < (m : ℝ) ∧ (m : ℝ) ≤ v then (1 : ℝ) else 0) =
    (v-u)/d + ((Int.fract (u/d + -(r:ℝ)/d) - 1/2) -
      (Int.fract (v/d + -(r:ℝ)/d) - 1/2)) := by
  classical
  let L := (u-(r:ℝ))/d
  let U := (v-(r:ℝ))/d
  let S := (squareWindow n).filter fun m => m % d = r
  let T := S.filter fun m : ℕ => u < (m:ℝ) ∧ (m:ℝ) ≤ v
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hLU : L ≤ U := div_le_div_of_nonneg_right (sub_le_sub_right huv _) hd'.le
  have hknot (k : ℤ) : k ∈ Finset.Ioc ⌊L⌋ ⌊U⌋ ↔
      u < (r:ℝ) + (d:ℝ) * k ∧ (r:ℝ) + (d:ℝ) * k ≤ v := by
    rw [Finset.mem_Ioc, Int.floor_lt, Int.le_floor]
    dsimp [L, U]
    rw [div_lt_iff₀ hd', le_div_iff₀ hd']
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hmem (m : ℕ) : m ∈ T ↔ m % d = r ∧ u < (m:ℝ) ∧ (m:ℝ) ≤ v := by
    simp only [T, S, Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.1.2, h.2⟩
    · rintro ⟨hm, h₁, h₂⟩
      refine ⟨⟨Finset.mem_Ioo.mpr ⟨?_, (window_end n m).mpr ?_⟩, hm⟩, h₁, h₂⟩
      · exact_mod_cast (hleft.trans_lt h₁)
      · exact_mod_cast h₂.trans hright
  have decomp (m : ℕ) (hm : m % d = r) : r + d * (m / d) = m := by
    simpa only [hm] using Nat.mod_add_div m d
  have hc : T.card = (Finset.Ioc ⌊L⌋ ⌊U⌋).card := by
    apply Finset.card_bij (fun m _ => ((m / d : ℕ) : ℤ))
    · intro m hm
      rcases (hmem m).mp hm with ⟨hrm, h₁, h₂⟩
      have he : (r:ℝ) + (d:ℝ) * ((m/d : ℕ):ℝ) = m := by exact_mod_cast decomp m hrm
      exact (hknot _).mpr (by simpa only [Int.cast_natCast, he] using And.intro h₁ h₂)
    · intro m hm m' hm' he
      have he' : m / d = m' / d := by exact_mod_cast he
      have h₁ := decomp m ((hmem m).mp hm).1
      have h₂ := decomp m' ((hmem m').mp hm').1
      rw [he'] at h₁
      exact h₁.symm.trans h₂
    · intro k hk
      rcases (hknot k).mp hk with ⟨hk₁, hk₂⟩
      have hk₀ : 0 ≤ k := by
        by_contra! h
        have hi : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        have hrd : (r:ℝ) < d := by exact_mod_cast hr
        nlinarith [sq_nonneg (n:ℝ), mul_le_mul_of_nonneg_left hi hd'.le]
      have he : ((k.toNat:ℕ):ℝ) = (k:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk₀
      refine ⟨r + d * k.toNat, (hmem _).mpr ⟨?_, ?_, ?_⟩, ?_⟩
      · simp [Nat.mod_eq_of_lt hr]
      · simpa only [Nat.cast_add, Nat.cast_mul, he] using hk₁
      · simpa only [Nat.cast_add, Nat.cast_mul, he] using hk₂
      · simp [Nat.add_mul_div_left, hd, Nat.div_eq_of_lt hr, Int.toNat_of_nonneg hk₀]
  have hcast : (T.card : ℝ) = (⌊U⌋:ℝ) - (⌊L⌋:ℝ) := by
    rw [hc]
    exact_mod_cast Int.card_Ioc_of_le ⌊L⌋ ⌊U⌋ (Int.floor_mono hLU)
  have hcount : (∑ m ∈ S, if u < (m:ℝ) ∧ (m:ℝ) ≤ v then (1 : ℝ) else 0) =
      (T.card:ℝ) := by simp [T]
  rw [hcount, hcast, show u/d + -(r:ℝ)/d = L by dsimp [L]; ring,
    show v/d + -(r:ℝ)/d = U by dsimp [U]; ring,
    show (v-u)/d = U-L by dsimp [U,L]; ring]
  linarith [Int.floor_add_fract U, Int.floor_add_fract L]

/-- The half-open shifts for which the translated interval contains a fixed point. -/
private def shiftHit (x A : ℝ) (m : ℕ) : ℝ → ℝ :=
  (Set.Ico ((m:ℝ)-x-A) ((m:ℝ)-x)).indicator (fun _ => 1)

private theorem shiftHit_value (x A s : ℝ) (m : ℕ) :
    shiftHit x A m s = if x+s < (m:ℝ) ∧ (m:ℝ) ≤ x+s+A then 1 else 0 := by
  simp only [shiftHit, Set.indicator_apply, Set.mem_Ico]
  have he : ((m:ℝ)-x-A ≤ s ∧ s < (m:ℝ)-x) ↔ (x+s < m ∧ (m:ℝ) ≤ x+s+A) := by
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  simp only [he]

private theorem shiftHit_integrable (x A B : ℝ) (m : ℕ) :
    IntervalIntegrable (shiftHit x A m) volume 0 B := by
  apply intervalIntegrable_iff.mpr
  have hc : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 0 B := intervalIntegrable_const
  exact hc.def'.integrable.indicator measurableSet_Ico

private theorem shiftHit_integral (x A B : ℝ) (hB : 0 ≤ B) (m : ℕ) :
    (∫ s in (0:ℝ)..B, shiftHit x A m s) =
      max (min B ((m:ℝ)-x) - max 0 ((m:ℝ)-x-A)) 0 := by
  rw [intervalIntegral.integral_of_le hB, ← integral_Ico_eq_integral_Ioc]
  simp only [shiftHit, setIntegral_indicator measurableSet_Ico, Set.Ico_inter_Ico,
    setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ico]

theorem residue_mass (n d r : ℕ) (δ : ℝ) (hn : 0 < n) (hd : 0 < d) (hr : r < d)
    (hδ : 0 ≤ δ ∧ δ ≤ 1/2) :
    weightedTotal n δ (fun m => if m % d = r then 1 else 0) =
      (1-δ)*(2*n)/d + latticeError ((n:ℝ)^2) (2*n) d (-(r:ℝ)/d) δ := by
  classical
  let x := (n:ℝ)^2
  let h := 2*(n:ℝ)
  let S := (squareWindow n).filter fun m => m % d = r
  have hh : 0 < h := by dsimp [h]; positivity
  have hw : weightedTotal n δ (fun m => if m % d = r then 1 else 0) =
      ∑ m ∈ S, windowWeight n δ m := by
    simp [weightedTotal, S, Finset.sum_filter, mul_ite]
  rw [hw]
  by_cases hz : δ = 0
  · subst δ
    have hm (m : ℕ) (hs : m ∈ S) :
        x < (m:ℝ) ∧ (m:ℝ) ≤ x+h := by
      have hm := Finset.mem_Ioo.mp (Finset.mem_filter.mp hs).1
      dsimp [x, h]
      exact ⟨by exact_mod_cast hm.1, by exact_mod_cast (window_end n m).mp hm.2⟩
    have hc := translate_count n d r hd hr (u := x) (v := x+h)
      le_rfl (by linarith) le_rfl
    calc
      (∑ m ∈ S, windowWeight n 0 m) =
          ∑ m ∈ S, if x < (m:ℝ) ∧ (m:ℝ) ≤ x+h then (1:ℝ) else 0 := by
            apply Finset.sum_congr rfl
            intro m hs
            simp [windowWeight, (Finset.mem_filter.mp hs).1, hm m hs]
      _ = _ := by simpa [latticeError, S, x, h] using hc
  · let B := δ*h
    let A := (1-δ)*h
    have hB : 0 < B := mul_pos (lt_of_le_of_ne hδ.1 (Ne.symm hz)) hh
    have hA : 0 ≤ A := mul_nonneg (by linarith [hδ.2]) hh.le
    have hAB : A+B=h := by dsimp [A,B]; ring
    have hsum (s : ℝ) (hs : s ∈ Set.Icc 0 B) :
        (∑ m ∈ S, shiftHit x A m s) =
          A/d + ((Int.fract ((x+s)/d + -(r:ℝ)/d) - 1/2) -
            (Int.fract ((x+s+A)/d + -(r:ℝ)/d) - 1/2)) := by
      simp_rw [shiftHit_value]
      have hc := translate_count n d r hd hr (u := x+s) (v := x+s+A)
        (by change x ≤ x+s; linarith [hs.1]) (by linarith)
        (by change x+s+A ≤ x+h; linarith [hs.2])
      simpa only [add_sub_cancel_left] using hc
    have hi (m : ℕ) (_hm : m ∈ S) := shiftHit_integrable x A B m
    have hiS : IntervalIntegrable (fun s => ∑ m ∈ S, shiftHit x A m s) volume 0 B :=
      intervalIntegrable_iff.mpr (integrable_finsetSum S (fun m hm => (hi m hm).def'))
    have he : (∫ s in (0:ℝ)..B,
        (Int.fract ((x+s)/d + -(r:ℝ)/d) - 1/2) -
        (Int.fract ((x+s+A)/d + -(r:ℝ)/d) - 1/2)) =
        (∑ m ∈ S, ∫ s in (0:ℝ)..B, shiftHit x A m s) - B * (A/d) := by
      calc
        _ = ∫ s in (0:ℝ)..B, (∑ m ∈ S, shiftHit x A m s) - A/d := by
          apply intervalIntegral.integral_congr
          intro s hs
          rw [Set.uIcc_of_le hB.le] at hs
          linarith [hsum s hs]
        _ = _ := by
          rw [intervalIntegral.integral_sub hiS
            intervalIntegrable_const, intervalIntegral.integral_finsetSum hi,
            intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hw' (m : ℕ) (hm : m ∈ S) :
        windowWeight n δ m = (∫ s in (0:ℝ)..B, shiftHit x A m s) / B := by
      rw [shiftHit_integral x A B hB.le m]
      simp only [windowWeight, ite_eq_left (Finset.mem_filter.mp hm).1, ite_eq_right hz]
      let z := min B ((m:ℝ)-x) - max 0 ((m:ℝ)-x-A)
      change max 0 (z / B) = max z 0 / B
      simpa only [zero_div, max_comm (0:ℝ)] using (max_div_div_right hB.le 0 z)
    change (∑ m ∈ S, windowWeight n δ m) = A/d + latticeError x h d (-(r:ℝ)/d) δ
    unfold latticeError
    simp only [ite_eq_right hz]
    change (∑ m ∈ S, windowWeight n δ m) = A/d +
      (∫ s in (0:ℝ)..B,
        (Int.fract ((x+s)/d + -(r:ℝ)/d) - 1/2) -
        (Int.fract ((x+s+A)/d + -(r:ℝ)/d) - 1/2)) / B
    rw [he, Finset.sum_congr rfl hw', ← Finset.sum_div]
    field_simp [hB.ne']
    ring

end LegendreP2.Proofs.G16
