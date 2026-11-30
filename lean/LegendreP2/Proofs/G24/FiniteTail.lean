import LegendreP2.Proofs.G24.WheelPeriod

/-! S9 PROOF §§5–6. Bound the reciprocal-square tail by an integer
telescoping sum and the wheel of modulus 30 by its complete periods. -/

namespace LegendreP2.Proofs.G24
open LegendreP2.Skeleton Finset

theorem primeSquareTail_le {P T : ℕ} (hP : 0 < P) :
    (∑ p ∈ (Nat.primesLE T).filter (P < ·), (1 : ℝ) / (p : ℝ)^2) ≤ 1 / (P : ℝ) := by
  let F (i : ℕ) : ℝ := 1 / ((P + i : ℕ) : ℝ)
  have mono (i : ℕ) : F (i+1) ≤ F i := by
    apply one_div_le_one_div_of_le
    · exact_mod_cast (show 0 < P+i by omega)
    · exact_mod_cast (show P+i ≤ P+(i+1) by omega)
  have term (x : ℝ) (hx : 0 < x) : 1 / (x+1)^2 ≤ 1/x - 1/(x+1) := by
    have h1 : 0 < x+1 := by linarith
    field_simp
    nlinarith
  calc
    _ ≤ ∑ i ∈ range T, (F i - F (i+1)) := by
      apply sum_le_sum_of_injOn (fun p => p-(P+1))
      · intro p hp q hq h
        have h1 := (mem_filter.mp hp).2
        have h2 := (mem_filter.mp hq).2
        dsimp at h
        omega
      · intro i hi
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
        have h1 := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).1
        have h2 := (mem_filter.mp hp).2
        apply mem_range.mpr
        omega
      · intro p hp
        let i := p-(P+1)
        have h1 := (mem_filter.mp hp).2
        have he : P+(i+1) = p := by dsimp [i]; omega
        change 1/(p:ℝ)^2 ≤ F i - F (i+1)
        rw [← he]
        dsimp only [F]
        rw [← Nat.add_assoc]
        push_cast
        exact term ((P:ℝ) + i) (by positivity)
      · intro i _ _
        exact sub_nonneg.mpr (mono i)
    _ = F 0 - F T := sum_range_sub' F T
    _ ≤ 1 / (P : ℝ) := by
      have h : 0 ≤ F T := by dsimp [F]; positivity
      simpa [F] using sub_le_self (F 0) h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem wheel30_residue :
    ∀ i : Fin 30, 30 * wheelCap 30 i ≤ 8 * (i:ℕ) + 60 := by decide +kernel

theorem wheelCap_thirty_le (B : ℕ) : (wheelCap 30 B : ℝ) ≤ (8/30:ℝ) * B + 2 := by
  have hb := wheelCap_period_bound 30 B (by decide)
  rw [show Nat.totient 30 = 8 by decide +kernel] at hb
  have hr := wheel30_residue ⟨B % 30, Nat.mod_lt _ (by decide)⟩
  change 30 * wheelCap 30 (B % 30) ≤ 8 * (B % 30) + 60 at hr
  have hd := Nat.mod_add_div B 30
  have h : 30 * wheelCap 30 B ≤ 8 * B + 60 := by omega
  have h' : 30 * (wheelCap 30 B : ℝ) ≤ 8 * (B:ℝ) + 60 := by exact_mod_cast h
  linarith

end LegendreP2.Proofs.G24
