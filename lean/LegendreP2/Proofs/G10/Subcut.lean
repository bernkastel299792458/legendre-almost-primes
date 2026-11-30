import LegendreP2.Proofs.G10.TerminalHybrid
import LegendreP2.Proofs.G10.Depends

/-! R23, R1 `audit_hybrid` §2. Moving the sieve cutoff to the first
prime preserves the ratio estimate. Its label lies above the child top
and below the parent top, with the right endpoint strict off v=1. -/

noncomputable section
open Set Finset LegendreP2.Skeleton
namespace LegendreP2.Proofs.G10

theorem euler_after_prime {z : ℝ} {p : ℕ} (hp : p ∈ oddPrimes z) :
    oddEuler z ≤ oddEuler p * (1-1/(p:ℝ)) := by
  have hsub : insert p (oddPrimes p) ⊆ oddPrimes z := by
    apply Finset.insert_subset hp
    rw [← filter_oddPrimes z p hp]
    exact filter_subset _ _
  have hmem : p ∉ oddPrimes p := fun h => ((mem_oddPrimes_iff _ _).mp h).1.false
  have h : (∑ q ∈ insert p (oddPrimes p), oddEuler q/q) ≤
      ∑ q ∈ oddPrimes z, oddEuler q/q :=
    sum_le_sum_of_subset_of_nonneg hsub fun q _ _ =>
      div_nonneg (euler_positive q).le (Nat.cast_nonneg q)
  rw [sum_insert hmem, euler_jump_sum, euler_jump_sum] at h
  linarith only [h, (by ring : oddEuler p * (1-1/(p:ℝ)) = oddEuler p - oddEuler p/p)]

private theorem cap_at_min {c B z : ℝ} (hB : 3 ≤ B)
    (hg : B < z → c = Real.log B * oddEuler B) :
    c / oddEuler (min B z) ≤ tagTop c B z := by
  by_cases h : z ≤ B
  · simp [tagTop, h]
  · have hbz := lt_of_not_ge h
    have hb₀ : 0 < B := by linarith
    simp [tagTop, h, min_eq_left hbz.le, hg hbz, (euler_positive B).ne',
      (Real.log_lt_log hb₀ hbz).le]

private theorem atom_child_top {c B z : ℝ} {p : ℕ} (hp : p ∈ oddPrimes z)
    (hg : B < z → c = Real.log B * oddEuler B) (hb : B ≤ p) :
    tagTop c B p = Real.log p := by
  rcases hb.lt_or_eq with h|h
  · simp [tagTop, h.not_ge]
  · subst B
    have hpz := ((mem_oddPrimes_iff _ _).mp hp).1
    simp [tagTop, hg hpz, (euler_positive p).ne']

/-- Bounds for the first label, including the endpoint v=1 present in the
skeleton's interval integral. At v<1 the upper bound is strict. -/
theorem labelValue_bounds {c B z v : ℝ} {p : ℕ} (hc : 0 < c) (hB : 3 ≤ B)
    (hg : B < z → c = Real.log B * oddEuler B) (hp : p ∈ oddPrimes z)
    (hv : v ∈ Ioc (0:ℝ) 1) :
    tagTop c B p ≤ drawTag c B p v ∧ drawTag c B p v ≤ tagTop c B z ∧
      (v < 1 → drawTag c B p v < tagTop c B z) := by
  obtain ⟨hpz,hprime,hp₂⟩ := (mem_oddPrimes_iff z p).mp hp
  have hpos : 0 < (p:ℝ) := by exact_mod_cast hprime.pos
  have hone : 1 < (p:ℝ) := by exact_mod_cast (show 1 < p by omega)
  by_cases hlo : (p:ℝ) < B
  · have hp' := (mem_oddPrimes_iff (min B z) p).mpr ⟨lt_min hlo hpz,hprime,hp₂⟩
    have hV := euler_positive (p:ℝ)
    have hcut := euler_positive (min B z)
    have hafter := euler_after_prime hp'
    have hvden : 0 < 1-v/p := sub_pos.mpr ((div_lt_one hpos).mpr (hv.2.trans_lt hone))
    have hd : oddEuler (min B z) ≤ oddEuler p * (1-v/p) := by
      apply hafter.trans
      apply mul_le_mul_of_nonneg_left _ hV.le
      exact sub_le_sub_left (div_le_div_of_nonneg_right hv.2 hpos.le) 1
    simp only [tagTop, ite_eq_left hlo.le, drawTag, ite_eq_left hlo]
    refine ⟨le_div_self (div_nonneg hc.le hV.le) hvden
      (sub_le_self _ (div_nonneg hv.1.le hpos.le)), ?_, ?_⟩
    · rw [div_div]
      exact (div_le_div_of_nonneg_left hc.le hcut hd).trans (cap_at_min hB hg)
    · intro hv₁
      rw [div_div]
      have hlt : oddEuler (min B z) < oddEuler p * (1-v/p) := by
        apply hafter.trans_lt
        apply mul_lt_mul_of_pos_left _ hV
        exact sub_lt_sub_left (div_lt_div_of_pos_right hv₁ hpos) 1
      exact (div_lt_div_of_pos_left hc hcut hlt).trans_le (cap_at_min hB hg)
  · have hb := le_of_not_gt hlo
    have hzB := (hb.trans_lt hpz).not_ge
    rw [atom_child_top hp hg hb]
    simp [drawTag, hlo, tagTop, hzB, (Real.log_lt_log hpos hpz).le, Real.log_lt_log hpos hpz]

/-- The continuous ratio estimate works at every endpoint and for every K ≥ 1. -/
theorem continuous_positiveRatio {c K : ℝ} (hc : 0 < c) (hK : 1 ≤ K) (top : ℝ) :
    PositiveRatio (fun t => min 1 (c/t)) K top := by
  intro u v hu huv _
  have hv := hu.trans_le huv
  have hW : 0 < min 1 (c/v) := lt_min zero_lt_one (div_pos hc hv)
  refine ⟨hW, ?_⟩
  have h1 : min 1 (c/u) ≤ (v/u)*min 1 (c/v) := by
    rcases le_total (c/v) 1 with h|h
    · rw [min_eq_right h]
      calc
        _ ≤ c/u := min_le_right _ _
        _ = (v/u)*(c/v) := by field_simp
    · rw [min_eq_left h, mul_one]
      exact (min_le_left _ _).trans ((one_le_div hu).mpr huv)
  exact h1.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (div_nonneg hv.le hu.le) hK) hW.le)

/-- Each child cutoff inherits the hypothesis of R23, including a child
in the continuous region of a mixed parent. -/
theorem positiveRatio_subcut {c B z K : ℝ} {p : ℕ} (hp : p ∈ oddPrimes z)
    (hc : 0 < c) (hK : 1 ≤ K)
    (h : PositiveRatio (if z ≤ B then fun t => min 1 (c/t) else tagPotential c B)
      K (tagTop c B z)) :
    PositiveRatio (if (p:ℝ) ≤ B then fun t => min 1 (c/t) else tagPotential c B)
      K (tagTop c B p) := by
  by_cases hpb : (p:ℝ) ≤ B
  · simpa only [ite_eq_left hpb] using continuous_positiveRatio hc hK (tagTop c B p)
  · obtain ⟨hpz,hp',_⟩ := (mem_oddPrimes_iff _ _).mp hp
    have hbz := ((lt_of_not_ge hpb).trans hpz).not_ge
    simp only [ite_eq_right hpb, ite_eq_right hbz, tagTop] at h ⊢
    intro u v hu huv hv
    have hp₀ : 0 < (p:ℝ) := by exact_mod_cast hp'.pos
    exact h u v hu huv (hv.trans (Real.log_lt_log hp₀ hpz).le)

end LegendreP2.Proofs.G10
