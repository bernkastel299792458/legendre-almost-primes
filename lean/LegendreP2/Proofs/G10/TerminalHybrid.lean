import LegendreP2.Proofs.G10.TagMass

/-! R23, R1 `audit_hybrid` §2. The terminal coordinate has Euler-weighted
mass on continuous label boxes and point masses at the remaining prime logs.
The inclusive tail formula computes both types at arbitrary real cutoffs. -/

noncomputable section
open Finset MeasureTheory
open LegendreP2.Skeleton
namespace LegendreP2.Proofs.G10

def terminalAt (c B a : ℝ) (p : ℕ) : ℝ :=
  if (p : ℝ) < B then
    ∫ v in (0 : ℝ)..1, if a ≤ (c/oddEuler p)/(1-v/p) then oddEuler p/p else 0
  else if a ≤ Real.log p then oddEuler p/p else 0

private theorem sum_before (z u : ℝ) (f : ℕ → ℝ) :
    (∑ p ∈ oddPrimes z, if (p : ℝ) < u then f p else 0) =
      ∑ p ∈ oddPrimes (min z u), f p := by
  rw [← sum_filter]
  have h : (oddPrimes z).filter (fun p : ℕ => (p : ℝ) < u) = oddPrimes (min z u) := by
    ext p
    simp only [mem_filter, mem_oddPrimes_iff, lt_min_iff]
    tauto
  rw [h]

/-- The total mass of the Euler jumps strictly below any real cutoff. -/
theorem euler_jump_sum (z : ℝ) :
    (∑ p ∈ oddPrimes z, oddEuler p / p) = 1 - oddEuler z := by
  calc
    _ = ∑ p ∈ oddPrimes z,
          (let V := ∏ q ∈ (oddPrimes z).filter (· < p), (1-1/(q:ℝ))
           V - V*(1-1/(p:ℝ))) := by
      apply sum_congr rfl
      intro p hp
      simp only [filter_oddPrimes z p hp, oddEuler]
      ring
    _ = _ := telescope (oddPrimes z) (fun q => 1-1/q) id

theorem euler_le_one (z : ℝ) : oddEuler z ≤ 1 := by
  have h : 0 ≤ ∑ p ∈ oddPrimes z, oddEuler p / p :=
    sum_nonneg fun p _ => div_nonneg (euler_positive p).le (Nat.cast_nonneg p)
  rw [euler_jump_sum] at h
  linarith

private theorem terminal_tail_raw (c B z a : ℝ) (ha : 0 < a) :
    (∑ p ∈ oddPrimes z, terminalAt c B a p) =
      (min 1 (c/a) - min (oddEuler (min z B)) (c/a)) +
        (oddEuler (min z (max B (Real.exp a))) - oddEuler z) := by
  let C (p : ℕ) := ∫ v in (0:ℝ)..1, if a ≤ (c/oddEuler p)/(1-v/p) then oddEuler p/p else 0
  let w (p : ℕ) := oddEuler p / p
  have hs : (∑ p ∈ oddPrimes z, terminalAt c B a p) =
      ∑ p ∈ oddPrimes z, ((if (p:ℝ) < B then C p else 0) +
        (w p - if (p:ℝ) < max B (Real.exp a) then w p else 0)) := by
    apply sum_congr rfl
    intro p hp
    have hp₀ : 0 < (p:ℝ) := by
      exact_mod_cast ((mem_oddPrimes_iff z p).mp hp).2.1.pos
    by_cases hlo : (p:ℝ) < B
    · simp [terminalAt, hlo, lt_of_lt_of_le hlo (le_max_left B (Real.exp a)), C]
    · by_cases hit : a ≤ Real.log p
      · have hn : ¬ (p:ℝ) < Real.exp a := fun h => hit.not_gt ((Real.log_lt_iff_lt_exp hp₀).mpr h)
        simp [terminalAt, hlo, hit, lt_max_iff, hn, w]
      · have hy : (p:ℝ) < Real.exp a := (Real.log_lt_iff_lt_exp hp₀).mp (lt_of_not_ge hit)
        simp [terminalAt, hlo, hit, lt_max_iff, hy]
  rw [hs, sum_add_distrib, sum_sub_distrib, sum_before, sum_before]
  change (∑ p ∈ oddPrimes (min z B), ∫ v in (0:ℝ)..1,
    if a ≤ (c/oddEuler p)/(1-v/p) then oddEuler p/p else 0) +
    ((∑ p ∈ oddPrimes z, oddEuler p/p) -
      (∑ p ∈ oddPrimes (min z (max B (Real.exp a))), oddEuler p/p)) = _
  rw [continuous_terminal_sum _ _ _ ha, euler_jump_sum, euler_jump_sum]
  ring

/-- Half-open terminal mass. Equality at the lower threshold includes an
atom, and equality at the sieve top leaves an empty tail. -/
theorem terminal_tail (c B z a : ℝ) (hc : 0 < c) (hB : 3 ≤ B)
    (hglue : B < z → c = Real.log B * oddEuler B) (ha : 0 < a) :
    (∑ p ∈ oddPrimes z, terminalAt c B a p) =
      if a < tagTop c B z then
        (if z ≤ B then fun t => min 1 (c/t) else tagPotential c B) a - oddEuler z
      else 0 := by
  rw [terminal_tail_raw c B z a ha]
  by_cases hzb : z ≤ B
  · have hzmax := hzb.trans (le_max_left B (Real.exp a))
    simp only [tagTop, if_pos hzb, min_eq_left hzb, min_eq_left hzmax, sub_self, add_zero]
    have hcut : a < c / oddEuler z ↔ oddEuler z < c/a := by
      rw [lt_div_iff₀ (euler_positive z), lt_div_iff₀ ha, mul_comm a]
    by_cases h : a < c / oddEuler z
    · rw [if_pos h, min_eq_left (hcut.mp h).le]
    · have hle := le_of_not_gt (mt hcut.mpr h)
      rw [if_neg h, min_eq_right hle, min_eq_right (hle.trans (euler_le_one z)), sub_self]
  · have hbz := lt_of_not_ge hzb
    have hB₀ : 0 < B := by linarith
    have hz₀ : 0 < z := hB₀.trans hbz
    have hlog := Real.log_lt_log hB₀ hbz
    have hgl := hglue hbz
    have hV := euler_positive B
    simp only [tagTop, if_neg hzb, min_eq_right hbz.le, tagPotential]
    by_cases hlo : a < Real.log B
    · have he := (Real.lt_log_iff_exp_lt hB₀).mp hlo
      have hle : oddEuler B ≤ c/a := (le_div_iff₀ ha).mpr (by
        rw [hgl, mul_comm (oddEuler B)]; exact mul_le_mul_of_nonneg_right hlo.le hV.le)
      rw [if_pos (hlo.trans hlog), if_pos hlo, max_eq_left he.le, min_eq_right hbz.le,
        min_eq_left hle]
      ring
    · have he := (Real.log_le_iff_le_exp hB₀).mp (le_of_not_gt hlo)
      have hle : c/a ≤ oddEuler B := (div_le_iff₀ ha).mpr (by
        rw [hgl, mul_comm (oddEuler B)]; exact mul_le_mul_of_nonneg_right (le_of_not_gt hlo) hV.le)
      rw [max_eq_right he, min_eq_right hle, min_eq_right (hle.trans (euler_le_one B)),
        sub_self, zero_add]
      by_cases hz : a < Real.log z
      · rw [if_pos hz, if_neg hlo, min_eq_right ((Real.lt_log_iff_exp_lt hz₀).mp hz).le]
      · rw [if_neg hz, min_eq_left ((Real.log_le_iff_le_exp hz₀).mp (le_of_not_gt hz)), sub_self]

/-- At the actual top the comparison potential agrees with the sieve's Euler product. -/
theorem potential_at_top (c B z : ℝ) (hc : 0 < c) (hB : 3 ≤ B) :
    (if z ≤ B then fun t => min 1 (c/t) else tagPotential c B) (tagTop c B z) =
      oddEuler z := by
  by_cases h : z ≤ B
  · simp only [if_pos h, tagTop]
    have hdiv : c / (c / oddEuler z) = oddEuler z := by
      field_simp [hc.ne', (euler_positive z).ne']
    rw [hdiv, min_eq_right (euler_le_one z)]
  · have hbz := lt_of_not_ge h
    have hb₀ : 0 < B := by linarith
    have hz₀ := hb₀.trans hbz
    simp [h, tagTop, tagPotential, (Real.log_lt_log hb₀ hbz).not_gt, Real.exp_log hz₀]

/-- Difference of the inclusive tails gives the mass of the half-open
interval [a,b), including when its upper endpoint is the sieve top. -/
theorem terminal_interval (c B z a b : ℝ) (hc : 0 < c) (hB : 3 ≤ B)
    (hglue : B < z → c = Real.log B * oddEuler B)
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ tagTop c B z) :
    (∑ p ∈ oddPrimes z, (terminalAt c B a p - terminalAt c B b p)) =
      (if z ≤ B then fun t => min 1 (c/t) else tagPotential c B) a -
      (if z ≤ B then fun t => min 1 (c/t) else tagPotential c B) b := by
  let W := if z ≤ B then fun t => min 1 (c/t) else tagPotential c B
  have htail (t : ℝ) (ht : 0 < t) (htop : t ≤ tagTop c B z) :
      (∑ p ∈ oddPrimes z, terminalAt c B t p) = W t - oddEuler z := by
    rw [terminal_tail c B z t hc hB hglue ht]
    rcases htop.lt_or_eq with h | rfl
    · rw [if_pos h]
    · rw [if_neg (lt_irrefl _)]
      simp [W, potential_at_top c B z hc hB]
  rw [sum_sub_distrib, htail a ha (hab.trans hb), htail b (ha.trans_le hab) hb]
  change (W a - oddEuler z) - (W b - oddEuler z) = W a - W b
  ring

end LegendreP2.Proofs.G10
