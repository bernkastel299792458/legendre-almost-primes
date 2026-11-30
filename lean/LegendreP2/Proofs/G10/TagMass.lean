import LegendreP2.Skeleton.SieveRosser

/-! R23, R1 audit_hybrid §§1–2. The continuous terminal coordinate and the
telescoping Euler product give the cumulative mass at an inclusive threshold. -/

noncomputable section
open MeasureTheory Finset Set
namespace LegendreP2.Proofs.G10
open LegendreP2.Skeleton

private theorem integral_tail (r w : ℝ) :
    (∫ v in (0 : ℝ)..1, if r ≤ v then w else 0) =
      max (1 - max 0 r) 0 * w := by
  have hi : Set.Icc (0 : ℝ) 1 ∩ Set.Ici r = Set.Icc (max 0 r) 1 := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici, max_le_iff]
    tauto
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  calc
    _ = ∫ v in Set.Icc (0 : ℝ) 1, (Set.Ici r).indicator (fun _ => w) v := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro v _
      simp [Set.indicator]
    _ = _ := by
      rw [setIntegral_indicator measurableSet_Ici, hi, setIntegral_const,
        Real.volume_real_Icc, smul_eq_mul]

/-- The terminal mass in one continuous prime interval equals the drop of the
potential across that interval, clipped at the failure threshold. -/
theorem terminal_coordinate (c a V p : ℝ) (ha : 0 < a) (hV : 0 < V) (hp : 1 < p) :
    (∫ v in (0 : ℝ)..1, if a ≤ (c/V)/(1-v/p) then V/p else 0) =
      min V (c/a) - min (V*(1-1/p)) (c/a) := by
  have hp' : 0 < p := by linarith
  let w := V/p
  have hw : 0 < w := div_pos hV hp'
  let r := (V-c/a)/w
  have hr : r*w = V-c/a := div_mul_cancel₀ _ hw.ne'
  have hVw : V*(1-1/p) = V-w := by dsimp [w]; ring
  calc
    _ = ∫ v in (0 : ℝ)..1, if r ≤ v then w else 0 := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [Set.uIcc_of_le zero_le_one] at hv
      have hden : 0 < 1-v/p := by
        have := (div_lt_one hp').2 (lt_of_le_of_lt hv.2 hp)
        linarith
      have hh : a ≤ c/V / (1-v/p) ↔ r ≤ v := by
        have he : a*(1-v/p)*V = (V-v*w)*a := by dsimp [w]; ring
        rw [le_div_iff₀ hden, le_div_iff₀ hV, he, ← le_div_iff₀ ha]
        dsimp only [r]
        rw [div_le_iff₀ hw]
        constructor <;> intro h <;> linarith
      simp only [hh, w]
    _ = _ := by
      rw [integral_tail, hVw]
      by_cases h0 : r ≤ 0
      · have h : V ≤ c/a := by nlinarith [mul_nonpos_of_nonpos_of_nonneg h0 hw.le]
        rw [max_eq_left h0, min_eq_left h, min_eq_left (by linarith)]
        norm_num
      · have h0' : 0 ≤ r := le_of_not_ge h0
        rw [max_eq_right h0']
        by_cases h1 : r ≤ 1
        · have hlo : V-w ≤ c/a := by nlinarith [mul_le_mul_of_nonneg_right h1 hw.le]
          have hhi : c/a ≤ V := by nlinarith [mul_nonneg h0' hw.le]
          rw [max_eq_left (by linarith), min_eq_right hhi, min_eq_left hlo]
          nlinarith
        · have hlo : c/a ≤ V-w := by nlinarith [mul_le_mul_of_nonneg_right (le_of_not_ge h1) hw.le]
          rw [max_eq_right (by linarith), min_eq_right (by linarith), min_eq_right hlo]
          ring

theorem telescope (P : Finset ℕ) (f F : ℝ → ℝ) :
    (∑ p ∈ P, let V := ∏ q ∈ P.filter (· < p), f q
              F V - F (V*f p)) = F 1 - F (∏ p ∈ P, f p) := by
  induction P using Finset.induction_on_max with
  | empty => simp
  | insert p P hmax ih =>
    have hnot : p ∉ P := fun h => (lt_irrefl p) (hmax p h)
    rw [Finset.sum_insert hnot, Finset.prod_insert hnot, Finset.filter_insert]
    simp only [lt_irrefl, if_false]
    have hfilter : P.filter (· < p) = P := Finset.filter_true_of_mem hmax
    rw [hfilter]
    have hchange (q : ℕ) (hq : q ∈ P) : (insert p P).filter (· < q) = P.filter (· < q) := by
      simp [Finset.filter_insert, (hmax q hq).not_gt]
    have hsum :
        (∑ q ∈ P, let V := ∏ r ∈ (insert p P).filter (· < q), f r; F V - F (V*f q)) =
          ∑ q ∈ P, let V := ∏ r ∈ P.filter (· < q), f r; F V - F (V*f q) := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [hchange q hq]
    rw [hsum, ih, mul_comm (f p)]
    ring

theorem mem_oddPrimes_iff (z : ℝ) (p : ℕ) :
    p ∈ oddPrimes z ↔ (p : ℝ) < z ∧ p.Prime ∧ 2 < p := by
  simp [oddPrimes, Nat.lt_ceil]

theorem filter_oddPrimes (z : ℝ) (p : ℕ) (hp : p ∈ oddPrimes z) :
    (oddPrimes z).filter (· < p) = oddPrimes p := by
  ext q
  rw [Finset.mem_filter, mem_oddPrimes_iff, mem_oddPrimes_iff, Nat.cast_lt]
  have hlt := ((mem_oddPrimes_iff z p).mp hp).1
  constructor
  · rintro ⟨⟨_, hq⟩, hqp⟩
    exact ⟨hqp, hq⟩
  · rintro ⟨hqp, hq⟩
    exact ⟨⟨lt_trans (by exact_mod_cast hqp) hlt, hq⟩, hqp⟩

theorem euler_positive (z : ℝ) : 0 < oddEuler z := by
  apply Finset.prod_pos
  intro p hp
  have h : (1 : ℝ) < p := by
    exact_mod_cast (show 1 < p by have := ((mem_oddPrimes_iff z p).mp hp).2.2; omega)
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr h)

/-- The first-failure mass for continuous terminal labels, at an inclusive
lower threshold. The formula holds for any real prime cutoff. -/
theorem continuous_terminal_sum (z c a : ℝ) (ha : 0 < a) :
    (∑ p ∈ oddPrimes z, ∫ v in (0 : ℝ)..1,
      if a ≤ (c/oddEuler p)/(1-v/p) then oddEuler p / p else 0) =
      min 1 (c/a) - min (oddEuler z) (c/a) := by
  calc
    _ = ∑ p ∈ oddPrimes z,
          (let V := ∏ q ∈ (oddPrimes z).filter (· < p), (1-1/(q:ℝ))
           min V (c/a) - min (V*(1-1/(p:ℝ))) (c/a)) := by
      apply Finset.sum_congr rfl
      intro p hp
      have h : (1:ℝ) < p := by
        exact_mod_cast (show 1 < p by have := ((mem_oddPrimes_iff z p).mp hp).2.2; omega)
      simpa only [filter_oddPrimes z p hp, oddEuler] using
        terminal_coordinate c a (oddEuler p) p ha (euler_positive p) h
    _ = _ := telescope (oddPrimes z) (fun q => 1-1/q) (fun V => min V (c/a))

/-- The normalized layer-one estimate for arbitrary all-continuous prime
cutoff; its upper bound is R23's actual recursive loss function. -/
theorem continuous_terminal_le_layer (z c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    (∑ p ∈ oddPrimes z, ∫ v in (0:ℝ)..1,
      if d / 3 ≤ (c/oddEuler p)/(1-v/p) then oddEuler p / p else 0) ≤
      oddEuler z * lossLayer 1 1 (d / (c/oddEuler z)) := by
  rw [continuous_terminal_sum z c (d/3) (by positivity)]
  let V := oddEuler z
  have hV : 0 < V := euler_positive z
  change min 1 (c / (d/3)) - min V (c / (d/3)) ≤ V * (if d/(c/V) < 3 then 3*1/(d/(c/V))-1 else 0)
  have hcV : 0 < c/V := div_pos hc hV
  by_cases hs : d/(c/V) < 3
  · have hcut : V ≤ c/(d/3) := by
      have hh := (div_lt_iff₀ hcV).1 hs
      apply (le_div_iff₀ (by positivity)).2
      field_simp at hh
      linarith
    rw [if_pos hs, min_eq_left hcut]
    have hh : V * (3 * 1/(d/(c/V)) - 1) = c/(d/3)-V := by field_simp <;> ring
    rw [hh]
    exact sub_le_sub_right (min_le_right _ _) _
  · have hcut : c/(d/3) ≤ V := by
      have hh := (le_div_iff₀ hcV).1 (le_of_not_gt hs)
      apply (div_le_iff₀ (by positivity)).2
      field_simp at hh
      linarith
    rw [if_neg hs, min_eq_right hcut, mul_zero]
    exact sub_nonpos.mpr (min_le_right _ _)

end LegendreP2.Proofs.G10

