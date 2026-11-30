import LegendreP2.Skeleton.SieveRosser
import LegendreP2.Interval.Tactic

/-! R25. Strict support of the tagged Rosser weights, S5 MAIN_S5 §1 and
S9 PROOF §4. The final tested prime leaves at most one smaller prime free. -/

noncomputable section
open Finset
open LegendreP2.Skeleton
namespace LegendreP2.Proofs.G11

private theorem peel (s : Finset ℕ) :
    s = ∅ ∨ ∃ p u, s = insert p u ∧ ∀ r ∈ u, p < r := by
  induction s using Finset.induction_on_min with
  | empty => exact Or.inl rfl
  | insert p u h _ => exact Or.inr ⟨p, u, rfl, h⟩

private theorem filter_min (p : ℕ) (u : Finset ℕ) (h : ∀ r ∈ u, p < r) :
    (insert p u).filter (p < ·) = u := by
  ext r
  simp only [Finset.mem_filter, Finset.mem_insert]
  grind

private theorem exp_three_tag {p : ℕ} {v : ℝ} (hp : 0 < p) (ht : Real.log p ≤ v) :
    (p : ℝ)^3 ≤ Real.exp (3*v) := by
  have he := Real.exp_le_exp.mpr (show 3 * Real.log p ≤ 3*v by linarith)
  have hc : 0 < (p : ℝ) := by exact_mod_cast hp
  calc
    (p : ℝ)^3 = Real.exp ((3 : ℕ) * Real.log p) := by
      rw [Real.exp_nat_mul, Real.exp_log hc]
    _ ≤ Real.exp (3*v) := he

private theorem euler_three : oddEuler 3 = 1 := by
  have h : oddPrimes 3 = ∅ := by
    rw [oddPrimes, show ⌈(3 : ℝ)⌉₊ = 3 by norm_num]
    decide
  simp [oddEuler, h]

private theorem euler_five : oddEuler 5 = 2 / 3 := by
  have h : oddPrimes 5 = {3} := by
    rw [oddPrimes, show ⌈(5 : ℝ)⌉₊ = 5 by norm_num]
    decide
  norm_num [oddEuler, h]

private theorem euler_seven : oddEuler 7 = 8 / 15 := by
  have h : oddPrimes 7 = {3, 5} := by
    rw [oddPrimes, show ⌈(7 : ℝ)⌉₊ = 7 by norm_num]
    decide
  norm_num [oddEuler, h]

set_option maxRecDepth 8000 in
private theorem cost_three : (3 : ℝ) < 10331/100000 * Real.exp (3 * (112288/100000)) := by
  interval_cert 32 16

set_option maxRecDepth 8000 in
private theorem cost_five : (15 : ℝ) < 10331/100000 * Real.exp (3 * (112288/100000 / (2/3))) := by
  interval_cert 32 16

set_option maxRecDepth 8000 in
private theorem cost_seven : (35 : ℝ) < 10331/100000 * Real.exp (3 * (112288/100000 / (8/15))) := by
  interval_cert 32 16

private theorem scale_exp {a v w : ℝ} (h : a < 10331/100000 * Real.exp (3*w)) (hw : w ≤ v) :
    a ≤ 0.10331 * Real.exp (3*v) := by
  have he := Real.exp_le_exp.mpr (show 3*w ≤ 3*v by linarith)
  linarith

private theorem final_prime_cost {p : ℕ} {v : ℝ}
    (hp : Nat.Prime p) (hodd : 2 < p) (ht : Real.log p ≤ v)
    (hs : p ≤ 7 → (1.12288:ℝ)/oddEuler p ≤ v) :
    (p : ℝ) ≤ 0.10331 * Real.exp (3*v) := by
  by_cases hp3 : p = 3
  · subst p
    apply scale_exp cost_three
    have hx := hs (by decide)
    rw [Nat.cast_ofNat, euler_three, div_one] at hx
    norm_num at hx ⊢
    exact hx
  · have hp5 : 5 ≤ p := by
      have h4 : p ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hp)
      omega
    have hp' : 5 ≤ (p : ℝ) := by exact_mod_cast hp5
    have hp2 : 25 ≤ (p : ℝ)^2 := by nlinarith [sq_nonneg ((p : ℝ)-5)]
    have hp3' : 25*(p : ℝ) ≤ (p : ℝ)^3 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hp2) (show 0 ≤ (p : ℝ) by positivity)]
    linarith [exp_three_tag hp.pos ht]

private theorem two_prime_cost {p q : ℕ} {v : ℝ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hodd : 2 < q) (hqp : q < p)
    (ht : Real.log p ≤ v) (hs : p ≤ 7 → (1.12288:ℝ)/oddEuler p ≤ v) :
    (q : ℝ)*p ≤ 0.10331 * Real.exp (3*v) := by
  have hsmall {r : ℕ} (hr : Nat.Prime r) (h : r < 11) :
      r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 := by
    interval_cases r <;> norm_num at *
  by_cases h11 : p < 11
  · obtain hp2 | hp3 | hp5 | hp7 := hsmall hp h11
    · omega
    · omega
    · subst p
      have hq3 : q = 3 := by rcases hsmall hq (by omega) with h | h | h | h <;> omega
      subst q
      have hv := hs (by decide)
      rw [Nat.cast_ofNat, euler_five] at hv
      convert scale_exp (v := v) cost_five (by convert hv using 1 <;> norm_num) using 1 <;> norm_num
    · subst p
      have hq5 : q ≤ 5 := by rcases hsmall hq (by omega) with h | h | h | h <;> omega
      have hv := hs (by decide)
      rw [Nat.cast_ofNat, euler_seven] at hv
      have he := scale_exp (v := v) cost_seven (by convert hv using 1 <;> norm_num)
      have hq' : (q : ℝ) ≤ 5 := by exact_mod_cast hq5
      norm_num only [Nat.cast_ofNat]
      linarith
  · have hp' : 11 ≤ (p : ℝ) := by exact_mod_cast (show 11 ≤ p by omega)
    have hq' : (q : ℝ) ≤ p := by exact_mod_cast hqp.le
    have hc : (q : ℝ)*p ≤ (p : ℝ)^2 := by nlinarith [mul_le_mul_of_nonneg_right hq' (by positivity : 0 ≤ (p : ℝ))]
    have hc' : 11*(p : ℝ)^2 ≤ (p : ℝ)^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hp') (sq_nonneg (p : ℝ))]
    linarith [exp_three_tag hp.pos ht, sq_nonneg (p : ℝ)]

private theorem support_from_test (U : Finset ℕ) (t : ℕ → ℝ) {Y v a : ℝ}
    (hY : 0 < Y) (ht : ∀ r ∈ U, Real.log r ≤ t r) (hp : ∀ r ∈ U, 0 < (r : ℝ))
    (h : (∑ r ∈ U, t r) + 3*v < Real.log Y) (ha : a ≤ 0.10331 * Real.exp (3*v)) :
    a * (∏ r ∈ U, (r : ℝ)) < 0.10331 * Y := by
  let P := ∏ r ∈ U, (r : ℝ)
  have hP : 0 < P := Finset.prod_pos hp
  have hlog : Real.log P ≤ ∑ r ∈ U, t r := by
    rw [show Real.log P = ∑ r ∈ U, Real.log (r : ℝ) from Real.log_prod (fun r hr => (hp r hr).ne')]
    exact Finset.sum_le_sum ht
  have he := Real.exp_lt_exp.mpr (show Real.log P + 3*v < Real.log Y by linarith)
  rw [Real.exp_add, Real.exp_log hP, Real.exp_log hY] at he
  have hm := mul_le_mul_of_nonneg_right ha hP.le
  change a * P < _
  nlinarith

theorem tag_support (side : TreeSide) (z Y : ℝ) (S : Finset ℕ) (t : ℕ → ℝ)
    (hY : 100 ≤ Y) (hz : side = .lower → z ≤ Real.sqrt Y) (hS : S ⊆ oddPrimes z)
    (ht : ∀ p ∈ S, Real.log p ≤ t p)
    (hsmall : ∀ p ∈ S, p ≤ 7 → (1.12288:ℝ)/oddEuler p ≤ t p)
    (hk : kept side t Y S) : (∏ p ∈ S, (p : ℝ)) < 0.10331 * Y := by
  classical
  have hm {p : ℕ} (hp : p ∈ S) : p.Prime ∧ 2 < p := (Finset.mem_filter.mp (hS hp)).2
  have hp0 {p : ℕ} (hp : p ∈ S) : 0 < (p : ℝ) := by exact_mod_cast (hm hp).1.pos
  have hY0 : 0 < Y := by linarith
  rcases peel S with rfl | ⟨p, V, rfl, hmin⟩
  · simp only [prod_empty]
    linarith
  have hpm : p ∈ insert p V := Finset.mem_insert_self .. 
  have hpV : p ∉ V := fun hp => (hmin p hp).false
  by_cases hc : tested side (V.card + 1)
  · have h := hk p hpm
    dsimp only at h
    rw [filter_min p V hmin] at h
    rw [Finset.prod_insert hpV]
    apply support_from_test V t hY0 (fun r hr => ht r (mem_insert_of_mem hr))
      (fun _ hr => hp0 (mem_insert_of_mem hr)) (h hc)
    exact final_prime_cost (hm hpm).1 (hm hpm).2 (ht p hpm) (hsmall p hpm)
  · rcases peel V with rfl | ⟨q, U, rfl, hqmin⟩
    · have hs : side = .lower := by cases side <;> simp_all [tested]
      have hpz : (p : ℝ) < z := Nat.lt_ceil.mp (Finset.mem_range.mp (Finset.mem_filter.mp (hS hpm)).1)
      have hr : 10 ≤ Real.sqrt Y := by
        have := Real.sqrt_le_sqrt hY
        norm_num at this
        exact this
      have he := Real.sq_sqrt (le_of_lt hY0)
      simp only [Finset.prod_insert hpV, Finset.prod_empty, mul_one]
      nlinarith [hpz.trans_le (hz hs), mul_nonneg (sub_nonneg.mpr hr) (Real.sqrt_nonneg Y)]
    · have hq : q ∉ U := fun h => (hqmin q h).false
      have hqmem : q ∈ insert p (insert q U) := mem_insert_of_mem (mem_insert_self ..)
      have hpq := hmin q (Finset.mem_insert_self ..)
      have htest : tested side (U.card + 1) := by
        rw [Finset.card_insert_of_notMem hq] at hc
        cases side <;> simp only [tested, Nat.even_iff, Nat.odd_iff] at hc ⊢ <;> omega
      have hf : (insert p (insert q U)).filter (q < ·) = U := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_insert]
        grind
      have h := hk q hqmem
      dsimp only at h
      rw [hf] at h
      rw [Finset.prod_insert hpV, Finset.prod_insert hq, ← mul_assoc]
      apply support_from_test U t hY0 (fun r hr => ht r (mem_insert_of_mem (mem_insert_of_mem hr)))
        (fun _ hr => hp0 (mem_insert_of_mem (mem_insert_of_mem hr))) (h htest)
      exact two_prime_cost (hm hqmem).1 (hm hpm).1 (hm hpm).2 hpq (ht q hqmem) (hsmall q hqmem)

end LegendreP2.Proofs.G11
