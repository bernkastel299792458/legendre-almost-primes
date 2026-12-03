import SmoothPriceCusp
import LegendreP2.Interval.Tactic

namespace ClosedCusp.Flat
open ClosedCusp Real Finset LegendreP2.Skeleton
open scoped BigOperators
noncomputable section

def price (A B : ℝ) (k : ℕ) := min 1 (min (A*((k:ℝ)+1)) (B/((k:ℝ)+1)))/((k:ℝ)+1)
def head (K : ℕ) := ∑ j ∈ range K, (1:ℝ)/((j:ℝ)+2)

theorem first_le {A B a : ℝ} (ha : min 1 A ≤ a) : price A B 0 ≤ a := by
  simpa [price] using (min_le_min_left 1 (min_le_left A B)).trans ha

theorem plain_le (A B : ℝ) (k : ℕ) : price A B k ≤ 1/((k:ℝ)+1) :=
  div_le_div_of_nonneg_right (min_le_left ..) (by positivity)

theorem head_le (A B a : ℝ) (K : ℕ) (ha : min 1 A ≤ a) :
    (∑ j ∈ range (K+1), price A B j) ≤ a + head K := by
  rw [sum_range_succ']
  have s : (∑ j ∈ range K, price A B (j+1)) ≤ head K := by
    apply sum_le_sum
    intro j _
    convert plain_le A B (j+1) using 1 <;> push_cast <;> ring
  linarith [first_le (B:=B) ha]

theorem step {A B : ℝ} (hb : 0 ≤ B) (m : ℕ) (hm : 0 < m) :
    price A B m ≤ B/m - B/((m:ℝ)+1) := by
  have p : 0 < (m:ℝ) := by exact_mod_cast hm
  have p' : 0 < (m:ℝ)+1 := by positivity
  apply (div_le_div_of_nonneg_right ((min_le_right ..).trans (min_le_right ..)) p'.le).trans
  calc _ ≤ B/m/((m:ℝ)+1) := div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hb p (by linarith)) p'.le
       _ = _ := by field_simp; ring

theorem tail (A B : ℝ) (hb : 0 ≤ B) (N t : ℕ) (hN : 0 < N) :
    (∑ j ∈ range t, price A B (N+j)) ≤ B/N - B/(N+t:ℕ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ]
    have p := step (A:=A) hb (N+t) (by omega)
    push_cast at *
    simp only [←add_assoc] at *
    linarith

theorem series {A B a : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (K : ℕ) (ha : min 1 A ≤ a) :
    Summable (price A B) ∧ (∑' k, price A B k) ≤ a+head K+B/((K:ℝ)+1) := by
  have nonneg (k : ℕ) : 0 ≤ price A B k := by unfold price; positivity
  have part (m : ℕ) : (∑ k ∈ range m, price A B k) ≤ a+head K+B/((K:ℝ)+1) := by
    by_cases hm : m ≤ K+1
    · have inc := sum_le_sum_of_subset_of_nonneg (range_mono hm) (fun x _ _ => nonneg x)
      have b0 : 0 ≤ B/((K:ℝ)+1) := by positivity
      linarith [inc,head_le A B a K ha]
    · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (by omega : K+1 ≤ m)
      rw [sum_range_add]
      have tt := tail A B hB (K+1) t (by omega)
      have p : 0 ≤ B/(((K+1+t:ℕ):ℝ)) := by positivity
      push_cast at tt p
      linarith [head_le A B a K ha]
  have sm := summable_of_sum_range_le nonneg part
  exact ⟨sm,le_of_tendsto_of_tendsto' sm.hasSum.tendsto_sum_nat tendsto_const_nhds part⟩

theorem numeric1 : 1 + head 9 + 10/10 ≤ (1261/1000:ℝ)*Real.pi := by
  apply le_of_lt
  norm_num [head, sum_range_succ]
  interval_cert 14 12
theorem numeric2 : (17/2:ℝ)/10 + head 11 + 12/12 ≤ (1261/1000:ℝ)*Real.pi := by
  apply le_of_lt
  norm_num [head, sum_range_succ]
  interval_cert 14 12
theorem numeric3 : (17/2:ℝ)/12 + head 13 + 14/14 ≤ (1261/1000:ℝ)*Real.pi := by
  apply le_of_lt
  norm_num [head, sum_range_succ]
  interval_cert 14 12
theorem numeric4 : (17/2:ℝ)/14 + head 14 + (15204/1000)/15 ≤ (1261/1000:ℝ)*Real.pi := by
  apply le_of_lt
  norm_num [head, sum_range_succ]
  interval_cert 14 12

theorem raw_cap {A B : ℝ} (ha : 0 ≤ A) (hb : 0 < B) (hprod : A*B ≤ 17/2) (hhi : B ≤ 15204/1000) :
    Summable (price A B) ∧ (∑' k, price A B k) ≤ (1261/1000:ℝ)*Real.pi := by
  constructor
  · exact (series ha hb.le 8 (min_le_left 1 A)).1
  by_cases h10 : B ≤ 10
  · have bound := (series ha hb.le 9 (min_le_left 1 A)).2
    norm_num at bound
    linarith only [bound,numeric1,h10]
  have cut10 : min 1 A ≤ (17/2:ℝ)/10 := by
    apply (min_le_right 1 A).trans
    apply (le_div_iff₀ (by norm_num)).mpr
    exact (mul_le_mul_of_nonneg_left (le_of_not_ge h10) ha).trans hprod
  by_cases h12 : B ≤ 12
  · have bound := (series ha hb.le 11 cut10).2
    norm_num at bound
    linarith only [bound,numeric2,h12]
  have cut12 : min 1 A ≤ (17/2:ℝ)/12 := by
    apply (min_le_right 1 A).trans
    apply (le_div_iff₀ (by norm_num)).mpr
    exact (mul_le_mul_of_nonneg_left (le_of_not_ge h12) ha).trans hprod
  by_cases h14 : B ≤ 14
  · have bound := (series ha hb.le 13 cut12).2
    norm_num at bound
    linarith only [bound,numeric3,h14]
  have cut14 : min 1 A ≤ (17/2:ℝ)/14 := by
    apply (min_le_right 1 A).trans
    apply (le_div_iff₀ (by norm_num)).mpr
    exact (mul_le_mul_of_nonneg_left (le_of_not_ge h14) ha).trans hprod
  have bound := (series ha hb.le 14 cut14).2
  norm_num at bound
  linarith only [bound,numeric4,hhi]

#print axioms raw_cap
end
end ClosedCusp.Flat
