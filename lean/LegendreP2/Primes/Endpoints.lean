import LegendreP2.Inputs

/-! F8 / P3. Passage to the left limit in Dusart 5.6, the three endpoint
budgets, and their half-open differences (L0b §2A). -/
namespace LegendreP2.Primes
open Filter Set
open scoped Topology

theorem mem_primesLE_real {x : ℝ} {p : ℕ} (hx : 0 ≤ x) :
    p ∈ primesLE ⌊x⌋₊ ↔ (p : ℝ) ≤ x ∧ p.Prime := by
  simp [primesLE, Nat.le_floor_iff hx]

theorem mem_primesLT_real {x : ℝ} {p : ℕ} (hx : 0 ≤ x) :
    p ∈ primesLT x ↔ (p : ℝ) < x ∧ p.Prime := by
  simp only [primesLT, Finset.mem_filter, mem_primesLE_real hx]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.le, h.2⟩, h.1⟩⟩

theorem input_threshold : Hleft 2278383 = primeH 2278383 := by
  unfold Hleft primeH
  congr 1
  ext p
  rw [mem_primesLE_real (by norm_num), mem_primesLT_real (by norm_num)]
  constructor
  · rintro ⟨hp, h⟩
    exact ⟨hp.le, h⟩
  · rintro ⟨hp, h⟩
    refine ⟨hp.lt_of_ne ?_, h⟩
    intro he
    have he' : p = 2278383 := by exact_mod_cast he
    subst p
    norm_num at h

theorem prime_jump {n : ℕ} (hp : (n + 1).Prime) :
    primeH ((n + 1 : ℕ) : ℝ) - primeH (n : ℝ) = ((n + 1 : ℕ) : ℝ)⁻¹ := by
  simp only [primeH, Nat.floor_natCast, primesLE]
  rw [Finset.range_add_one (n := n+1), Finset.filter_insert, ite_eq_left hp]
  rw [Finset.sum_insert (by simp)]
  abel

theorem strict_seven : Hleft 7 = primeH 6 := by
  unfold Hleft primeH
  congr 1
  ext p
  rw [mem_primesLE_real (by norm_num), mem_primesLT_real (by norm_num)]
  have e : (p : ℝ) < 7 ↔ (p : ℝ) ≤ 6 := by
    norm_cast
    omega
  rw [e]

/-- On a left neighbourhood of x, the last eligible integer is ceil x - 1. -/
theorem eventually_primeH_left {x : ℝ} (hx : 0 < x) :
    ∀ᶠ y in 𝓝[<] x, primeH y = Hleft x := by
  let n := ⌈x⌉₊ - 1
  have hc : 0 < ⌈x⌉₊ := Nat.ceil_pos.mpr hx
  have hn : (n : ℝ) < x := Nat.lt_ceil.mp (by dsimp [n]; omega)
  filter_upwards [Ioo_mem_nhdsLT hn] with y hy
  unfold primeH Hleft
  congr 1
  ext p
  rw [mem_primesLE_real (le_trans (Nat.cast_nonneg n) hy.1.le), mem_primesLT_real hx.le]
  refine and_congr_left fun _ => ⟨fun h => h.trans_lt hy.2, fun h => ?_⟩
  have hp := Nat.lt_ceil.mpr h
  have hh : p ≤ n := by dsimp [n]; omega
  exact le_trans (by exact_mod_cast hh) hy.1.le

theorem strict_of_dusart (h : Dusart56) {x : ℝ} (hx : 2278383 ≤ x) :
    |Hleft x - Real.log (Real.log x) - mertensConstant| ≤ (1/5 : ℝ) / (Real.log x)^3 := by
  rcases hx.eq_or_lt with e | ht
  · subst x
    rw [input_threshold]
    exact h _ le_rfl
  have hpos : 1 < x := by linarith
  have hlog := Real.log_pos hpos
  have hc : ContinuousAt (fun y : ℝ => |Hleft x - Real.log (Real.log y) - mertensConstant|) x := by
    fun_prop (disch := positivity)
  have hd : ContinuousAt (fun y : ℝ => (1/5 : ℝ) / (Real.log y)^3) x := by
    fun_prop (disch := positivity)
  apply le_of_tendsto_of_tendsto (b := 𝓝[<] x) (hc.tendsto.mono_left nhdsWithin_le_nhds)
    (hd.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [Ioo_mem_nhdsLT ht, eventually_primeH_left (lt_trans zero_lt_one hpos)] with y hy he
  rw [← he]
  exact h y hy.1.le

private theorem extend_endpoint (h : Dusart56) {s c : ℝ} (hs : 0 < s)
    (hc : 1 / 5 ≤ c) (hf : finiteEndpoint s c) : endpointBudget s c := by
  intro x hx
  by_cases ht : x < 2278383
  · exact hf x hx ht
  have hl : 0 < Real.log x := Real.log_pos ((Real.one_lt_exp_iff.mpr hs).trans_le hx)
  exact (strict_of_dusart h (le_of_not_gt ht)).trans (div_le_div_of_nonneg_right hc (by positivity))

theorem endpoint7 (h : Dusart56) (hf : finiteEndpoint 7 (5/2)) : endpointBudget 7 (5/2) :=
  extend_endpoint h (by norm_num) (by norm_num) hf

theorem endpoint11 (h : Dusart56) (hf : finiteEndpoint 11 1) : endpointBudget 11 1 :=
  extend_endpoint h (by norm_num) (by norm_num) hf

theorem endpoint23 (h : Dusart56) : endpointBudget 23 (21/100) := by
  apply extend_endpoint h (by norm_num) (by norm_num)
  intro x hx ht
  have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) Real.exp_one_gt_two.le 23
  rw [← Real.exp_nat_mul] at hh
  norm_num at hh
  linarith

theorem cell_of_endpoint {s c : ℝ} (hs : 0 < s) (hc : 0 ≤ c)
    (h : endpointBudget s c) : cellBudget s (2*c) := by
  intro a b ha hab
  have ha1 := (Real.one_lt_exp_iff.mpr hs).trans_le ha
  have la := Real.log_pos ha1
  have lb := Real.log_pos (ha1.trans_le hab)
  have hm := Real.log_le_log (by linarith : 0 < a) hab
  have hd : c / (Real.log b)^3 ≤ c / (Real.log a)^3 :=
    div_le_div_of_nonneg_left hc (by positivity) (by gcongr)
  have h₁ := abs_le.mp (h a ha)
  have h₂ := abs_le.mp (h b (ha.trans hab))
  rw [Real.log_div lb.ne' la.ne', abs_le, mul_div_assoc]
  constructor <;> linarith

theorem cell7 (h : Dusart56) (hf : finiteEndpoint 7 (5/2)) : cellBudget 7 5 := by
  convert cell_of_endpoint (by norm_num) (by norm_num) (endpoint7 h hf) using 1 <;> first | norm_num

theorem cell11 (h : Dusart56) (hf : finiteEndpoint 11 1) : cellBudget 11 2 := by
  convert cell_of_endpoint (by norm_num) (by norm_num) (endpoint11 h hf) using 1 <;> first | norm_num

theorem cell23 (h : Dusart56) : cellBudget 23 (42/100) := by
  convert cell_of_endpoint (by norm_num) (by norm_num) (endpoint23 h) using 1 <;> first | norm_num

theorem anchor60001 (h : Dusart56) (hf : finiteEndpoint 11 1) :
    |Hleft 60001 - Real.log (Real.log 60001) - mertensConstant| ≤ 1 / (11 : ℝ)^3 := by
  have e := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 11
  rw [← Real.exp_nat_mul] at e
  norm_num at e
  have hx : Real.exp 11 ≤ 60001 := by linarith
  have hlog : 11 ≤ Real.log 60001 := (Real.le_log_iff_exp_le (by norm_num)).mpr hx
  exact (endpoint11 h hf _ hx).trans (div_le_div_of_nonneg_left (by norm_num)
    (by norm_num) (by gcongr))

end LegendreP2.Primes
