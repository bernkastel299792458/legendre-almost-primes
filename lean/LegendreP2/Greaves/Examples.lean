import LegendreP2.Greaves.Defs

/-!
# Exact checks for the V7 square window

In V7 `window_notes.md`, the frozen first slab has τ = .515, a₀ = .068
and b = .196. Its test at n = 10⁶ uses ε = 10⁻²⁴ or ε = 10⁻⁶.
All comparisons below are proved over the reals from integer inequalities.
-/

namespace LegendreP2.Greaves.V7

noncomputable section

def m : ℕ := 1000000000009
def x : ℝ := 10 ^ 12
def tau : ℝ := 103 / 200
def level : ℝ := x ^ tau
def exponent (ε : ℝ) : ℝ := (1 + ε) / tau
def frozen : ℝ := 1 / 10 ^ 24
def adjusted : ℝ := 1 / 10 ^ 6

def params (ε : ℝ) : Params :=
  let g := exponent ε
  let U := (2 * g - 1) / 3
  ⟨level, g, U, (1-U)/2, level ^ (17 / 250 : ℝ), level ^ (49 / 250 : ℝ)⟩

#check (ArithmeticFunction.cardFactors m = 3 : Prop)
#check (level ^ exponent frozen < (m : ℝ) : Prop)
#check ((m : ℝ) < level ^ exponent adjusted : Prop)
#check (let P := params frozen
        P.Admissible ∧ Rough m P.z ∧ P.D ^ P.g < (m : ℝ) ∧
        ArithmeticFunction.cardFactors m = 3 ∧
        P.W * (if ArithmeticFunction.cardFactors m ≤ 2 then 1 else 0) < P.Hcorr m : Prop)
#check (let P := params adjusted
        P.Admissible ∧ Rough m P.z ∧ (m : ℝ) < P.D ^ P.g ∧
        P.Hcorr m ≤ P.W * (if ArithmeticFunction.cardFactors m ≤ 2 then 1 else 0) : Prop)

private theorem prime₁ : Nat.Prime 29 := by decide
private theorem prime₂ : Nat.Prime 66413 := by norm_num1
private theorem prime₃ : Nat.Prime 519217 := by norm_num1

private theorem m_eq : m = 29 * 66413 * 519217 := by decide

theorem omega_m : ArithmeticFunction.cardFactors m = 3 := by
  rw [m_eq, ArithmeticFunction.cardFactors_mul (by decide) (by decide),
    ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp [prime₁, prime₂, prime₃]

private theorem primeFactors_m : m.primeFactors = {29, 66413, 519217} := by
  rw [m_eq, Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_mul (by decide) (by decide),
    prime₁.primeFactors, prime₂.primeFactors, prime₃.primeFactors]
  decide

private theorem x_pos : 0 < x := by norm_num [x]

private theorem level_pos : 0 < level := Real.rpow_pos_of_pos x_pos _

private theorem log_level : Real.log level = 309 / 50 * Real.log 10 := by
  rw [level, Real.log_rpow x_pos, x, Real.log_pow, tau]
  push_cast
  ring

private theorem log_endpoint (ε : ℝ) :
    Real.log (level ^ exponent ε) = Real.log x + ε * (12 * Real.log 10) := by
  rw [Real.log_rpow level_pos, log_level, x, Real.log_pow, exponent, tau]
  push_cast
  ring

private theorem log_m : Real.log (m : ℝ) =
    Real.log x + Real.log (1000000000009 / 1000000000000) := by
  rw [← Real.log_mul x_pos.ne' (by norm_num)]
  congr 1
  norm_num [m, x]

theorem frozen_endpoint : level ^ exponent frozen < (m : ℝ) := by
  apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos level_pos _) (by norm_num [m])).mp
  rw [log_endpoint, log_m, frozen]
  have h₁ := Real.log_le_sub_one_of_pos (by norm_num : 0 < (10 : ℝ))
  have h₂ := Real.one_sub_inv_le_log_of_pos
    (by norm_num : 0 < (1000000000009 / 1000000000000 : ℝ))
  norm_num at h₁ h₂ ⊢
  linarith

theorem adjusted_endpoint : (m : ℝ) < level ^ exponent adjusted := by
  apply (Real.log_lt_log_iff (by norm_num [m]) (Real.rpow_pos_of_pos level_pos _)).mp
  rw [log_endpoint, log_m, adjusted]
  have h₁ := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (10 : ℝ))
  have h₂ := Real.log_le_sub_one_of_pos
    (by norm_num : 0 < (1000000000009 / 1000000000000 : ℝ))
  norm_num at h₁ h₂ ⊢
  linarith

private theorem log_level_pos : 0 < Real.log level := by
  rw [log_level]
  positivity

private theorem level_lt : level < 10000000 := by
  apply (Real.log_lt_log_iff level_pos (by norm_num)).mp
  rw [log_level, show (10000000 : ℝ) = 10 ^ 7 by norm_num, Real.log_pow]
  have := Real.log_pos (by norm_num : (1 : ℝ) < 10)
  norm_num
  linarith

/-- Uniform rational bounds on the three normalized logarithms. -/
private theorem t_bounds {p : ℕ} (hlo : 29 ≤ p) (hhi : p ≤ 519217) :
    1 / 5 < Real.log (p : ℝ) / Real.log level ∧
    Real.log (p : ℝ) / Real.log level < 94 / 100 := by
  have h₁ := Real.log_lt_log (by norm_num : (0 : ℝ) < 10 ^ 7)
    (by norm_num : (10 : ℝ) ^ 7 < 29 ^ 5)
  have h₂ := Real.log_lt_log (by norm_num : (0 : ℝ) < 519217 ^ 4)
    (by norm_num : (519217 : ℝ) ^ 4 < 10 ^ 23)
  simp only [Real.log_pow, Nat.cast_ofNat] at h₁ h₂
  have h₃ := Real.log_le_log (by norm_num : (0 : ℝ) < 29)
    (show (29 : ℝ) ≤ p by exact_mod_cast hlo)
  have h₄ := Real.log_le_log (by positivity : (0 : ℝ) < p)
    (show (p : ℝ) ≤ 519217 by exact_mod_cast hhi)
  have ht := Real.log_pos (by norm_num : (1 : ℝ) < 10)
  constructor
  · apply (lt_div_iff₀ log_level_pos).2
    rw [log_level]
    linarith
  · apply (div_lt_iff₀ log_level_pos).2
    rw [log_level]
    linarith

private theorem U_bounds {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ adjusted) :
    19 / 20 < (params ε).U ∧ (params ε).U < 1 := by
  change 19 / 20 < (2 * ((1 + ε) / (103/200)) - 1) / 3 ∧
    (2 * ((1 + ε) / (103/200)) - 1) / 3 < 1
  unfold adjusted at hε'
  constructor <;> linarith

private theorem admissible {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ adjusted) :
    (params ε).Admissible := by
  have hu := U_bounds hε hε'
  have hv : (params ε).V = (1 - (params ε).U) / 2 := rfl
  have hD := (Real.log_pos_iff level_pos.le).mp log_level_pos
  refine ⟨hD, by linarith, by linarith, by linarith, ?_, by linarith, ?_, ?_, ?_, ?_⟩
  · simp [params]
    ring
  · exact Real.rpow_le_rpow_of_exponent_le hD.le (show (params ε).V ≤ 17/250 by linarith)
  · exact Real.rpow_le_rpow_of_exponent_le hD.le (by norm_num : (17:ℝ)/250 ≤ 49/250)
  · exact Real.rpow_le_rpow_of_exponent_le hD.le (show 49/250 ≤ (params ε).U by linarith)
  · change (level ^ (49/250:ℝ)) ^ (3:ℕ) < level
    apply (Real.log_lt_log_iff (by positivity) level_pos).mp
    rw [Real.log_pow, Real.log_rpow level_pos]
    norm_num
    linarith [log_level_pos]

private theorem factor_range {q : ℕ} (hq : q ∈ m.primeFactors) :
    29 ≤ q ∧ q ≤ 519217 := by
  rw [primeFactors_m] at hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl <;> decide

private theorem z_le (ε : ℝ) : (params ε).z ≤ 29 := by
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos level_pos _) (by norm_num)).mp
  rw [Real.log_rpow level_pos]
  have := (lt_div_iff₀ log_level_pos).mp (t_bounds (p := 29) (by decide) (by decide)).1
  push_cast at this
  linarith [log_level_pos]

private theorem rough_m (ε : ℝ) : Rough m (params ε).z := by
  intro q hq
  exact (z_le ε).trans (by exact_mod_cast (factor_range hq).1)

private theorem marks {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ adjusted) :
    factorsBetween m (params ε).z (params ε).y = m.primeFactors := by
  apply Finset.filter_true_of_mem
  intro q hq
  have hr := factor_range hq
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 29) hr.1
  refine ⟨rough_m ε q hq, (Real.log_lt_log_iff hqpos (Real.rpow_pos_of_pos level_pos _)).mp ?_⟩
  rw [Real.log_rpow level_pos]
  exact (div_lt_iff₀ log_level_pos).mp
    ((t_bounds hr.1 hr.2).2.trans (by linarith [(U_bounds hε hε').1]))

private theorem linear_weight {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ adjusted)
    {q : ℕ} (hq : q ∈ m.primeFactors) :
    (params ε).w q = (params ε).t q - (params ε).V := by
  have hr := factor_range hq
  have ht : 1/5 < (params ε).t q ∧ (params ε).t q < 94/100 := t_bounds hr.1 hr.2
  have hu := (U_bounds hε hε').1
  have hv := (admissible hε hε').V_pos
  have hpos : 0 < (params ε).t q := by linarith
  have h₁ : 1 ≤ 9 * ((params ε).U - 1 / 3) * (params ε).t q := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu.le) hpos.le]
  rw [Params.w, min_eq_left]
  apply le_min
  · nlinarith [mul_nonneg (sub_nonneg.mpr h₁) hpos.le]
  · unfold Params.W
    linarith

private theorem cut_le {ε : ℝ} {q : ℕ} (hq : q ∈ m.primeFactors) :
    (params ε).cut q ≤ 29 := by
  apply max_le (z_le ε)
  rw [primeFactors_m] at hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl
  · exact min_le_left _ _
  all_goals
    apply (min_le_right _ _).trans
    apply (Real.sqrt_le_left (by norm_num)).mpr
    apply (div_le_iff₀ (by norm_num)).mpr
    exact level_lt.le.trans (by norm_num)

private theorem charge_eq (ε : ℝ) {q : ℕ} (hq : q ∈ m.primeFactors) :
    (params ε).charge (m/q) q = (params ε).C q := by
  classical
  have hdiv := (Nat.mem_primeFactors.mp hq).2.1
  have hf : (m / q).primeFactors ⊆ m.primeFactors :=
    Nat.primeFactors_mono (Nat.div_dvd_of_dvd hdiv) (by decide)
  have hR : Rough (m/q) ((params ε).cut q) := by
    intro p hp
    exact (cut_le (ε := ε) hq).trans (by exact_mod_cast (factor_range (hf hp)).1)
  have he : factorsBetween (m/q) (params ε).z ((params ε).cut q) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro p hp h
    exact h.2.not_ge (hR p hp)
  simp [Params.charge, I, hR, he]

private theorem not_bad {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ adjusted) :
    ¬ (params ε).bad m := by
  rintro ⟨p, hp, hd⟩
  rw [marks hε hε', primeFactors_m] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> revert hd <;> decide

private theorem weight_eq {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ adjusted) :
    (params ε).Hcorr m = Real.log (m : ℝ) / Real.log level - exponent ε := by
  classical
  have hsum : (∑ q ∈ m.primeFactors, (params ε).charge (m/q) q) =
      ∑ q ∈ m.primeFactors, ((params ε).W - ((params ε).t q - (params ε).V)) :=
    Finset.sum_congr rfl (fun q hq => by rw [charge_eq ε hq, Params.C, linear_weight hε hε' hq])
  have hm : Real.log (m : ℝ) = Real.log 29 + Real.log 66413 + Real.log 519217 := by
    rw [show (m : ℝ) = 29 * 66413 * 519217 by norm_num [m],
      Real.log_mul (by norm_num : (29*66413:ℝ) ≠ 0) (by norm_num),
      Real.log_mul (by norm_num : (29:ℝ) ≠ 0) (by norm_num)]
  rw [Params.Hcorr, Params.penalty, ite_eq_right (by simp [not_bad hε hε']), sub_zero,
    Params.H, I, ite_eq_left (rough_m ε), marks hε hε', hsum, primeFactors_m, hm]
  simp only [Finset.sum_insert (by decide : (29:ℕ) ∉ {66413, 519217}),
    Finset.sum_insert (by decide : (66413:ℕ) ∉ {519217}), Finset.sum_singleton, mul_one,
    Params.t, Params.W]
  change _ = _ / Real.log level - exponent ε
  simp only [params]
  push_cast
  ring

theorem frozen_counterexample :
    let P := params frozen
    P.Admissible ∧ Rough m P.z ∧ P.D ^ P.g < (m : ℝ) ∧
    ArithmeticFunction.cardFactors m = 3 ∧
    P.W * (if ArithmeticFunction.cardFactors m ≤ 2 then 1 else 0) < P.Hcorr m := by
  dsimp only
  have h₀ : 0 ≤ frozen := by norm_num [frozen]
  have h₁ : frozen ≤ adjusted := by norm_num [frozen, adjusted]
  refine ⟨admissible h₀ h₁, rough_m _, frozen_endpoint, omega_m, ?_⟩
  rw [omega_m, ite_eq_right (by decide), mul_zero, weight_eq h₀ h₁, sub_pos]
  apply (lt_div_iff₀ log_level_pos).2
  rw [← Real.log_rpow level_pos]
  exact Real.log_lt_log (Real.rpow_pos_of_pos level_pos _) frozen_endpoint

theorem adjusted_check :
    let P := params adjusted
    P.Admissible ∧ Rough m P.z ∧ (m : ℝ) < P.D ^ P.g ∧
    P.Hcorr m ≤ P.W * (if ArithmeticFunction.cardFactors m ≤ 2 then 1 else 0) := by
  dsimp only
  have h₀ : 0 ≤ adjusted := by norm_num [adjusted]
  refine ⟨admissible h₀ le_rfl, rough_m _, adjusted_endpoint, ?_⟩
  rw [omega_m, ite_eq_right (by decide), mul_zero, weight_eq h₀ le_rfl, sub_nonpos]
  apply (div_le_iff₀ log_level_pos).2
  rw [← Real.log_rpow level_pos]
  exact (Real.log_lt_log (by norm_num [m]) adjusted_endpoint).le

end

end LegendreP2.Greaves.V7

namespace LegendreP2.Greaves.Examples

noncomputable section

/-- D = 2⁴, z = 2 and y = 2³ make the one-mark examples exact. -/
def toy : Params := ⟨16, 13/8, 3/4, 1/8, 2, 9/4⟩

#check (toy.Hcorr 2 = 1/8 : Prop)
#check (toy.Hcorr 8 = 0 ∧ ArithmeticFunction.cardFactors 8 = 3 : Prop)
#check (toy.diagonal 8 = 1/8 : Prop)

private theorem toy_w : toy.w 2 = 1/8 := by
  have hl : Real.log (16:ℝ) = 4 * Real.log 2 := by
    rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow]
    norm_num
  have ht : toy.t 2 = 1/4 := by
    change Real.log 2 / Real.log 16 = 1/4
    rw [hl]
    field_simp [ne_of_gt (Real.log_pos (by norm_num : 1 < (2:ℝ)))]
  rw [Params.w, ht]
  norm_num [toy, Params.W]

private theorem toy_y : (2:ℝ) < toy.y := by
  change 2 < (16:ℝ) ^ (3/4:ℝ)
  apply (Real.log_lt_log_iff (by norm_num) (by positivity)).mp
  rw [Real.log_rpow (by norm_num), show (16:ℝ) = 2^4 by norm_num, Real.log_pow]
  have := Real.log_pos (by norm_num : 1 < (2:ℝ))
  push_cast
  linarith

private theorem toy_cut : toy.cut 2 = 2 := by
  change max (2:ℝ) (min 2 _) = 2
  exact max_eq_left (min_le_left _ _)

private theorem toy_charge {v : ℕ} (hr : Rough v 2) : toy.charge v 2 = toy.C 2 := by
  have h : factorsBetween v 2 2 = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    exact fun p _ hp => hp.2.not_ge hp.1
  simp [Params.charge, toy_cut, show toy.z = 2 from rfl, h, I, hr]

private theorem rough_two (v : ℕ) : Rough v 2 :=
  fun _ h => by exact_mod_cast (Nat.prime_of_mem_primeFactors h).two_le

private theorem factors_eight : Nat.primeFactors 8 = {2} :=
  Nat.primeFactors_prime_pow (k := 3) (by decide) Nat.prime_two

private theorem toy_marks {v : ℕ} (hf : v.primeFactors = {2}) :
    factorsBetween v toy.z toy.y = {2} := by
  classical
  simp [factorsBetween, hf, show toy.z = 2 from rfl, toy_y]

theorem small_prime : toy.Hcorr 2 = 1/8 := by
  have h := toy_marks Nat.prime_two.primeFactors
  have hb : ¬ toy.bad 2 := by
    rintro ⟨p, hp, hd⟩
    rw [h, Finset.mem_singleton] at hp
    subst p
    revert hd
    decide
  rw [Params.Hcorr, Params.penalty, ite_eq_right (by simp [hb]), sub_zero, Params.H,
    h, Finset.sum_singleton, toy_charge (rough_two _), I, show toy.z = 2 from rfl,
    ite_eq_left (rough_two 2),
    mul_one, Params.C, toy_w]
  ring

theorem small_cube : toy.Hcorr 8 = 0 ∧ ArithmeticFunction.cardFactors 8 = 3 := by
  have h := toy_marks factors_eight
  have hb : toy.bad 8 := ⟨2, h ▸ Finset.mem_singleton_self _, by decide⟩
  constructor
  · rw [Params.Hcorr, Params.penalty, ite_eq_left ⟨rough_two 8, hb⟩, Params.H,
      h, Finset.sum_singleton, toy_charge (rough_two _), I, show toy.z = 2 from rfl,
      ite_eq_left (rough_two 8),
      mul_one, Params.C, show Nat.minFac 8 = 2 by decide]
    ring
  · exact ArithmeticFunction.cardFactors_apply_prime_pow (k := 3) Nat.prime_two

theorem small_diagonal : toy.diagonal 8 = 1/8 := by
  have h : factorsBetween 8 toy.z toy.Z = {2} := by
    rw [factorsBetween, factors_eight]
    norm_num [toy]
  rw [Params.diagonal, h, Finset.sum_singleton, ite_eq_left (by decide), I,
    show ((2:ℕ):ℝ) = 2 from rfl, ite_eq_left (rough_two _), mul_one, toy_w]

end
end LegendreP2.Greaves.Examples
