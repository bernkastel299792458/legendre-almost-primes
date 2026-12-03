import HardMoment

namespace K1Next.Parity
open LegendreP2.Proofs Finset Real
noncomputable section
set_option maxHeartbeats 0
def halfFactor (p : ℕ) : ℝ := factor p/Real.sqrt p

theorem oddEuler (P : Finset ℕ) (hp : ∀p∈P,Nat.Prime p) (odd : 2 ∉ P) :
    (∏ p ∈ P, localFactor p) ≤ 9/5 := by
  have h := euler (insert 2 P) (by intro p h; rcases mem_insert.mp h with rfl|h; exact Nat.prime_two; exact hp p h)
  rw [prod_insert odd] at h
  norm_num [localFactor] at h
  unfold localFactor; linarith

theorem halfEuler (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (odd : 2 ∉ P) :
    (∏ p ∈ P, (1+halfFactor p)) ≤ 20 := by
  let A : Finset ℕ := {3,5,7}
  let B := P.filter (fun p => p≤7)
  let T := P.filter (fun p => ¬p≤7)
  have nz (p : ℕ) (h : p.Prime) : 0≤halfFactor p :=
    div_nonneg (factor_nonneg h) (Real.sqrt_nonneg _)
  have sub : B ⊆ A := by
    intro p h; obtain ⟨h,hr⟩ := mem_filter.mp h
    have prime := hp p h
    have ne : p≠2 := by intro e; exact odd (e ▸ h)
    interval_cases p <;> norm_num [A] at *
  have primes (p : ℕ) (h : p∈A) : p.Prime := by
    change p∈({3,5,7}:Finset ℕ) at h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> decide
  have pref := prod_le_prod_of_subset_of_one_le₀ (f:=fun p : ℕ => (1+halfFactor p)) sub
    (fun p h => by linarith [nz p (hp p (mem_filter.mp h).1)])
    (fun p h _ => by linarith [nz p (primes p h)])
  have basic {p : ℕ} (hp : 1<p) (t : ℝ) (tp : 0<t) (small : t≤Real.sqrt p) :
      halfFactor p ≤ 2/((p:ℝ)-1)/t := by
    have z : 1<(p:ℝ) := by exact_mod_cast hp
    exact div_le_div_of_nonneg_left (show 0≤factor p from div_nonneg (by norm_num) (by linarith)) tp small
  have p3 := basic (p:=3) (by decide) (3/2) (by norm_num) (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
  have p5 := basic (p:=5) (by decide) 2 (by norm_num) (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
  have p7 := basic (p:=7) (by decide) 2 (by norm_num) (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
  norm_num at p3 p5 p7
  have initial : (∏ p ∈ A, (1+halfFactor p)) ≤ 5/2 := by
    norm_num [A]
    have m := mul_le_mul (add_le_add_left p5 1) (add_le_add_left p7 1)
      (by linarith [nz 7 (by decide)]) (by norm_num)
    have n := mul_le_mul (add_le_add_left p3 1) m
      (mul_nonneg (by linarith [nz 5 (by decide)]) (by linarith [nz 7 (by decide)])) (by norm_num)
    linarith only [n]
  let a (p : ℕ) := ((p:ℝ)+1)/(p*(p-1))/Real.sqrt p
  have cap (p : ℕ) (h : p∈T) : 1+halfFactor p ≤ (1+a p)^2 := by
    have pr := hp p (mem_filter.mp h).1
    have n : 1 < (p:ℝ) := by exact_mod_cast pr.one_lt
    have sq : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by linarith)
    have s : halfFactor p ≤ 2*a p := by
      dsimp [a,halfFactor,factor]
      field_simp
      nlinarith
    nlinarith [sq_nonneg (a p)]
  have top := G15.first_moment_euler_tail T 7 (1/2) (by decide) (by norm_num) (fun p h => lt_of_not_ge (mem_filter.mp h).2)
  have upper : (∏ p ∈ T, (1+a p)) ≤ exp ((1+2/(7:ℝ)) * ((7:ℝ)^(-(1/2:ℝ))/(1/2))) := by
    simpa only [a,Real.sqrt_eq_rpow,Nat.cast_ofNat] using top
  have t0 (p : ℕ) (pp : p∈T) : 0≤a p := by
    have n : 1<(p:ℝ) := by exact_mod_cast (hp p (mem_filter.mp pp).1).one_lt
    dsimp [a]; positivity
  have tail : (∏ p ∈ T, (1+halfFactor p)) ≤ 8 := by
    have first := prod_le_prod₀ (fun p h => (by linarith [nz p (hp p (mem_filter.mp h).1)] : 0≤1+halfFactor p)) cap
    rw [prod_pow] at first
    have hsm : (7:ℝ)^(-(1/2:ℝ)) ≤ 5/13 := by
      rw [Real.rpow_neg (by norm_num), ←Real.sqrt_eq_rpow, inv_eq_one_div,div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      have h : (13/5:ℝ)≤Real.sqrt 7 := by rw [Real.le_sqrt (by norm_num) (by norm_num)];norm_num
      linarith
    have pow := (pow_le_pow_left₀ (prod_nonneg (fun p h => by linarith [t0 p h])) upper 2)
    have e : exp (2:ℝ) ≤ 8 := by apply le_of_lt;interval_cert 36 20
    apply (first.trans pow).trans
    rw [pow_two,←Real.exp_add]
    exact (Real.exp_le_exp.mpr (by linarith only [hsm])).trans e
  rw [←prod_filter_mul_prod_filter_not (s:=P) (p:=fun p => p≤7)]
  change (∏ p ∈ B, (1+halfFactor p))*(∏ p ∈ T, (1+halfFactor p)) ≤ 20
  exact (mul_le_mul (pref.trans initial) tail
    (prod_nonneg (fun p h => by linarith [nz p (hp p (mem_filter.mp h).1)])) (by norm_num)).trans (by norm_num)

#print axioms halfEuler
end
end K1Next.Parity
