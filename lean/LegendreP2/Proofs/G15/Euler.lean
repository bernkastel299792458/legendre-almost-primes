import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! S7 JOINT_PROOF §I and S8 SMOOTH_PROOF, Euler products beyond a cutoff.
The finite sets can be taken as precisely the primes occurring in a divisor
expansion. Bounds are uniform in their upper endpoint. -/

noncomputable section
open Finset
namespace LegendreP2.Proofs.G15

private theorem cutoff_power_sum (T : Finset ℕ) (B : ℕ) (t : ℝ)
    (hB : 0 < B) (ht : 0 < t) (hT : ∀ p ∈ T, B < p) :
    ∑ p ∈ T, (p : ℝ) ^ (-t-1) ≤ (B : ℝ) ^ (-t) / t := by
  let N := max B (T.sup id)
  have hBN : B ≤ N := le_max_left _ _
  have hsub : T ⊆ Ioc B N := fun p hp => mem_Ioc.mpr
    ⟨hT p hp, (le_sup (f := id) hp).trans (le_max_right _ _)⟩
  have hb : 0 < (B : ℝ) := by exact_mod_cast hB
  have hbn : (B : ℝ) ≤ N := by exact_mod_cast hBN
  have hdec : AntitoneOn (fun x : ℝ => x ^ (-t-1)) (Set.Icc (B : ℝ) N) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (hb.trans_le hx.1) hxy (by linarith)
  have hzero : (0 : ℝ) ∉ Set.uIcc (B : ℝ) N := by
    rw [Set.uIcc_of_le hbn]
    exact fun h => (not_le_of_gt hb) h.1
  calc
    _ ≤ ∑ p ∈ Ioc B N, (p : ℝ) ^ (-t-1) :=
      sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => Real.rpow_nonneg (by positivity) _
    _ = ∑ i ∈ Ico B N, ((i+1 : ℕ) : ℝ) ^ (-t-1) := by
      rw [← Ico_add_one_add_one_eq_Ioc]
      exact (sum_Ico_add' (fun p : ℕ => (p : ℝ) ^ (-t-1)) B N 1).symm
    _ ≤ ∫ x in (B : ℝ)..(N : ℝ), x ^ (-t-1) := hdec.sum_le_integral_Ico hBN
    _ ≤ _ := by
      rw [integral_rpow (r := -t-1) (Or.inr ⟨by linarith, hzero⟩), sub_add_cancel]
      rw [div_neg, ← neg_div]
      apply (div_le_div_iff_of_pos_right ht).mpr
      linarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) N) (-t)]

/-- The S8 tail, with local excess `(p+1)/(p*(p-1))`. It applies to both
exponents used in the first moment, `1` and `1/4`. -/
theorem first_moment_euler_tail (T : Finset ℕ) (B : ℕ) (t : ℝ)
    (hB : 0 < B) (ht : 0 < t) (hT : ∀ p ∈ T, B < p) :
    (∏ p ∈ T, (1 + ((p : ℝ)+1) / (p*(p-1)) / (p : ℝ)^t)) ≤
      Real.exp ((1 + 2/(B : ℝ)) * ((B : ℝ)^(-t) / t)) := by
  let C : ℝ := 1 + 2/(B : ℝ)
  have hb : 0 < (B : ℝ) := by exact_mod_cast hB
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have localBound (p : ℕ) (hp : p ∈ T) :
      ((p : ℝ)+1) / (p*(p-1)) / (p : ℝ)^t ≤ C * (p : ℝ)^(-t-1) := by
    have hbp : (B : ℝ) + 1 ≤ p := by exact_mod_cast (show B+1 ≤ p from hT p hp)
    have hp₀ : (0 : ℝ) < p := by linarith
    have hp₁ : 0 < (p : ℝ)-1 := by linarith
    have hratio : ((p : ℝ)+1) / (p-1) ≤ C := by
      dsimp [C]
      rw [div_le_iff₀ hp₁]
      field_simp
      nlinarith
    rw [Real.rpow_sub hp₀, Real.rpow_one, Real.rpow_neg hp₀.le]
    calc
      _ = (((p : ℝ)+1) / (p-1)) * (((p : ℝ)^t)⁻¹ / p) := by
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hratio (by positivity)
  calc
    _ ≤ ∏ p ∈ T, (1 + C * (p : ℝ)^(-t-1)) := by
      apply prod_le_prod₀
      · intro p hp
        have h : 1 < p := lt_of_le_of_lt hB (hT p hp)
        have hreal : (1 : ℝ) < p := by exact_mod_cast h
        have h' : 0 < (p : ℝ)-1 := sub_pos.mpr hreal
        positivity
      · exact fun p hp => add_le_add_right (localBound p hp) _
    _ ≤ Real.exp (∑ p ∈ T, C * (p : ℝ)^(-t-1)) :=
      Real.prod_one_add_le_exp_sum _ fun p => mul_nonneg hc (Real.rpow_nonneg (by positivity) _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (cutoff_power_sum T B t hB ht hT) hc)

/-- The S7 zero-moment `t=1` tail uses the exact telescoping sum
`2/(p*(p-1)) = 2/(p-1) - 2/p`. -/
theorem zeroth_moment_euler_one (T : Finset ℕ) (B : ℕ)
    (hB : 0 < B) (hT : ∀ p ∈ T, B < p) :
    (∏ p ∈ T, (1 + 2 / ((p : ℝ) * (p-1)))) ≤ Real.exp (2 / (B : ℝ)) := by
  let f (p : ℕ) : ℝ := 2 / ((p : ℝ) * (p-1))
  have hn (p : ℕ) : 0 ≤ f p := by
    cases p with
    | zero => simp [f]
    | succ k =>
      simp only [f, Nat.cast_succ, add_sub_cancel_right]
      positivity
  let N := max B (T.sup id)
  have hBN : B ≤ N := le_max_left _ _
  have hsub : T ⊆ Ioc B N := fun p hp => mem_Ioc.mpr
    ⟨hT p hp, (le_sup (f := id) hp).trans (le_max_right _ _)⟩
  apply (Real.prod_one_add_le_exp_sum T hn).trans
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ ∑ p ∈ Ioc B N, f p := sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hn p
    _ = ∑ i ∈ Ico B N, f (i+1) := by
      rw [← Ico_add_one_add_one_eq_Ioc]
      exact (sum_Ico_add' f B N 1).symm
    _ = ∑ i ∈ Ico B N, ((-2 : ℝ) / (i+1 : ℕ) - (-2 : ℝ) / i) := by
      apply sum_congr rfl
      intro i hi
      have hi₀ : 0 < (i : ℝ) := by exact_mod_cast hB.trans_le (mem_Ico.mp hi).1
      simp only [f, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      field_simp
      ring
    _ = (-2 : ℝ) / N - (-2 : ℝ) / B := sum_Ico_sub (fun i : ℕ => (-2 : ℝ) / i) hBN
    _ ≤ _ := by
      have hN : 0 ≤ (2 : ℝ) / N := by positivity
      simp only [neg_div]
      linarith only [hN]

private theorem block_card (T : Finset ℕ) (k : ℕ)
    (hcop : ∀ p ∈ T, Nat.Coprime 210 p) :
    (T.filter (fun p => p/210 = k)).card ≤ 48 := by
  let residues := (range 210).filter (Nat.Coprime 210)
  have hc : residues.card = 48 := by decide
  rw [← hc]
  apply card_le_card_of_injOn (fun p => p % 210)
  · intro p hp
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
    change Nat.gcd 210 (p % 210) = 1
    rw [Nat.gcd_comm, ← Nat.gcd_rec]
    exact hcop p (mem_filter.mp hp).1
  · intro p hp q hq heq
    have hpq := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
    change p % 210 = q % 210 at heq
    omega

/-- Each block of length 210 has at most 48 admissible residues.  Summing the
block envelope from `K+1` onwards gives the integral starting at `K`. -/
private theorem wheel_power_sum (T : Finset ℕ) (K : ℕ) (t : ℝ)
    (hK : 0 < K) (ht : 0 < t) (hT : ∀ p ∈ T, 210*(K+1) < p)
    (hcop : ∀ p ∈ T, Nat.Coprime 210 p) :
    ∑ p ∈ T, (p : ℝ)^(-t-1) ≤ (48/210 : ℝ) * ((210*K : ℝ)^(-t) / t) := by
  let blocks := Ioc K (T.sup id)
  have hmap (p : ℕ) (hp : p ∈ T) : p/210 ∈ blocks := by
    apply mem_Ioc.mpr
    exact ⟨by have := hT p hp; omega, (Nat.div_le_self _ _).trans (le_sup (f := id) hp)⟩
  let D := (48 : ℝ) * (210 : ℝ)^(-t-1)
  have hd : 0 ≤ D := by dsimp [D]; positivity
  calc
    _ = ∑ k ∈ blocks, ∑ p ∈ T.filter (fun p => p/210 = k), (p : ℝ)^(-t-1) :=
      (sum_fiberwise_of_maps_to hmap _).symm
    _ ≤ ∑ k ∈ blocks, D * (k : ℝ)^(-t-1) := by
      apply sum_le_sum
      intro k hk
      have hk₀ : 0 < (k : ℝ) := by exact_mod_cast hK.trans (mem_Ioc.mp hk).1
      let F := T.filter (fun p => p/210 = k)
      have hbase : 0 ≤ (210 * (k : ℝ))^(-t-1) := by positivity
      calc
        _ ≤ ∑ _p ∈ F, (210*(k : ℝ))^(-t-1) := by
          apply sum_le_sum
          intro p hp
          refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
          have heq := (mem_filter.mp hp).2
          exact_mod_cast (show 210*k ≤ p by omega)
        _ = (F.card : ℝ) * (210*(k : ℝ))^(-t-1) := by simp
        _ ≤ 48 * (210*(k : ℝ))^(-t-1) := by
          apply mul_le_mul_of_nonneg_right _ hbase
          exact_mod_cast block_card T k hcop
        _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity)]; dsimp [D]; ring
    _ = D * ∑ k ∈ blocks, (k : ℝ)^(-t-1) := (mul_sum ..).symm
    _ ≤ D * ((K : ℝ)^(-t) / t) := mul_le_mul_of_nonneg_left
      (cutoff_power_sum blocks K t hK ht fun _ hk => (mem_Ioc.mp hk).1) hd
    _ = _ := by
      dsimp [D]
      rw [Real.mul_rpow (by norm_num) (by positivity), Real.rpow_sub (by norm_num : (0 : ℝ) < 210),
        Real.rpow_one]
      ring

/-- S7's wheel-density tail for `B = 210*(K+1)`.  In the certificate
`K=47`, `B=10080`, and `t=1/4`. -/
theorem zeroth_moment_euler_wheel (T : Finset ℕ) (K : ℕ) (t : ℝ)
    (hK : 0 < K) (ht : 0 < t) (hT : ∀ p ∈ T, 210*(K+1) < p)
    (hcop : ∀ p ∈ T, Nat.Coprime 210 p) :
    (∏ p ∈ T, (1 + 2 / (((p : ℝ)-1) * (p : ℝ)^t))) ≤
      Real.exp ((2*(1+1/(210*(K+1) : ℝ))) * ((48/210 : ℝ) * ((210*K : ℝ)^(-t)/t))) := by
  let B : ℝ := 210*(K+1 : ℝ)
  let C : ℝ := 2*(1+1/B)
  have hb : 0 < B := by dsimp [B]; positivity
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have hd (p : ℕ) (hp : p ∈ T) : B + 1 ≤ p := by
    dsimp [B]
    exact_mod_cast (show 210*(K+1)+1 ≤ p from hT p hp)
  calc
    _ ≤ ∏ p ∈ T, (1 + C * (p : ℝ)^(-t-1)) := by
      apply prod_le_prod₀
      · intro p hp
        have hp₁ : 0 < (p : ℝ)-1 := by linarith [hd p hp]
        positivity
      · intro p hp
        have hp₀ : 0 < (p : ℝ) := by linarith [hd p hp]
        have hp₁ : 0 < (p : ℝ)-1 := by linarith [hd p hp]
        have hratio : 2*(p : ℝ)/(p-1) ≤ C := by
          dsimp [C]
          rw [div_le_iff₀ hp₁]
          field_simp
          nlinarith [hd p hp]
        apply add_le_add_right
        rw [Real.rpow_sub hp₀, Real.rpow_one, Real.rpow_neg hp₀.le]
        calc
          _ = (2*(p : ℝ)/(p-1)) * (((p : ℝ)^t)⁻¹/p) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right hratio (by positivity)
    _ ≤ Real.exp (∑ p ∈ T, C * (p : ℝ)^(-t-1)) :=
      Real.prod_one_add_le_exp_sum _ fun p => mul_nonneg hc (Real.rpow_nonneg (by positivity) _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (wheel_power_sum T K t hK ht hT hcop) hc)

end LegendreP2.Proofs.G15
