import PrimeAlternative.LcmSource.LcmGrid
import LegendreP2.Proofs.H28.FreqGEMonomials

/-! S7 F-SQ, summation of the four spatial powers. The prime side and
the lcm profile are kept separate in either orientation. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton G28 Finset
noncomputable section

def lcmMonomial (swap : Bool) (T R p q : ℝ) :=
  if swap then R^p*T^q else T^p*R^q

def lcmGridMonomial (swap : Bool) (T R : ℝ) (H : ℕ → ℝ) (P D : Finset ℕ) (p q : ℝ) :=
  ∑ i ∈ P, ∑ j ∈ D, H j*lcmMonomial swap (oddBoxTop T i) (oddBoxTop R j) p q

private theorem gridLinear (s : Finset ℕ) (g : ℕ → ℝ → ℝ → ℝ) (Y L A B C : ℝ) :
    (∑ i ∈ s, geFourTerms (g i) Y L A B C 1) =
      geFourTerms (fun p q => ∑ i ∈ s, g i p q) Y L A B C 1 := by
  simp only [geFourTerms,mul_sum,sum_add_distrib]

theorem lcmGridTerms (swap : Bool) (T R Y L A ρ : ℝ) (H : ℕ → ℝ) (P D : Finset ℕ)
    (tp : 0 < T) (rp : 0 < R) (yp : 0 < Y) (lp : 0≤L) (ap : 0≤A) (dc : 0≤ρ)
    (hp : ∀ j ∈ D, 0≤H j) :
    lcmGridBill swap T R Y L A ρ H P D = geFourTerms (lcmGridMonomial swap T R H P D)
      Y L A (Real.sqrt ρ) (if swap then ρ else Real.sqrt ρ) 1 := by
  let I := fun i => oddBoxTop T i
  let J := fun j => oddBoxTop R j
  let f := fun i j => fun p q : ℝ => H j*lcmMonomial swap (I i) (J j) p q
  let c := if swap then ρ else Real.sqrt ρ
  have ip (i : ℕ) : 0 < I i := div_pos tp (by positivity)
  have jp (j : ℕ) : 0 < J j := div_pos rp (by positivity)
  have term (i j : ℕ) (hj : j ∈ D) : lcmRectangleCost swap (I i) (J j) Y L A ρ (H j) =
      geFourTerms (f i j) Y L A (Real.sqrt ρ) c 1 := by
    have hp' := hp j hj
    cases swap <;> simp only [lcmRectangleCost,Bool.false_eq_true,if_false,if_true]
    · rw [geRootMonomials _ _ _ _ _ _ _ _ (ip i) (jp j) yp lp (by positivity) hp' hp' zero_le_one]
      dsimp [geFourTerms,f,c,lcmMonomial]; ring
    · rw [geRootMonomials _ _ _ _ _ _ _ _ (jp j) (ip i) yp lp hp' (by positivity) (by positivity) zero_le_one]
      dsimp [geFourTerms,f,c,lcmMonomial]; ring
  calc
    _ = ∑ i ∈ P, ∑ j ∈ D, geFourTerms (f i j) Y L A (Real.sqrt ρ) c 1 :=
      sum_congr rfl (fun i _ => sum_congr rfl (fun j hj => term i j hj))
    _ = _ := by simp_rw [gridLinear]; rfl

theorem lcmMonomialBound (T R p q : ℝ) (H : ℕ → ℝ) (P D : Finset ℕ) (depth : ℕ)
    (tp : 0 ≤ T) (rp : 0 ≤ R) (pp : 0 < p) (cut : P ⊆ range depth)
    (hp : ∀ j ∈ D, 0≤H j) (S : ℝ) (cap : (∑ j ∈ D, H j*dyadicRatio q^j) ≤ S) :
    lcmGridMonomial false T R H P D p q ≤ T^p*R^q*primeGeom p depth*S := by
  have r0 (e : ℝ) : 0 ≤ dyadicRatio e := Real.rpow_nonneg (by norm_num) _
  have geom : (∑ i ∈ P, dyadicRatio p^i) ≤ primeGeom p depth := by
    apply (sum_le_sum_of_subset_of_nonneg cut (fun i _ _ => pow_nonneg (r0 _) _)).trans_eq
    exact (eq_div_iff (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr pp))).ne').mpr
      (geom_sum_mul_neg _ _)
  have m0 : 0 ≤ ∑ j ∈ D, H j*dyadicRatio q^j := sum_nonneg fun j hj => mul_nonneg (hp j hj) (pow_nonneg (r0 _) _)
  have sum0 : 0 ≤ ∑ i ∈ P, dyadicRatio p^i := sum_nonneg fun i _ => pow_nonneg (r0 _) i
  calc
    _ = (T^p*R^q)*((∑ i ∈ P, dyadicRatio p^i)*(∑ j ∈ D, H j*dyadicRatio q^j)) := by
      simp only [lcmGridMonomial,lcmMonomial,Bool.false_eq_true,if_false,dyadic_monomial _ _ _ tp,
        dyadic_monomial _ _ _ rp,sum_mul,mul_sum]
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl; intro i _
      exact sum_congr rfl (fun j _ => by ring)
    _ ≤ _ := (mul_le_mul_of_nonneg_left (mul_le_mul geom cap m0 (sum0.trans geom))
      (mul_nonneg (Real.rpow_nonneg tp _) (Real.rpow_nonneg rp _))).trans_eq (by ring)

theorem lcmMonomialSwap (T R : ℝ) (H : ℕ → ℝ) (P D : Finset ℕ) (p q : ℝ) :
    lcmGridMonomial true T R H P D p q = lcmGridMonomial false T R H P D q p := by
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  dsimp [lcmMonomial]; ring

#print axioms lcmGridTerms
#print axioms lcmMonomialBound
#print axioms lcmMonomialSwap
end
end LegendreP2.Proofs.H28
