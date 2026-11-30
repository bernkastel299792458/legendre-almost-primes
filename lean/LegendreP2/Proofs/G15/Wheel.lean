import LegendreP2.Skeleton.SieveSquare

/-! S7 JOINT_PROOF §I (2) and S8 SMOOTH_PROOF, the four small primes.
Regroup the finite majorant into the sixteen classes indexed by divisors of 210.
Divisibility by each wheel prime and its square is visible modulo 210². -/

noncomputable section
open Finset LegendreP2.Skeleton
namespace LegendreP2.Proofs.G15

def classMass (S : Finset ℕ) (j d : ℕ) : ℝ :=
  ∑ u ∈ S.filter (fun u => u.gcd 210 = d), classWeight j u

theorem wheel_residue (u d : ℕ) (hd : d ∣ 210 ^ 2) :
    d ∣ u % (210 ^ 2) ↔ d ∣ u := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd u hd, Nat.dvd_iff_mod_eq_zero]

private theorem discount_bounds (p j : ℕ) (hp : p.Prime) :
    0 ≤ sharedDiscount j p ∧ sharedDiscount j p ≤ 1 := by
  have h₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpow : (p : ℝ) ≤ (p : ℝ) ^ (j+1) := by
    rw [pow_succ]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))
  have hpos : 0 < 1 + (p : ℝ) ^ (j+1) := by positivity
  unfold sharedDiscount
  refine ⟨div_nonneg (by positivity) (sq_nonneg _), ?_⟩
  rw [div_le_one (sq_pos_of_pos hpos)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hpow) (pow_nonneg (Nat.cast_nonneg (α := ℝ) p) (j+1))]

private theorem classWeight_nonneg (j u : ℕ) : 0 ≤ classWeight j u := by
  apply prod_nonneg
  intro p hp
  have h₂ : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  exact div_nonneg (by positivity) (by linarith)

private theorem sum_by_wheel (S : Finset ℕ) (f g : ℕ → ℝ) :
    (∑ u ∈ S, f u * g (u.gcd 210)) =
      ∑ d ∈ (210 : ℕ).divisors, (∑ u ∈ S.filter (fun u => u.gcd 210 = d), f u) * g d := by
  have h (u : ℕ) (_ : u ∈ S) : u.gcd 210 ∈ (210 : ℕ).divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, by decide⟩
  rw [← sum_fiberwise_of_maps_to h (fun u => f u * g (u.gcd 210))]
  apply sum_congr rfl
  intro d _
  rw [sum_mul]
  exact sum_congr rfl fun u hu => by rw [(mem_filter.mp hu).2]

theorem wheel_classes (S : Finset ℕ) (hS : divClosed S) (j : ℕ) :
    (∑ u ∈ S, ∑ v ∈ S, classWeight j u * classWeight j v *
      ∏ p ∈ (Nat.gcd u v).primeFactors, sharedDiscount j p) ≤
    ∑ d ∈ (210 : ℕ).divisors, ∑ e ∈ (210 : ℕ).divisors, classMass S j d * classMass S j e *
      ∏ p ∈ (Nat.gcd d e).primeFactors, sharedDiscount j p := by
  let c (d e : ℕ) := ∏ p ∈ (Nat.gcd d e).primeFactors, sharedDiscount j p
  have cut (u v : ℕ) (hu : u ∈ S) : c u v ≤ c (u.gcd 210) (v.gcd 210) := by
    have hd : (u.gcd 210).gcd (v.gcd 210) ∣ u.gcd v := Nat.dvd_gcd
      ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
      ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
    apply prod_le_prod_of_subset_of_le_one₀ (Nat.primeFactors_mono hd
      (Nat.gcd_ne_zero_left (hS.2.1 u hu).1.ne'))
    · exact fun p hp => (discount_bounds p j (Nat.prime_of_mem_primeFactors hp)).1
    · exact fun p hp _ => (discount_bounds p j (Nat.prime_of_mem_primeFactors hp)).2
  calc
    _ ≤ ∑ u ∈ S, ∑ v ∈ S, classWeight j u * (classWeight j v * c (u.gcd 210) (v.gcd 210)) := by
      refine sum_le_sum fun u hu => sum_le_sum fun v _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (cut u v hu)
        (mul_nonneg (classWeight_nonneg j u) (classWeight_nonneg j v))
    _ = ∑ d ∈ (210 : ℕ).divisors, classMass S j d *
          ∑ e ∈ (210 : ℕ).divisors, classMass S j e * c d e := by
      simp_rw [← mul_sum, sum_by_wheel S (classWeight j)]
      exact sum_by_wheel S (classWeight j)
        (fun d => ∑ e ∈ (210 : ℕ).divisors, classMass S j e * c d e)
    _ = _ := by simp only [mul_sum, mul_assoc, c]

end LegendreP2.Proofs.G15
