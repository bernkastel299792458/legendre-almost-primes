import LegendreP2.Proofs.H28.CoefficientPrefix

/-! S7 JOINT_PROOF §II. Replacing prime factors by the smallest allowed
primes increases the totient ratio and decreases their product. -/
namespace LegendreP2.Proofs.H28
open Finset
noncomputable section

def primeRatio (p : ℕ) : ℝ := (p:ℝ)/((p:ℝ)-1)

private theorem ratioMono {p q : ℕ} (hp : 2 ≤ p) (order : p ≤ q) :
    primeRatio q ≤ primeRatio p := by
  have p2 : (2:ℝ) ≤ p := by exact_mod_cast hp
  have pq : (p:ℝ) ≤ q := by exact_mod_cast order
  unfold primeRatio
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

theorem primePrefixRatio (B P : Finset ℕ) (x : ℕ) (x2 : 2 ≤ x)
    (valid : ∀ p ∈ B ∪ P, 2 ≤ p)
    (small : ∀ p ∈ P \ B, p ≤ x) (big : ∀ p ∈ B \ P, x ≤ p)
    (size : (∏ p ∈ B, p) < x*(∏ p ∈ P, p)) :
    (∏ p ∈ B, primeRatio p) ≤ ∏ p ∈ P, primeRatio p := by
  have low : x^(B \ P).card ≤ ∏ p ∈ B \ P, p := by
    simpa using (prod_le_prod' (s := B \ P) (f := fun _ => x) (g := id) big)
  have high : (∏ p ∈ P \ B, p) ≤ x^(P \ B).card := by
    simpa using (prod_le_prod' (s := P \ B) (f := id) (g := fun _ => x) small)
  have count : (B \ P).card ≤ (P \ B).card := by
    by_contra! bad
    have power := Nat.pow_le_pow_right (by omega : 0 < x)
      (by omega : (P \ B).card+1 ≤ (B \ P).card)
    rw [pow_succ] at power
    have gap := (Nat.mul_le_mul_right x high).trans (power.trans low)
    rw [← prod_inter_mul_prod_sdiff B P (fun p => p),← prod_inter_mul_prod_sdiff P B (fun p => p),inter_comm P B] at size
    have t := Nat.mul_le_mul_left (∏ p ∈ B ∩ P, p) gap
    nlinarith only [size,t]
  have positive (p : ℕ) (hp : 2 ≤ p) : 1 ≤ primeRatio p := by
    have a : (2:ℝ) ≤ p := by exact_mod_cast hp
    unfold primeRatio
    rw [one_le_div (by linarith)]
    linarith
  have pr := positive x x2
  have upper : (∏ p ∈ B \ P, primeRatio p) ≤ (primeRatio x)^(B \ P).card := by
    simpa using (prod_le_prod₀ (s := B \ P)
      (fun p hp => zero_le_one.trans (positive p (valid p (mem_union_left _ (mem_sdiff.mp hp).1))))
      (fun p hp => ratioMono x2 (big p hp)))
  have lower : (primeRatio x)^(P \ B).card ≤ ∏ p ∈ P \ B, primeRatio p := by
    simpa using (prod_le_prod₀ (s := P \ B) (fun _ _ => zero_le_one.trans pr)
      (fun p hp => ratioMono (valid p (mem_union_right _ (mem_sdiff.mp hp).1)) (small p hp)))
  rw [← prod_inter_mul_prod_sdiff B P primeRatio,← prod_inter_mul_prod_sdiff P B primeRatio,inter_comm P B]
  apply mul_le_mul_of_nonneg_left (upper.trans ((pow_le_pow_right₀ pr count).trans lower))
  exact prod_nonneg (fun p hp => zero_le_one.trans (positive p (valid p (mem_union_left _ (mem_inter.mp hp).1))))

theorem totientRatio {d : ℕ} (sq : Squarefree d) :
    (d:ℝ)/d.totient = ∏ p ∈ d.primeFactors, primeRatio p := by
  have tot : d.totient = ∏ p ∈ d.primeFactors, (p-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul,Nat.prod_primeFactors_of_squarefree sq,
      Nat.div_self (Nat.pos_of_ne_zero sq.ne_zero),one_mul]
  have num : (∏ p ∈ d.primeFactors, (p:ℝ)) = d := by
    rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree sq]
  rw [tot,Nat.cast_prod,← num,← prod_div_distrib]
  apply prod_congr rfl
  intro p hp
  unfold primeRatio
  rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le,Nat.cast_one]

#print axioms primePrefixRatio
#print axioms totientRatio
end
end LegendreP2.Proofs.H28
