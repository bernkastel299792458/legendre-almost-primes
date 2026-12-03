import LegendreP2.Proofs.H28.MeanPrefix
import LegendreP2.Proofs.H28.MomentSupport

/-! S7 JOINT_PROOF §IV. Transfer any of the certified sixteen-class
prefix means to a real squarefree support, retaining its Euler factors. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton G15 Finset
noncomputable section

def wheelMix (v : ℕ → ℚ) (n : ℕ) : ℝ :=
  ∑ d ∈ (210:ℕ).divisors, (v d:ℝ)/classWeight 0 d * wheelValue 0 d n

private theorem weightPositive (d : ℕ) : 0 < classWeight 0 d := by
  apply prod_pos
  intro p hp
  have pr : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  apply div_pos (by positivity) (by linarith)

theorem wheelMix_prefix (v : ℕ → ℚ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, wheelMix v n) = (classPrefix v N:ℝ) := by
  unfold wheelMix classPrefix
  rw [sum_comm]
  push_cast
  apply sum_congr rfl
  intro d hd
  rw [← mul_sum,prefix_Icc,G15.wheel_prefix_count 0 d N (Nat.dvd_of_mem_divisors hd)]
  field_simp [(weightPositive d).ne']

theorem wheelMix_value (v : ℕ → ℚ) (n : ℕ) (sq : Squarefree n) :
    wheelMix v n = (v (n.gcd 210):ℝ) := by
  let s := n.gcd 210
  have member : s ∈ (210:ℕ).divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,by decide⟩
  unfold wheelMix
  rw [sum_eq_single_of_mem s member]
  · rw [value_eq n s sq rfl,div_mul_cancel₀ _ (weightPositive s).ne']
  · intro d _ ne
    have no : n.gcd 210 ≠ d := Ne.symm ne
    simp [wheelValue,no]

theorem wheelMixTransfer (v : ℕ → ℚ) (cap : ℚ) (a : ℕ → ℝ) (T : Finset ℕ)
    (cap0 : 0 ≤ cap) (bounds : ∀ N : ℕ, classPrefix v N ≤ cap*N)
    (primes : ∀ p ∈ T, p.Prime ∧ p.Coprime 210 ∧ 0 ≤ a p) (N : ℕ) :
    weightedPrefix (wheelMix v) a T N ≤ ((cap:ℝ)*∏ p ∈ T, (1+a p/p))*N := by
  have h := momentTransfer (wheelMix v) a T (cap:ℝ) 0 (by exact_mod_cast cap0) le_rfl
    (fun p hp => (primes p hp).1) (fun p hp => (primes p hp).2.2)
    (fun p hp n => by
      unfold wheelMix
      simp_rw [wheel_invar 0 _ p n (primes p hp).2.1])
    (fun N => by
      simp only [wheelMix_prefix,zero_mul,add_zero]
      exact_mod_cast bounds N) N
  simpa only [zero_mul,add_zero] using h

#print axioms wheelMix_prefix
#print axioms wheelMix_value
#print axioms wheelMixTransfer
end
end LegendreP2.Proofs.H28
