import LegendreP2.Primes.CountData
import LegendreP2.Primes.FiniteMask

/-! I1, L0b §3 step 6. Exact inclusive prime count at the Dusart threshold.
The gcd mask classifies each integer in (a,a+n]. Short leaves and a balanced
tree bound the recursion depth of kernel evaluation. -/
namespace LegendreP2.Proofs.G03
open LegendreP2.Primes

private def countLeaf (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => countLeaf a n + if blockPrime 1510 bridgeMask (a+n+1) then 1 else 0

private theorem countLeaf_sound (a n : ℕ) (h : a+n ≤ 1510^2) :
    Nat.primeCounting (a+n) = Nat.primeCounting a + countLeaf a n := by
  induction n with
  | zero => simp [countLeaf]
  | succ n ih =>
    have hp := blockPrime_correct (b := 1510) (n := a+n+1) (by decide) (by omega)
    rw [bridgeMask_eq] at hp
    change Nat.primeCounting ((a+n)+1) = _
    rw [show Nat.primeCounting ((a+n)+1) = Nat.primeCounting (a+n) +
      (if (a+n+1).Prime then 1 else 0) from Nat.count_succ .., ih (by omega), countLeaf]
    simp only [Nat.add_assoc] at hp ⊢
    by_cases hq : (a + (n + 1)).Prime
    · simp only [ite_eq_left hq, ite_eq_left (hp.mpr hq)]
    · simp only [ite_eq_right hq, ite_eq_right (fun h' => hq (hp.mp h'))]

private def countTree : ℕ → ℕ → ℕ → ℕ
  | 0, a, n => countLeaf a n
  | k+1, a, n => countTree k a (n/2) + countTree k (a+n/2) (n-n/2)

private theorem countTree_sound (k a n : ℕ) (h : a+n ≤ 1510^2) :
    Nat.primeCounting (a+n) = Nat.primeCounting a + countTree k a n := by
  induction k generalizing a n with
  | zero => exact countLeaf_sound a n h
  | succ k ih =>
    have h₁ := ih a (n/2) (by omega)
    have h₂ := ih (a+n/2) (n-n/2) (by omega)
    rw [show a+n/2+(n-n/2) = a+n by omega, h₁] at h₂
    simpa only [countTree, Nat.add_assoc] using h₂

theorem joinPrimeCount {a b m d : ℕ} (h : Nat.primeCounting a = m)
    (ha : a ≤ b) (hb : b ≤ 1510^2) (hv : countTree 8 a (b-a) = d) :
    Nat.primeCounting b = m+d := by
  have eqn := countTree_sound 8 a (b-a) (by omega)
  rwa [Nat.add_sub_of_le ha, hv, h] at eqn

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem primeCount69632 : Nat.primeCounting 69632 = 6906 :=
  joinPrimeCount (d := 364) countPrefix65536.count (by decide) (by decide) (by decide +kernel)

end LegendreP2.Proofs.G03
