import LegendreP2.Primes.FiniteMask

/-! Split off the initial short range so that kernel primality checks use the
smaller gcd mask there as well. Above 1510 the large mask acts directly. -/
namespace LegendreP2.Primes

private theorem fixedBlock_independent {q b c a n : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c)
    (h₁ : a+n ≤ b^2+1) (h₂ : a+n ≤ c^2+1) :
    fixedBlock q b (divisorMask b) a n = fixedBlock q c (divisorMask c) a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fixedBlock, fixedBlock, ih (by omega) (by omega)]
    have h := blockPrime_correct (n := a+n) hb (by omega)
    have h' := blockPrime_correct (n := a+n) hc (by omega)
    by_cases hp : (a+n).Prime
    · simp only [h.mpr hp, h'.mpr hp]
    · rw [ite_eq_right (fun e => hp (h.mp e)), ite_eq_right (fun e => hp (h'.mp e))]

def bridgeSum (q a n : ℕ) : ℕ :=
  if a < 1511 then
    let k := min n (1511-a)
    fixedTree q 39 (divisorMask 39) 4 a k +
      fixedTree q 1510 bridgeMask 4 (a+k) (n-k)
  else fixedTree q 1510 bridgeMask 4 a n

theorem bridgeSum_eq (q a n : ℕ) (h : a+n ≤ 1510^2+1) :
    bridgeSum q a n = fixedBlock q 1510 bridgeMask a n := by
  unfold bridgeSum
  split_ifs with ha
  · simp only [fixedTree_eq]
    rw [← bridgeMask_eq, fixedBlock_independent (b := 39) (c := 1510) (by decide)
      (by decide) (by omega) (by omega), ← fixedBlock_append]
    congr 1
    omega
  · exact fixedTree_eq _ _ _ _ _ _

end LegendreP2.Primes
