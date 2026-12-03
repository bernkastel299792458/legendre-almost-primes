import Mertens.Grid

namespace DusartWork.Grid
open LegendreP2.Primes
/-- A small preliminary wheel avoids a division by the large divisor mask on most inputs. -/
def quickBlock (B mask W a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => quickBlock B mask W a n +
      (if (a+n).gcd W == 1 && blockPrime B mask (a+n) then scale/(a+n) else 0)

def quickTree (B mask W : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, n => quickBlock B mask W a n
  | d+1, a, n => quickTree B mask W d a (n/2) + quickTree B mask W d (a+n/2) (n-n/2)

theorem quickBlock_eq (B mask W a n : ℕ) (hB : 1 ≤ B) (hm : divisorMask B = mask)
    (hW : 0 < W ∧ W < a) (hn : a+n ≤ B^2+1) :
    quickBlock B mask W a n = fixedBlock scale B mask a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [quickBlock,fixedBlock,ih (by omega)]
    have spec := blockPrime_correct (n := a+n) hB (by omega)
    rw [hm] at spec
    by_cases p : (a+n).Prime
    · have c : (a+n).Coprime W :=
        p.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hW.1 (by omega))
      have g : (a+n).gcd W = 1 := c
      simp [g,spec.mpr p]
    · have no : blockPrime B mask (a+n) = false := by
        rw [Bool.eq_false_iff]
        exact fun h => p (spec.mp h)
      simp [no]

theorem quickTree_eq (B mask W d a n : ℕ) (hB : 1 ≤ B) (hm : divisorMask B = mask)
    (hW : 0 < W ∧ W < a) (hn : a+n ≤ B^2+1) :
    quickTree B mask W d a n = fixedBlock scale B mask a n := by
  induction d generalizing a n with
  | zero => exact quickBlock_eq _ _ _ _ _ hB hm hW hn
  | succ d ih =>
    rw [quickTree,ih a (n/2) hW (by omega),ih (a+n/2) (n-n/2) ⟨hW.1,by omega⟩ (by omega),
      ←fixedBlock_append]
    congr 1
    omega

theorem quickCheck {B mask W d a b s t : ℕ} (hB : 1 ≤ B) (hm : divisorMask B = mask)
    (hW : 0 < W ∧ W < a) (hab : a ≤ b ∧ b ≤ B^2+1)
    (data : s+quickTree B mask W d a (b-a) = t) :
    s+fixedTree scale B mask 4 a (b-a) = t := by
  rw [quickTree_eq _ _ _ _ _ _ hB hm hW (by omega)] at data
  simpa only [fixedTree_eq] using data

#print axioms quickCheck
end DusartWork.Grid

