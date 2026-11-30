module
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Data.Nat.ModEq

/-! # Batch certificates for prime witnesses in square windows
The finite prefix in blueprint §5. A common multiple covers all trial divisors.
One modular inverse certifies the product of an entire batch of witnesses.
-/

@[expose] public section
namespace LegendreP2.Finite

/-- All natural indices in a half-open interval satisfy the predicate. -/
def On (lo hi : ℕ) (P : ℕ → Prop) := ∀ n, lo ≤ n → n < hi → P n

theorem join {lo mid hi : ℕ} {P : ℕ → Prop} (a : On lo mid P) (b : On mid hi P) :
    On lo hi P := fun n hl hr => if h : n < mid then a n hl h else b n (by omega) hr

def dividesFrom (m lo : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => (m % (lo + k) == 0) && dividesFrom m lo k

theorem divisors {m lo k : ℕ} (h : dividesFrom m lo k = true) :
    On lo (lo + k) (fun d => d ∣ m) := by
  induction k with
  | zero => intro d hl hr; omega
  | succ k ih =>
    obtain ⟨ht, hs⟩ := Bool.and_eq_true_iff.mp h
    intro d hl hr
    by_cases hd : d = lo + k
    · exact hd ▸ Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp ht)
    · exact ih hs d hl (by omega)

def primeWindow (n : ℕ) := ∃ p : ℕ, n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧ p.Prime

/-- Low-order bytes give successive offsets minus one. -/
def candidate (n digits : ℕ) := n ^ 2 + (digits % 256 + 1)

def batchProduct (n digits : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => candidate n digits * batchProduct (n + 1) (digits / 256) k

def fits (n digits : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => decide (candidate n digits < (n + 1) ^ 2) &&
      fits (n + 1) (digits / 256) k

private theorem extract {lo digits k : ℕ} (h : fits lo digits k = true) :
    On lo (lo + k) (fun n => ∃ p : ℕ,
      n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧ p ∣ batchProduct lo digits k) := by
  induction k generalizing lo digits with
  | zero => intro n hl hr; omega
  | succ k ih =>
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
    intro n hl hr
    by_cases he : n = lo
    · subst n
      exact ⟨_, by unfold candidate; omega, of_decide_eq_true h₁, dvd_mul_right ..⟩
    · obtain ⟨p, hp, hq, hd⟩ := ih h₂ n (by omega) (by omega)
      exact ⟨p, hp, hq, dvd_mul_of_dvd_right hd _⟩

theorem primeBatch {m limit : ℕ} (cover : On 2 (limit + 1) (fun d => d ∣ m))
    (lo digits k inv : ℕ) (hl : 1 ≤ lo) (hr : lo + k ≤ limit + 1)
    (bounds : fits lo digits k = true)
    (unit : m * inv ≡ 1 [MOD batchProduct lo digits k]) :
    On lo (lo + k) primeWindow := by
  intro n hn hn'
  obtain ⟨p, h₁, h₂, hd⟩ := extract bounds n hn hn'
  refine ⟨p, h₁, h₂, Nat.prime_def_le_sqrt.mpr ⟨?_, ?_⟩⟩
  · have : 0 < n ^ 2 := pow_pos (by omega) _
    omega
  · intro d h₂d hd' hdp
    have hs := Nat.sqrt_lt'.mpr h₂
    exact Nat.not_coprime_of_dvd_of_dvd h₂d (cover d h₂d (by omega)) (hdp.trans hd)
      (Nat.coprime_of_mul_modEq_one inv unit)

theorem almostPrime_of_primeWindow {n : ℕ} (h : primeWindow n) :
    ∃ a : ℕ, n ^ 2 < a ∧ a < (n + 1) ^ 2 ∧ ArithmeticFunction.cardFactors a ≤ 2 := by
  obtain ⟨p, hl, hr, hp⟩ := h
  exact ⟨p, hl, hr, by rw [ArithmeticFunction.cardFactors_apply_prime hp]; decide⟩

end LegendreP2.Finite
