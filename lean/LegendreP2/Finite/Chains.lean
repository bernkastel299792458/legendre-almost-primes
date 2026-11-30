module
public import LegendreP2.Finite.Certificate
import Mathlib.Tactic.Linarith

/-! # Products of primes from two short chains
The two-chain block argument of blueprint §5. A cut in the first chain fixes
one prime factor. A cut in the second chain puts their product in the window.
-/

@[expose] public section
namespace LegendreP2.Finite

def Chain (R : ℕ → ℕ → Prop) (first last : ℕ) := ∀ s x : ℕ,
  first * s ≤ x → x < last * s → ∃ p r : ℕ,
    p.Prime ∧ r.Prime ∧ p * s ≤ x ∧ x < r * s ∧ R p r

theorem splice {R : ℕ → ℕ → Prop} {a b c : ℕ} (u : Chain R a b) (v : Chain R b c) :
    Chain R a c := by
  intro s x hl hr
  by_cases h : x < b * s
  · exact u s x hl h
  · exact v s x (by omega) hr

private theorem edge {R : ℕ → ℕ → Prop} {a b : ℕ} (ha : a.Prime) (hb : b.Prime)
    (h : R a b) : Chain R a b :=
  fun _ _ hl hr => ⟨_, _, ha, hb, hl, hr, h⟩

/-- Each 16-bit digit is a gap from the previous node. The start is stored separately. -/
def nodes (start digits : ℕ) : ℕ → ℕ
  | 0 => start
  | k + 1 => start * nodes (start + digits % 65536) (digits / 65536) k

def checkEdges (R : ℕ → ℕ → Bool) (cap last start digits : ℕ) : ℕ → Bool
  | 0 => (start == last) && decide (2 ≤ start ∧ start < (cap + 1) ^ 2)
  | k + 1 => decide (2 ≤ start ∧ start < (cap + 1) ^ 2) &&
      R start (start + digits % 65536) &&
      checkEdges R cap last (start + digits % 65536) (digits / 65536) k

private theorem prime_of_unit {m cap p : ℕ} (cover : On 2 (cap + 1) (fun d => d ∣ m))
    (bounds : 2 ≤ p ∧ p < (cap + 1) ^ 2) (unit : m.Coprime p) : p.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨bounds.1, ?_⟩
  intro d hl hr hd
  exact Nat.not_coprime_of_dvd_of_dvd hl (cover d hl (lt_of_le_of_lt hr
    (Nat.sqrt_lt'.mpr bounds.2))) hd unit

private theorem certifiedEdges {m cap : ℕ} (cover : On 2 (cap + 1) (fun d => d ∣ m))
    (R : ℕ → ℕ → Bool) {last start digits k : ℕ}
    (h : checkEdges R cap last start digits k = true)
    (unit : m.Coprime (nodes start digits k)) :
    start.Prime ∧ Chain (fun p r => R p r = true) start last := by
  induction k generalizing start digits with
  | zero =>
    obtain ⟨he, hb⟩ := Bool.and_eq_true_iff.mp h
    have he' : start = last := beq_iff_eq.mp he
    exact ⟨prime_of_unit cover (of_decide_eq_true hb) unit, fun _ _ hl hr => by subst last; omega⟩
  | succ k ih =>
    obtain ⟨h₁, ht⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hb, he⟩ := Bool.and_eq_true_iff.mp h₁
    have hp := prime_of_unit cover (of_decide_eq_true hb) (unit.of_dvd_right (dvd_mul_right ..))
    obtain ⟨hq, rest⟩ := ih ht (unit.of_dvd_right (dvd_mul_left ..))
    exact ⟨hp, splice (edge hp hq he) rest⟩

theorem chainBatch {m cap : ℕ} (cover : On 2 (cap + 1) (fun d => d ∣ m))
    (R : ℕ → ℕ → Bool) (start last digits k inv : ℕ)
    (h : checkEdges R cap last start digits k = true)
    (unit : m * inv ≡ 1 [MOD nodes start digits k]) :
    Chain (fun p r => R p r = true) start last :=
  (certifiedEdges cover R h (Nat.coprime_of_mul_modEq_one inv unit)).2

def coarse (t width : ℕ) (p r : ℕ) := decide (r * t ≤ p * (t + width))
def fine (step : ℕ) (p r : ℕ) := decide (r ≤ p + 2 * step)

def almostWindow (n : ℕ) :=
  ∃ a : ℕ, n ^ 2 < a ∧ a < (n + 1) ^ 2 ∧ ArithmeticFunction.cardFactors a ≤ 2

theorem chainBlock (lo hi step t width a b c d : ℕ)
    (hs : t = step * hi) (ha : a * t ≤ lo ^ 2) (hb : hi ^ 2 < b * t)
    (hc : c ≤ t) (hd : t + width ≤ d)
    (u : Chain (fun p r => coarse t width p r = true) a b)
    (v : Chain (fun p r => fine step p r = true) c d) : On lo hi almostWindow := by
  intro n hl hr
  have hn : n ^ 2 ≤ hi ^ 2 := Nat.pow_le_pow_left hr.le 2
  obtain ⟨q, r, hq, _, hqt, hrt, hgap⟩ :=
    u t (n ^ 2) (ha.trans (Nat.pow_le_pow_left hl 2)) (hn.trans_lt hb)
  have g : r * t ≤ q * (t + width) := of_decide_eq_true hgap
  obtain ⟨p, s, _, hsp, hp, hsq, hstep⟩ := v q (n ^ 2)
    ((Nat.mul_le_mul_right q hc).trans (by rwa [Nat.mul_comm]))
    (by calc
      n ^ 2 < q * (t + width) := hrt.trans_le g
      _ ≤ q * d := Nat.mul_le_mul_left q hd
      _ = d * q := Nat.mul_comm ..)
  have stepBound : q * step ≤ n := by
    refine Nat.le_of_mul_le_mul_right (c := hi) ?_ (by omega)
    calc
      q * step * hi = q * t := by rw [hs, Nat.mul_assoc]
      _ ≤ n ^ 2 := hqt
      _ ≤ n * hi := by rw [sq]; exact Nat.mul_le_mul_left n hr.le
  have hstep' : s ≤ p + 2 * step := of_decide_eq_true hstep
  refine ⟨s * q, hsq, ?_, ?_⟩
  · have hu := Nat.mul_le_mul_right q hstep'
    nlinarith only [hu, hp, stepBound]
  · rw [ArithmeticFunction.cardFactors_mul hsp.ne_zero hq.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime hsp, ArithmeticFunction.cardFactors_apply_prime hq]

end LegendreP2.Finite
