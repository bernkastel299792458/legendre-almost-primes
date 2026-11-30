import LegendreP2.Primes.FiniteGridLog
import LegendreP2.Primes.FiniteFast
import LegendreP2.Primes.GridCell
import LegendreP2.Primes.Endpoints

/-! A sound, balanced checker for the two finite endpoint-budget grids.
Adjacent leaves share their exact directed prefix and their logarithmic boxes.
The integer on a boundary belongs to the block on its right. -/
namespace LegendreP2.Primes

def gridScale : ℕ := 1125899906842624
def gridMLo : ℚ := 261496/1000000
def gridMHi : ℚ := 261626/1000000

namespace GridPoint

def upperInt (p : GridPoint) : ℕ := p.h +
  (if blockPrime 1510 bridgeMask p.x then gridScale/p.x else 0) + (p.x+1)
def hLo (p : GridPoint) : ℚ := (p.h:ℚ)/gridScale
def hHi (p : GridPoint) : ℚ := (p.upperInt:ℚ)/gridScale
def Prefix (p : GridPoint) : Prop := fixedBlock gridScale 1510 bridgeMask 0 p.x = p.h

structure State (p : GridPoint) : Prop where
  prefix_eq : p.Prefix
  logs : p.LogBoxes
  bounds : 2 ≤ p.x ∧ p.x ≤ 1510^2

private theorem hleft_nat (n : ℕ) (hn : 1 ≤ n) : Hleft n = primeH (n-1 : ℕ) := by
  unfold Hleft primeH
  congr 1
  ext i
  rw [mem_primesLT_real (by positivity), mem_primesLE_real (by positivity)]
  have h : ((i:ℝ) < n) ↔ (i:ℝ) ≤ (n-1:ℕ) := by
    constructor <;> intro hi <;> norm_cast at hi ⊢ <;> omega
  rw [h]

theorem h_bounds {p : GridPoint} (s : p.State) :
    (p.hLo:ℝ) ≤ Hleft p.x ∧ primeH p.x ≤ (p.hHi:ℝ) := by
  have hz : 0 < gridScale := by decide
  have hz' : (0:ℝ) < gridScale := by exact_mod_cast hz
  have hp := s.bounds
  have hpre := s.prefix_eq
  unfold Prefix at hpre
  have hadd : p.x - 1 + 1 = p.x := by omega
  have h₁ := (fixedBlock_primeH (q := gridScale) (b := 1510) (n := p.x-1) (by decide) (by omega)).1
  rw [hadd, bridgeMask_eq, hpre] at h₁
  have h₂ := (fixedBlock_primeH (q := gridScale) (b := 1510) (n := p.x) (by decide) hp.2).2
  rw [bridgeMask_eq, fixedBlock, Nat.zero_add, hpre] at h₂
  simp only [hLo, hHi, Rat.cast_div, Rat.cast_natCast, hleft_nat p.x (by omega)]
  rw [div_le_iff₀ hz', le_div_iff₀ hz']
  constructor
  · simpa only [mul_comm] using h₁
  · simpa only [upperInt, Nat.cast_add, mul_comm] using h₂

end GridPoint

open GridPoint

def edgeOK (a b : GridPoint) (c : ℚ) : Bool := decide (
  a.x ≤ b.x ∧ 2 ≤ b.x ∧ b.x ≤ 1510^2 ∧
  a.h + bridgeSum gridScale a.x (b.x-a.x) = b.h ∧
  b.logsOK = true ∧ 0 ≤ c ∧ 0 < b.lHi ∧
  -c ≤ (a.hLo-b.dHi-gridMHi)*b.lHi^3 ∧
  (b.hHi-a.dLo-gridMLo)*b.lHi^3 ≤ c)

def Covers (a b : GridPoint) (c : ℚ) : Prop := a.State → b.State ∧
  ∀ x : ℝ, (a.x : ℝ) ≤ x → x ≤ (b.x : ℝ) →
    (gridMLo : ℝ) ≤ mertensConstant → mertensConstant ≤ (gridMHi : ℝ) →
    |Hleft x - Real.log (Real.log x) - mertensConstant| ≤ (c:ℝ) / (Real.log x)^3

theorem edgeOK_sound {a b : GridPoint} {c : ℚ} (he : edgeOK a b c = true) :
    Covers a b c := by
  unfold edgeOK at he
  simp only [decide_eq_true_eq] at he
  obtain ⟨hab,hb,hmax,hsum,logs,hc,hu,h₁,h₂⟩ := he
  intro sa
  have hadd : a.x + (b.x-a.x) = b.x := by omega
  have hp : b.Prefix := by
    have h := fixedBlock_append gridScale 1510 bridgeMask 0 a.x (b.x-a.x)
    rw [hadd, Nat.zero_add, sa.prefix_eq,
      ← bridgeSum_eq _ a.x (b.x-a.x) (by omega)] at h
    exact h.trans hsum
  have sb : b.State := ⟨hp, logsOK_sound logs, hb, hmax⟩
  refine ⟨sb, ?_⟩
  intro x hax hxb hm₁ hm₂
  have hax' := sa.bounds.1
  apply grid_cell (a := (a.x:ℝ)) (b := (b.x:ℝ)) (by exact_mod_cast (show 1 < a.x by omega))
      hax hxb (by exact_mod_cast hc) (by exact_mod_cast hu) hm₁ hm₂
      (h_bounds sa).1 (h_bounds sb).2 sa.logs.2.2.1 sb.logs.2.2.2 sb.logs.2.1
  · exact_mod_cast h₁
  · exact_mod_cast h₂

inductive GridTree where
  | leaf
  | split (middle : GridPoint) (left right : GridTree)

def GridTree.check (c : ℚ) (a b : GridPoint) : GridTree → Bool
  | .leaf => edgeOK a b c
  | .split m l r => l.check c a m && r.check c m b

theorem GridTree.sound (t : GridTree) (a b : GridPoint) (c : ℚ)
    (h : t.check c a b = true) : Covers a b c := by
  induction t generalizing a b with
  | leaf => exact edgeOK_sound h
  | split m l r hl hr =>
    simp only [check, Bool.and_eq_true] at h
    intro sa
    obtain ⟨sm,bl⟩ := hl _ _ h.1 sa
    obtain ⟨sb,br⟩ := hr _ _ h.2 sm
    refine ⟨sb, fun x hax hxb => ?_⟩
    by_cases hm : x ≤ (m.x:ℝ)
    · exact bl x hax hm
    · exact br x (le_of_not_ge hm) hxb

theorem covers_trans {a m b : GridPoint} {c : ℚ} (l : Covers a m c) (r : Covers m b c) :
    Covers a b c := by
  intro sa
  obtain ⟨sm,bl⟩ := l sa
  obtain ⟨sb,br⟩ := r sm
  refine ⟨sb, fun x hax hxb => ?_⟩
  by_cases hm : x ≤ (m.x:ℝ)
  · exact bl x hax hm
  · exact br x (le_of_not_ge hm) hxb

end LegendreP2.Primes
