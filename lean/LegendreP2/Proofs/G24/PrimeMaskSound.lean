import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-! S9 PROOF §6. A geometric sum marks each arithmetic progression of proper
multiples. The union of these bit masks certifies that the given candidate
word contains every prime in the block. -/

namespace LegendreP2.Proofs.G24
open Finset

def strideMask (d len : ℕ) := (2^(d*len)-1)/(2^d-1)

private theorem lowSum {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    ∑ i ∈ range n, b^i < b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    nlinarith only [ih,Nat.mul_le_mul_left (b^n) hb]

private theorem bitSum_dvd {d : ℕ} (hd : 0 < d) (n i : ℕ)
    (h : (∑ j ∈ range n, (2^d)^j).testBit i = true) : d ∣ i := by
  have h2 : 2 ≤ 2^d := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1 ≤ d by omega)
  induction n with
  | zero => simp at h
  | succ n ih =>
    rw [sum_range_succ, ← pow_mul, ← Nat.or_two_pow_eq_add_of_lt, Nat.testBit_or] at h
    · rw [Bool.or_eq_true] at h
      rcases h with h | h
      · exact ih h
      · rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
        exact ⟨n,h.symm⟩
    · rw [pow_mul]
      exact lowSum h2 n

private theorem bitStride_dvd {d n i : ℕ} (hd : 0 < d) (h : (strideMask d n).testBit i = true) :
    d ∣ i := by
  apply bitSum_dvd hd n i
  rw [Nat.geomSum_eq (Nat.pow_le_pow_right (by decide : 0<2) (show 1≤d by omega)) n, ←pow_mul]
  exact h

def divisibleMask (a w d : ℕ) : ℕ :=
  if 1 < d then
    let start := max a (d+1)
    (strideMask d ((w+d-1)/d) <<< ((start-a)+((d-start%d)%d))) % 2^w
  else 0

private theorem starts_on_multiple (a d : ℕ) (hd : 0 < d) :
    d ∣ a+((d-a%d)%d) := by
  by_cases h : a%d=0
  · simpa [h] using (Nat.dvd_of_mod_eq_zero h)
  · have ha := Nat.mod_lt a hd
    have he : d-a%d < d := by omega
    rw [Nat.mod_eq_of_lt he]
    refine ⟨a/d+1, ?_⟩
    have eq := Nat.mod_add_div a d
    rw [Nat.mul_add, Nat.mul_one]
    omega

private theorem divisibleMask_reject {a w d i : ℕ}
    (h : (divisibleMask a w d).testBit i = true) : ¬ (a+i).Prime := by
  unfold divisibleMask at h
  split at h
  next hd =>
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨_,hi,hs⟩ := h
    let start := max a (d+1)
    have has : a ≤ start := le_max_left _ _
    have hds : d < start := (Nat.lt_succ_self _).trans_le (le_max_right _ _)
    change (start-a)+((d-start%d)%d) ≤ i at hi
    have hd0 : 0<d := by omega
    have h1 := starts_on_multiple start d hd0
    have h2 := bitStride_dvd hd0 hs
    have h3 : d ∣ a+i := by
      rw [show a+i = (start+((d-start%d)%d)) + (i-((start-a)+((d-start%d)%d))) by omega]
      exact dvd_add h1 h2
    intro hp
    rcases (Nat.dvd_prime hp).mp h3 with h | h <;> omega
  next => simp at h

def compositeBits (a w : ℕ) (ds : List ℕ) : ℕ :=
  ds.foldr (fun d bits => divisibleMask a w d ||| bits) (2^(2-a)-1)

private theorem compositeBits_reject {a w i : ℕ} (ds : List ℕ)
    (h : (compositeBits a w ds).testBit i = true) : ¬ (a+i).Prime := by
  induction ds with
  | nil =>
    change (2^(2-a)-1).testBit i = true at h
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at h
    exact fun hp => by have := hp.two_le; omega
  | cons d ds ih =>
    change (divisibleMask a w d ||| compositeBits a w ds).testBit i = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    exact h.elim divisibleMask_reject ih

theorem candidateBits_sound {a w survivors : ℕ} {ds : List ℕ}
    (check : survivors ||| compositeBits a w ds = 2^w-1) (i : ℕ) (hi : i<w)
    (hp : (a+i).Prime) : survivors.testBit i = true := by
  have h := congrArg (fun k : ℕ => k.testBit i) check
  simp only [Nat.testBit_or, Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.or_eq_true] at h
  exact h.resolve_right (fun h => compositeBits_reject ds h hp)

end LegendreP2.Proofs.G24
