import LegendreP2.Proofs.G24.PrimeMasks
import LegendreP2.Proofs.G24.PrimeBitCount
import Mathlib.NumberTheory.PrimeCounting

/-! S9 PROOF §6. Strict candidate prefixes price the integer bins for square
divisors and rough cofactors. Every rejected integer above 1 has a checked
proper divisor. Byte population counts evaluate adjacent differences. -/

namespace LegendreP2.Proofs.G24
open Finset

private def prefixPrimeTest (n : ℕ) : Bool :=
  (prefixBlockWord (n / prefixBlockWidth)).testBit (n % prefixBlockWidth)

private theorem prime_passes {n : ℕ} (hp : n.Prime) : prefixPrimeTest n = true := by
  apply prefixBlock_prime _ _ (Nat.mod_lt _ (by decide))
  simpa only [Nat.div_add_mod] using hp

def primePrefix (n : ℕ) : ℕ := Nat.count (fun i => prefixPrimeTest i = true) n

theorem primePrefix_mono : Monotone primePrefix := Nat.count_monotone _

theorem primePrefix_le_self (n : ℕ) : primePrefix n ≤ n := Nat.count_le _

theorem primeBand_card_le (a b : ℕ) :
    ((Nat.primesLE b).filter (a ≤ ·)).card ≤ primePrefix (b+1) - primePrefix a := by
  by_cases h : a ≤ b+1
  · let S (m : ℕ) := (range m).filter (fun i => prefixPrimeTest i = true)
    have card (m : ℕ) : (S m).card = primePrefix m := (Nat.count_eq_card_filter_range _ _).symm
    have sub : S a ⊆ S (b+1) := filter_subset_filter _ (range_mono h)
    rw [← card (b+1), ← card a, ← card_sdiff_of_subset sub]
    apply card_le_card
    intro p hp
    obtain ⟨hp,ha⟩ := mem_filter.mp hp
    obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp hp
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle), prime_passes hpr⟩,
      fun hm => ha.not_gt (mem_range.mp (mem_filter.mp hm).1)⟩
  · have hem : (Nat.primesLE b).filter (a ≤ ·) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have ha := (mem_filter.mp hp).2
      have hb := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).1
      omega
    simp [hem]

private theorem withinBlock (i a n : ℕ) (h : a+n ≤ prefixBlockWidth) :
    primePrefix (prefixBlockWidth*i+a+n) = primePrefix (prefixBlockWidth*i+a) +
      bitRangeCount (prefixBlockWord i) a n := by
  rw [bitRangeCount_eq]
  induction n with
  | zero => simp
  | succ n ih =>
    have hlt : a+n < prefixBlockWidth := by omega
    have bit : prefixPrimeTest (prefixBlockWidth*i+a+n) = (prefixBlockWord i).testBit (a+n) := by
      rw [prefixPrimeTest, Nat.add_assoc, Nat.mul_add_div (by decide : 0<prefixBlockWidth),
        Nat.div_eq_of_lt hlt, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    have hs : primePrefix (prefixBlockWidth*i+a+n+1) = primePrefix (prefixBlockWidth*i+a+n) +
        if prefixPrimeTest (prefixBlockWidth*i+a+n) then 1 else 0 := Nat.count_succ ..
    rw [Nat.add_succ, hs, ih hlt.le, Nat.count_succ, bit, Nat.add_assoc]

private def segmentQuote (a b : ℕ) : ℕ :=
  let i := a / prefixBlockWidth
  let j := b / prefixBlockWidth
  if i = j then bitRangeCount (prefixBlockWord i) (a%prefixBlockWidth) (b-a)
  else bitRangeCount (prefixBlockWord i) (a%prefixBlockWidth) (prefixBlockWidth-a%prefixBlockWidth) +
    bitRangeCount (prefixBlockWord j) 0 (b%prefixBlockWidth)

def primePrefixStep (a v b w : ℕ) : Bool :=
  decide (a ≤ b ∧ b/prefixBlockWidth ≤ a/prefixBlockWidth+1 ∧ w = v + segmentQuote a b)

theorem primePrefixStep_sound {a v b w : ℕ} (ha : v = primePrefix a)
    (h : primePrefixStep a v b w = true) : w = primePrefix b := by
  obtain ⟨hab, span, hw⟩ := of_decide_eq_true h
  have har := Nat.mod_lt a (by decide : 0 < prefixBlockWidth)
  have hbr := Nat.mod_lt b (by decide : 0 < prefixBlockWidth)
  have had := Nat.div_add_mod a prefixBlockWidth
  have hbd := Nat.div_add_mod b prefixBlockWidth
  unfold segmentQuote at hw
  dsimp only at hw
  split at hw
  next he =>
    rw [← he] at hbd
    have hlen : a%prefixBlockWidth + (b-a) ≤ prefixBlockWidth := by omega
    have eq := withinBlock (a / prefixBlockWidth) _ _ hlen
    rw [Nat.div_add_mod, Nat.add_sub_of_le hab] at eq
    omega
  next he =>
    have hnext : b/prefixBlockWidth = a/prefixBlockWidth+1 := by
      have := Nat.div_le_div_right (c := prefixBlockWidth) hab
      omega
    have hr := withinBlock (a/prefixBlockWidth) (a%prefixBlockWidth)
      (prefixBlockWidth-a%prefixBlockWidth) (by omega)
    have hl := withinBlock (b/prefixBlockWidth) 0 (b%prefixBlockWidth) (by omega)
    simp only [Nat.add_zero, Nat.div_add_mod] at hl
    have mid : prefixBlockWidth * (a / prefixBlockWidth) + a%prefixBlockWidth +
        (prefixBlockWidth-a%prefixBlockWidth) = prefixBlockWidth * (b / prefixBlockWidth) := by
      rw [hnext, Nat.mul_succ]
      omega
    rw [mid, Nat.div_add_mod] at hr
    omega

def PrefixStepsOK (last : ℕ) (query value : ℕ → ℕ) : Prop :=
  ∀ i : Fin last, primePrefixStep (query i) (value i) (query (i.val+1)) (value (i.val+1)) = true

def PrefixStepsFrom (query value : ℕ → ℕ) (start len : ℕ) : Prop :=
  ∀ i : Fin len, primePrefixStep (query (start+i)) (value (start+i))
    (query (start+i+1)) (value (start+i+1)) = true

theorem prefixStepsFrom_append {q v : ℕ → ℕ} {s n m : ℕ} (h : PrefixStepsFrom q v s n)
    (h' : PrefixStepsFrom q v (s+n) m) : PrefixStepsFrom q v s (n+m) := by
  intro i
  by_cases e : i.val < n
  · exact h ⟨i,e⟩
  · have H := h' ⟨i.val-n, by have := i.isLt; omega⟩
    dsimp only at H
    rwa [show s+n+(i.val-n) = s+i.val by omega] at H

theorem prefixTrace_mono {last : ℕ} {query value : ℕ → ℕ} (trace : PrefixStepsOK last query value) :
    MonotoneOn query (Set.Iic last) := by
  intro a ha b hb hab
  change b ≤ last at hb
  induction hab with
  | refl => exact le_rfl
  | @step b h ih =>
    have step := (of_decide_eq_true (trace ⟨b, by omega⟩) : _ ∧ _).1
    exact (ih (by omega)).trans step

theorem prefixTrace_sound {last : ℕ} {query value : ℕ → ℕ}
    (hq : query 0 = 0) (hv : value 0 = 0) (trace : PrefixStepsOK last query value)
    (i : ℕ) (hi : i ≤ last) : value i = primePrefix (query i) := by
  induction i with
  | zero => rw [hq, hv]; rfl
  | succ i ih =>
    exact primePrefixStep_sound (ih (by omega)) (trace ⟨i, by omega⟩)

end LegendreP2.Proofs.G24
