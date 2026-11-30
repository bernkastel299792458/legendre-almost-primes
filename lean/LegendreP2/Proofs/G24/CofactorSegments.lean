import LegendreP2.Proofs.G24.PriceSegments
import LegendreP2.Proofs.G24.RoughCofactors

/-! S9 PROOF §6. Charge rough prime cofactors and ordered prime pairs on
the common partition. The possible second prime is counted in a larger
interval using its first factor's segment lower endpoint. -/

namespace LegendreP2.Proofs.G24
open LegendreP2.Skeleton Finset

private def primeMult (c : TagCell) (i : ℕ) : ℕ :=
  let lo := smallPrimeQuery i
  let hi := smallPrimeQuery (i+1)
  if c.cut+1 < hi ∧ lo ≤ c.last then 1 else 0

private def pairUpper (c : TagCell) (i : ℕ) :=
  primePrefixUpper (c.last / max 1 (smallPrimeQuery i) + 1) - smallPrimePrefix i

private def pairMult (c : TagCell) (i : ℕ) :=
  let lo := smallPrimeQuery i
  let hi := smallPrimeQuery (i+1)
  if c.cut+1 < hi ∧ lo ≤ Nat.sqrt c.last then pairUpper c i else 0

def cofactorMult (c : TagCell) (i : ℕ) : ℕ := primeMult c i + pairMult c i

theorem cofactorMult_formula (c : TagCell) (i : ℕ) :
    cofactorMult c i =
      (if c.cut+1 < smallPrimeQuery (i+1) ∧ smallPrimeQuery i ≤ c.last then 1 else 0) +
      (if c.cut+1 < smallPrimeQuery (i+1) ∧ smallPrimeQuery i ≤ Nat.sqrt c.last then
        primePrefixUpper (c.last / max 1 (smallPrimeQuery i) + 1) - smallPrimePrefix i
       else 0) := rfl

def cofactorUnits (c : TagCell) (r : BandRow) (i : ℕ) : ℕ :=
  let count := segCount i * cofactorMult c i
  if count = 0 then 0 else count * c.segmentWeight r (smallPrimeQuery (i+1))

theorem cofactorUnits_eq (c : TagCell) (r : BandRow) (i : ℕ) :
    cofactorUnits c r i = segCount i * cofactorMult c i * c.segmentWeight r (smallPrimeQuery (i+1)) := by
  unfold cofactorUnits
  dsimp only
  split
  next h => rw [h, zero_mul]
  next => rfl

theorem cofactorUnits_zero (c : TagCell) (r : BandRow) (i : ℕ)
    (h : c.last < smallPrimeQuery i) : cofactorUnits c r i = 0 := by
  have hs := (Nat.sqrt_le_self c.last).trans_lt h
  simp [cofactorUnits_eq, cofactorMult, primeMult, pairMult, h.not_ge, hs.not_ge]

theorem sum_cofactor_cut (c : TagCell) (r : BandRow) (K : ℕ) (hK : K ≤ smallPrimeLastIndex)
    (hEnd : c.last < smallPrimeQuery K) :
    (∑ i ∈ range smallPrimeLastIndex, cofactorUnits c r i) =
      ∑ i ∈ range K, cofactorUnits c r i := by
  symm
  apply sum_subset (range_mono hK)
  intro i hi hout
  have hik : K ≤ i := le_of_not_gt (fun h => hout (mem_range.mpr h))
  exact cofactorUnits_zero c r i (hEnd.trans_le (smallPrimeQuery_mono hK
    (mem_range.mp hi).le hik))

private theorem pairUpper_sound (c : TagCell) (i p : ℕ) (hi : i < smallPrimeLastIndex)
    (hp : p.Prime) (hl : smallPrimeQuery i ≤ p) :
    ((Nat.primesLE (c.last/p)).filter (p ≤ ·)).card ≤ pairUpper c i := by
  let d := max 1 (smallPrimeQuery i)
  have hd : 0 < d := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have hdp : d ≤ p := max_le (by have := hp.two_le; omega) hl
  have hdiv : c.last/p ≤ c.last/d := (Nat.le_div_iff_mul_le hd).mpr
    ((Nat.mul_le_mul_left (c.last/p) hdp).trans (Nat.div_mul_le_self c.last p))
  have low : smallPrimePrefix i ≤ primePrefix p := by
    rw [smallPrimePrefix_sound i (by omega)]
    exact primePrefix_mono hl
  have up : primePrefix (c.last/p+1) ≤ primePrefixUpper (c.last/d+1) :=
    (primePrefix_mono (Nat.succ_le_succ hdiv)).trans (primePrefix_le_upper _)
  apply (primeBand_card_le p (c.last/p)).trans
  change _ ≤ primePrefixUpper (c.last/d+1) - smallPrimePrefix i
  omega

private theorem sum_scaled_units (S : Finset ℕ) (f : ℕ → ℚ) (u : ℕ → ℕ)
    (hpr : ∀ p ∈ S, p.Prime)
    (hbound : ∀ p ∈ S, p < smallPrimeQuery smallPrimeLastIndex)
    (hterm : ∀ i < smallPrimeLastIndex, ∀ p ∈ S,
      smallPrimeQuery i ≤ p → p < smallPrimeQuery (i+1) → f p ≤ (u i : ℚ)/1048576) :
    (∑ p ∈ S, f p) ≤ ((∑ i ∈ range smallPrimeLastIndex, segCount i * u i : ℕ) : ℚ)/1048576 := by
  have h := smallSegments_sum_le S f (fun i => (u i : ℚ)/1048576) hpr hbound
    (fun i _ => by positivity) hterm
  apply h.trans_eq
  rw [Nat.cast_sum, Finset.sum_div]
  apply sum_congr rfl
  intro i _
  push_cast
  ring

theorem TagCell.quotient_le_segments (c : TagCell) (r : BandRow)
    (hlo : 0 < r.tau*c.lo) (hcube : c.last < (c.cut+1)^3)
    (hbound : c.last < smallPrimeQuery smallPrimeLastIndex) :
    c.quotientCharge r ≤
      ((∑ i ∈ range smallPrimeLastIndex, cofactorUnits c r i : ℕ) : ℚ)/1048576 := by
  let S (T : ℕ) := (Nat.primesLE T).filter (c.cut < ·)
  have pinfo {p T : ℕ} (hp : p ∈ S T) : c.cut < p ∧ p ≤ T ∧ p.Prime :=
    ⟨(mem_filter.mp hp).2, Nat.mem_primesLE.mp (mem_filter.mp hp).1⟩
  let G (p : ℕ) := ((((Nat.primesLE (c.last/p)).filter (p ≤ ·)).card : ℕ) : ℚ) * c.price r p
  let w (i : ℕ) := c.segmentWeight r (smallPrimeQuery (i+1))
  have hpr := sum_scaled_units (S c.last) (c.price r) (fun i => primeMult c i * w i)
    (fun _ hp => (pinfo hp).2.2) (fun _ hp => (pinfo hp).2.1.trans_lt hbound) (by
      intro i _ p hp hl hu
      obtain ⟨hcut,hp',_⟩ := pinfo hp
      rw [primeMult, ite_eq_left (show c.cut+1 < smallPrimeQuery (i+1) ∧
        smallPrimeQuery i ≤ c.last from ⟨by omega, hl.trans hp'⟩), one_mul]
      exact c.price_le_segmentWeight r hu hlo)
  have hpair := sum_scaled_units (S (Nat.sqrt c.last)) G (fun i => pairMult c i * w i)
    (fun _ hp => (pinfo hp).2.2)
    (fun _ hp => ((pinfo hp).2.1.trans (Nat.sqrt_le_self _)).trans_lt hbound) (by
      intro i hi p hp hl hu
      obtain ⟨hcut,hp',pp⟩ := pinfo hp
      rw [pairMult, ite_eq_left (show c.cut+1 < smallPrimeQuery (i+1) ∧
        smallPrimeQuery i ≤ Nat.sqrt c.last from ⟨by omega, hl.trans hp'⟩), Nat.cast_mul, mul_div_assoc]
      exact mul_le_mul (Nat.cast_le.mpr (pairUpper_sound c i p hi pp hl))
        (c.price_le_segmentWeight r hu hlo) (c.price_nonneg r p) (Nat.cast_nonneg _))
  apply (roughCofactor_sum_le c.cut c.last (c.price r) (c.price_nonneg r) hcube).trans
  apply (add_le_add hpr hpair).trans_eq
  have heq : (∑ i ∈ range smallPrimeLastIndex,
      (segCount i * (primeMult c i * w i) + segCount i * (pairMult c i * w i))) =
      ∑ i ∈ range smallPrimeLastIndex, cofactorUnits c r i := by
    apply sum_congr rfl
    intro i _
    rw [cofactorUnits_eq, cofactorMult]
    dsimp only [w]
    ring
  rw [← add_div, ← Nat.cast_add, ← sum_add_distrib, heq]

end LegendreP2.Proofs.G24
