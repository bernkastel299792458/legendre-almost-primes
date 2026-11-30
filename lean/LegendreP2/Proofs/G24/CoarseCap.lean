import LegendreP2.Proofs.G24.FrozenCap
import LegendreP2.Proofs.G24.FiniteEnvelope

/-! S9 PROOF §§5–6. Keep the exact frozen wheel bill up to a finite
prefix and pay the rest with the reciprocal-square tail and cofactor count. -/

namespace LegendreP2.Proofs.G24
open LegendreP2.Skeleton Finset

def TagCell.coarseCharge (c : TagCell) (r : BandRow) (P : ℕ) : ℚ :=
  c.primeCharge r P + (2*(c.maxN:ℚ)/P + ((c.T:ℚ)+1) + (c.last:ℚ)) *
    (max 0 (r.U-r.V) + 1/1048576)

theorem TagCell.positions_bound (c : TagCell) (p : ℕ) :
    c.wheelPositions p ≤ c.positions p := by
  let B := c.positions p
  have hres : wheelCap c.M (B % c.M) ≤ B % c.M := by
    apply Finset.sup_le
    intro j _
    exact (card_le_card (filter_subset _ _)).trans_eq (card_range _)
  calc
    c.wheelPositions p ≤ (B / c.M) * c.M + B % c.M :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.totient_le _)) hres
    _ = B := by rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]

private theorem TagCell.price_bound (c : TagCell) (r : BandRow) (p : ℕ) :
    c.price r p ≤ max 0 (r.U-r.V) + 1/1048576 := by
  let w := max 0 (min (r.U-r.V) (tagLogUpper p / (r.tau*c.lo) - r.V))
  have hw : w ≤ max 0 (r.U-r.V) := max_le_max_left _ (min_le_left _ _)
  have hn : 0 ≤ w := le_max_left _ _
  have hc := Nat.ceil_lt_add_one (show 0 ≤ 1048576*w by positivity)
  change (⌈1048576*w⌉₊:ℚ) / 1048576 ≤ _
  linarith

theorem TagCell.coarse_bound (c : TagCell) (r : BandRow) (P : ℕ)
    (hP : 0 < P) (hPT : P ≤ c.T) :
    c.primeCharge r c.T + c.quotientCharge r ≤ c.coarseCharge r P := by
  classical
  let A := (Nat.primesLE c.T).filter (c.cut < ·)
  let B := A.filter fun p => ¬p ≤ P
  let J := (Icc 2 c.last).filter fun j : ℕ => c.cut < j.minFac
  let C := max 0 (r.U-r.V) + 1/1048576
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have price (p : ℕ) : c.price r p ≤ C := c.price_bound r p
  have hA : A.filter (· ≤ P) = (Nat.primesLE P).filter (c.cut < ·) := by
    ext p
    simp only [A, mem_filter, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨⟨_, hpr⟩, hcut⟩, hp⟩
      exact ⟨⟨hp,hpr⟩,hcut⟩
    · rintro ⟨⟨hp,hpr⟩,hcut⟩
      exact ⟨⟨⟨hp.trans hPT,hpr⟩,hcut⟩,hp⟩
  have hB : B ⊆ (Nat.primesLE c.T).filter (P < ·) := by
    intro p hp
    obtain ⟨ha, ht⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1, lt_of_not_ge ht⟩
  have split := sum_filter_add_sum_filter_not A (· ≤ P)
    (fun p : ℕ => (c.wheelPositions p : ℚ) * c.price r p)
  rw [hA] at split
  change c.primeCharge r P + (∑ p ∈ B, (c.wheelPositions p:ℚ)*c.price r p) =
      c.primeCharge r c.T at split
  have htail := finiteSquareTail_le c.maxN P c.T (C : ℝ) B (fun p => (c.price r p : ℝ))
    hP (Rat.cast_nonneg.mpr hC) hB (fun p _ => Rat.cast_le.mpr (price p))
  have tail : (∑ p ∈ B, (c.positions p : ℚ) * c.price r p) ≤
      (2*(c.maxN:ℚ)/P + ((c.T:ℚ)+1))*C := by
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact htail
  have hco := finiteCofactorSum_le c.last J (fun j => (c.price r j.minFac : ℝ))
    (C : ℝ) (Rat.cast_nonneg.mpr hC) (filter_subset _ _)
    (fun j _ => Rat.cast_le.mpr (price j.minFac))
  have co : c.quotientCharge r ≤ (c.last:ℚ)*C := by
    unfold TagCell.quotientCharge
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact hco
  have cheaper : (∑ p ∈ B, (c.wheelPositions p:ℚ)*c.price r p) ≤
      ∑ p ∈ B, (c.positions p:ℚ)*c.price r p := by
    apply sum_le_sum
    exact fun p _ => mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (c.positions_bound p)) (c.price_nonneg r p)
  unfold TagCell.coarseCharge
  rw [← split]
  change _ ≤ _ + (_ + _) * C
  rw [add_mul]
  linarith only [cheaper, tail, co]

end LegendreP2.Proofs.G24
