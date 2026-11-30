import LegendreP2.Proofs.G24.PriceSegments
import LegendreP2.Proofs.G24.CoarseCap
import LegendreP2.Proofs.G24.Wheel2310

/-! S9 PROOF §6. Count all small squared-prime divisors in a shared
interval. Equal quotient widths allow one residue-table lookup per block. -/

namespace LegendreP2.Proofs.G24
open LegendreP2.Skeleton Finset

private theorem width_anti (c : TagCell) {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    c.positions b ≤ c.positions a := by
  change (2*c.maxN) ⌈/⌉ (b^2) ≤ (2*c.maxN) ⌈/⌉ (a^2)
  have hb := ha.trans_le hab
  apply (ceilDiv_le_iff_le_mul (by positivity : 0 < b^2)).mpr
  exact ((ceilDiv_le_iff_le_mul (by positivity : 0 < a^2)).mp le_rfl).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hab 2))

def TagCell.segmentPositions (c : TagCell) (lo hi : ℕ) : ℕ :=
  let B := c.positions (max 1 lo)
  if B = c.positions (max 1 (hi-1)) then
    (B/2310)*480 + wheel2310Cap (B%2310)
  else B

private theorem positions_le_segment (c : TagCell) {p lo hi : ℕ} (hM : c.M = 2310)
    (hp : 0 < p) (hl : lo ≤ p) (hr : p < hi) :
    c.wheelPositions p ≤ c.segmentPositions lo hi := by
  have h1 := width_anti c (by omega : 0 < max 1 lo) (by omega : max 1 lo ≤ p)
  have h2 := width_anti c hp (by omega : p ≤ max 1 (hi-1))
  unfold TagCell.segmentPositions
  dsimp only
  split
  next heq =>
    have he : c.positions p = c.positions (max 1 lo) := by omega
    unfold TagCell.wheelPositions
    rw [he,hM,show (2310:ℕ).totient=480 by decide +kernel]
    exact Nat.add_le_add_left (wheel2310Cap_sound _ (Nat.mod_lt _ (by decide))) _
  next => exact (c.positions_bound p).trans h1

def primeSegmentCost (c : TagCell) (r : BandRow) (lo hi : ℕ) : ℕ :=
  if c.cut+1 < hi ∧ lo ≤ c.T then
    c.segmentPositions lo hi * c.segmentWeight r hi
  else 0

def primeUnits (c : TagCell) (r : BandRow) (i : ℕ) : ℕ :=
  segCount i * primeSegmentCost c r (smallPrimeQuery i) (smallPrimeQuery (i+1))

theorem TagCell.prime_le_segments (c : TagCell) (r : BandRow) (hM : c.M = 2310)
    (hlo : 0 < r.tau*c.lo) (hbound : c.T < smallPrimeQuery smallPrimeLastIndex) :
    c.primeCharge r c.T ≤ ((∑ i ∈ range smallPrimeLastIndex, primeUnits c r i : ℕ):ℚ)/1048576 := by
  let S := (Nat.primesLE c.T).filter (c.cut < ·)
  let g (i : ℕ) : ℚ :=
    (primeSegmentCost c r (smallPrimeQuery i) (smallPrimeQuery (i+1)):ℚ)/1048576
  have h := smallSegments_sum_le S (fun p => (c.wheelPositions p : ℚ)*c.price r p) g
    (fun p hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2)
    (fun p hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).1.trans_lt hbound)
    (fun _ _ => by dsimp [g]; positivity) (by
      intro i _ p hp hl hr
      obtain ⟨hmem,hc⟩ := mem_filter.mp hp
      obtain ⟨hT,hp⟩ := Nat.mem_primesLE.mp hmem
      dsimp only [g]
      unfold primeSegmentCost
      rw [ite_eq_left ⟨by omega, hl.trans hT⟩,Nat.cast_mul,mul_div_assoc]
      exact mul_le_mul (Nat.cast_le.mpr (positions_le_segment c hM hp.pos hl hr))
        (c.price_le_segmentWeight r hr hlo) (c.price_nonneg r p) (Nat.cast_nonneg _))
  apply h.trans_eq
  simp only [primeUnits, Nat.cast_sum, Nat.cast_mul, sum_div, g, mul_div_assoc]

end LegendreP2.Proofs.G24
