import LegendreP2.Proofs.G23.TightGeometry
import LegendreP2.Interval.Exp

/-! S9 [46,50]. Three marked-prime weight tiers and their strict integer
cutoffs on each quarter-cell. The price is checked on real prime numerators
with a common lower density and an absolute count of all lattice errors. -/
namespace LegendreP2.Proofs.G23
open LegendreP2.Skeleton

def markCutA : Fin 16 → ℕ := ![72, 73, 75, 77, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 99, 101]

def markCutB : Fin 16 → ℕ := ![130, 133, 137, 141, 144, 148, 152, 156, 160, 165, 169, 173, 178, 183, 188, 193]

def markCutC : Fin 16 → ℕ := ![236, 243, 250, 258, 266, 274, 282, 290, 299, 308, 317, 327, 336, 346, 357, 367]

def markCutD : Fin 16 → ℕ := ![416, 429, 444, 458, 474, 489, 506, 523, 540, 558, 577, 596, 616, 636, 657, 679]

def markDensityNum : Fin 16 → ℕ := ![86172, 85024, 84471, 83660, 83142, 82386, 81900, 81660, 80975, 80313, 79671, 78843, 78239, 77463, 76713, 76169]

def markError : Fin 16 → ℕ := ![276528, 294256, 303120, 316416, 325280, 338576, 347440, 351872, 365168, 378464, 391760, 409488, 422784, 440512, 458240, 471536]

def markDensity (i : Fin 16) : ℚ := (markDensityNum i : ℚ) / 1000000
def markPrimes (i : Fin 16) : Finset ℕ :=
  ((Finset.range (markCutD i)).filter Nat.Prime).filter fun p => markCutA i ≤ p
def markWeight (i : Fin 16) (p : ℕ) : ℚ :=
  if markCutC i ≤ p then 204/1000 else if markCutB i ≤ p then 179/1000 else 154/1000
def markShare (i : Fin 16) (p : ℕ) : ℚ :=
  markDensity i / p - markError i / ((1-11/50)*(2*cellN i : ℚ))

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

theorem mark_prices : ∀ i : Fin 16,
    10583839/100000000 ≤ (259/500 * cellLo i) *
      ∑ p ∈ markPrimes i, markWeight i p * markShare i p := by
  decide +kernel

theorem mark_nonnegative : ∀ i : Fin 16, ∀ p ∈ markPrimes i, 0 ≤ markShare i p := by
  decide +kernel

theorem mark_cuts : ∀ i : Fin 16,
    (LegendreP2.Interval.expPoint 10 (178/1000*(259/500)*cellHi i)).hi ≤ markCutA i ∧
    (LegendreP2.Interval.expPoint 10 (203/1000*(259/500)*cellHi i)).hi ≤ markCutB i ∧
    (LegendreP2.Interval.expPoint 10 (228/1000*(259/500)*cellHi i)).hi ≤ markCutC i ∧
    ((markCutD i-1 : ℕ) : ℚ) <
      (LegendreP2.Interval.expPoint 10 (253/1000*(259/500)*cellLo i)).lo := by
  decide +kernel

end LegendreP2.Proofs.G23

