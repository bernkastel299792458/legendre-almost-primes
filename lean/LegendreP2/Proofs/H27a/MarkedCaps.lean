import LegendreP2.Proofs.G27.BadCheck

/-! S8 §3 and S7 §4. Kernel-checked exponential caps reusable by every marked key. -/
namespace LegendreP2.Proofs.H27a
open LegendreP2.Proofs.G27
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000
private def capNums : Array ℕ := #[
  1000000001, 882496904, 778800785, 687289280, 606530661, 535261430, 472366554, 416862021,
  367879443, 324652469, 286504798, 252839597, 223130162, 196911677, 173773945, 153354968,
  135335285, 119432970, 105399226, 93014491, 82085000, 72439759, 63927863, 56416141,
  49787070, 43936935, 38774209, 34218120, 30197385, 26649099, 23517747, 20754339,
  18315640, 16163496, 14264235, 12588144, 11108998, 9803657, 8651697, 7635096,
  6737948, 5946219, 5247520, 4630920, 4086773, 3606565, 3182782, 2808796,
  2478754, 2187493, 1930456, 1703621, 1503441, 1326782, 1170881, 1033299,
  911883, 804735, 710176, 626728, 553086, 488097, 430744, 380130,
  335464, 296046, 261260, 230561, 203470, 179562, 158463, 139843,
  123411]
def markCapNum (j : ℕ) : ℕ := capNums[j]!
def MarkCapOK (j : ℕ) : Prop := 0 < badExpLower ((j:ℚ)/8) ∧
  1 ≤ ((markCapNum j:ℚ)/10^9)*badExpLower ((j:ℚ)/8)
instance (j : ℕ) : Decidable (MarkCapOK j) := by unfold MarkCapOK; infer_instance
private theorem caps : ∀ j : Fin 73, MarkCapOK j.val := by decide +kernel
theorem markCap_sound (j : ℕ) (h : j < 73) : MarkCapOK j := caps ⟨j,h⟩
end LegendreP2.Proofs.H27a
