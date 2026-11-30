import LegendreP2.Proofs.G27.PriceCoarse
import LegendreP2.Proofs.G27.PriceFine
import LegendreP2.Proofs.G27.PriceQueryBounds
import LegendreP2.Proofs.G27.PriceNormParts

/-! S7 [339,340]. Instantiate the mixed-grid query bound using the two
frozen natural-number tables, including the coarse-grid norm at layer 64. -/
namespace LegendreP2.Proofs.G27.RosserPrice
open LegendreP2.Skeleton Finset

private def tables : Tables := ⟨Coarse.words, Fine.words⟩

private theorem coarseNormChecks : tables.NormChecks := coarseNorm64Checks

theorem coarseNorm (u : ℝ) (hu : 2 ≤ u) :
    lossLayer (100027/100000) 64 u ≤ (1/1000000)*rosserH u :=
  tables.coarseNorm Coarse.checked coarseNormChecks u hu

private def divisionCost (s : ℚ) (n : ℕ) : ℚ :=
  let b := tables.bookAt n
  (b.divisionHeight n ⌊s*b.grid⌋₊ : ℚ) / 2^180

def price (side : TreeSide) (s : ℚ) : ℚ :=
  (∑ n ∈ range 65, if n%2 = (if side = .lower then 0 else 1) then divisionCost s n else 0) + 1/20000

private theorem price_eq (side : TreeSide) (s : ℚ) : price side s = tables.price side s := by
  simp only [price, divisionCost, Tables.price, Tables.costAt, PriceBook.divisionHeight_eq]

theorem price_sound (rs : RosserAPI) (side : TreeSide) (s cap : ℚ) (hs : 2 ≤ s)
    (hc : price side s ≤ cap) (j : ℕ) :
    layerSum side (100027/100000) (s:ℝ) j ≤ (cap:ℝ) :=
  tables.price_sound Coarse.checked Fine.checked coarseNormChecks rs side s cap hs
    (by simpa only [price_eq] using hc) j

end LegendreP2.Proofs.G27.RosserPrice
