import LegendreP2.Proofs.H27a.PriceAssembly
import LegendreP2.Proofs.H27a.PriceValid

/-! S8 §3, S7 §4. Instantiate the fine Rosser prices with the frozen
certificates for layers 1–16 and the G27 certificates for layers 17–64. -/
namespace LegendreP2.Proofs.H27a.Price
open LegendreP2.Skeleton

def sharpPrice := mixedPrice pieces

theorem sharpPrice_sound (rs : RosserAPI) (side : TreeSide) (s cap : ℚ) (hs : 2 ≤ s)
    (hpos : 0 < G27.badExpLower s) (hc : sharpPrice side s ≤ cap) (j : ℕ) :
    layerSum side (100027/100000) (s:ℝ) j ≤ (cap:ℝ) :=
  mixedPrice_sound pieces pieces_valid rs side s cap hs hpos hc j

end LegendreP2.Proofs.H27a.Price
