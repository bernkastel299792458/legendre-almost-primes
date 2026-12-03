import LegendreP2.Proofs.H27a.PriceData01
import LegendreP2.Proofs.H27a.PriceData07
import LegendreP2.Proofs.H27a.PriceData11
import LegendreP2.Proofs.H27a.PriceData14

/-! S8/S7 §3–4. The first 16 Rosser layers at logical mesh 1/32768. -/
namespace LegendreP2.Proofs.H27a.Price
def pieces : Table
  | 1, j => decode PriceData01.row1 384 j
  | 2, j => decode PriceData01.row2 512 j
  | 3, j => decode PriceData01.row3 640 j
  | 4, j => decode PriceData01.row4 768 j
  | 5, j => decode PriceData01.row5 896 j
  | 6, j => decode PriceData01.row6 1024 j
  | 7, j => decode PriceData07.row7 1152 j
  | 8, j => decode PriceData07.row8 1280 j
  | 9, j => decode PriceData07.row9 1408 j
  | 10, j => decode PriceData07.row10 1536 j
  | 11, j => decode PriceData11.row11 1664 j
  | 12, j => decode PriceData11.row12 1792 j
  | 13, j => decode PriceData11.row13 1920 j
  | 14, j => decode PriceData14.row14 2048 j
  | 15, j => decode PriceData14.row15 2176 j
  | 16, j => decode PriceData14.row16 2304 j
  | _, _ => default

end LegendreP2.Proofs.H27a.Price
