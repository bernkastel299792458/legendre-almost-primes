import LegendreP2.Proofs.H27a.PriceCheck01
import LegendreP2.Proofs.H27a.PriceCheck07
import LegendreP2.Proofs.H27a.PriceCheck11
import LegendreP2.Proofs.H27a.PriceCheck14

/-! S8/S7 §3–4. All 16 interpolated layers satisfy the fine-grid test. -/
namespace LegendreP2.Proofs.H27a.Price
theorem pieces_valid : Valid pieces 16 := by
  intro n hn hd j hj
  match n with
  | 0 => omega
  | 1 => exact valid1 ⟨j,hj⟩
  | 2 => exact valid2 ⟨j,hj⟩
  | 3 => exact valid3 ⟨j,hj⟩
  | 4 => exact valid4 ⟨j,hj⟩
  | 5 => exact valid5 ⟨j,hj⟩
  | 6 => exact valid6 ⟨j,hj⟩
  | 7 => exact valid7 ⟨j,hj⟩
  | 8 => exact valid8 ⟨j,hj⟩
  | 9 => exact valid9 ⟨j,hj⟩
  | 10 => exact valid10 ⟨j,hj⟩
  | 11 => exact valid11 ⟨j,hj⟩
  | 12 => exact valid12 ⟨j,hj⟩
  | 13 => exact valid13 ⟨j,hj⟩
  | 14 => exact valid14 ⟨j,hj⟩
  | 15 => exact valid15 ⟨j,hj⟩
  | 16 => exact valid16 ⟨j,hj⟩
  | k+17 => omega
end LegendreP2.Proofs.H27a.Price
