import LegendreP2.Proofs.G27.PriceBook

/-! S7 [339,340]. Split a Rosser rectangle row into consecutive bounded
checks. Division with remainder assigns each checked column to its block. -/
namespace LegendreP2.Proofs.G27.RosserPrice.PriceBook

def blockOK (b : PriceBook) (n start width : ℕ) : Bool :=
  (List.range width).all fun k => decide (b.Cell n (start+k))

theorem rowOK_of_blocks (b : PriceBook) (n width blocks : ℕ)
    (hw : 0 < width) (hs : (n+2)*b.grid = blocks*width)
    (checked : ∀ i : Fin blocks, b.blockOK n (width*i.val) width = true) :
    b.rowOK n = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have hb : j/width < blocks := (Nat.div_lt_iff_lt_mul hw).mpr
    (by rw [← hs]; exact List.mem_range.mp hj)
  have hk := List.all_eq_true.mp (checked ⟨j/width,hb⟩) (j%width)
    (List.mem_range.mpr (Nat.mod_lt _ hw))
  change decide (b.Cell n (width*(j/width)+j%width)) = true at hk
  simpa only [Nat.div_add_mod] using hk

end LegendreP2.Proofs.G27.RosserPrice.PriceBook

namespace LegendreP2.Proofs.G27.RosserPrice

def queryBlock (f : ℕ → Bool) (start width : ℕ) : Bool :=
  (List.range width).all fun k => f (start+k)

theorem query_of_blocks {f : ℕ → Bool} {width blocks : ℕ} (hw : 0 < width)
    (hs : ∀ i : Fin blocks, queryBlock f (width*i.val) width = true)
    (j : ℕ) (hj : j < blocks*width) : f j = true := by
  have hb := (Nat.div_lt_iff_lt_mul hw).mpr hj
  have hk := List.all_eq_true.mp (hs ⟨j/width,hb⟩) (j%width)
    (List.mem_range.mpr (Nat.mod_lt _ hw))
  change f (width*(j/width)+j%width) = true at hk
  simpa only [Nat.div_add_mod] using hk

end LegendreP2.Proofs.G27.RosserPrice
