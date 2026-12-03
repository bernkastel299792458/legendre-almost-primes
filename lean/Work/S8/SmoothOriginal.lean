import S8.SmoothTile
import LegendreP2.Proofs.H28.Interfaces
import MultiRemaining

namespace ClosedCusp.SmoothOriginal
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 S8SmoothMoments

theorem frozen (pe : LegendreInputs.PrimeEstimates) (i : ℕ) (hi : i<9) (job : BlockJob) (lev cut top : ℚ)
    (tiles : List Tile) (bits : ℕ) (hb : (Q4.k1Row i).hi=some top)
    (cover : coversSlabs (fun s : Tile=>s.data.loL) (fun s=>s.data.hiL) (Q4.k1Row i).lo top tiles=true)
    (all : ∀ s∈tiles, tileCheck (Q4.k1Row i) job lev cut s bits=true) : OscillationJob (Q4.k1Row i) job := by
  obtain ⟨adm,degree⟩ := rowsGeometry k1RowsChecked _ (Q4.k1Row_mem i hi)
  exact paid_list pe rosser _ adm degree job lev cut top tiles bits hb cover all

#print axioms frozen
end ClosedCusp.SmoothOriginal
