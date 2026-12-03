import S9High.S8Full130Registration
import S9High.S8Batch135Registration
import S9High.S8Batch140Registration
import S9High.S8Batch145Registration
import S9High.S8Batch149Registration
import S9High.S8Collected154Registration
import S9High.S8Collected158Registration
import S9High.S8Collected160Registration
namespace ConsecutiveSquares.S8Through161
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs ClosedCusp
set_option maxRecDepth 300000
set_option maxHeartbeats 0
def rows : List (Fin 54) := [0, 1, 2, 3, 4, 5, 6, 7]
theorem certified (i : Fin 54) (hi : i∈rows) (pe : LegendreInputs.PrimeEstimates) :
    GrantRows.RowGoal (S8RowBasis.rowAt i) := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | hi
  · exact S8Full130.goal pe
  rcases hi with rfl | hi
  · exact S8Batch135.goal pe
  rcases hi with rfl | hi
  · exact S8Batch140.goal pe
  rcases hi with rfl | hi
  · exact S8Batch145.goal pe
  rcases hi with rfl | hi
  · exact S8Batch149.goal pe
  rcases hi with rfl | hi
  · exact S8Collected154.goal pe
  rcases hi with rfl | hi
  · exact S8Collected158.goal pe
  subst i
  exact S8Collected160.goal pe
end ConsecutiveSquares.S8Through161
