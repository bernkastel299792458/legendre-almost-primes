import S8RowBasis
import LegendreP2.Final.K1Rows

namespace ClosedCusp.S8RowBasis
open LegendreP2.Skeleton

theorem mem (i : Fin 54) : rowAt i ∈ s8Rows := List.getElem_mem _

theorem geometry (i : Fin 54) : (rowAt i).Admissible ∧ (rowAt i).DegreeOK :=
  LegendreP2.Final.rowsGeometry (upperRowsChecked .s8) _ (mem i)

#print axioms geometry
end ClosedCusp.S8RowBasis
