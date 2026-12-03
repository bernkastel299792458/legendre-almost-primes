import LocalRow23Curve13Over10At200To201Span3
import RowWheel
import Wheel.DirectGrid
import Wheel.Ordered1171

-- SmoothPrices.MiddleAux.R200.Tails
section
namespace ClosedCusp.Aux200WheelTails
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
open LocalRow23Curve13Over10At200To201Span3
theorem admiss : row.Admissible := by decide +kernel
theorem degree : row.DegreeOK := LocalRow23Curve13Over10At200To201Span3.degree
abbrev p1171 := Ordered.p1171
end ClosedCusp.Aux200WheelTails
end
