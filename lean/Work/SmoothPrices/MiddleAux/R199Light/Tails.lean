import Wheel.Ordered1129
import LocalRow21Curve13Over10At199To200Span6
import RowWheel
import Wheel.DirectGrid
namespace ClosedCusp.Aux199WheelTails
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
open LocalRow21Curve13Over10At199To200Span6
theorem admiss : row.Admissible := by decide +kernel
theorem degree : row.DegreeOK := LocalRow21Curve13Over10At199To200Span6.degree
abbrev p1129 := Ordered.p1129
end ClosedCusp.Aux199WheelTails
