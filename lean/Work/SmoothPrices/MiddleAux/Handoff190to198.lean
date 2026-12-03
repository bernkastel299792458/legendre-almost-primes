import SmoothPrices.MiddleAux.Handoff190.B03
import SmoothPrices.MiddleAux.Handoff192.B03
import SmoothPrices.MiddleAux.Handoff193.B03
import SmoothPrices.MiddleAux.Handoff194.B03
import SmoothPrices.MiddleAux.Handoff195.B06
import SmoothPrices.MiddleAux.Handoff196.B10
import SmoothPrices.MiddleAux.Handoff197.B10

namespace ClosedCusp.MiddleRecovery
open ConsecutiveSquares.WindowUnion
theorem paid190to198 (pe : LegendreInputs.PrimeEstimates) : Paid 190 198 :=
  (ConsecutiveSquares.WindowUnion.join (b:=197) (c:=197) (by decide +kernel) (ConsecutiveSquares.WindowUnion.join (b:=196) (c:=196) (by decide +kernel) (ConsecutiveSquares.WindowUnion.join (b:=195) (c:=195) (by decide +kernel) (ConsecutiveSquares.WindowUnion.join (b:=194) (c:=194) (by decide +kernel) (ConsecutiveSquares.WindowUnion.join (b:=193) (c:=193) (by decide +kernel) (ConsecutiveSquares.WindowUnion.join (b:=192) (c:=192) (by decide +kernel) (ClosedCusp.Aux190LightFunding.interval pe) (ClosedCusp.Aux192FastFunding.interval pe)) (ClosedCusp.Aux193LightFunding.interval pe)) (ClosedCusp.Aux194FastFunding.interval pe)) (ClosedCusp.Aux195LightFunding.interval pe)) (ClosedCusp.Aux196LightFunding.interval pe)) (ClosedCusp.Aux197LightFunding.interval pe))
#print axioms paid190to198
end ClosedCusp.MiddleRecovery
