import LegendreP2.Final.Merged
import Low161Certified
import Paid163
import Low165Certified
import Low171Certified
import Low175Certified
import Low177Certified
import Low180Certified
import SmoothPrices.MiddleAux.Handoff190.B03
import SmoothPrices.MiddleAux.Handoff192.B03
import SmoothPrices.MiddleAux.Handoff193.B03
import SmoothPrices.MiddleAux.Handoff194.B03
import SmoothPrices.MiddleAux.Handoff195.B06
import SmoothPrices.MiddleAux.Handoff196.B10
import SmoothPrices.MiddleAux.Handoff190to198
import PrimeAlternative.SmoothSquares.OriginalWindows.Simplified293.R228Final
import S8Middle200Certified
import S8.Medium293.R232Final00
import S8.Medium293.R234Final00
import S8.RealRows.Hybrid258Closed
import S8.MiddleRows.R201.B08
import S8.MiddleRows.R202.B08
import S8.MiddleRows.R203.B08
import S8.MiddleRows.R204.B13
import S8.MiddleRows.R205.B16
import S8.MiddleRows.R206.B17
import S8.MiddleRows.R207.B20
import S8.MiddleRows.R208.B23
import S8.MiddleRows.Panel209.B25
import S8.MiddleRows.R210.B18
import S8.MiddleRows.R211.B19
import S8.MiddleRows.R212.B21
import S8.MiddleRows.R213.B22
import S8.MiddleRows.R214.B24
import S8.MiddleRows.R215.B26
import S8.MiddleRows.R216.B28
import S8.MiddleRows.R217.B27
import PrimeAlternative.SmoothSquares.OriginalWindows.Simplified293.R218Final
import PrimeAlternative.SmoothSquares.OriginalWindows.Simplified293.R220Final
import PrimeAlternative.SmoothSquares.OriginalWindows.Simplified293.R222Final
import PrimeAlternative.SmoothSquares.OriginalWindows.Simplified293.R224Final
import PrimeAlternative.SmoothSquares.OriginalWindows.Simplified293.R226Final
import S8.RealRows.Dyadic236Closed
import S8.RealRows.Dyadic237Closed
import S8.RealRows.Dyadic240Closed
import S8.RealRows.Dyadic244Closed
import S8.RealRows.Dyadic247Closed
import S8.RealRows.Dyadic250Closed

namespace LegendreP2.S8Progress
open ConsecutiveSquares.WindowUnion

/-- The simplified row uses the same prime estimates as the merged theorem. -/
theorem p228 (pe : LegendreInputs.PrimeEstimates) : Paid 228 230 :=
  ClosedCusp.Simplified293Row228.Closed.interval pe

theorem low161to180 (pe : LegendreInputs.PrimeEstimates) : Paid 161 180 := by
  have a : Paid 161 165 := join (by decide +kernel) (p161 pe) (p163 pe)
  have b : Paid 165 175 := join (by decide +kernel) (p165 pe) (p171 pe)
  have c : Paid 175 180 := join (by decide +kernel) (p175 pe) (p177 pe)
  exact join (by decide +kernel) (join (by decide +kernel) a b) c

theorem low161to184 (pe : LegendreInputs.PrimeEstimates) : Paid 161 184 :=
  join (by decide +kernel) (low161to180 pe) (p180 pe)

theorem p190to194 (pe : LegendreInputs.PrimeEstimates) : Paid 190 194 := by
  have a : Paid 190 193 := join (by decide +kernel)
    (ClosedCusp.Aux190LightFunding.interval pe) (ClosedCusp.Aux192FastFunding.interval pe)
  exact join (by decide +kernel) a (ClosedCusp.Aux193LightFunding.interval pe)

theorem p190to195 (pe : LegendreInputs.PrimeEstimates) : Paid 190 195 :=
  join (by decide +kernel) (p190to194 pe) (ClosedCusp.Aux194FastFunding.interval pe)

theorem p190to196 (pe : LegendreInputs.PrimeEstimates) : Paid 190 196 :=
  join (by decide +kernel) (p190to195 pe) (ClosedCusp.Aux195LightFunding.interval pe)

theorem p190to197 (pe : LegendreInputs.PrimeEstimates) : Paid 190 197 :=
  join (by decide +kernel) (p190to196 pe) (ClosedCusp.Aux196LightFunding.interval pe)

theorem p232 (pe : LegendreInputs.PrimeEstimates) : Paid 232 234 :=
  ClosedCusp.Medium293Row232.Closed.interval pe

theorem p234 (pe : LegendreInputs.PrimeEstimates) : Paid 234 236 :=
  ClosedCusp.Medium293Row234.Closed.interval pe

/-! Assembly of the source-verified S8 intervals. -/

theorem paid200to230 (pe : LegendreInputs.PrimeEstimates) : Paid 200 230 := by
  have h202 : Paid 200 202 := join (by decide +kernel) (p200 pe) (ClosedCusp.Aux201Funding.interval pe)
  have h203 : Paid 200 203 := join (by decide +kernel) h202 (ClosedCusp.Aux202Funding.interval pe)
  have h204 : Paid 200 204 := join (by decide +kernel) h203 (ClosedCusp.Aux203Funding.interval pe)
  have h205 : Paid 200 205 := join (by decide +kernel) h204 (ClosedCusp.Aux204Funding.interval pe)
  have h206 : Paid 200 206 := join (by decide +kernel) h205 (ClosedCusp.Aux205Funding.interval pe)
  have h207 : Paid 200 207 := join (by decide +kernel) h206 (ClosedCusp.Aux206Funding.interval pe)
  have h208 : Paid 200 208 := join (by decide +kernel) h207 (ClosedCusp.Aux207Funding.interval pe)
  have h209 : Paid 200 209 := join (by decide +kernel) h208 (ClosedCusp.Aux208Funding.interval pe)
  have h210 : Paid 200 210 := join (by decide +kernel) h209 (ClosedCusp.Panel209Funding.interval pe)
  have h211 : Paid 200 211 := join (by decide +kernel) h210 (ClosedCusp.Aux210Funding.interval pe)
  have h212 : Paid 200 212 := join (by decide +kernel) h211 (ClosedCusp.Aux211Funding.interval pe)
  have h213 : Paid 200 213 := join (by decide +kernel) h212 (ClosedCusp.Aux212Funding.interval pe)
  have h214 : Paid 200 214 := join (by decide +kernel) h213 (ClosedCusp.Aux213Funding.interval pe)
  have h215 : Paid 200 215 := join (by decide +kernel) h214 (ClosedCusp.Aux214Funding.interval pe)
  have h216 : Paid 200 216 := join (by decide +kernel) h215 (ClosedCusp.Aux215Funding.interval pe)
  have h217 : Paid 200 217 := join (by decide +kernel) h216 (ClosedCusp.Aux216Funding.interval pe)
  have h218 : Paid 200 218 := join (by decide +kernel) h217 (ClosedCusp.Aux217Funding.interval pe)
  have h220 : Paid 200 220 := join (by decide +kernel) h218 (ClosedCusp.Simplified293Row218.Closed.interval pe)
  have h222 : Paid 200 222 := join (by decide +kernel) h220 (ClosedCusp.Simplified293Row220.Closed.interval pe)
  have h224 : Paid 200 224 := join (by decide +kernel) h222 (ClosedCusp.Simplified293Row222.Closed.interval pe)
  have h226 : Paid 200 226 := join (by decide +kernel) h224 (ClosedCusp.Simplified293Row224.Closed.interval pe)
  have h228 : Paid 200 228 := join (by decide +kernel) h226 (ClosedCusp.Simplified293Row226.Closed.interval pe)
  exact join (by decide +kernel) h228 (p228 pe)

theorem paid232to254 (pe : LegendreInputs.PrimeEstimates) : Paid 232 254 := by
  have h236 : Paid 232 236 := join (by decide +kernel) (p232 pe) (p234 pe)
  have h237 : Paid 232 237 := join (by decide +kernel) h236 (ClosedCusp.Dyadic236.Collected.interval pe)
  have h240 : Paid 232 240 := join (by decide +kernel) h237 (ClosedCusp.Dyadic237.Collected.interval pe)
  have h244 : Paid 232 244 := join (by decide +kernel) h240 (ClosedCusp.Dyadic240.Collected.interval pe)
  have h247 : Paid 232 247 := join (by decide +kernel) h244 (ClosedCusp.Dyadic244.Collected.interval pe)
  have h250 : Paid 232 250 := join (by decide +kernel) h247 (ClosedCusp.Dyadic247.Collected.interval pe)
  exact join (by decide +kernel) h250 (ClosedCusp.Dyadic250.Collected.interval pe)

theorem fromEstimates (pe : LegendreInputs.PrimeEstimates) : LegendreAlmostPrime :=
  Merged.fromEstimates pe (low161to184 pe) (ClosedCusp.MiddleRecovery.paid190to198 pe)
    (paid200to230 pe) (paid232to254 pe)
    (ClosedCusp.Hybrid258.Collected.interval pe)

theorem main (h : LegendreInputs.Dusart56) : LegendreAlmostPrime :=
  fromEstimates (Assembly.derive h)

end LegendreP2.S8Progress
