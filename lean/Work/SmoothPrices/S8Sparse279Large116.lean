import SmoothPrices.S8PlanSparse279
namespace K1Next.SmoothPrices.S8Row279.Large116
open LegendreP2.Skeleton LegendreP2.Proofs ClosedCusp
noncomputable section
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelTables
def J116K0caps : List (ℕ×ℕ) := [(76656,9980),(78582,10213),(80738,10470),(83052,10757),(85622,11066),(88484,11408),(91740,11790),(94212,12099),(95280,12223),(96032,12315),(98034,12553),(99280,12694),(100340,12814),(102872,13116),(105602,13447),(108636,13804),(111998,14200),(115713,14640),(119798,15125),(122860,15486)]
abbrev jobJ116K0 := Ledger.editJob values 116 Funded279.job116
theorem J116K0 : PrimeHeightJob r jobJ116K0 (jobJ116K0.block.steps[0]'(by decide +kernel)) :=
  RowWheel.cap_paid (SparseWheel.cap193 p193 rfl J116K0caps (by decide +kernel)) r context.adm context.deg
    290 rfl (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms J116K0
def J116K1caps : List (ℕ×ℕ) := [(70076,9188),(71946,9412),(74012,9663),(76310,9940),(78920,10249),(81816,10600),(85014,10988),(86084,11119),(87950,11342),(88571,11418),(89970,11588),(92252,11854),(92566,11892),(94716,12155),(97400,12480),(100478,12834),(103838,13239),(107624,13682),(111840,14181),(114397,14484)]
abbrev jobJ116K1 := Ledger.editJob values 116 Funded279.job116
theorem J116K1 : PrimeHeightJob r jobJ116K1 (jobJ116K1.block.steps[1]'(by decide +kernel)) :=
  RowWheel.cap_paid (SparseWheel.cap193 p193 rfl J116K1caps (by decide +kernel)) r context.adm context.deg
    290 rfl (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms J116K1
def J116K2caps : List (ℕ×ℕ) := [(67142,8822),(68581,9008),(70191,9201),(71980,9417),(73962,9657),(76158,9923),(78632,10218),(81390,10550),(82332,10669),(83762,10836),(84391,10920),(85314,11025),(87030,11229),(88838,11455),(90908,11693),(93084,11965),(95522,12252),(98190,12573),(101296,12924),(104108,13268)]
abbrev jobJ116K2 := Ledger.editJob values 116 Funded279.job116
theorem J116K2 : PrimeHeightJob r jobJ116K2 (jobJ116K2.block.steps[2]'(by decide +kernel)) :=
  RowWheel.cap_paid (SparseWheel.cap193 p193 rfl J116K2caps (by decide +kernel)) r context.adm context.deg
    290 rfl (.slab .leaf .leaf) _ _ rfl (by decide +kernel) (by decide +kernel)
#print axioms J116K2
end
end K1Next.SmoothPrices.S8Row279.Large116
