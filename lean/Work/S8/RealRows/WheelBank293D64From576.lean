import S8.RealRows.WheelBank293D64Data
namespace ClosedCusp.WheelBank293D64
open LegendreP2.Skeleton LegendreP2.Proofs
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables H25.WheelTables.QuotientTable K1Next.SmoothPrices.SparseWheel
theorem width576 : Between verifyWidth 576 580 := fromCheck verifyWidth 576 4 (by decide +kernel)
theorem width580 : Between verifyWidth 580 584 := fromCheck verifyWidth 580 4 (by decide +kernel)
theorem width584 : Between verifyWidth 584 588 := fromCheck verifyWidth 584 4 (by decide +kernel)
theorem width588 : Between verifyWidth 588 592 := fromCheck verifyWidth 588 4 (by decide +kernel)
theorem width592 : Between verifyWidth 592 596 := fromCheck verifyWidth 592 4 (by decide +kernel)
theorem width596 : Between verifyWidth 596 600 := fromCheck verifyWidth 596 4 (by decide +kernel)
theorem width600 : Between verifyWidth 600 604 := fromCheck verifyWidth 600 4 (by decide +kernel)
theorem width604 : Between verifyWidth 604 608 := fromCheck verifyWidth 604 4 (by decide +kernel)
theorem width608 : Between verifyWidth 608 612 := fromCheck verifyWidth 608 4 (by decide +kernel)
theorem width612 : Between verifyWidth 612 616 := fromCheck verifyWidth 612 4 (by decide +kernel)
theorem width616 : Between verifyWidth 616 620 := fromCheck verifyWidth 616 4 (by decide +kernel)
theorem width620 : Between verifyWidth 620 624 := fromCheck verifyWidth 620 4 (by decide +kernel)
end
end ClosedCusp.WheelBank293D64
