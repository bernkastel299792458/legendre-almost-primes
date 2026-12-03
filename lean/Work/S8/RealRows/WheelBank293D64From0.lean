import S8.RealRows.WheelBank293D64Data
namespace ClosedCusp.WheelBank293D64
open LegendreP2.Skeleton LegendreP2.Proofs
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables H25.WheelTables.QuotientTable K1Next.SmoothPrices.SparseWheel
theorem width0 : Between verifyWidth 0 4 := fromCheck verifyWidth 0 4 (by decide +kernel)
theorem width4 : Between verifyWidth 4 8 := fromCheck verifyWidth 4 4 (by decide +kernel)
theorem width8 : Between verifyWidth 8 12 := fromCheck verifyWidth 8 4 (by decide +kernel)
theorem width12 : Between verifyWidth 12 16 := fromCheck verifyWidth 12 4 (by decide +kernel)
theorem width16 : Between verifyWidth 16 20 := fromCheck verifyWidth 16 4 (by decide +kernel)
theorem width20 : Between verifyWidth 20 24 := fromCheck verifyWidth 20 4 (by decide +kernel)
theorem width24 : Between verifyWidth 24 28 := fromCheck verifyWidth 24 4 (by decide +kernel)
theorem width28 : Between verifyWidth 28 32 := fromCheck verifyWidth 28 4 (by decide +kernel)
theorem width32 : Between verifyWidth 32 36 := fromCheck verifyWidth 32 4 (by decide +kernel)
theorem width36 : Between verifyWidth 36 40 := fromCheck verifyWidth 36 4 (by decide +kernel)
theorem width40 : Between verifyWidth 40 44 := fromCheck verifyWidth 40 4 (by decide +kernel)
theorem width44 : Between verifyWidth 44 48 := fromCheck verifyWidth 44 4 (by decide +kernel)
theorem width48 : Between verifyWidth 48 52 := fromCheck verifyWidth 48 4 (by decide +kernel)
theorem width52 : Between verifyWidth 52 56 := fromCheck verifyWidth 52 4 (by decide +kernel)
theorem width56 : Between verifyWidth 56 60 := fromCheck verifyWidth 56 4 (by decide +kernel)
theorem width60 : Between verifyWidth 60 64 := fromCheck verifyWidth 60 4 (by decide +kernel)
theorem width64 : Between verifyWidth 64 68 := fromCheck verifyWidth 64 4 (by decide +kernel)
theorem width68 : Between verifyWidth 68 72 := fromCheck verifyWidth 68 4 (by decide +kernel)
end
end ClosedCusp.WheelBank293D64
