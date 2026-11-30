import LegendreP2.Proofs.G27.SlabChargeSample

/-! S7 [339,340], root Fourier blocks 12–22. Each theorem certifies
the original fee against its six-term interval upper bound. -/
namespace LegendreP2.Proofs.G27.SlabRows

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem root12 : checkRoot 12 = true := by decide +kernel
theorem root13 : checkRoot 13 = true := by decide +kernel
theorem root14 : checkRoot 14 = true := by decide +kernel
theorem root15 : checkRoot 15 = true := by decide +kernel
theorem root16 : checkRoot 16 = true := by decide +kernel
theorem root17 : checkRoot 17 = true := by decide +kernel
theorem root18 : checkRoot 18 = true := by decide +kernel
theorem root19 : checkRoot 19 = true := by decide +kernel
theorem root20 : checkRoot 20 = true := by decide +kernel
theorem root21 : checkRoot 21 = true := by decide +kernel
theorem root22 : checkRoot 22 = true := by decide +kernel

end LegendreP2.Proofs.G27.SlabRows
