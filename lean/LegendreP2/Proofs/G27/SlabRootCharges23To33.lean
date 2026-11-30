import LegendreP2.Proofs.G27.SlabChargeSample

/-! S7 [339,340], root Fourier blocks 23–33. Each theorem certifies
the original fee against its six-term interval upper bound. -/
namespace LegendreP2.Proofs.G27.SlabRows

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem root23 : checkRoot 23 = true := by decide +kernel
theorem root24 : checkRoot 24 = true := by decide +kernel
theorem root25 : checkRoot 25 = true := by decide +kernel
theorem root26 : checkRoot 26 = true := by decide +kernel
theorem root27 : checkRoot 27 = true := by decide +kernel
theorem root28 : checkRoot 28 = true := by decide +kernel
theorem root29 : checkRoot 29 = true := by decide +kernel
theorem root30 : checkRoot 30 = true := by decide +kernel
theorem root31 : checkRoot 31 = true := by decide +kernel
theorem root32 : checkRoot 32 = true := by decide +kernel
theorem root33 : checkRoot 33 = true := by decide +kernel

end LegendreP2.Proofs.G27.SlabRows
