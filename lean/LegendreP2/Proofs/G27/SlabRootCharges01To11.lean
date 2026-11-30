import LegendreP2.Proofs.G27.SlabChargeSample

/-! S7 [339,340], root Fourier blocks 1–11. Each theorem certifies
the original fee against its six-term interval upper bound. -/
namespace LegendreP2.Proofs.G27.SlabRows

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem root1 : checkRoot 1 = true := by decide +kernel
theorem root2 : checkRoot 2 = true := by decide +kernel
theorem root3 : checkRoot 3 = true := by decide +kernel
theorem root4 : checkRoot 4 = true := by decide +kernel
theorem root5 : checkRoot 5 = true := by decide +kernel
theorem root6 : checkRoot 6 = true := by decide +kernel
theorem root7 : checkRoot 7 = true := by decide +kernel
theorem root8 : checkRoot 8 = true := by decide +kernel
theorem root9 : checkRoot 9 = true := by decide +kernel
theorem root10 : checkRoot 10 = true := by decide +kernel
theorem root11 : checkRoot 11 = true := by decide +kernel

end LegendreP2.Proofs.G27.SlabRows
