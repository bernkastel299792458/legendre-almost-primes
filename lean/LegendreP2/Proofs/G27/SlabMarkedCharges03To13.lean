import LegendreP2.Proofs.G27.SlabChargeSample

/-! S7 [339,340], marked Fourier blocks 3–13. Each theorem certifies
the original fee against its six-term interval upper bound. -/
namespace LegendreP2.Proofs.G27.SlabRows

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem marked3 : checkMarked 3 = true := by decide +kernel
theorem marked4 : checkMarked 4 = true := by decide +kernel
theorem marked5 : checkMarked 5 = true := by decide +kernel
theorem marked6 : checkMarked 6 = true := by decide +kernel
theorem marked7 : checkMarked 7 = true := by decide +kernel
theorem marked8 : checkMarked 8 = true := by decide +kernel
theorem marked9 : checkMarked 9 = true := by decide +kernel
theorem marked10 : checkMarked 10 = true := by decide +kernel
theorem marked11 : checkMarked 11 = true := by decide +kernel
theorem marked12 : checkMarked 12 = true := by decide +kernel
theorem marked13 : checkMarked 13 = true := by decide +kernel

end LegendreP2.Proofs.G27.SlabRows
