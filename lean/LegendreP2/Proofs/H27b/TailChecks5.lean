import LegendreP2.Proofs.H27b.TailTariffs

/-! S5 ASSEMBLY §4. Verified unbounded-row Fourier envelopes. -/
namespace LegendreP2.Proofs.H27b.Tail
open LegendreP2.Proofs.G27

set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem marked3 : let c := (s5Grid 8).marked[3]'(by decide)
    check true c (fee true c) = true := by decide +kernel

theorem marked4 : let c := (s5Grid 8).marked[4]'(by decide)
    check true c (fee true c) = true := by decide +kernel

theorem marked5 : let c := (s5Grid 8).marked[5]'(by decide)
    check true c (fee true c) = true := by decide +kernel

theorem marked6 : let c := (s5Grid 8).marked[6]'(by decide)
    check true c (fee true c) = true := by decide +kernel

theorem marked7 : let c := (s5Grid 8).marked[7]'(by decide)
    check true c (fee true c) = true := by decide +kernel

theorem marked8 : let c := (s5Grid 8).marked[8]'(by decide)
    check true c (fee true c) = true := by decide +kernel

theorem marked9 : let c := (s5Grid 8).marked[9]'(by decide)
    check true c (fee true c) = true := by decide +kernel

theorem marked10 : let c := (s5Grid 8).marked[10]'(by decide)
    check true c (fee true c) = true := by decide +kernel

theorem marked11 : let c := (s5Grid 8).marked[11]'(by decide)
    check true c (fee true c) = true := by decide +kernel


end LegendreP2.Proofs.H27b.Tail
