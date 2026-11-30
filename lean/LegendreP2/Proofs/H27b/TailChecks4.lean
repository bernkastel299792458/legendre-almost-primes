import LegendreP2.Proofs.H27b.TailTariffs

/-! S5 ASSEMBLY §4. Verified unbounded-row Fourier envelopes. -/
namespace LegendreP2.Proofs.H27b.Tail
open LegendreP2.Proofs.G27

set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem root36 : let c := (s5Grid 8).deduct[36]'(by decide)
    check false c (fee false c) = true := by decide +kernel

theorem root37 : let c := (s5Grid 8).deduct[37]'(by decide)
    check false c (fee false c) = true := by decide +kernel

theorem root38 : let c := (s5Grid 8).deduct[38]'(by decide)
    check false c (fee false c) = true := by decide +kernel

theorem root39 : let c := (s5Grid 8).deduct[39]'(by decide)
    check false c (fee false c) = true := by decide +kernel

theorem root40 : let c := (s5Grid 8).deduct[40]'(by decide)
    check false c (fee false c) = true := by decide +kernel

theorem root41 : let c := (s5Grid 8).deduct[41]'(by decide)
    check false c (fee false c) = true := by decide +kernel

theorem marked0 : let c := (s5Grid 8).marked[0]'(by decide)
    check true c (fee true c) = true := by decide +kernel

theorem marked1 : let c := (s5Grid 8).marked[1]'(by decide)
    check true c (fee true c) = true := by decide +kernel

theorem marked2 : let c := (s5Grid 8).marked[2]'(by decide)
    check true c (fee true c) = true := by decide +kernel


end LegendreP2.Proofs.H27b.Tail
