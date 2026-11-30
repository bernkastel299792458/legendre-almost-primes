import LegendreP2.Proofs.H27b.TailTariffs

/-! S5 ASSEMBLY §4. Verified unbounded-row Fourier envelopes. -/
namespace LegendreP2.Proofs.H27b.Tail
open LegendreP2.Proofs.G27

set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem root27 : let c := (s5Grid 8).deduct[27]'(by decide)
    check false c (fee false c) = true := by decide +kernel

theorem root28 : let c := (s5Grid 8).deduct[28]'(by decide)
    check false c (fee false c) = true := by decide +kernel

theorem root29 : let c := (s5Grid 8).deduct[29]'(by decide)
    check false c (fee false c) = true := by decide +kernel

theorem root30 : let c := (s5Grid 8).deduct[30]'(by decide)
    check false c (fee false c) = true := by decide +kernel

theorem root31 : let c := (s5Grid 8).deduct[31]'(by decide)
    check false c (fee false c) = true := by decide +kernel

theorem root32 : let c := (s5Grid 8).deduct[32]'(by decide)
    check false c (fee false c) = true := by decide +kernel

theorem root33 : let c := (s5Grid 8).deduct[33]'(by decide)
    check false c (fee false c) = true := by decide +kernel

theorem root34 : let c := (s5Grid 8).deduct[34]'(by decide)
    check false c (fee false c) = true := by decide +kernel

theorem root35 : let c := (s5Grid 8).deduct[35]'(by decide)
    check false c (fee false c) = true := by decide +kernel


end LegendreP2.Proofs.H27b.Tail
