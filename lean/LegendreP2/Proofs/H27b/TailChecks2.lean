import LegendreP2.Proofs.H27b.TailTariffs

/-! S5 ASSEMBLY §4. Verified unbounded-row Fourier envelopes. -/
namespace LegendreP2.Proofs.H27b.Tail
open LegendreP2.Proofs.G27

set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem root18 : let c := (s5Grid 8).deduct[18]'(by decide)
    check false c (fee false c) = true := by decide +kernel

theorem root19 : let c := (s5Grid 8).deduct[19]'(by decide)
    check false c (fee false c) = true := by decide +kernel

theorem root20 : let c := (s5Grid 8).deduct[20]'(by decide)
    check false c (fee false c) = true := by decide +kernel

theorem root21 : let c := (s5Grid 8).deduct[21]'(by decide)
    check false c (fee false c) = true := by decide +kernel

theorem root22 : let c := (s5Grid 8).deduct[22]'(by decide)
    check false c (fee false c) = true := by decide +kernel

theorem root23 : let c := (s5Grid 8).deduct[23]'(by decide)
    check false c (fee false c) = true := by decide +kernel

theorem root24 : let c := (s5Grid 8).deduct[24]'(by decide)
    check false c (fee false c) = true := by decide +kernel

theorem root25 : let c := (s5Grid 8).deduct[25]'(by decide)
    check false c (fee false c) = true := by decide +kernel

theorem root26 : let c := (s5Grid 8).deduct[26]'(by decide)
    check false c (fee false c) = true := by decide +kernel


end LegendreP2.Proofs.H27b.Tail
