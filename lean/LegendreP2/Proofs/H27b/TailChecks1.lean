import LegendreP2.Proofs.H27b.TailTariffs

/-! S5 ASSEMBLY §4. Verified unbounded-row Fourier envelopes. -/
namespace LegendreP2.Proofs.H27b.Tail
open LegendreP2.Proofs.G27

set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem root9 : let c := (s5Grid 8).deduct[9]'(by decide)
    check false c (fee false c) = true := by decide +kernel

theorem root10 : let c := (s5Grid 8).deduct[10]'(by decide)
    check false c (fee false c) = true := by decide +kernel

theorem root11 : let c := (s5Grid 8).deduct[11]'(by decide)
    check false c (fee false c) = true := by decide +kernel

theorem root12 : let c := (s5Grid 8).deduct[12]'(by decide)
    check false c (fee false c) = true := by decide +kernel

theorem root13 : let c := (s5Grid 8).deduct[13]'(by decide)
    check false c (fee false c) = true := by decide +kernel

theorem root14 : let c := (s5Grid 8).deduct[14]'(by decide)
    check false c (fee false c) = true := by decide +kernel

theorem root15 : let c := (s5Grid 8).deduct[15]'(by decide)
    check false c (fee false c) = true := by decide +kernel

theorem root16 : let c := (s5Grid 8).deduct[16]'(by decide)
    check false c (fee false c) = true := by decide +kernel

theorem root17 : let c := (s5Grid 8).deduct[17]'(by decide)
    check false c (fee false c) = true := by decide +kernel


end LegendreP2.Proofs.H27b.Tail
