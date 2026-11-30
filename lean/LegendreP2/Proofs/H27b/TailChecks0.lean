import LegendreP2.Proofs.H27b.TailTariffs

/-! S5 ASSEMBLY §4. Verified unbounded-row Fourier envelopes. -/
namespace LegendreP2.Proofs.H27b.Tail
open LegendreP2.Proofs.G27

set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem root0 : let c := (s5Grid 8).deduct[0]'(by decide)
    check false c (fee false c) = true := by decide +kernel

theorem root1 : let c := (s5Grid 8).deduct[1]'(by decide)
    check false c (fee false c) = true := by decide +kernel

theorem root2 : let c := (s5Grid 8).deduct[2]'(by decide)
    check false c (fee false c) = true := by decide +kernel

theorem root3 : let c := (s5Grid 8).deduct[3]'(by decide)
    check false c (fee false c) = true := by decide +kernel

theorem root4 : let c := (s5Grid 8).deduct[4]'(by decide)
    check false c (fee false c) = true := by decide +kernel

theorem root5 : let c := (s5Grid 8).deduct[5]'(by decide)
    check false c (fee false c) = true := by decide +kernel

theorem root6 : let c := (s5Grid 8).deduct[6]'(by decide)
    check false c (fee false c) = true := by decide +kernel

theorem root7 : let c := (s5Grid 8).deduct[7]'(by decide)
    check false c (fee false c) = true := by decide +kernel

theorem root8 : let c := (s5Grid 8).deduct[8]'(by decide)
    check false c (fee false c) = true := by decide +kernel


end LegendreP2.Proofs.H27b.Tail
