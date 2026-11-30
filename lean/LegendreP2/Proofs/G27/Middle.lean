import LegendreP2.Proofs.G27.MiddleData

/-! U1d, S8 CERT_S8 §3 and S7 EXTENSION_PROOF §4. Each of the 71
indices names a whole row and a single receipt fixed before the window.
The three independent jobs concern the actual window sums. -/

namespace LegendreP2.Proofs.G27

open LegendreP2.Skeleton

def MiddleRoot (i : MiddleIndex) : Prop := RootJob (middleRow i) (middleReceipt i)
def MiddleMarked (i : MiddleIndex) : Prop := MarkedJob (middleRow i) (middleReceipt i)
def MiddleBad (i : MiddleIndex) : Prop := BadSquareJob (middleRow i) (middleReceipt i)

theorem middleRegistration (i : MiddleIndex) (root : MiddleRoot i)
    (marked : MiddleMarked i) (bad : MiddleBad i) :
    PositiveRegistration (middleRow i) (middleReceipt i) :=
  ⟨middleReceiptCheck i, root, marked, bad⟩

theorem middlePositiveTable_of_jobs
    (roots : ∀ i, LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleRoot i)
    (marks : ∀ i, LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI → MiddleMarked i)
    (bads : ∀ i, SelbergAPI → MiddleBad i)
    (stage : UpperStage) (hstage : stage ≠ .s5)
    (h : LegendreInputs.PrimeEstimates) (rosser : RosserAPI) (sq : SelbergAPI) (fourier : FourierAPI)
    (r : BandRow) (hr : r ∈ stage.rows) :
    ∃ p : PositiveReceipt, PositiveRegistration r p := by
  have hm : r ∈ middleRows := by
    cases stage with
    | s8 => exact List.mem_append_left _ hr
    | s7 => exact List.mem_append_right _ hr
    | s5 => exact (hstage rfl).elim
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hm
  exact ⟨middleReceipt i, middleRegistration i (roots i h rosser sq fourier)
    (marks i h rosser sq fourier) (bads i sq)⟩

end LegendreP2.Proofs.G27
