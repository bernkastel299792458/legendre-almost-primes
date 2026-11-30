import LegendreP2.Proofs.G27.TightAllDensities
import LegendreP2.Proofs.G27.TightRootSlab
import LegendreP2.Proofs.G27.MarkedPaid
import LegendreP2.Proofs.G27.TightMethodJobs

/-! S7 [339,340]. Pay the root, the marked sum, and the bad squares
of the same frozen receipt using precisely the four U1d interfaces. -/
namespace LegendreP2.Proofs.G27
open LegendreP2.Skeleton

theorem tightFullJobs (h : LegendreInputs.PrimeEstimates) (rs : RosserAPI)
    (sq : SelbergAPI) (f : FourierAPI) : TightSieveRemaining :=
  tightSieve_of_methodJobs h rs sq f (tightBase_layers rs) (tightUpper_layers rs)
    (tightMarked_layers rs) (fun i => tightRootShellBudget_of_charge h i (slabRootCharge i))
    (markedSlabPaid h)

theorem tightFullRegistration (h : LegendreInputs.PrimeEstimates) (rs : RosserAPI)
    (sq : SelbergAPI) (f : FourierAPI) : PositiveRegistration tightRow tightReceipt :=
  tightRegistration h rs sq (tightFullJobs h rs sq f)

theorem tightFullBound (h : LegendreInputs.PrimeEstimates) (rs : RosserAPI)
    (sq : SelbergAPI) (f : FourierAPI) : OnRow tightRow fun n =>
    tightRow.unitMass n * (302952353 / 100000000 : ℝ) ≤
      positiveTotal n tightRow.delta (tightRow.kernel n) -
      badTotal n tightRow.delta (tightRow.kernel n) :=
  tightPositiveBound h rs sq (tightFullJobs h rs sq f)

theorem middlePositiveTable
    (roots : ∀ i, i ≠ tightIndex → LegendreInputs.PrimeEstimates → RosserAPI →
      SelbergAPI → FourierAPI → MiddleRoot i)
    (marks : ∀ i, i ≠ tightIndex → LegendreInputs.PrimeEstimates → RosserAPI →
      SelbergAPI → FourierAPI → MiddleMarked i)
    (bads : ∀ i : MiddleIndex, i.val < 53 → SelbergAPI → MiddleBad i)
    (stage : UpperStage) (hstage : stage ≠ .s5)
    (h : LegendreInputs.PrimeEstimates) (rosser : RosserAPI) (sq : SelbergAPI) (fourier : FourierAPI)
    (r : BandRow) (hr : r ∈ stage.rows) :
    ∃ p : PositiveReceipt, PositiveRegistration r p :=
  middlePositiveTable_of_remaining tightFullJobs roots marks bads stage hstage h rosser sq fourier r hr

end LegendreP2.Proofs.G27
