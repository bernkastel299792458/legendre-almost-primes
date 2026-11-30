import LegendreP2.Proofs.G27.S5Columns
import LegendreP2.Proofs.G27.TightPaidSlab
import LegendreP2.Proofs.G28.Registration

/-! Unpaid high-row jobs in S8/S7/S5. The positive jobs are the premises of
G27's three conditional theorems. The negative jobs are the premises of G28's
refined registration, which already installs the four checked priority plans
and the paid parts of S7 [339,340]. -/
namespace LegendreP2.Assembly

open Skeleton Proofs.G27 Proofs.G28

structure HighPositiveRemaining : Prop where
  s5Roots : ∀ i, LegendreInputs.PrimeEstimates → RosserAPI → FourierAPI →
    TailControl → S5RootReplay i
  s5Marks : ∀ i, LegendreInputs.PrimeEstimates → RosserAPI → FourierAPI →
    TailControl → S5MarkedReplay i
  roots : ∀ i, i ≠ tightIndex → LegendreInputs.PrimeEstimates → RosserAPI →
    SelbergAPI → FourierAPI → MiddleRoot i
  marks : ∀ i, i ≠ tightIndex → LegendreInputs.PrimeEstimates → RosserAPI →
    SelbergAPI → FourierAPI → MiddleMarked i
  bads : ∀ i : MiddleIndex, i.val < 53 → SelbergAPI → MiddleBad i

structure HighNegativeRemaining where
  early : WithInputs EarlyLcmFees
  long : TightOddLongSamples
  three : OddFrontSample 3 1 tightOddLayerThree
  pairs : WithInputs TightOddPositivePairs
  point : WithInputs PointFees
  dc : WithInputs (TightSpectralFees true)
  ac : WithInputs (TightSpectralFees false)
  oddAC : WithInputs TightOddAC
  plans : RowId → OuterPlan
  checked : ∀ id, priorityPlan id = none → (plans id).check (rowAt id) = true
  prices : ∀ id, id ≠ row339 → ∀ m, WithInputs
    (CellPrices (rowAt id) ((priorityPlan id).getD (plans id)) m)
  square : ∀ id, id ≠ row339 → WithInputs
    (SquareOscillations (rowAt id) ((priorityPlan id).getD (plans id)))
  tree : ∀ id, id ≠ row339 → WithInputs
    (TreeOscillations (rowAt id) ((priorityPlan id).getD (plans id)))

structure HighRemaining extends HighPositiveRemaining, HighNegativeRemaining

end LegendreP2.Assembly
