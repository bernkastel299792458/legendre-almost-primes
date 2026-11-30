import LegendreP2.Proofs.G25.Negative
import LegendreP2.Proofs.G25.DataAllChecks
import LegendreP2.Proofs.G25.FixedJoin

/-! S9 §5 (L9). Discharge all finite receipt and knot checks. Only
G25's row-indexed wheel and phase-square price jobs and the displayed
project interfaces remain as explicit inputs. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton

/-- On row 19 the fixed alternative square already pays indices 21 through 36. -/
def RemainingSquareJobs (i : Fin 38) : Prop :=
  if i = 18 then RemainingSquare46 else RowSquareJob i

theorem remainingRow (table : type_of% lowTableChecks) (pe : LegendreInputs.PrimeEstimates)
    (sq : SelbergAPI) (geom : type_of% band_geometry) (degree : type_of% degreeOK_of_test)
    (i : Fin 38) (left : RemainingWheelJobs i) (right : RemainingSquareJobs i) :
    let s := frozenRow i
    let p := frozenReceipt i
    p.check s.band = true ∧ ∀ n : ℕ, 1 ≤ n → s.band.Contains (logX n) →
      p.Knots s.band n ∧ ∀ b ∈ p.blocks,
        (b.method = .wheel ∨ b.method = .phaseSquare) ∧ b.oscillation = 0 ∧
        stepsFit b.lo b.steps b.hi = true ∧ ∀ e ∈ b.steps, singletonPaid s.band n e := by
  by_cases h : i = 18
  · subst i
    exact rowReceipt46_of_remaining table pe sq geom degree left
      (by simpa [RemainingSquareJobs] using right)
  · exact rowReceipt table pe sq geom degree i (frozen_check i)
      (rowWheelJob_of_remaining i left) (by simpa [RemainingSquareJobs, h] using right)

theorem lowOuterReceipts (table : type_of% lowTableChecks)
    (geom : type_of% band_geometry) (degree : type_of% degreeOK_of_test)
    (mask : type_of% wheelMask_bound) (lp : type_of% wheelLP_bound)
    (wheels : ∀ i, (type_of% wheelMask_bound) → (type_of% wheelLP_bound) →
      (type_of% wheelCap_sound) → RemainingWheelJobs i)
    (squares : ∀ i, LegendreInputs.PrimeEstimates → SelbergAPI → RemainingSquareJobs i)
    (pe : LegendreInputs.PrimeEstimates) (sq : SelbergAPI)
    (wheel : type_of% wheelCap_sound) (s : LowRow) (hs : s ∈ lowRows) :
    ∃ p : NegativeReceipt, p.check s.band = true ∧
      ∀ n : ℕ, 1 ≤ n → s.band.Contains (logX n) →
        p.Knots s.band n ∧ ∀ b ∈ p.blocks,
          (b.method = .wheel ∨ b.method = .phaseSquare) ∧ b.oscillation = 0 ∧
          stepsFit b.lo b.steps b.hi = true ∧ ∀ e ∈ b.steps, singletonPaid s.band n e := by
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hs
  let i : Fin 38 := ⟨j,hj⟩
  exact ⟨frozenReceipt i, remainingRow table pe sq geom degree i
    (wheels i mask lp wheel) (squares i pe sq)⟩

example (table : type_of% lowTableChecks) (geom : type_of% band_geometry) (degree : type_of% degreeOK_of_test)
    (mask : type_of% wheelMask_bound) (lp : type_of% wheelLP_bound)
    (wheels : ∀ i, (type_of% wheelMask_bound) → (type_of% wheelLP_bound) →
      (type_of% wheelCap_sound) → RemainingWheelJobs i)
    (squares : ∀ i, LegendreInputs.PrimeEstimates → SelbergAPI → RemainingSquareJobs i) :
    type_of% LegendreP2.Skeleton.lowOuterReceipts :=
  lowOuterReceipts table geom degree mask lp wheels squares

end LegendreP2.Proofs.G25
