import LegendreP2.Proofs.G27.MiddleBad
import LegendreP2.Proofs.G27.TightPrimePaid
import LegendreP2.Proofs.G27.HardSupport

/-! U1d. Insert the certified Abel sums and W3 fees before dispatching
the remaining true-window jobs. S7 [339,340] is the least grant-cost row. -/
namespace LegendreP2.Proofs.G27
open LegendreP2.Skeleton

structure TightSieveRemaining : Prop where
  base : TightBaseDensity
  root (i : Fin 34) : OnRow tightRow fun n =>
    (∑ p ∈ (tightRootAxis n).filter (fun p => (tightPrice tightRootCells n p).group = i),
      (tightRootTerm n p - tightIdeal n p (tightPrice tightRootCells n p).mainNum)) ≤
      tightRow.unitMass n * (tightRootFee i : ℝ)
  marked : TightMarkedRemaining

theorem tightRegistration (h : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (sq : SelbergAPI)
    (jobs : TightSieveRemaining) :
    PositiveRegistration tightRow tightReceipt :=
  middleRegistration tightIndex
    (tightRootFromRemaining h ⟨tightBase_of_density rs sq.residue jobs.base, jobs.root⟩)
    (tightMarkedFromRemaining h jobs.marked) (tightBad sq)

theorem tightPositiveBound (h : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (sq : SelbergAPI)
    (jobs : TightSieveRemaining) :
    OnRow tightRow fun n => tightRow.unitMass n * (302952353 / 100000000 : ℝ) ≤
      positiveTotal n tightRow.delta (tightRow.kernel n) -
      badTotal n tightRow.delta (tightRow.kernel n) := by
  intro n hn hc
  obtain ⟨check, paid⟩ := upperPositiveReceipts _ _ (tightRegistration h rs sq jobs)
  have hL := hc.1
  rw [show tightRow.lo = 339 by rfl, Rat.cast_ofNat] at hL
  have hp : 0 < logX n := by linarith
  have hm : 0 ≤ tightRow.unitMass n := by
    simp only [BandRow.unitMass, show tightRow.delta = 0 by rfl,
      show tightRow.tau = 13/25 by rfl, Rat.cast_zero, sub_zero]
    positivity
  have hg : (tightRow.grant : ℝ) = 302952353/100000000 := by
    rw [show tightRow.grant = 302952353/100000000 from rfl]
    norm_num
  rw [← hg]
  exact tightReceipt.bound tightRow n check (paid n hn hc) hm

theorem middlePositiveTable_of_remaining
    (tight : LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → FourierAPI →
      TightSieveRemaining)
    (roots : ∀ i, i ≠ tightIndex → LegendreInputs.PrimeEstimates → RosserAPI →
      SelbergAPI → FourierAPI → MiddleRoot i)
    (marks : ∀ i, i ≠ tightIndex → LegendreInputs.PrimeEstimates → RosserAPI →
      SelbergAPI → FourierAPI → MiddleMarked i)
    (bads : ∀ i : MiddleIndex, i.val < 53 → SelbergAPI → MiddleBad i)
    (stage : UpperStage) (hstage : stage ≠ .s5)
    (h : LegendreInputs.PrimeEstimates) (rosser : RosserAPI) (sq : SelbergAPI) (fourier : FourierAPI)
    (r : BandRow) (hr : r ∈ stage.rows) :
    ∃ p : PositiveReceipt, PositiveRegistration r p := by
  apply middlePositiveTable_of_jobs _ _ _ stage hstage h rosser sq fourier r hr
  · intro i pe rs square f
    by_cases hi : i = tightIndex
    · subst i
      exact (tightRegistration pe rs square (tight pe rs square f)).root
    · exact roots i hi pe rs square f
  · intro i pe rs square f
    by_cases hi : i = tightIndex
    · subst i
      exact (tightRegistration pe rs square (tight pe rs square f)).marked
    · exact marks i hi pe rs square f
  · intro i square
    by_cases hi : i.val < 53
    · exact bads i hi square
    · exact middleBadSuffix square i (le_of_not_gt hi)

#print axioms middlePositiveTable_of_remaining

end LegendreP2.Proofs.G27
