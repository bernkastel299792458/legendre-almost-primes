import LegendreP2.Assembly.Seam
import LegendreP2.Assembly.Low
import LegendreP2.Assembly.High

/-! Blueprint §2, Z. Join the finite witnesses, the selected suffix of S9,
and S8/S7/S5. Both finite and analytic witnesses target the original
Mathlib statement in LegendreP2.Statement. -/
namespace LegendreP2.Assembly
open Skeleton

/-- Outstanding jobs when S9 starts at the left endpoint of row `first`. -/
structure RemainingFrom (first : Fin 38) extends LowRemaining first, HighRemaining

/-- Row 16 in zero-based indexing starts at 40. -/
abbrev Remaining := RemainingFrom 16

/-- Common join for the detailed G interfaces and the row-level H interfaces. -/
theorem main_of_windows (first : Fin 38) (cutoff : ℕ)
    (finitePart : ∀ n : ℕ, 1 ≤ n → n < cutoff → Good n)
    (seam : ∀ n : ℕ, cutoff ≤ n → ((Proofs.G25.frozenRow first).band.lo : ℝ) ≤ logX n)
    (low : ∀ n : ℕ, 1 ≤ n → ((Proofs.G25.frozenRow first).band.lo : ℝ) ≤ logX n →
      logX n ≤ 130 → Good n)
    (high : ∀ n : ℕ, 1 ≤ n → 130 ≤ logX n → Good n) : LegendreAlmostPrime := by
  intro n hn
  by_cases small : n < cutoff
  · exact finitePart n hn small
  by_cases atLow : logX n ≤ 130
  · exact low n hn (seam n (Nat.le_of_not_gt small)) atLow
  · exact high n hn (le_of_not_ge atLow)

/-- A larger finite prefix can choose any later S9 row, with its own integer seam. -/
theorem main_at_seam (first : Fin 38) (hfirst : 16 ≤ first.val) (cutoff : ℕ)
    (finitePart : ∀ n : ℕ, 1 ≤ n → n < cutoff → Good n)
    (seam : ∀ n : ℕ, cutoff ≤ n → ((Proofs.G25.frozenRow first).band.lo : ℝ) ≤ logX n)
    (h : LegendreInputs.Dusart56) (rest : RemainingFrom first) : LegendreAlmostPrime :=
  main_of_windows first cutoff finitePart seam
    (s9From first hfirst (Assembly.derive h) rest.toLowRemaining)
    (Assembly.upperRay rest.toHighRemaining (Assembly.derive h))

private theorem currentSeam (n : ℕ) (hn : 485165196 ≤ n) :
    ((Proofs.G25.frozenRow 16).band.lo : ℝ) ≤ logX n := by
  change ((40 : ℚ) : ℝ) ≤ logX n
  exact_mod_cast seam_lower_40 n hn

theorem main_modulo (h : LegendreInputs.Dusart56) (rest : Remaining) : LegendreAlmostPrime :=
  main_at_seam 16 (by decide) 485165196 LegendreP2.Finite.seam_range currentSeam h rest

theorem main_modulo_dusart (h : LegendreP2.Dusart56) (rest : Remaining) : LegendreAlmostPrime :=
  main_modulo (dusart56_iff.mpr h) rest

/-- H25 can also deliver net S9 grants and frozen receipts, and H28 can deliver
whole negative registrations. The row proofs may use the derived prime estimates. -/
theorem main_of_receipts (h : LegendreInputs.Dusart56)
    (low : LegendreInputs.PrimeEstimates → LowReceipts 16)
    (positive : LegendreInputs.PrimeEstimates → ∀ (stage : UpperStage) (r : BandRow),
      r ∈ stage.rows → ∃ p : PositiveReceipt, PositiveRegistration r p)
    (negative : LegendreInputs.PrimeEstimates → ∀ (stage : UpperStage) (r : BandRow),
      r ∈ stage.rows → ∃ p : OuterPlan, NegativeRegistration r p) : LegendreAlmostPrime := by
  have pe := Assembly.derive h
  exact main_of_windows 16 485165196 LegendreP2.Finite.seam_range currentSeam
    (s9FromReceipts 16 (by decide) (low pe))
    (upperRay_of_registrations pe (positive pe) (negative pe))

end LegendreP2.Assembly
