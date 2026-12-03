import Main
import LowRemaining

namespace ConsecutiveSquares
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25

private theorem allHigh : ∀ i : Fin 38, 28 ≤ i.val →
    i ∈ S9Completed.rows.map S9Completed.Row.i := by decide +kernel

private theorem allPrices (pe : LegendreInputs.PrimeEstimates) (i : Fin 38)
    (hi : 28 ≤ i.val) (miss : ¬S9Completed.covered i) :
    ∀ j ∈ S9Work.missingUnder pe i, S9Work.claim (S9Work.revision i) j :=
  False.elim (miss (allHigh i hi))

/-- The finite range and the S9 rows cover every positive n with log(n²) ≤ 130. -/
theorem finite_and_s9 (pe : LegendreInputs.PrimeEstimates) (n : ℕ)
    (hn : 1 ≤ n) (h : logX n ≤ 130) : Good n := through130 pe n hn h

#print axioms finite_and_s9
end ConsecutiveSquares
