import LocalFunds

namespace ClosedCusp.PhysicalSubwindow
open LegendreP2.Skeleton LegendreP2.Proofs H25

/-- A single original Abel step can use different certified models on two closed log windows. -/
theorem join (r : BandRow) (l m h : ℚ) (j : BlockJob) (e : AbelStep)
    (left : PrimeHeightJob (restrictWindow r l m) j e)
    (right : PrimeHeightJob (restrictWindow r m h) j e) :
    PrimeHeightJob (restrictWindow r l h) j e := by
  intro n hn on
  have lift (a b : ℚ) :
      j.model.paysStep (restrictWindow r a b) n e → j.model.paysStep (restrictWindow r l h) n e := by
    cases j.model <;> exact id
  by_cases step : logX n ≤ (m:ℝ)
  · apply lift l m
    apply left n hn
    exact ⟨on.1,by intro k hk; cases hk; exact step⟩
  · apply lift m h
    exact right n hn ⟨le_of_not_ge step,on.2⟩

#print axioms join
end ClosedCusp.PhysicalSubwindow
