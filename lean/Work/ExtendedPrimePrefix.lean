import Mertens.Range122000001

namespace ExtendedPrimePrefix
abbrev cutoff : ℕ := 122000001
theorem checked (x : ℝ) (hx : 2278383 ≤ x) (hu : x < (cutoff:ℝ)) :
    LegendreInputs.reciprocalBound (1/5) x := DusartWork.Range122000001.verified x hx hu
end ExtendedPrimePrefix
