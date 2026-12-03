import Mertens.Range50000001

namespace VerifiedPrefix
abbrev cutoff : ℕ := 50000001
theorem checked (x : ℝ) (hx : 2278383 ≤ x) (hu : x < (cutoff:ℝ)) :
    LegendreInputs.reciprocalBound (1/5) x := DusartWork.Range50000001.verified x hx hu
end VerifiedPrefix
