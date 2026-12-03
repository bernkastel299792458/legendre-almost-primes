import LocalFunds
import Curve194Strong

namespace ClosedCusp.Window194
open LegendreP2.Skeleton LegendreP2.Proofs H25

abbrev window (a b : ℚ) := restrictWindow Curve194Strong.band a b
abbrev Ready (a b : ℚ) := LocalFunds.Debited (window a b) Curve194Strong.gain

theorem degree (a b : ℚ) (lo : 194 ≤ a) : (window a b).DegreeOK :=
  (LocalFunds.geometry (b:=b) (by decide +kernel : Curve194Strong.band.Admissible)
    Curve194Strong.degree lo).2

private theorem atWindow (a b : ℚ) (pe : LegendreInputs.PrimeEstimates)
    (la : 194 ≤ a) (bh : b ≤ 198) (pay : Ready a b)
    (n : ℕ) (hn : 1 ≤ n) (lo : (a:ℝ) ≤ logX n) (hi : logX n ≤ (b:ℝ)) : Good n := by
  apply LocalFunds.onWindow pe (Curve194Strong.credit pe) (by decide +kernel) Curve194Strong.degree
    la (fun t ht => ?_) pay n hn ⟨lo,by simpa [restrictWindow] using hi⟩
  change t ∈ some (198:ℚ) at ht
  have eq : 198 = t := by simpa using ht
  simpa only [←eq] using bh

theorem covered (pe : LegendreInputs.PrimeEstimates) (q0 : Ready 194 195) (q1 : Ready 195 196)
    (q2 : Ready 196 197) (q3 : Ready 197 198)
    (n : ℕ) (hn : 1 ≤ n) (on : Curve194Strong.old.Contains (logX n)) : Good n := by
  have lo : 194 ≤ logX n := by exact_mod_cast on.1
  have hi : logX n ≤ 198 := by exact_mod_cast on.2 198 (by decide +kernel)
  by_cases c0 : logX n ≤ 195
  · exact atWindow 194 195 pe (by norm_num) (by norm_num) q0 n hn (by exact_mod_cast lo) (by exact_mod_cast c0)
  by_cases c1 : logX n ≤ 196
  · exact atWindow 195 196 pe (by norm_num) (by norm_num) q1 n hn (by exact_mod_cast (le_of_not_ge c0)) (by exact_mod_cast c1)
  by_cases c2 : logX n ≤ 197
  · exact atWindow 196 197 pe (by norm_num) (by norm_num) q2 n hn (by exact_mod_cast (le_of_not_ge c1)) (by exact_mod_cast c2)
  exact atWindow 197 198 pe (by norm_num) (by norm_num) q3 n hn (by exact_mod_cast (le_of_not_ge c2)) (by exact_mod_cast hi)

#print axioms degree
#print axioms covered
end ClosedCusp.Window194
