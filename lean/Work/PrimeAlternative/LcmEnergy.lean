import PrimeAlternative.LcmSource.RankCaps
import PrimeAlternative.LcmEnergyCore

namespace PrimeAlternative.MovingLcm
open Finset Real LegendreP2.Skeleton LegendreP2.Proofs H28 G28
noncomputable section

theorem energy (p : Profile) (R C : ℝ) (r : 1 < R) (z : ℝ) (zp : 1 ≤ z) (g u top : ℚ)
    (gp : 0 < g) (up : 0 ≤ u) (tp : 0 ≤ top) (gram : (g:ℝ) ≤ gram (gramSupport R C))
    (logar : log R+1 ≤ z*(u:ℝ)) (rmax : R^2 ≤ exp (z*top)) (ok : verified p g u top=true)
    (j : ℕ) (T : Finset ℕ)
    (box : ∀ m∈T,m∈lcmSupport (gramSupport R C) ∧ R^2/2^j/2<(m:ℝ) ∧ (m:ℝ) ≤ R^2/2^j) :
    (∑ m∈T,(lcmCoeff (gramSupport R C) (selbergCoeff (gramSupport R C)) m)^2) ≤
      (z^4*((p.bin j).2:ℝ))^2*oddBoxTop (R^2) j :=
  energy_of_means rankPlainFor rankMarkedFor p R C r z zp g u top gp up tp gram logar rmax ok j T box

#print axioms energy
end
end PrimeAlternative.MovingLcm
