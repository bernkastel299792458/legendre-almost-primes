import PrimeAlternative.SmoothSquares.FiniteCash
import PrimeAlternative.LcmChecks

namespace PrimeAlternative.SmoothSquares
open LegendreP2.Skeleton LegendreP2.Proofs H28 G28 MovingLcm
noncomputable section

def finiteCheck (p : Profile) (depth : ℕ) (r : BandRow) (b : OuterBlock) (rad cut B D g root inv : ℚ) : Bool :=
  let t:=r.tau
  let ρ:=lcmDensityQ b.lo b.hi (t*B*b.lo)
  let A:=oddAmplitude r b.lo
  verified p g (t*D*rad+1) (2*t*D*rad) && decide
    (r.delta=19/100 ∧ t*D*(b.hi-b.lo)<69/100*depth ∧ 50 ≤ B ∧ B ≤ D ∧ 0<t ∧ 0<b.lo ∧ b.lo ≤ b.hi ∧
     0<cut ∧ cut ≤ rad ∧ t*b.hi ≤ 1/2 ∧ 2*t*rad ≤ 1/2 ∧ 23 ≤ t*B*b.lo-7/10 ∧
     0<g ∧ g ≤ t*B*cut ∧ 0 ≤ root ∧ 0 ≤ ρ ∧ ρ ≤ root^2 ∧ 0 ≤ inv ∧ 2*D ≤ 3*inv^2 ∧
     (∀i,0 ≤ finiteUnit p depth A root ρ inv i) ∧
     finiteBudget p depth B D t b.hi rad A root ρ inv ≤ (1-19/100)*b.oscillation)

end
end PrimeAlternative.SmoothSquares
