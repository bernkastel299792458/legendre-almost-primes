import LegendreP2.Proofs.H28.LcmNormData
import LegendreP2.Proofs.H28.RankMeans
import PrimeAlternative.LcmLedger
import PrimeAlternative.LcmSource.LcmPhysical

namespace PrimeAlternative.MovingLcm
open Finset Real LegendreP2.Skeleton LegendreP2.Proofs H28 G28
noncomputable section

def headOK (g u tail : ℚ) (j d : ℕ) (h : ℚ) : Prop :=
  0 ≤ h ∧ (if d=0 then tail ≤ h else ((d=1 ∨ d=2 ∨ d=4) ∧
    (2:ℚ)^(j*d+j+1)*(rationalPrefix (rankRateQ g u d) j)^(2*d) ≤ h^(2*d)))

instance (g u tail : ℚ) (j d : ℕ) (h : ℚ) : Decidable (headOK g u tail j d h) := by
  unfold headOK;infer_instance

def verified (p : Profile) (g u top : ℚ) : Bool := decide
  (0 ≤ p.tail ∧ (559/10:ℚ)*rationalPoly 8 top ≤ p.tail^2 ∧
   ∀j∈range p.head.size,headOK g u p.tail j (p.bin j).1 (p.bin j).2)

def tests (p : Profile) (r : BandRow) (b : OuterBlock) (rad cut κ cap g root : ℚ) : Bool :=
  let B:=r.lo
  let t:=r.tau
  let ρ:=lcmDensityQ b.lo b.hi (t*B*b.lo)
  verified p g (t*B*rad+1) (2*t*B*rad) && decide
    (r.delta=0 ∧ 50 ≤ B ∧ 0 < t ∧ 0 < b.lo ∧ b.lo ≤ b.hi ∧ 0 < cut ∧ cut ≤ rad ∧
     t*b.hi≤1/2 ∧ 2*t*rad≤1/2 ∧ 23 ≤ t*B*b.lo-7/10 ∧
     0 < g ∧ g ≤ t*B*cut ∧ 0 ≤ root ∧ 0 ≤ ρ ∧ ρ ≤ root^2 ∧ 0 ≤ κ ∧ 5 ≤ κ*B ∧
     (∀i : Fin 4,6≤(1/2-powerQ t b.hi rad κ i)*B) ∧
     quote p B t b.hi rad κ (oddAmplitude r b.lo) ρ root ≤ b.oscillation-cap)

end
end PrimeAlternative.MovingLcm
