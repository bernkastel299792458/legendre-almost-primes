import LegendreP2.Proofs.H28.FreqGEParameters
import LegendreP2.Proofs.H28.FreqGEPolyData
import LegendreP2.Proofs.H28.DCNumbers

/-! Rational tests for a finite g,e block with a frozen Fourier order.
The exponential Taylor arguments are short rational upper bounds on
both ends of the affine phase. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton G28 LegendreP2.Interval Finset
noncomputable section

def geDataWeight (G : ℚ) (d j : ℕ) : ℝ :=
  if j<12 then (((55/G)*ge58Amplitude d j:ℚ):ℝ) else 1

def geSpatialQ (G : ℚ) (i : Fin 4) : ℚ :=
  let P := gePolynomialBound i
  P 0+P 1*(55/G)+P 2*(55/G)^2

def gePhaseQ : Fin 4 → ℚ := ![0,0,-1/2,1/4]
def gePadQ : Fin 4 → ℚ := ![1,1,1,101/100]
def geCoeffQ (l : ℚ) : Fin 4 → ℚ := ![72/100,2,l,4]
def geMomQ (m : FrequencyPower → ℚ) : Fin 4 → ℚ := ![m .flat,m .flat,m .invRoot,m .fourthRoot]
def geSlopeQ (tau hi rad : ℚ) (i : Fin 4) : ℚ :=
  tau*hi*((geP4 i:ℚ)/4)+tau*rad*(((geP4 i:ℚ)/4)+((geQ4 i:ℚ)/4))+gePhaseQ i-1/2

structure GEFiniteWitness where
  gram : ℚ
  root : ℚ
  point : Fin 4 → ℚ
  expUp : Fin 4 → ℚ

def GEFiniteWitness.tests (x : GEFiniteWitness) (r : BandRow) (hi inv : ℚ) (b : OuterBlock)
    (rad cut : ℚ) (w : DCWitness) (v : SpectralSplit) (m : FrequencyPower → ℚ) : Bool :=
  let E := r.lo*r.tau
  let A := oddAmplitude r b.lo
  decide (v.layout=.ge ∧ 0<x.gram ∧ x.gram≤w.slope*E ∧ 0≤x.root ∧
    b.hi/b.lo-1+(42/100)/(E*b.lo)^3≤x.root^2 ∧ cut≤b.lo ∧ 12≤r.lo ∧
    4+r.tau*rad*hi≤hi ∧ 0 ≤ m .flat ∧ 0 ≤ m .invRoot ∧ 0 ≤ m .fourthRoot ∧
    (∀ i : Fin 4, 0≤geSpatialQ x.gram i ∧
      r.lo*geSlopeQ r.tau b.hi rad i ≤ x.point i ∧ hi*geSlopeQ r.tau b.hi rad i ≤ x.point i ∧
      (expPoint 18 (x.point i)).hi ≤ x.expUp i) ∧
    (hi*r.tau)*(∑ i : Fin 4, (A*x.root*geCoeffQ inv i*geSpatialQ x.gram i*gePadQ i*geMomQ m i)*x.expUp i)
      ≤ v.acCap)

end
end LegendreP2.Proofs.H28
