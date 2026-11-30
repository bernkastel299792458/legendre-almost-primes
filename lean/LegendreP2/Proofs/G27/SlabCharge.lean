import LegendreP2.Proofs.G27.SlabMoments
import LegendreP2.Proofs.G27.SlabScaling

/-! S7 finite_fourier. The normalized q-inner envelope on the closed
[339,340] slab. The small-denominator tail uses the full prime count
once. The other five components sum geometric prime and divisor shells. -/
noncomputable section
namespace LegendreP2.Proofs.G27
open LegendreP2.Skeleton Finset

def slabGeo (t1 sigma d p phase : ℝ) (boxes : ℕ) : ℝ :=
  (∑ j ∈ range boxes, ((2:ℝ)^(-p))^j) *
    (10331/100000:ℝ)^d * slabExp (d*sigma+p*t1+phase-1/2) / (1-(2:ℝ)^(-d))

def slabCharge (t1 sigma amplitude b tailRate : ℝ) (boxes K : ℕ) : ℝ :=
  let a : ℝ := 33/128
  let w := slabFlatCap (K/2)
  let P := 4+3/Real.pi*(340 + Real.log (34*K))
  let L := 1+340*t1
  let xmax := (1+2*Real.exp (-339/2))/2
  (13/25:ℝ)*amplitude*170 * (
    128*tailRate*slabExp (t1-1/2) +
    a*b/(K+1)*slabGeo t1 sigma 1 1 0 boxes +
    2*Real.sqrt (a*a*b)*w*slabGeo t1 sigma 1 (1/2) 0 boxes +
    2*b*Real.sqrt (a*P)*w*slabGeo t1 sigma (1/2) 1 0 boxes +
    2*Real.sqrt (a*b*L/Real.pi)*w*slabGeo t1 sigma (3/2) (3/2) (-1/2) boxes +
    8*(2/Real.pi)^(1/4:ℝ)*Real.sqrt a*b*xmax^(1/4:ℝ)*
      (K:ℝ)^(1/4:ℝ)*w*slabGeo t1 sigma (1/4) (3/4) (1/4) boxes)

end LegendreP2.Proofs.G27
