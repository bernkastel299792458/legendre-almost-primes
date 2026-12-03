import WideMoving
import LegendreP2.Proofs.G28.OddAxisMass
import LegendreP2.Proofs.G26.TailPower
namespace K1Next.Wide
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs G28 Real Finset
noncomputable section
set_option maxHeartbeats 2000000

def shiftedTransform {ι : Type} (s : HardSignal ι) (w : ι → ℝ) (x theta : ℝ) (m : ℕ) : ℂ :=
  ∑ i∈s.support, (w i:ℂ)*fourierE (m*(x/s.modulus i+theta))

def shiftedAC {ι : Type} (s : HardSignal ι) (x h theta : ℝ) (K : ℕ) : ℝ :=
  let J := (K+1:ℝ)
  let wabs := fun i => |s.weight i|
  ∑ m ∈ Icc 1 K, (vaalerW (m/J)/(Real.pi*m) *
    ‖shiftedTransform s s.weight x theta m-shiftedTransform s s.weight (x+h) theta m‖ +
    (1-m/J)/J*(‖shiftedTransform s wabs x theta m‖+‖shiftedTransform s wabs (x+h) theta m‖))

def shiftedError {ι : Type} (s : HardSignal ι) (x h theta : ℝ) : ℝ :=
  ∑ i∈s.support, s.weight i*latticeError x h (s.modulus i) theta 0

theorem shiftedBound {ι : Type} (s : HardSignal ι) (e : ι ≃ ℕ)
    (x h theta : ℝ) (K : ℕ) (positive : 1≤K) :
    |shiftedError s x h theta| ≤ s.dc K + shiftedAC s x h theta K := by
  have bound := Assembly.fourierAPI.original (s.support.map e.toEmbedding) (fun i=>s.weight (e.symm i))
    (fun i=> x/s.modulus (e.symm i)+theta) (fun i=> (x+h)/s.modulus (e.symm i)+theta) K positive
  simpa only [shiftedError,HardSignal.dc,shiftedAC,shiftedTransform,latticeError,ite_true,saw,
    sum_map,Equiv.toEmbedding_apply,Equiv.symm_apply_apply] using bound

def oddSignal (r : BandRow) (n : ℕ) (b : OuterBlock) (lev cut : ℚ) : HardSignal (ℕ × ℕ) :=
  let k := r.kernel n
  let z := r.cut n cut
  let Y := r.cut n lev
  ⟨blockPrimes r n b ×ˢ oddModuli z, fun i=>(k.W-k.w i.1)*oddAxisCoeff 463181 z Y i.2,
    fun i=>2*(i.1:ℝ)*i.2⟩

theorem oddDCFactor (r : BandRow) (n : ℕ) (b : OuterBlock) (lev cut : ℚ) (K : ℕ) :
    (oddSignal r n b lev cut).dc K =
    (∑ q∈blockPrimes r n b, |squareWeight r n 1 q|)*
      (∑ d∈oddModuli (r.cut n cut), |oddAxisCoeff 463181 (r.cut n cut) (r.cut n lev) d|)/(K+1:ℝ) := by
  simp only [HardSignal.dc,oddSignal,squareWeight,Rat.cast_one,mul_one,sum_product,abs_mul,Finset.sum_mul_sum]

theorem oddError (r : BandRow) (n : ℕ) (b : OuterBlock) (lev cut : ℚ) (hard : r.delta=0) :
    (∑ q ∈ blockPrimes r n b, (OuterKernel.oddTree lev cut 463181).remainderAt r n q) =
      shiftedError (oddSignal r n b lev cut) ((n:ℝ)^2) (2*n) (1/2) := by
  rw [oddTree_block_eq]
  simp only [oddWindowSum,hard,Rat.cast_zero,shiftedError,oddSignal,sum_product,Finset.mul_sum,mul_assoc]

#print axioms shiftedBound
#print axioms oddError
end
end K1Next.Wide
