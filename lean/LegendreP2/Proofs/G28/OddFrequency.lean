import LegendreP2.Proofs.G28.OddBlock

/-! S2 PRIME and S7 EXTENSION_PROOF. The odd lattice uses the two phases
x/2 and (x+h)/2, with a common shift 1/2. This lemma prices a rectangle
using the G20 hard Fourier bound with the actual separated coefficients. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton Finset
noncomputable section

private theorem sawSum_odd_real (Q M : Finset ℕ) (w b : ℕ → ℝ) (x h : ℝ) :
    (oddWindowSum Q M w b x h 0 : ℂ) =
      sawSum Q M (fun q => (w q : ℂ)) (fun d => (b d : ℂ)) (x/2) (1/2) -
      sawSum Q M (fun q => (w q : ℂ)) (fun d => (b d : ℂ)) (x/2+h/2) (1/2) := by
  have phase (t q d : ℝ) : t/(2*q*d) = (t/2)/(q*d) := by
    simp only [div_eq_mul_inv, mul_inv_rev]; ring
  simp only [oddWindowSum, latticeError, ite_true, sawSum, saw, phase, add_div,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sub, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply sum_congr rfl; intro q _
  apply sum_congr rfl; intro d _
  ring

theorem oddBox_frequency (f : FourierAPI) (box : FourierBox) (w b : ℕ → ℝ)
    (x h : ℝ) (K : ℕ) (price : ℕ → ℝ) (hh : 0 ≤ h) (hK : 1 ≤ K)
    (freq : FrequencyMajorant box.left box.right (fun q => |w q|) (fun d => |b d|)
      (x/2) (h/2) price) :
    |oddWindowSum box.left box.right w b x h 0| ≤
      (∑ q ∈ box.left, |w q|) * (∑ d ∈ box.right, |b d|)/(K+1 : ℝ) +
      2 * ∑ k ∈ Icc 1 K, price k * hardPrice K k (h/2) (box.u₀*box.v₀) := by
  have bound := f.hard box (fun q => (w q : ℂ)) (fun d => (b d : ℂ))
    (x/2) (h/2) (1/2) K price (by positivity) hK (by simpa only [Complex.norm_real, Real.norm_eq_abs] using freq)
  rw [← sawSum_odd_real] at bound
  simpa only [Complex.norm_real, Real.norm_eq_abs] using bound

/-- For finite right-axis boxes the small moduli have already been paid
absolutely. It suffices to provide the spatial partition, one uniform
frequency majorant on each rectangle, and the sum of their actual tariffs. -/
theorem oddTree_block_of_boxes (f : FourierAPI) (r : BandRow) (n : ℕ)
    (j : OuterBlock) (lev cut : ℚ) (B K : ℕ) (hK : 1 ≤ K) (hard : r.delta = 0)
    {ι : Type*} (I : Finset ι) (box : ι → FourierBox) (price : ι → ℕ → ℝ)
    (partition : ∀ F : ℕ → ℕ → ℝ, (∀ q d, oddAxisCoeff B (r.cut n cut) (r.cut n lev) d = 0 →
        F q d = 0) →
      (∑ q ∈ blockPrimes r n j,
        ∑ d ∈ (oddModuli (r.cut n cut)).filter (128 ≤ ·), F q d) =
      ∑ i ∈ I, ∑ q ∈ (box i).left, ∑ d ∈ (box i).right, F q d)
    (freq : ∀ i ∈ I, FrequencyMajorant (box i).left (box i).right
      (fun q => |(r.kernel n).W - (r.kernel n).w q|)
      (fun d => |oddAxisCoeff B (r.cut n cut) (r.cut n lev) d|)
      ((n:ℝ)^2/2) n (price i))
    (budget : (∑ q ∈ blockPrimes r n j, |(r.kernel n).W-(r.kernel n).w q|)*64 +
      (∑ i ∈ I, ((∑ q ∈ (box i).left, |(r.kernel n).W-(r.kernel n).w q|) *
        (∑ d ∈ (box i).right, |oddAxisCoeff B (r.cut n cut) (r.cut n lev) d|)/(K+1:ℝ) +
        2 * ∑ k ∈ Icc 1 K, price i k * hardPrice K k n ((box i).u₀*(box i).v₀))) ≤
      r.unitMass n * j.oscillation) :
    (OuterKernel.oddTree lev cut B).paysOscillation r n j := by
  let Q := blockPrimes r n j
  let z := r.cut n cut
  let Y := r.cut n lev
  let w := fun q => (r.kernel n).W - (r.kernel n).w q
  let b := oddAxisCoeff B z Y
  let x := (n:ℝ)^2
  change (∑ q ∈ Q, _) ≤ _
  rw [oddTree_block_eq r n j lev cut B, hard, Rat.cast_zero, oddWindowSum_split]
  have part : oddWindowSum Q ((oddModuli z).filter (128 ≤ ·)) w b x (2*n) 0 =
      ∑ i ∈ I, oddWindowSum (box i).left (box i).right w b x (2*n) 0 := by
    simpa only [oddWindowSum, Finset.mul_sum] using
      partition (fun q d => w q * (b d * latticeError x (2*n) (2*(q:ℝ)*d) (1/2) 0))
        (fun q d hz => by change b d = 0 at hz; simp [hz])
  rw [part]
  apply le_trans _ budget
  apply add_le_add ((le_abs_self _).trans (oddSmall_bound Q B z Y x (2*n) w))
  apply sum_le_sum
  intro i hi
  apply (le_abs_self _).trans
  have half : 2*(n:ℝ)/2 = n := by ring
  simpa only [half] using oddBox_frequency f (box i) w b x (2*n) K (price i) (by positivity)
    hK (by simpa only [half] using freq i hi)

end
end LegendreP2.Proofs.G28
