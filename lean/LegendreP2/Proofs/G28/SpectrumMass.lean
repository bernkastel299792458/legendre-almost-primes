import LegendreP2.Proofs.G28.Spectrum

/-! S7 FOURIER_PROOF §3, V5 BILINEAR_AUDIT. Factor the DC mass on its
actual support. Separate each nonzero transform on the same signed or
absolute input, retaining the Möbius sign after expanding the gcd. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton Finset
noncomputable section

theorem lcmSignal_dc (Q S : Finset ℕ) (w : ℕ → ℝ) (K : ℕ) :
    (lcmSignal Q S w).dc K = (∑ q ∈ Q, |w q|) *
      (∑ m ∈ lcmSupport S, |lcmCoeff S (selbergCoeff S) m|) / (K+1 : ℝ) := by
  simp only [HardSignal.dc, lcmSignal, sum_product, abs_mul, Finset.sum_mul_sum]

theorem tripleSignal_dc (Q S : Finset ℕ) (w : ℕ → ℝ) (K : ℕ) :
    (tripleSignal Q S w).dc K = (∑ q ∈ Q, |w q|) *
      (∑ d ∈ S, |selbergCoeff S d|)^2 / (K+1 : ℝ) := by
  simp only [HardSignal.dc, tripleSignal, sum_product, abs_mul, pow_two,
    Finset.sum_mul_sum] <;> simp only [Finset.mul_sum]

def transformWeight (positiveKernel : Bool) (w : ℕ → ℝ) (i : ℕ) : ℝ :=
  if positiveKernel then |w i| else w i

theorem lcmSignal_frequency (Q S : Finset ℕ) (w : ℕ → ℝ) (x : ℝ) (k : ℕ) (absolute : Bool) :
    let a := lcmSignal Q S w
    a.transform (if absolute then (fun i => |a.weight i|) else a.weight) x k =
      singleSum Q (lcmSupport S) (fun q => (transformWeight absolute w q : ℂ))
        (fun m => (transformWeight absolute (lcmCoeff S (selbergCoeff S)) m : ℂ)) (k*x) := by
  cases absolute <;> simp [HardSignal.transform, lcmSignal, singleSum, sum_product,
    transformWeight, abs_mul, mul_div_assoc]

private theorem gcd_complex (sq : SelbergAPI) (S : Finset ℕ) (M : ℕ) (hb : S ⊆ Icc 1 M)
    (v : ℕ → ℝ) (F : ℕ → ℂ) :
    (∑ i ∈ S, ∑ j ∈ S, ((v i*v j:ℝ):ℂ)*F (Nat.lcm i j)) =
      ∑ g ∈ Icc 1 M, ∑ e ∈ Icc 1 M,
      ∑ a ∈ (Icc 1 M).filter (fun a => g*e*a ∈ S),
      ∑ b ∈ (Icc 1 M).filter (fun b => g*e*b ∈ S),
        (((ArithmeticFunction.moebius e:ℝ)*v (g*e*a)*v (g*e*b):ℝ):ℂ)*F (g*e^2*a*b) := by
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.re_ofReal_mul]
    exact sq.gcd S M hb v (fun d => (F d).re)
  · simp only [Complex.im_sum, Complex.im_ofReal_mul]
    exact sq.gcd S M hb v (fun d => (F d).im)

/-- The absolute-weight transform first takes |w(q)|, |λ_i|, |λ_j|
on (q,i,j). The subsequent separation of that transform still uses μ(e). -/
theorem tripleSignal_frequency (sq : SelbergAPI) (Q S : Finset ℕ) (M : ℕ)
    (hb : S ⊆ Icc 1 M) (w : ℕ → ℝ) (x : ℝ) (k : ℕ) (absolute : Bool) :
    let a := tripleSignal Q S w
    let v := transformWeight absolute (selbergCoeff S)
    a.transform (if absolute then (fun i => |a.weight i|) else a.weight) x k =
      ∑ q ∈ Q, (transformWeight absolute w q:ℂ) *
        ∑ g ∈ Icc 1 M, ∑ e ∈ Icc 1 M,
        ∑ u ∈ (Icc 1 M).filter (fun u => g*e*u ∈ S),
        ∑ z ∈ (Icc 1 M).filter (fun z => g*e*z ∈ S),
          (((ArithmeticFunction.moebius e:ℝ)*v (g*e*u)*v (g*e*z):ℝ):ℂ) *
            fourierE (k*(x/((q:ℝ)*(g*e^2*u*z:ℕ)))) := by
  dsimp only
  simp only [HardSignal.transform, tripleSignal, sum_product]
  apply sum_congr rfl
  intro q _
  rw [← gcd_complex sq S M hb (transformWeight absolute (selbergCoeff S))
    (fun m => fourierE (k*(x/((q:ℝ)*m))))]
  cases absolute <;> simp only [transformWeight, Bool.false_eq_true, ite_false, ite_true,
    abs_mul, Complex.ofReal_mul, mul_assoc, Finset.mul_sum]

end
end LegendreP2.Proofs.G28
