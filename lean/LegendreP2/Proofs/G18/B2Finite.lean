import LegendreP2.Vaaler.Coefficients
import LegendreP2.Skeleton.Oscillation

/-! B2, S2/PRIME.md (P). Exact finite expansion of the Vaaler approximation
against the derivative of an exponential with a real phase. -/
namespace LegendreP2.Proofs.G18
open LegendreP2 LegendreP2.Skeleton MeasureTheory Set
open scoped BigOperators
noncomputable section

/-- The integral of the weight d against a translated frequency. -/
def poissonMode (a b : ℝ) (f d : ℝ → ℝ) (m : ℝ) : ℂ :=
  ∫ x in a..b, (d x : ℂ)*fourierE (f x-m*x)

/-- The derivative of exp(2π i f) written in terms of its real slope d. -/
def poissonWaveDeriv (f d : ℝ → ℝ) (x : ℝ) : ℂ :=
  ((2*Real.pi : ℝ) : ℂ)*Complex.I*(d x : ℂ)*fourierE (f x)

private theorem finite_mode_identity (n j : ℕ) (f d : ℝ → ℝ) (x : ℝ) :
    let m : ℝ := (j:ℝ)+1
    (Vaaler.coeff n (↑(j+1 : ℕ)) * Vaaler.character (m*x) +
      Vaaler.coeff n (-(↑(j+1 : ℕ))) * Vaaler.character (-m*x)) * poissonWaveDeriv f d x =
      ((Vaaler.weight (m/(n+1 : ℝ)) : ℝ) : ℂ)/(m:ℂ) *
      ((d x : ℂ)*fourierE (f x-m*x) - (d x : ℂ)*fourierE (f x-(-m)*x)) := by
  let m : ℝ := (j:ℝ)+1
  have hm : 0 < m := by dsimp [m]; positivity
  have hc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  change _ = _ * ((d x : ℂ)*Vaaler.character (f x-m*x) -
    (d x : ℂ)*Vaaler.character (f x-(-m)*x))
  rw [show f x-m*x = -m*x+f x by ring, show f x-(-m)*x = m*x+f x by ring,
    Vaaler.character_add, Vaaler.character_add]
  unfold Vaaler.coeff poissonWaveDeriv
  have hcastR : (((j+1 : ℕ) : ℤ) : ℝ) = m := by dsimp [m]; push_cast; rfl
  have hcastC : (((j+1 : ℕ) : ℤ) : ℂ) = (m : ℂ) := by dsimp [m]; push_cast; rfl
  simp only [Int.cast_neg, hcastR, hcastC, abs_neg, abs_of_pos hm]
  change _ = _ * ((d x : ℂ)*(Vaaler.character (-m*x)*Vaaler.character (f x)) -
    (d x : ℂ)*(Vaaler.character (m*x)*Vaaler.character (f x)))
  change (-(Vaaler.weight (m/(n+1 : ℝ)) : ℂ) /
      (2*(Real.pi:ℂ)*Complex.I*(m:ℂ)) * Vaaler.character (m*x) +
    -(Vaaler.weight (m/(n+1 : ℝ)) : ℂ) /
      (2*(Real.pi:ℂ)*Complex.I*(-(m:ℂ))) * Vaaler.character (-m*x)) *
      (((2*Real.pi : ℝ):ℂ)*Complex.I*(d x : ℂ)*Vaaler.character (f x)) = _
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp [Complex.I_ne_zero] <;> ring

/-- Multiplication by the derivative removes the angular constant in the
Vaaler coefficients. The remaining scalar weight is real and nonnegative. -/
theorem poissonPoly_integral_eq (n : ℕ) {a b : ℝ} {f d : ℝ → ℝ}
    (hf : ContinuousOn f (uIcc a b)) (hd : ContinuousOn d (uIcc a b)) :
    (∫ x in a..b, Vaaler.poly n x * poissonWaveDeriv f d x) =
      ∑ j ∈ Finset.range n, let m := (j:ℝ)+1
        ((Vaaler.weight (m/(n+1 : ℝ)) : ℝ) : ℂ)/(m:ℂ) *
          (poissonMode a b f d m - poissonMode a b f d (-m)) := by
  let F (m x : ℝ) := (d x : ℂ)*fourierE (f x-m*x)
  have hF (m : ℝ) : ContinuousOn (F m) (uIcc a b) := by
    have hs : ContinuousOn (fun x => f x-m*x) (uIcc a b) := hf.sub (continuousOn_const.mul continuousOn_id)
    have hc : Continuous fourierE := by unfold fourierE; fun_prop
    exact (Complex.continuous_ofReal.comp_continuousOn hd).mul (hc.comp_continuousOn hs)
  let c (j : ℕ) := ((Vaaler.weight (((j:ℝ)+1)/(n+1 : ℝ)) : ℝ) : ℂ)/(((j:ℝ)+1:ℝ):ℂ)
  have he (x : ℝ) : Vaaler.poly n x * poissonWaveDeriv f d x =
      ∑ j ∈ Finset.range n, c j*(F ((j:ℝ)+1) x-F (-((j:ℝ)+1)) x) := by
    unfold Vaaler.poly
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    simpa only [Nat.cast_add, Nat.cast_one] using finite_mode_identity n j f d x
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (s := Finset.range n)
    (f := fun (j : ℕ) (x : ℝ) => c j*(F ((j:ℝ)+1) x-F (-((j:ℝ)+1)) x))
    (fun j _ => (continuousOn_const.mul ((hF ((j:ℝ)+1)).sub (hF (-((j:ℝ)+1))))).intervalIntegrable)]
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (hF _).intervalIntegrable (hF _).intervalIntegrable]
  rfl

end
end LegendreP2.Proofs.G18
