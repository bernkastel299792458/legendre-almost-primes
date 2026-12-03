import LegendreP2.Proofs.H28.ACLocalSpacing

/-! S7 F-SQ dyadic rectangles with unrestricted arithmetic coefficients.
The inner axis may have a separate first moment, as happens for a sparse
prime axis. The diagonal uses the size of the ambient outer interval. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton Finset
noncomputable section

theorem fullBoxCount (U : ℝ) (hu : 0 ≤ U) :
    ((fullAxis (U/2) U).card:ℝ) ≤ U := by
  unfold fullAxis
  rw [Nat.card_Ioc]
  exact (show ((⌊U⌋₊-⌊U/2⌋₊:ℕ):ℝ) ≤ ⌊U⌋₊ by exact_mod_cast Nat.sub_le ..).trans
    (Nat.floor_le hu)

theorem boxFirstMoment (J : Finset ℕ) (b : ℕ → ℝ) (V β : ℝ)
    (hv : 0 ≤ V) (hβ : 0 ≤ β) (size : (J.card:ℝ) ≤ V)
    (energy : (∑ v ∈ J, |b v|^2) ≤ β^2*V) :
    (∑ v ∈ J, |b v|)^2 ≤ (β*V)^2 := by
  have cs := sum_mul_sq_le_sq_mul_sq J (fun _ => (1:ℝ)) (fun v => |b v|)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
  apply cs.trans
  exact (mul_le_mul size energy (sum_nonneg (fun v _ => sq_nonneg _)) hv).trans_eq (by ring)

/-- The squares of the four geometric terms use actual dyadic upper
endpoints. The last coefficient is valid for arbitrary inner weights. -/
def geRootTerms (U V Y L A B C D : ℝ) :=
  Real.sqrt (A^2*B^2*D * U^2*V) +
  Real.sqrt (A^2*C^2*(5/2) * U*V^2) +
  Real.sqrt (A^2*B^2*(2*L/Real.pi) * U^3*V^3/Y) +
  Real.sqrt (A^2*C^2*(20/Real.sqrt 2) * U*V^2 * Real.sqrt (Y/(U*V)))

private theorem rootSplit {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x+y) ≤ Real.sqrt x + Real.sqrt y := by
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  nlinarith only [Real.sq_sqrt hx,Real.sq_sqrt hy,
    mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]

theorem geDyadicBox (I J : Finset ℕ) (a b : ℕ → ℝ) (U V Y L A B C D : ℝ)
    (hu : 0 < U) (hv : 1 ≤ V) (hy : 0 < Y) (hL : 0 ≤ L) (hd : 0 ≤ D)
    (axis : ∀ v ∈ J, V/2 < (v:ℝ) ∧ (v:ℝ) ≤ V)
    (logcap : 1+Real.log (2*V+2) ≤ L)
    (outerCard : ((fullAxis (U/2) U).card:ℝ) ≤ D*U)
    (outerEnergy : (∑ i ∈ I, |a i|^2) ≤ A^2*U)
    (innerEnergy : (∑ v ∈ J, |b v|^2) ≤ B^2*V)
    (innerMass : (∑ v ∈ J, |b v|)^2 ≤ (C*V)^2) :
    spacingNorm I J a b (U/2) U Y ≤ geRootTerms U V Y L A B C D := by
  have vp : 0 < V := by linarith
  have l0 : 0 ≤ 1+Real.log (2*V+2) := by
    linarith only [Real.log_nonneg (show 1 ≤ 2*V+2 by linarith)]
  apply (weightedSpacingBill I J a b U V Y hu hv hy axis).trans
  calc
    _ ≤ Real.sqrt ((A^2*U) * ((D*U)*(B^2*V) +
      (5/2+(20/Real.sqrt 2)*Real.sqrt (Y/(U*V)))*(C*V)^2 +
      (U^2*V^2/(Real.pi*Y))*(B^2*V)*(2*L))) := by
        apply Real.sqrt_le_sqrt
        have e0 : 0 ≤ ∑ v ∈ J, |b v|^2 := sum_nonneg (fun v _ => sq_nonneg _)
        gcongr
    _ = Real.sqrt ((A^2*B^2*D * U^2*V + A^2*C^2*(5/2)*U*V^2) +
      (A^2*B^2*(2*L/Real.pi)*U^3*V^3/Y) +
      (A^2*C^2*(20/Real.sqrt 2)*U*V^2*Real.sqrt (Y/(U*V)))) := by
        congr 1
        ring
    _ ≤ _ := by
      unfold geRootTerms
      apply (rootSplit (by positivity) (by positivity)).trans
      apply add_le_add_left
      apply (rootSplit (by positivity) (by positivity)).trans
      apply add_le_add_left
      exact rootSplit (by positivity) (by positivity)

#print axioms geDyadicBox
end
end LegendreP2.Proofs.H28
