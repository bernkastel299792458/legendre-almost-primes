import SmoothPriceCusp
import LegendreP2.Proofs.G14.GcdSeparate
import LegendreP2.Proofs.G14.LcmGroup
import LegendreP2.Proofs.H28.ACProduct
import LegendreP2.Proofs.Q6.SmoothBlocks

/-! Exact smooth-window gcd and Möbius decomposition of the original signed
Selberg square. No injectivity is required of the product axis. -/
namespace ClosedCusp
open LegendreP2.Skeleton LegendreP2.Proofs H28 Q6 G28 Finset
noncomputable section

theorem product_kernel (Q U V : Finset ℕ) (a c b F : ℕ → ℝ) :
    (∑ q ∈ Q, ∑ u ∈ U, ∑ v ∈ V, a q*c u*b v*F (q*u*v)) =
      ∑ m ∈ productAxis Q U, ∑ v ∈ V, productWeight Q U a c m * b v * F (m*v) := by
  let key := fun t : ℕ × ℕ => t.1*t.2
  let f := fun t : ℕ × ℕ => ∑ v ∈ V, a t.1*c t.2*b v*F (key t*v)
  have group := sum_fiberwise_of_maps_to (s := Q ×ˢ U) (fun t ht => mem_image_of_mem key ht) f
  change _ = ∑ m ∈ (Q ×ˢ U).image key, _
  rw [← sum_product Q U (fun t => f t), ← group]
  apply sum_congr rfl
  intro m _
  unfold productWeight
  simp only [sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro t ht
  dsimp only [f]
  rw [(mem_filter.mp ht).2]

theorem separated_kernel (Q S : Finset ℕ) (M : ℕ) (hb : S ⊆ Icc 1 M)
    (a w F : ℕ → ℝ) :
    (∑ q ∈ Q, a q * ∑ m ∈ lcmSupport S, lcmCoeff S w m * F (q*m)) =
      ∑ g ∈ Icc 1 M, ∑ e ∈ Icc 1 M,
        let J := geAxis S M g e
        let w' := fun u => w (g*e*u)
        (ArithmeticFunction.moebius e:ℝ) * ∑ m ∈ productAxis Q J, ∑ v ∈ J,
          productWeight Q J a w' m * w' v * F ((g*e^2)*(m*v)) := by
  dsimp only
  have per (q : ℕ) := (G14.lcm_group S w (fun m => F (q*m))).symm.trans
    (G14.gcd_separate S M hb w (fun m => F (q*m)))
  simp_rw [per]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro g _
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  have aux := product_kernel Q (geAxis S M g e) (geAxis S M g e) a
    (fun u => w (g*e*u)) (fun u => w (g*e*u)) (fun m => F ((g*e^2)*m))
  try dsimp only at aux
  simp only [← mul_sum]
  rw [← aux]
  simp only [mul_sum]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  try dsimp only
  rw [show q*(g*e^2*u*v) = (g*e^2)*(q*u*v) by ring]
  ring

theorem separated_boxLattice (Q S : Finset ℕ) (M : ℕ) (hb : S ⊆ Icc 1 M)
    (a w : ℕ → ℝ) (x h θ δ : ℝ) :
    boxLattice Q (lcmSupport S) a (lcmCoeff S w) x h 1 θ δ =
      ∑ g ∈ Icc 1 M, ∑ e ∈ Icc 1 M,
        let J := geAxis S M g e
        let w' := fun u => w (g*e*u)
        (ArithmeticFunction.moebius e:ℝ) *
          boxLattice (productAxis Q J) J (productWeight Q J a w') w' x h (g*e^2) θ δ := by
  have id := separated_kernel Q S M hb a w (fun m => latticeError x h (m:ℝ) θ δ)
  dsimp only at *
  simp only [boxLattice, mul_sum, Nat.cast_mul, Nat.cast_pow, one_mul, mul_assoc] at *
  exact id

theorem squareRemainder_eq_GE (r : BandRow) (n : ℕ) (j : OuterBlock) (rad cut share : ℚ)
    (M : ℕ) (hb : gramSupport (r.cut n rad) (r.cut n cut) ⊆ Icc 1 M) :
    let S := gramSupport (r.cut n rad) (r.cut n cut)
    let Q := blockPrimes r n j
    let a := G28.squareWeight r n share
    (∑ q ∈ Q, (OuterKernel.square rad cut share).remainderAt r n q) =
      ∑ g ∈ Icc 1 M, ∑ e ∈ Icc 1 M,
        let J := geAxis S M g e
        let w' := fun u => selbergCoeff S (g*e*u)
        (ArithmeticFunction.moebius e:ℝ) * boxLattice (productAxis Q J) J
          (productWeight Q J a w') w' ((n:ℝ)^2) (2*n) (g*e^2) 0 r.delta := by
  exact (squareRemainder_eq_box r n j rad cut share).trans
    (separated_boxLattice _ _ _ hb _ _ _ _ _ _)

#print axioms squareRemainder_eq_GE
end
end ClosedCusp


