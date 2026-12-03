import LegendreP2.Proofs.H28.ACBoxes

/-! S7 JOINT_PROOF §IV. Group the exterior prime and the first divisor
by their product, retaining every representation and its signed weight. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton G28 Finset
noncomputable section

def productAxis (Q U : Finset ℕ) := (Q ×ˢ U).image (fun t => t.1*t.2)

def productWeight (Q U : Finset ℕ) (a c : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ t ∈ (Q ×ˢ U).filter (fun t => t.1*t.2=m), a t.1*c t.2

theorem productSum (Q U V : Finset ℕ) (a c b : ℕ → ℝ) (Y : ℝ) :
    (∑ q ∈ Q, ∑ u ∈ U, ∑ v ∈ V, ((a q*c u*b v:ℝ):ℂ)*
      fourierE (Y/(((q*u:ℕ):ℝ)*v))) =
      singleSum (productAxis Q U) V (fun m => (productWeight Q U a c m:ℂ))
        (fun v => (b v:ℂ)) Y := by
  let key := fun t : ℕ × ℕ => t.1*t.2
  let F := fun t : ℕ × ℕ => ∑ v ∈ V, ((a t.1*c t.2*b v:ℝ):ℂ)*
    fourierE (Y/((key t:ℝ)*v))
  have group := sum_fiberwise_of_maps_to (s := Q ×ˢ U) (fun t ht => mem_image_of_mem key ht) F
  change _ = ∑ m ∈ (Q ×ˢ U).image key, _
  rw [← sum_product Q U (fun t => F t), ← group]
  apply sum_congr rfl
  intro m _
  unfold productWeight
  push_cast
  simp only [sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro t ht
  have eq := (mem_filter.mp ht).2
  dsimp only [F]
  rw [eq]
  apply sum_congr rfl
  intro v _
  push_cast <;> rfl

def geAxis (S : Finset ℕ) (M g e : ℕ) :=
  (Icc 1 M).filter (fun u => g*e*u ∈ S)

/-- The Möbius sign is outside the two weighted axes for each pair (g,e). -/
theorem tripleProduct (Q S : Finset ℕ) (M : ℕ) (hb : S ⊆ Icc 1 M)
    (w : ℕ → ℝ) (y : ℝ) (k : ℕ) (absolute : Bool) :
    let sig := tripleSignal Q S w
    let a := transformWeight absolute w
    let c := transformWeight absolute (selbergCoeff S)
    sig.transform (if absolute then (fun i => |sig.weight i|) else sig.weight) y k =
      ∑ g ∈ Icc 1 M, ∑ e ∈ Icc 1 M,
        let J := geAxis S M g e
        let v := fun u => c (g*e*u)
        (ArithmeticFunction.moebius e:ℂ)*singleSum (productAxis Q J) J
          (fun m => (productWeight Q J a v m:ℂ)) (fun z => (v z:ℂ)) (k*y/(g*e^2:ℕ)) := by
  dsimp only
  rw [tripleSignal_frequency selberg Q S M hb w y k absolute]
  simp only [mul_sum]
  conv_lhs => rw [sum_comm]
  apply sum_congr rfl
  intro g hg
  conv_lhs => rw [sum_comm]
  apply sum_congr rfl
  intro e he
  rw [← productSum]
  simp only [mul_sum]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  push_cast
  rw [show (k:ℝ)*(y/((q:ℝ)*(g*e^2*u*v))) =
      ((k:ℝ)*y/(g*e^2))/((q*u)*v) by rw [div_div]; ring_nf]
  ring

#print axioms productSum
#print axioms tripleProduct
end
end LegendreP2.Proofs.H28
