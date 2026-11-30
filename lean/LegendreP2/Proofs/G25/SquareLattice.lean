import LegendreP2.Proofs.G25.Quotient

/-! S9 §5, S8 SMOOTH_PROOF. Expand the actual quotient square in the
original window. A divisor d of the quotient has residue zero modulo q*d
in that window. The entire signed lcm coefficient multiplies its error. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton Finset
noncomputable section

private theorem quotient_divisor_mass (r : BandRow) (n q d : ℕ) (hq : 0 < q) :
    quotientMass r n q (fun v => if d ∣ v then 1 else 0) =
      weightedTotal n r.delta (fun m => if m % (q*d) = 0 then 1 else 0) := by
  classical
  unfold quotientMass weightedTotal
  simp only [mul_ite, mul_one, mul_zero, ← Nat.dvd_iff_mod_eq_zero]
  rw [← sum_filter, ← sum_filter]
  refine sum_bij' (fun v _ => v*q) (fun m _ => m/q) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    obtain ⟨hwin,hd⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨(quotient_mem_iff n q v hq).mp hwin,?_⟩
    simpa only [mul_comm q v] using Nat.mul_dvd_mul_left q hd
  · intro m hm
    obtain ⟨hwin,hqd⟩ := mem_filter.mp hm
    have hqm := dvd_trans (dvd_mul_right q d) hqd
    refine mem_filter.mpr ⟨(quotient_mem_iff n q _ hq).mpr ?_,?_⟩
    · rwa [Nat.div_mul_cancel hqm]
    · obtain ⟨j,rfl⟩ := hqd
      rw [show q*d*j = d*j*q by ring, Nat.mul_div_cancel _ hq]
      exact dvd_mul_right _ _
  · exact fun v _ => Nat.mul_div_cancel _ hq
  · intro m hm
    exact Nat.div_mul_cancel ((dvd_mul_right q d).trans (mem_filter.mp hm).2)
  · exact fun _ _ => rfl

private theorem square_lcm (group : type_of% lcm_group) (S : Finset ℕ)
    (w : ℕ → ℝ) (v : ℕ) :
    (divisorPoly S w v)^2 =
      ∑ d ∈ lcmSupport S, lcmCoeff S w d * (if d ∣ v then 1 else 0) := by
  rw [← group S w (fun d => if d ∣ v then 1 else 0)]
  simp only [divisorPoly, sum_filter, pow_two, sum_mul, mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases hi : i ∣ v <;> by_cases hj : j ∣ v <;> simp [Nat.lcm_dvd_iff,hi,hj,mul_comm]

/-- Phase zero on the q*d lattice, with the same q and window as in
`charge_le_square_and_pairs`. The outside factor K is kept signed. -/
theorem squarePart_lattice (residue : type_of% residue_mass) (group : type_of% lcm_group)
    (r : BandRow) (n q : ℕ) (hn : 0 < n) (hq : 0 < q)
    (hδ : 0 ≤ (r.delta : ℝ) ∧ (r.delta : ℝ) ≤ 1/2) (R C K : ℝ) :
    let S := gramSupport R C
    let w := selbergCoeff S
    quotientMass r n q (squarePart R C K) =
      K * ∑ d ∈ lcmSupport S, lcmCoeff S w d *
        ((1-(r.delta:ℝ))*(2*n)/((q*d:ℕ):ℝ) +
          latticeError ((n:ℝ)^2) (2*n) ((q*d:ℕ):ℝ) 0 r.delta) := by
  classical
  let S := gramSupport R C
  let w := selbergCoeff S
  change (∑ v ∈ quotientWindow n q, windowWeight n r.delta (v*q) * (K*(divisorPoly S w v)^2)) = _
  simp_rw [square_lcm group, mul_left_comm (windowWeight ..) K]
  rw [← mul_sum]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hd
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  have hpos := Nat.lcm_pos ((mem_filter.mp hi).2.1) ((mem_filter.mp hj).2.1)
  have hstep := Nat.mul_pos hq hpos
  have hx := residue n (q*Nat.lcm i j) 0 r.delta hn hstep hstep hδ
  simp only [Nat.cast_zero, neg_zero, zero_div] at hx
  rw [← hx, ← quotient_divisor_mass _ _ _ _ hq]
  unfold quotientMass
  rw [mul_sum]
  apply sum_congr rfl
  intro _ _
  ring

end
end LegendreP2.Proofs.G25
