import LegendreP2.Skeleton.Low

/-! S9 PROOF §§1,5. Change variables in the actual weighted window and lift
the joint Selberg square to the outer-prime debit, keeping its residual pairs. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton Finset
noncomputable section

def quotientWindow (n q : ℕ) := Ioc (n^2 / q) ((n^2 + 2*n) / q)

def quotientMass (r : BandRow) (n q : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ v ∈ quotientWindow n q, windowWeight n r.delta (v*q) * f v

theorem quotient_mem_iff (n q v : ℕ) (hq : 0 < q) :
    v ∈ quotientWindow n q ↔ v*q ∈ squareWindow n := by
  simp only [quotientWindow, squareWindow, mem_Ioc, mem_Ioo, Nat.div_lt_iff_lt_mul hq,
    Nat.le_div_iff_mul_le hq, show (n+1)^2 = (n^2+2*n)+1 by ring, Nat.lt_succ_iff]

theorem outerCharge_eq_quotient (r : BandRow) (n q : ℕ) (hq : 0 < q) :
    outerCharge r n q = quotientMass r n q (markCharge (r.kernel n) q) := by
  classical
  unfold outerCharge weightedTotal quotientMass
  simp_rw [mul_ite, mul_zero]
  rw [← sum_filter]
  refine sum_bij' (fun m _ => m/q) (fun v _ => v*q) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨h, hd⟩ := mem_filter.mp hm
    apply (quotient_mem_iff n q _ hq).mpr
    rwa [Nat.div_mul_cancel hd]
  · intro v hv
    exact mem_filter.mpr ⟨(quotient_mem_iff n q v hq).mp hv, dvd_mul_left q v⟩
  · intro m hm
    exact Nat.div_mul_cancel (mem_filter.mp hm).2
  · intro v _
    exact Nat.mul_div_cancel v hq
  · intro m hm
    rw [Nat.div_mul_cancel (mem_filter.mp hm).2]

theorem weight_nonneg (n : ℕ) (δ : ℝ) (m : ℕ) : 0 ≤ windowWeight n δ m := by
  unfold windowWeight
  split_ifs <;> first | exact le_max_left _ _ | norm_num

theorem quotientMass_mono (r : BandRow) (n q : ℕ) {f g : ℕ → ℝ}
    (h : ∀ v ∈ quotientWindow n q, f v ≤ g v) :
    quotientMass r n q f ≤ quotientMass r n q g :=
  sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (h v hv) (weight_nonneg ..)

def squarePart (R C K : ℝ) (v : ℕ) : ℝ :=
  let S := gramSupport R C
  K * (divisorPoly S (selbergCoeff S) v)^2

def residualPairs (k : Greaves) (q : ℕ) (R C K : ℝ) (v : ℕ) : ℝ :=
  let S := gramSupport R C
  ∑ p ∈ primeBand v k.z (k.cut q),
    max 0 (k.w p - K * (1 + (if p ∈ S then selbergCoeff S p else 0))^2) *
      siftIndicator (v/p) q

/-- G3 is consumed at the actual quotient v=m/q. No estimate on the signed
square remainder is taken here. -/
theorem charge_le_square_and_pairs (sq : SelbergAPI) (r : BandRow) (n q : ℕ)
    (hk : (r.kernel n).Valid)
    (hq : q.Prime ∧ (r.kernel n).z ≤ q ∧ (q : ℝ) < (r.kernel n).y)
    (R C K : ℝ) (hR : 1 < R) (hC : 0 < C ∧ C ≤ (r.kernel n).cut q)
    (hK : (r.kernel n).W - (r.kernel n).w q ≤ K) :
    outerCharge r n q ≤ quotientMass r n q (squarePart R C K) +
      quotientMass r n q (residualPairs (r.kernel n) q R C K) := by
  rw [outerCharge_eq_quotient r n q hq.1.pos]
  have hm := quotientMass_mono r n q (f := markCharge (r.kernel n) q)
    (g := fun v => squarePart R C K v + residualPairs (r.kernel n) q R C K v)
    (fun v hv => sq.singleton _ hk q v (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hv).1)
      hq R C K hR hC hK)
  simpa only [quotientMass, mul_add, sum_add_distrib] using hm

end
end LegendreP2.Proofs.G25
