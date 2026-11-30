import LegendreP2.Proofs.G25.RoughWheel

/-! S9 §5, S8 SMOOTH_PROOF, residual pairs in a phase-square cell.
After the joint square, only supported prime divisors can cost anything.
Change variables from the actual q quotient to the actual pq quotient in
the same trapezoid, before assigning any upper prices to the pairs. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton Finset
noncomputable section

def pairCoeff (k : Greaves) (S : Finset ℕ) (K : ℝ) (p : ℕ) : ℝ :=
  max 0 (k.w p - K * (1+selbergCoeff S p)^2)

def pairSupport (k : Greaves) (S : Finset ℕ) (q : ℕ) : Finset ℕ :=
  S.filter fun p => p.Prime ∧ k.z ≤ (p:ℝ) ∧ (p:ℝ) < k.cut q

private theorem pair_expansion (k : Greaves) (v q : ℕ) (hv : 0 < v)
    (hk : k.Valid) (hq : 0 < q) (hy : (q:ℝ) < k.y)
    (R C K : ℝ) (hK : k.W-k.w q ≤ K) :
    let S := gramSupport R C
    residualPairs k q R C K v =
      ∑ p ∈ pairSupport k S q, if p ∣ v then pairCoeff k S K p * siftIndicator (v/p) q else 0 := by
  classical
  let S := gramSupport R C
  let B := primeBand v k.z (k.cut q)
  change (∑ p ∈ B, _) = _
  rw [← sum_filter]
  have heq : (pairSupport k S q).filter (· ∣ v) = B.filter (· ∈ S) := by
    ext p
    simp only [pairSupport, B, primeBand, mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hs,hp,hz,hc⟩,hd⟩
      exact ⟨⟨⟨hp,hd,hv.ne'⟩,hz,hc⟩,hs⟩
    · rintro ⟨⟨⟨hp,hd,_⟩,hz,hc⟩,hs⟩
      exact ⟨⟨hs,hp,hz,hc⟩,hd⟩
  rw [heq, sum_filter]
  apply sum_congr rfl
  intro p hp
  by_cases hs : p ∈ S
  · simp only [S, hs, pairCoeff] at *
    simp_all
  · have h := (wheel_pair_amplitude k hk hq hy hp).trans hK
    change p ∉ gramSupport R C at hs
    simp [S, hs, max_eq_left (sub_nonpos.mpr h)]

/-- Multiplication by p is a bijection of the half-open quotient windows,
including when n² or n²+2n is a multiple of p*q. -/
theorem quotientMass_divisor (r : BandRow) (n q p : ℕ) (hp : 0 < p)
    (f : ℕ → ℝ) :
    quotientMass r n q (fun v => if p ∣ v then f (v/p) else 0) =
      quotientMass r n (p*q) f := by
  classical
  unfold quotientMass
  simp only [mul_ite, mul_zero, ← sum_filter]
  refine sum_bij' (fun v _ => v/p) (fun w _ => w*p) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    obtain ⟨hv, hd⟩ := mem_filter.mp hv
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hv
    apply mem_Ioc.mpr
    rw [mul_comm p q, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    rw [Nat.div_lt_iff_lt_mul hp, Nat.le_div_iff_mul_le hp, Nat.div_mul_cancel hd]
    exact ⟨hl,hu⟩
  · intro w hw
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hw
    rw [mul_comm p q, ← Nat.div_div_eq_div_mul] at hl hu
    exact mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨(Nat.div_lt_iff_lt_mul hp).mp hl, (Nat.le_div_iff_mul_le hp).mp hu⟩, dvd_mul_left p w⟩
  · exact fun v hv => Nat.div_mul_cancel (mem_filter.mp hv).2
  · exact fun w _ => Nat.mul_div_cancel w hp
  · intro v hv
    rw [← mul_assoc, Nat.div_mul_cancel (mem_filter.mp hv).2]

theorem residualPairs_price (r : BandRow) (n q : ℕ) (hq : 0 < q)
    (hk : (r.kernel n).Valid) (hy : (q:ℝ) < (r.kernel n).y)
    (R C K : ℝ) (hK : (r.kernel n).W-(r.kernel n).w q ≤ K) :
    let k := r.kernel n
    let S := gramSupport R C
    quotientMass r n q (residualPairs k q R C K) =
      ∑ p ∈ pairSupport k S q, pairCoeff k S K p *
        quotientMass r n (p*q) (fun w => siftIndicator w q) := by
  classical
  let k := r.kernel n
  let S := gramSupport R C
  let P := pairSupport k S q
  change (∑ v ∈ quotientWindow n q, _) = ∑ p ∈ P, _
  calc
    _ = ∑ v ∈ quotientWindow n q, ∑ p ∈ P, windowWeight n r.delta (v*q) *
        (if p ∣ v then pairCoeff k S K p * siftIndicator (v/p) q else 0) := by
      apply sum_congr rfl
      intro v hv
      rw [pair_expansion k v q (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hv).1)
        hk hq hy R C K hK, mul_sum]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p hp
      have hp' := (mem_filter.mp hp).2.1.pos
      rw [← quotientMass_divisor r n q p hp' (fun w => siftIndicator w q)]
      simp only [quotientMass, mul_sum]
      apply sum_congr rfl
      intro v _
      split <;> ring

end
end LegendreP2.Proofs.G25
