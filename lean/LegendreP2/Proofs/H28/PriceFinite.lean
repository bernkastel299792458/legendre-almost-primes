import LegendreP2.Proofs.G28.GramMass
import LegendreP2.Proofs.G15.Price

/-! S7 EXTENSION_PROOF §IV. Small fixed secondary squares in the marked
quotient. Check two rational sums at a strict integer radius, and use the
Selberg sign identity to recover the actual absolute coefficient mass. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton LegendreP2.Proofs.G28 Finset
noncomputable section

def gramQ (N : ℕ) : ℚ :=
  ∑ u ∈ G15.priceSupport N N, ((u.totient:ℚ)⁻¹)

def numeratorQ (N : ℕ) : ℚ :=
  ∑ u ∈ G15.priceSupport N N, (∑ d ∈ u.divisors, (d:ℚ)) / u.totient

private theorem fixedSupport (N : ℕ) : gramSupport N N = G15.priceSupport N N := by
  ext u
  simp only [gramSupport,G15.priceSupport,mem_filter,mem_range,Nat.ceil_natCast,Nat.cast_lt]

theorem fixedSupport_closed (N : ℕ) (hn : 1 < N) : divClosed (gramSupport N N) := by
  rw [fixedSupport]
  refine ⟨by simp [G15.priceSupport,hn], ?_, ?_⟩
  · intro u hu
    exact ⟨(mem_filter.mp hu).2.1,(mem_filter.mp hu).2.2.1⟩
  · intro u hu d hd
    obtain ⟨bound,pos,sf,factors⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_dvd pos hd).trans_lt (mem_range.mp bound)),
      Nat.pos_of_dvd_of_pos hd pos,sf.squarefree_of_dvd hd,
      fun p hp => factors p (Nat.primeFactors_mono hd pos.ne' hp)⟩

theorem fixedMoment (sq : SelbergAPI) (N : ℕ) (g M : ℚ) (hn : 1 < N)
    (ck : 0 < g ∧ g ≤ gramQ N ∧ 0 ≤ M ∧ numeratorQ N ≤ g*M) :
    let S := gramSupport N N
    (g:ℝ) ≤ gram S ∧
      (∑ l ∈ lcmSupport S, |lcmCoeff S (selbergCoeff S) l|) ≤ (M:ℝ)^2 := by
  let S := gramSupport N N
  let w := selbergCoeff S
  have G : (gramQ N : ℝ) = gram S := by
    unfold gramQ gram S
    simp only [fixedSupport,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
  have A : (numeratorQ N : ℝ) =
      ∑ u ∈ S, (∑ d ∈ u.divisors, (d:ℝ)) / u.totient := by
    unfold numeratorQ S
    simp only [fixedSupport,Rat.cast_sum,Rat.cast_div,Rat.cast_natCast]
  have gramcap : (g:ℝ) ≤ gram S := (Rat.cast_le.mpr ck.2.1).trans_eq G
  have gp : 0 < gram S := (Rat.cast_pos.mpr ck.1).trans_le gramcap
  have mp : 0 ≤ (M:ℝ) := by exact_mod_cast ck.2.2.1
  have mass : ∑ d ∈ S, |w d| ≤ (M:ℝ) := by
    apply le_of_mul_le_mul_left _ gp
    rw [show gram S*(∑ d ∈ S, |w d|) = (numeratorQ N:ℝ) from
      (coeffMass_sigma S (fixedSupport_closed N hn)).trans A.symm]
    exact (by exact_mod_cast ck.2.2.2 : (numeratorQ N:ℝ) ≤ (g:ℝ)*M).trans
      (mul_le_mul_of_nonneg_right gramcap mp)
  refine ⟨gramcap, ?_⟩
  have each (l : ℕ) : |lcmCoeff S w l| ≤ lcmCoeff S (fun d => |w d|) l := by
    unfold lcmCoeff
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    simpa only [abs_mul] using abs_sum_le_sum_abs
      (fun j => w i*w j) (S.filter fun j => Nat.lcm i j = l)
  have group := sq.lcm S (fun d => |w d|) (fun _ => 1)
  simp only [mul_one, ← mul_sum, ← sum_mul] at group
  calc
    _ ≤ ∑ l ∈ lcmSupport S, lcmCoeff S (fun d => |w d|) l := sum_le_sum (fun l _ => each l)
    _ = (∑ d ∈ S, |w d|)^2 := by rw [←group,pow_two]
    _ ≤ _ := pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) mass 2

#print axioms fixedSupport_closed
#print axioms fixedMoment
end
end LegendreP2.Proofs.H28
