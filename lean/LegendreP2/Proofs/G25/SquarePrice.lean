import LegendreP2.Proofs.G25.SquareLattice

/-! S9 §5, S8 SMOOTH_PROOF. Separate the main term of the actual
Selberg square from its signed phase error. The resulting denominator
and every remainder use the support selected for this same prime. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton Finset
noncomputable section

/-- Divisor closure for the support with two strict real cutoffs.
The argument is the elementary support calculation of G12/Support. -/
private theorem squareSupport_closed {R C : ℝ} (hr : 1 < R) :
    divClosed (gramSupport R C) := by
  refine ⟨by simpa [gramSupport, Nat.lt_ceil] using hr, ?_, ?_⟩
  · intro d hd
    exact ⟨(mem_filter.mp hd).2.1, (mem_filter.mp hd).2.2.1⟩
  · intro d hd e hed
    obtain ⟨hdr, hdpos, hsq, hprime⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_dvd hdpos hed).trans_lt (mem_range.mp hdr)),
      Nat.pos_of_dvd_of_pos hed hdpos, hsq.squarefree_of_dvd hed,
      fun p hp => hprime p (Nat.primeFactors_mono hed hdpos.ne' hp)⟩

def squarePhase (r : BandRow) (n q : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ d ∈ lcmSupport S, lcmCoeff S (selbergCoeff S) d *
    latticeError ((n:ℝ)^2) (2*n) ((q*d:ℕ):ℝ) 0 r.delta

theorem squarePart_price (sq : SelbergAPI)
    (r : BandRow) (n q : ℕ) (hn : 0 < n) (hq : 0 < q)
    (hδ : 0 ≤ (r.delta : ℝ) ∧ (r.delta : ℝ) ≤ 1/2)
    (R C K : ℝ) (hR : 1 < R) :
    let S := gramSupport R C
    quotientMass r n q (squarePart R C K) =
      K * (((1-(r.delta:ℝ))*(2*n)/q) / gram S + squarePhase r n q S) := by
  let S := gramSupport R C
  let w := selbergCoeff S
  let mass := (1-(r.delta:ℝ))*(2*n)/(q:ℝ)
  have hgram : (∑ d ∈ lcmSupport S, lcmCoeff S w d * (d:ℝ)⁻¹) = 1 / gram S := by
    rw [← sq.lcm S w (fun d => (d:ℝ)⁻¹)]
    simpa only [gramForm, div_eq_mul_inv] using (sq.optimal S (squareSupport_closed hR)).2.2.1
  rw [squarePart_lattice sq.residue sq.lcm r n q hn hq hδ R C K]
  dsimp only
  congr 1
  simp only [mul_add, sum_add_distrib, squarePhase, Nat.cast_mul]
  congr 1
  change (∑ d ∈ lcmSupport S, lcmCoeff S w d * (_ / ((q:ℝ)*d))) = mass / gram S
  calc
    _ = ∑ d ∈ lcmSupport S, mass * (lcmCoeff S w d * (d:ℝ)⁻¹) := by
      apply sum_congr rfl
      intro d _
      dsimp only [mass]
      rw [div_mul_eq_div_div]
      ring
    _ = _ := by rw [← mul_sum, hgram, one_div, ← div_eq_mul_inv]

/-- Scalar row workers may use either a grouped phase estimate or the
individual lattice-error bound. Both enter with the unmodified coefficient. -/
theorem squarePart_le_budget (sq : SelbergAPI)
    (r : BandRow) (n q : ℕ) (hn : 0 < n) (hq : 0 < q)
    (hδ : 0 ≤ (r.delta : ℝ) ∧ (r.delta : ℝ) ≤ 1/2)
    (R C K E A : ℝ) (hR : 1 < R) (hK : 0 ≤ K)
    (hphase : squarePhase r n q (gramSupport R C) ≤ E)
    (hprice : K * (((1-(r.delta:ℝ))*(2*n)/q) / gram (gramSupport R C) + E) ≤ A) :
    quotientMass r n q (squarePart R C K) ≤ A := by
  rw [squarePart_price sq r n q hn hq hδ R C K hR]
  exact (mul_le_mul_of_nonneg_left (add_le_add_right hphase _) hK).trans hprice

end
end LegendreP2.Proofs.G25
