import WideDCNorm
namespace K1Next.Wide
open LegendreP2.Skeleton LegendreP2.Proofs G28 Finset Real
noncomputable section
set_option maxHeartbeats 2000000

theorem restrictedNorm (layout : SquareLayout) {R C : ℝ} (c1 : 1<C) (cr : C ≤ R) (large : 18 ≤ log R) :
    normBy layout (gramSupport R C) ≤ (2.26*R/log C)^2 := by
  let S := gramSupport R C
  have r1 := c1.trans_le cr
  have pos := zero_lt_one.trans r1
  have lg := log_pos c1
  have closed : divClosed S := Q7.support_divClosed r1
  have cap (m : ℕ) (mem : m∈S) : (m:ℝ) ≤ R :=
    (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp mem).1)).le
  have clean := normClean large pos
  have subset : gramSupport C C ⊆ S := by
    intro m hm; obtain ⟨bound,rest⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr ((Nat.lt_ceil.mp (mem_range.mp bound)).trans_le cr)),rest⟩
  have G : log C ≤ gram S := (G13.full_gram C c1.le).1.trans
    (sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => by positivity))
  cases layout with
  | lcm =>
    change (∑ l∈lcmSupport S, |lcmCoeff S (selbergCoeff S) l|) ≤ _
    rw [div_pow,le_div_iff₀ (sq_pos_of_pos lg),mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ lg.le G 2) (sum_nonneg fun _ _ => abs_nonneg _)).trans
      ((K1Next.Parity.parityMoment S R closed pos.le cap).trans (pow_le_pow_left₀ (by positivity) clean 2))
  | ge =>
    change (∑ d∈S, |selbergCoeff S d|)^2 ≤ _
    apply pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) _ 2
    apply (le_div_iff₀ lg).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right G (sum_nonneg fun _ _ => abs_nonneg _)).trans
      ((coeffNorm S R pos.le closed cap).trans clean)

def restrictedDC (layout : SquareLayout) (r : BandRow) (n : ℕ) (b : OuterBlock) (rad cut : ℚ) (K : ℕ) : ℝ :=
  let Q := blockPrimes r n b
  let S := gramSupport (r.cut n rad) (r.cut n cut)
  let w := squareWeight r n 1
  match layout with
  | .lcm => (lcmSignal Q S w).dc K
  | .ge => (tripleSignal Q S w).dc K

theorem restrictedFactor (layout : SquareLayout) (r : BandRow) (n : ℕ) (b : OuterBlock) (rad cut : ℚ) (K : ℕ) :
    restrictedDC layout r n b rad cut K = (∑ q∈blockPrimes r n b, |squareWeight r n 1 q|)*
      normBy layout (gramSupport (r.cut n rad) (r.cut n cut))/(K+1:ℝ) := by
  cases layout
  · exact lcmSignal_dc _ _ _ _
  · exact tripleSignal_dc _ _ _ _
#print axioms restrictedNorm
end
end K1Next.Wide
