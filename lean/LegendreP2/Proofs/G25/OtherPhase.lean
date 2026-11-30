import LegendreP2.Proofs.G25.PhaseJobs

/-! S8 PHASE8 §2, S9 §5. Price the actual signed lcm sum by partitioning its
support with a wheel modulus. For each exterior factor the two oscillations
are finite extrema evaluated with the actual signed Selberg coefficients. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton Finset
noncomputable section

private def splitModulus (M d : ℕ) : ℕ × ℕ := (d / d.gcd M, d.gcd M)

private theorem split_product (M d : ℕ) :
    (splitModulus M d).1 * (splitModulus M d).2 = d :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left d M)

/-- The coefficient of the local divisor v within the exterior factor u. -/
def phaseFiberCoeff (D : Finset ℕ) (w : ℕ → ℝ) (M u v : ℕ) : ℝ :=
  if (u,v) ∈ D.image (splitModulus M) then w (u*v) else 0

private theorem sum_phase_fibers (D : Finset ℕ) (w F : ℕ → ℝ) (M : ℕ) (hM : 0 < M) :
    (∑ d ∈ D, w d * F d) =
      ∑ u ∈ D.image (fun d => (splitModulus M d).1),
        ∑ v ∈ M.divisors, phaseFiberCoeff D w M u v * F (u*v) := by
  classical
  let P := D.image (splitModulus M)
  let U := D.image (fun d => (splitModulus M d).1)
  have hsub : P ⊆ U ×ˢ M.divisors := by
    intro t ht
    obtain ⟨d,hd,rfl⟩ := mem_image.mp ht
    exact mem_product.mpr ⟨mem_image_of_mem _ hd,
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d M,hM.ne'⟩⟩
  let f := fun t : ℕ × ℕ => w (t.1*t.2) * F (t.1*t.2)
  calc
    _ = ∑ t ∈ P, f t := by
      dsimp only [P]
      rw [sum_image]
      · simp only [f,split_product]
      · intro a _ b _ h
        simpa only [split_product] using congrArg (fun t : ℕ × ℕ => t.1*t.2) h
    _ = ∑ t ∈ U ×ˢ M.divisors, if t ∈ P then f t else 0 := by
      rw [← sum_filter]
      congr 1
      ext t
      simp only [mem_filter]
      exact ⟨fun h => ⟨hsub h,h⟩, And.right⟩
    _ = _ := by
      rw [sum_product]
      simp only [phaseFiberCoeff, ite_mul, zero_mul, U, P, f]

/-- Exact range of the finitely many left/right or endpoint/critical samples. -/
def sampledRange (M : ℕ) (v : ℕ → Bool → ℝ) : ℝ :=
  let f := fun k : Fin (M+1) × Bool => v k.1 k.2
  univ.sup' univ_nonempty f - univ.inf' univ_nonempty f

private theorem sample_diff (M : ℕ) (v : ℕ → Bool → ℝ)
    (i j : ℕ) (hi : i ≤ M) (hj : j ≤ M) (b c : Bool) :
    |v i b - v j c| ≤ sampledRange M v := by
  let f := fun k : Fin (M+1) × Bool => v k.1 k.2
  let a : Fin (M+1) × Bool := (⟨i,by omega⟩,b)
  let z : Fin (M+1) × Bool := (⟨j,by omega⟩,c)
  change |f a - f z| ≤ univ.sup' univ_nonempty f - univ.inf' univ_nonempty f
  have top (p : Fin (M+1) × Bool) := Finset.le_sup' f (mem_univ p)
  have bot (p : Fin (M+1) × Bool) := Finset.inf'_le f (mem_univ p)
  exact abs_sub_le_iff.mpr ⟨sub_le_sub (top _) (bot _), sub_le_sub (top _) (bot _)⟩

/-- A finite price for a square remainder. The maximum and minimum for a
given exterior factor use the same signed divisor polynomial. -/
def groupedPhasePrice (M : ℕ) (r : BandRow) (n q : ℕ) (S : Finset ℕ) : ℝ :=
  let D := lcmSupport S
  ∑ u ∈ D.image (fun d => (splitModulus M d).1),
    let a := phaseFiberCoeff D (lcmCoeff S (selbergCoeff S)) M u
    let hard := sampledRange M (phaseEdge M a)
    let prim := sampledRange M (fun i b => phasePrimitive M a (phaseTest M a i b))
    if r.delta = 0 then hard else min hard (2*prim*(q*u:ℕ)/((r.delta:ℝ)*(2*n)))

theorem squarePhase_le_grouped (phase : type_of% phase_block) (M : ℕ) (hM : 0 < M)
    (r : BandRow) (n q : ℕ) (hn : 0 < n) (hq : 0 < q)
    (hd : 0 ≤ (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2) (R C : ℝ) :
    squarePhase r n q (gramSupport R C) ≤ groupedPhasePrice M r n q (gramSupport R C) := by
  let S := gramSupport R C
  let D := lcmSupport S
  let w := lcmCoeff S (selbergCoeff S)
  change (∑ d ∈ D, w d * latticeError ((n:ℝ)^2) (2*n) ((q*d:ℕ):ℝ) 0 r.delta) ≤ _
  rw [sum_phase_fibers D w _ M hM]
  apply sum_le_sum
  intro u hu
  obtain ⟨d,hdmem,rfl⟩ := mem_image.mp hu
  obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hdmem
  set d := Nat.lcm i j
  let u := (splitModulus M d).1
  have hpos : 0 < d := Nat.lcm_pos ((mem_filter.mp (mem_product.mp hij).1).2.1)
    ((mem_filter.mp (mem_product.mp hij).2).2.1)
  have hu : 0 < u := Nat.div_pos (Nat.gcd_le_left _ hpos) (Nat.gcd_pos_of_pos_left _ hpos)
  let a := phaseFiberCoeff D w M u
  let hard := sampledRange M (phaseEdge M a)
  let prim := sampledRange M (fun i b => phasePrimitive M a (phaseTest M a i b))
  have H := phase M a hard prim ((n:ℝ)^2) (2*n) ((q*u:ℕ):ℝ) r.delta
    hM (Nat.cast_pos.mpr (Nat.mul_pos hq hu)) (by positivity) hd
    (fun i hi j hj b c => sample_diff M (phaseEdge M a) i j hi hj b c)
    (fun i hi j hj b c => sample_diff M
      (fun k side => phasePrimitive M a (phaseTest M a k side)) i j hi hj b c)
  change (∑ v ∈ M.divisors, a v * latticeError ((n:ℝ)^2) (2*n)
    ((q*(u*v):ℕ):ℝ) 0 r.delta) ≤ _
  simpa only [Nat.cast_mul, mul_assoc, Rat.cast_eq_zero] using (le_abs_self _).trans H

/-- Choosing the finite phase price discharges the analytic error job on
every cell, uniformly in both radii. The row budget can inspect this price. -/
theorem phaseErrorJob_grouped (phase : type_of% phase_block) (M : ℕ) (hM : 0 < M)
    (r : BandRow) (hd : 0 ≤ (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2)
    (e : AbelStep) (a c : ℚ) (t : PhasePrices) :
    PhaseErrorJob r e a c { t with
      phase := fun n q => groupedPhasePrice M r n q (gramSupport (r.cut n a) (r.cut n c)) } := by
  intro n hn _ q hq
  have hp := Nat.prime_of_mem_primesBelow (show q ∈ Nat.primesBelow _ from hq.1)
  exact squarePhase_le_grouped phase M hM r n q hn hp.pos hd _ _

end
end LegendreP2.Proofs.G25
