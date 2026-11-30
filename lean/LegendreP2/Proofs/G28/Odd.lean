import LegendreP2.Skeleton.Bands

/-! S5 MAIN_S5 odd quotient lattice and S7/S8 Fourier-Rosser blocks.
The signed discrepancy in the frozen kernel is the discrepancy for odd
multiples of q times the product of a retained subset of odd primes. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton Finset

/-- At the odd residue the literal negative offset in F2a differs by one period
from the positive half in the odd-tree model, also for the smoothed window. -/
theorem latticeError_half_period (x h d δ : ℝ) :
    latticeError x h d (-(1/2)) δ = latticeError x h d (1/2) δ := by
  have hf (v : ℝ) : Int.fract (v + -(1/2)) = Int.fract (v + 1/2) := by
    rw [show v + -(1/2) = (v + 1/2) - 1 by ring, Int.fract_sub_one]
  simp only [latticeError, hf]

theorem odd_multiple_residue (m a : ℕ) (ha : 0 < a) :
    m % (2*a) = a ↔ ∃ k : ℕ, m = a*(2*k+1) := by
  constructor
  · intro hm
    refine ⟨m/(2*a), ?_⟩
    calc m = m % (2*a) + (2*a)*(m/(2*a)) := (Nat.mod_add_div m (2*a)).symm
         _ = _ := by rw [hm]; ring
  · rintro ⟨k,rfl⟩
    rw [show a*(2*k+1) = a+(2*a)*k by ring, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)

/-- The exact signed mass for qd times an odd integer. -/
theorem odd_multiple_mass (sq : SelbergAPI) (n q d : ℕ) (δ : ℝ)
    (hn : 0 < n) (hq : 0 < q) (hd : 0 < d) (hδ : 0 ≤ δ ∧ δ ≤ 1/2) :
    weightedTotal n δ (fun m => if m % (2*(q*d)) = q*d then 1 else 0) =
      (1-δ)*(2*n)/(2*(q:ℝ)*d) + latticeError ((n:ℝ)^2) (2*n) (2*(q:ℝ)*d) (1/2) δ := by
  have hqd := Nat.mul_pos hq hd
  have h := sq.residue n (2*(q*d)) (q*d) δ hn (by omega) (by omega) hδ
  push_cast at h
  rw [show -((q:ℝ)*d)/(2*((q:ℝ)*d)) = -(1/2) by
    field_simp [show (q:ℝ) ≠ 0 by positivity, show (d:ℝ) ≠ 0 by positivity],
    latticeError_half_period] at h
  simpa only [mul_assoc] using h

/-- The exact discrepancy, for one fixed set of tags, is written directly
with the weighted integer residue classes. -/
noncomputable def oddTreeWindowError (r : BandRow) (n q : ℕ) (z Y : ℝ) (t : ℕ → ℝ) : ℝ :=
  ∑ S ∈ (oddPrimes z).powerset, subsetCoeff .upper t Y S *
    (weightedTotal n r.delta (fun m =>
        if m % (2*(q*(∏ p ∈ S,p))) = q*(∏ p ∈ S,p) then 1 else 0) -
      (1-(r.delta:ℝ))*(2*n)/(2*(q:ℝ)*(∏ p ∈ S,(p:ℝ))))

/-- The same fixed polynomial, average over tags and exterior weight occur on
both sides. No sign of a Rosser coefficient is discarded. -/
theorem oddTree_remainder_eq (sq : SelbergAPI) (r : BandRow) (n q : ℕ)
    (lev cut : ℚ) (B : ℕ) (hn : 0 < n) (hq : 0 < q)
    (hδ : 0 ≤ (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2) :
    (OuterKernel.oddTree lev cut B).remainderAt r n q =
      ((r.kernel n).W - (r.kernel n).w q) *
        tagMean (Real.log B * oddEuler B) B (r.cut n cut)
          (oddTreeWindowError r n q (r.cut n cut) (r.cut n lev)) := by
  dsimp only [OuterKernel.remainderAt, oddTreeWindowError]
  apply congrArg (((r.kernel n).W - (r.kernel n).w q) * ·)
  apply congrArg (tagMean _ _ _)
  funext t
  apply sum_congr rfl
  intro S hS
  have hd : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp =>
    (Finset.mem_filter.mp (Finset.mem_powerset.mp hS hp)).2.1.pos
  rw [odd_multiple_mass sq n q (∏ p ∈ S,p) r.delta hn hq hd hδ]
  push_cast
  ring

#print axioms latticeError_half_period
#print axioms odd_multiple_residue
#print axioms odd_multiple_mass
#print axioms oddTree_remainder_eq

end LegendreP2.Proofs.G28
