import Block16Paid
import LegendreP2.Proofs.H28.LcmAxes
import LegendreP2.Proofs.G21.Band
import LegendreP2.Proofs.G01.N1
import LegendreP2.Proofs.G28.PrimeBlockCount

/-! The actual reciprocal prime sum on a half-open outer block.
The rational relaxation pays for the sparse first axis of g,e. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton LegendreInputs Finset
noncomputable section

theorem gePrimeReciprocal (pe : PrimeEstimates) (E x a b : ℝ)
    (e0 : 0<E) (lo : E≤x) (ap : 0<a) (ord : a≤b) (tier : 23≤E*a) :
    (∑ q ∈ (LegendreInputs.primesLT (Real.exp (x*b))).filter (fun q : ℕ => Real.exp (x*a) ≤ (q:ℝ)), (q:ℝ)⁻¹) ≤
      b/a-1+(42/100)/(E*a)^3 := by
  have xp := e0.trans_le lo
  have bp := ap.trans_le ord
  have xlo := mul_le_mul_of_nonneg_right lo ap.le
  have xhi := mul_le_mul_of_nonneg_left ord xp.le
  have pm {z : ℝ} {q : ℕ} : q ∈ LegendreInputs.primesLT z ↔ (q:ℝ)<z ∧ q.Prime := by
    simp only [LegendreInputs.primesLT,Nat.mem_primesBelow,Nat.lt_ceil]
  let h := Real.exp (x*b)
  let l := Real.exp (x*a)
  have lhh : l ≤ h := Real.exp_le_exp.mpr xhi
  have subset : LegendreInputs.primesLT l ⊆ LegendreInputs.primesLT h := fun q hq => pm.mpr ⟨(pm.mp hq).1.trans_le lhh,(pm.mp hq).2⟩
  have setEq : (LegendreInputs.primesLT h).filter (fun q : ℕ => l ≤ (q:ℝ)) = LegendreInputs.primesLT h \ LegendreInputs.primesLT l := by
    ext q
    simp only [mem_filter,mem_sdiff,pm]
    constructor
    · rintro ⟨h,le⟩; exact ⟨h,fun hq => le.not_gt hq.1⟩
    · rintro ⟨h,no⟩; exact ⟨h,le_of_not_gt (fun lt => no ⟨lt,h.2⟩)⟩
  change (∑ q ∈ (LegendreInputs.primesLT h).filter (fun q : ℕ => l ≤ (q:ℝ)), (q:ℝ)⁻¹) ≤ _
  rw [setEq,sum_sdiff_eq_sub subset]
  change LegendreInputs.Hleft h-LegendreInputs.Hleft l ≤ _
  have one := pe.h23 l (Real.exp_le_exp.mpr (tier.trans xlo))
  have two := pe.h23 h (Real.exp_le_exp.mpr (tier.trans (xlo.trans xhi)))
  dsimp only [h,l,LegendreInputs.center] at one two ⊢
  simp only [Real.log_exp] at one two
  have err (z : ℝ) (ez : E*a ≤ z) : (21/100:ℝ)/z^3 ≤ (21/100)/(E*a)^3 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by positivity) ez 3)
  have ratio : Real.log (x*b)-Real.log (x*a)=Real.log (b/a) := by
    rw [Real.log_mul xp.ne' bp.ne',Real.log_mul xp.ne' ap.ne',Real.log_div bp.ne' ap.ne']; ring
  calc
    _ ≤ Real.log (x*b)-Real.log (x*a)+((21/100)/(x*a)^3+(21/100)/(x*b)^3) := by
      linarith only [(abs_le.mp one).1,(abs_le.mp two).2]
    _ ≤ b/a-1+((21/100)/(E*a)^3+(21/100)/(E*a)^3) := add_le_add
      (ratio.le.trans (Real.log_le_sub_one_of_pos (div_pos bp ap))) (add_le_add (err _ xlo) (err _ (xlo.trans xhi)))
    _ = _ := by ring

#print axioms gePrimeReciprocal
end
end LegendreP2.Proofs.H28

namespace ClosedCusp.Block16
open LegendreP2.Skeleton LegendreP2.Proofs H28 G28 Finset Real
noncomputable section

theorem row_degree : row.DegreeOK := by
  have test : row.DegreeTest 64 := by decide +kernel
  obtain ⟨he, hl, ht⟩ := test
  have hE := G01.expLowerSum_sound (row.lo/2) 64 (by positivity)
  have hT : (2 : ℝ) < (row.eps : ℝ) * row.lo * (expLowerSum (row.lo/2) 64 : ℝ) := by exact_mod_cast ht
  push_cast at hE
  have hP : (0 : ℝ) ≤ (row.eps : ℝ) * row.lo := by positivity
  unfold BandRow.DegreeOK
  rw [neg_div,Real.exp_neg,←div_eq_mul_inv]
  exact (div_lt_iff₀ (Real.exp_pos _)).mpr (hT.trans_le (mul_le_mul_of_nonneg_left hE hP))

theorem score_drop (n q : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n)) (hq : q ∈ primes n) :
    ((row.tau:ℝ)/(1-(row.delta:ℝ)))*|squareWeight row n 1 q| ≤ 411/1000 := by
  have valid := (G21.band_geometry row n hn onRow (by decide +kernel) row_degree).1
  have drop := lcmSquareAmplitude row n job.block valid (by decide +kernel) q hq
  have positive : 0≤(row.tau:ℝ)/(1-(row.delta:ℝ)) := by change 0≤((13/25:ℚ):ℝ)/(1-((8/25:ℚ):ℝ)); norm_num
  have bound := (Rat.cast_le (K:=ℝ)).mpr (by decide +kernel : row.tau/(1-row.delta)*oddAmplitude row job.block.lo ≤ 411/1000)
  push_cast at bound
  exact (mul_le_mul_of_nonneg_left drop positive).trans bound

theorem reciprocal_cap (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (onRow : row.Contains (logX n)) :
    (∑ q ∈ primes n, (q:ℝ)⁻¹) ≤ (229/1000:ℝ)^2 := by
  let E : ℚ := row.tau * 226
  let x := (row.tau:ℝ)*logX n
  have τ : 0 < (row.tau:ℝ) := by change 0 < ((13/25:ℚ):ℝ); norm_num
  have U : (226:ℝ) ≤ logX n := by exact_mod_cast onRow.1
  have ex : (E:ℝ) ≤ x := by dsimp [E,x]; push_cast; gcongr
  have tier : (23:ℝ) ≤ (E:ℝ)*job.block.lo := by
    have h := (Rat.cast_le (K:=ℝ)).mpr (by decide +kernel : 23 ≤ E*job.block.lo)
    push_cast at h; exact h
  have bill := gePrimeReciprocal pe (E:ℝ) x job.block.lo job.block.hi
    (by dsimp [E]; push_cast; positivity) ex (by exact_mod_cast (by decide +kernel : 0<job.block.lo))
    (by exact_mod_cast (by decide +kernel : job.block.lo ≤ job.block.hi)) tier
  have cap := (Rat.cast_le (K:=ℝ)).mpr (by decide +kernel : job.block.hi/job.block.lo-1+(42/100)/(E*job.block.lo)^3 ≤ (229/1000)^2)
  push_cast at cap
  apply le_trans _ cap
  simpa only [primes,blockPrimes,cutExp,x] using bill

theorem weighted_outer_mass (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n)) :
    ((row.tau:ℝ)/(1-(row.delta:ℝ)))^2 * (∑ q ∈ primes n, (squareWeight row n 1 q)^2/q) ≤
      ((411/1000:ℝ)*(229/1000))^2 := by
  let scale := (row.tau:ℝ)/(1-(row.delta:ℝ))
  have sn : 0 ≤ scale := by change 0≤((13/25:ℚ):ℝ)/(1-((8/25:ℚ):ℝ)); norm_num
  have bounds (q : ℕ) (hq : q∈primes n) : scale^2*((squareWeight row n 1 q)^2/q) ≤ (411/1000:ℝ)^2*(q:ℝ)⁻¹ := by
    have d := pow_le_pow_left₀ (mul_nonneg sn (abs_nonneg _)) (score_drop n q hn onRow hq) 2
    simp only [mul_pow,sq_abs] at d
    exact (by simpa only [div_eq_mul_inv,←mul_assoc] using mul_le_mul_of_nonneg_right d (inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) q)))
  change scale^2*_ ≤ _
  rw [mul_sum,mul_pow]
  apply (sum_le_sum bounds).trans
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (reciprocal_cap pe n onRow) (sq_nonneg _)

#print axioms weighted_outer_mass
end
end ClosedCusp.Block16
