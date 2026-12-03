import UnitSharePlan
import Neighbor29
import Neighbor31
import Neighbor32
open LegendreP2.Skeleton LegendreP2.Proofs G28 Finset Real
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace ClosedCusp.Block29
noncomputable section
private theorem tight_share (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n)) :
    (∑ q∈primes n, job.model.remainderAt row n q) ≤ row.unitMass n*((361/400:ℝ)*(job.block.oscillation:ℝ)) := by
  apply (le_abs_self _).trans
  let sc := (row.tau:ℝ)/(1-(row.delta:ℝ))
  have p0 : 0 ≤ primeMass n := by unfold primeMass;positivity
  have nn : 0<(n:ℝ) := by exact_mod_cast hn
  have tau : 0<(row.tau:ℝ) := by change 0<((13/25:ℚ):ℝ);norm_num
  have dl : 0<1-(row.delta:ℝ) := by change 0<1-((8/25:ℚ):ℝ);norm_num
  have lo : (226:ℝ) ≤ logX n := by exact_mod_cast onRow.1
  have hi : logX n ≤ 228 := by exact_mod_cast onRow.2 228 (by decide +kernel)
  have posL : 0<logX n := by linarith
  have score : sc*Real.sqrt (primeMass n) ≤ (267/1000:ℝ)*(99/1000) := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,Real.sq_sqrt p0]
    exact weighted_outer_mass pe n hn onRow
  have numer : (0:ℝ) ≤ rawPrice := by
    unfold rawPrice body Budget29.peak0 Budget29.peak1 Budget29.peak2 Budget29.peak3 Budget29.inverseCap Budget29.sharedCap
    norm_num
  have computed : (267/1000:ℝ)*(99/1000)*228*rawPrice ≤ ((361/400:ℝ)*(job.block.oscillation:ℝ)) := by
    have h := (Rat.cast_le (K:=ℝ)).mpr (by
      decide +kernel : Budget29.spent ≤ (361/400:ℚ)*Budget29.frozen)
    have same := registered.2.2.1
    rw [same]
    unfold Budget29.spent Budget29.constant Budget29.frozen at h
    push_cast at h ⊢
    simpa only [rawPrice,body,mul_assoc] using h
  have money : (sc*Real.sqrt (primeMass n))*logX n*rawPrice ≤ ((361/400:ℝ)*(job.block.oscillation:ℝ)) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul score hi posL.le (by norm_num)) numer).trans computed
  unfold BandRow.unitMass
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (mul_pos tau posL)).mpr
  calc
    _ ≤ ((2*(n:ℝ)*Real.sqrt (primeMass n))*rawPrice)*((row.tau:ℝ)*logX n) :=
      mul_le_mul_of_nonneg_right (priced_original n hn onRow) (mul_pos tau posL).le
    _ = ((1-(row.delta:ℝ))*(2*n))*((sc*Real.sqrt (primeMass n))*logX n*rawPrice) := by
      unfold sc;field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left money (by positivity)
theorem full_share (pe : LegendreInputs.PrimeEstimates) : OscillationJob row (UnitShare.full job) := by
  intro n hn hc
  change (∑ q∈primes n,(UnitShare.full job).model.remainderAt row n q) ≤ row.unitMass n*(job.block.oscillation:ℝ)
  apply le_of_mul_le_mul_left (a:=(361/400:ℝ)) _ (by norm_num)
  have scale (q : ℕ) : job.model.remainderAt row n q = (361/400:ℝ)*(UnitShare.full job).model.remainderAt row n q := by
    change (OuterKernel.square rad rad (361/400)).remainderAt row n q = (361/400:ℝ)*(OuterKernel.square rad rad 1).remainderAt row n q
    simp only [OuterKernel.remainderAt,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,mul_one]
    ring
  have paid := tight_share pe n hn hc
  simp_rw [scale] at paid
  rw [←Finset.mul_sum] at paid
  exact paid.trans_eq (by ring)
#print axioms full_share
end
end ClosedCusp.Block29
namespace ClosedCusp.Block31
noncomputable section
private theorem tight_share (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n)) :
    (∑ q∈primes n, job.model.remainderAt row n q) ≤ row.unitMass n*((361/400:ℝ)*(job.block.oscillation:ℝ)) := by
  apply (le_abs_self _).trans
  let sc := (row.tau:ℝ)/(1-(row.delta:ℝ))
  have p0 : 0 ≤ primeMass n := by unfold primeMass;positivity
  have nn : 0<(n:ℝ) := by exact_mod_cast hn
  have tau : 0<(row.tau:ℝ) := by change 0<((13/25:ℚ):ℝ);norm_num
  have dl : 0<1-(row.delta:ℝ) := by change 0<1-((8/25:ℚ):ℝ);norm_num
  have lo : (226:ℝ) ≤ logX n := by exact_mod_cast onRow.1
  have hi : logX n ≤ 228 := by exact_mod_cast onRow.2 228 (by decide +kernel)
  have posL : 0<logX n := by linarith
  have score : sc*Real.sqrt (primeMass n) ≤ (262/1000:ℝ)*(98/1000) := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,Real.sq_sqrt p0]
    exact weighted_outer_mass pe n hn onRow
  have numer : (0:ℝ) ≤ rawPrice := by
    unfold rawPrice body Budget31.peak0 Budget31.peak1 Budget31.peak2 Budget31.peak3 Budget31.inverseCap Budget31.sharedCap
    norm_num
  have computed : (262/1000:ℝ)*(98/1000)*228*rawPrice ≤ ((361/400:ℝ)*(job.block.oscillation:ℝ)) := by
    have h := (Rat.cast_le (K:=ℝ)).mpr (by
      decide +kernel : Budget31.spent ≤ (361/400:ℚ)*Budget31.frozen)
    have same := registered.2.2.1
    rw [same]
    unfold Budget31.spent Budget31.constant Budget31.frozen at h
    push_cast at h ⊢
    simpa only [rawPrice,body,mul_assoc] using h
  have money : (sc*Real.sqrt (primeMass n))*logX n*rawPrice ≤ ((361/400:ℝ)*(job.block.oscillation:ℝ)) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul score hi posL.le (by norm_num)) numer).trans computed
  unfold BandRow.unitMass
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (mul_pos tau posL)).mpr
  calc
    _ ≤ ((2*(n:ℝ)*Real.sqrt (primeMass n))*rawPrice)*((row.tau:ℝ)*logX n) :=
      mul_le_mul_of_nonneg_right (priced_original n hn onRow) (mul_pos tau posL).le
    _ = ((1-(row.delta:ℝ))*(2*n))*((sc*Real.sqrt (primeMass n))*logX n*rawPrice) := by
      unfold sc;field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left money (by positivity)
theorem full_share (pe : LegendreInputs.PrimeEstimates) : OscillationJob row (UnitShare.full job) := by
  intro n hn hc
  change (∑ q∈primes n,(UnitShare.full job).model.remainderAt row n q) ≤ row.unitMass n*(job.block.oscillation:ℝ)
  apply le_of_mul_le_mul_left (a:=(361/400:ℝ)) _ (by norm_num)
  have scale (q : ℕ) : job.model.remainderAt row n q = (361/400:ℝ)*(UnitShare.full job).model.remainderAt row n q := by
    change (OuterKernel.square rad rad (361/400)).remainderAt row n q = (361/400:ℝ)*(OuterKernel.square rad rad 1).remainderAt row n q
    simp only [OuterKernel.remainderAt,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,mul_one]
    ring
  have paid := tight_share pe n hn hc
  simp_rw [scale] at paid
  rw [←Finset.mul_sum] at paid
  exact paid.trans_eq (by ring)
#print axioms full_share
end
end ClosedCusp.Block31
namespace ClosedCusp.Block32
noncomputable section
private theorem tight_share (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n)) :
    (∑ q∈primes n, job.model.remainderAt row n q) ≤ row.unitMass n*((361/400:ℝ)*(job.block.oscillation:ℝ)) := by
  apply (le_abs_self _).trans
  let sc := (row.tau:ℝ)/(1-(row.delta:ℝ))
  have p0 : 0 ≤ primeMass n := by unfold primeMass;positivity
  have nn : 0<(n:ℝ) := by exact_mod_cast hn
  have tau : 0<(row.tau:ℝ) := by change 0<((13/25:ℚ):ℝ);norm_num
  have dl : 0<1-(row.delta:ℝ) := by change 0<1-((8/25:ℚ):ℝ);norm_num
  have lo : (226:ℝ) ≤ logX n := by exact_mod_cast onRow.1
  have hi : logX n ≤ 228 := by exact_mod_cast onRow.2 228 (by decide +kernel)
  have posL : 0<logX n := by linarith
  have score : sc*Real.sqrt (primeMass n) ≤ (258/1000:ℝ)*(97/1000) := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,Real.sq_sqrt p0]
    exact weighted_outer_mass pe n hn onRow
  have numer : (0:ℝ) ≤ rawPrice := by
    unfold rawPrice body Budget32.peak0 Budget32.peak1 Budget32.peak2 Budget32.peak3 Budget32.inverseCap Budget32.sharedCap
    norm_num
  have computed : (258/1000:ℝ)*(97/1000)*228*rawPrice ≤ ((361/400:ℝ)*(job.block.oscillation:ℝ)) := by
    have h := (Rat.cast_le (K:=ℝ)).mpr (by
      decide +kernel : Budget32.spent ≤ (361/400:ℚ)*Budget32.frozen)
    have same := registered.2.2.1
    rw [same]
    unfold Budget32.spent Budget32.constant Budget32.frozen at h
    push_cast at h ⊢
    simpa only [rawPrice,body,mul_assoc] using h
  have money : (sc*Real.sqrt (primeMass n))*logX n*rawPrice ≤ ((361/400:ℝ)*(job.block.oscillation:ℝ)) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul score hi posL.le (by norm_num)) numer).trans computed
  unfold BandRow.unitMass
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (mul_pos tau posL)).mpr
  calc
    _ ≤ ((2*(n:ℝ)*Real.sqrt (primeMass n))*rawPrice)*((row.tau:ℝ)*logX n) :=
      mul_le_mul_of_nonneg_right (priced_original n hn onRow) (mul_pos tau posL).le
    _ = ((1-(row.delta:ℝ))*(2*n))*((sc*Real.sqrt (primeMass n))*logX n*rawPrice) := by
      unfold sc;field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left money (by positivity)
theorem full_share (pe : LegendreInputs.PrimeEstimates) : OscillationJob row (UnitShare.full job) := by
  intro n hn hc
  change (∑ q∈primes n,(UnitShare.full job).model.remainderAt row n q) ≤ row.unitMass n*(job.block.oscillation:ℝ)
  apply le_of_mul_le_mul_left (a:=(361/400:ℝ)) _ (by norm_num)
  have scale (q : ℕ) : job.model.remainderAt row n q = (361/400:ℝ)*(UnitShare.full job).model.remainderAt row n q := by
    change (OuterKernel.square rad rad (361/400)).remainderAt row n q = (361/400:ℝ)*(OuterKernel.square rad rad 1).remainderAt row n q
    simp only [OuterKernel.remainderAt,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,mul_one]
    ring
  have paid := tight_share pe n hn hc
  simp_rw [scale] at paid
  rw [←Finset.mul_sum] at paid
  exact paid.trans_eq (by ring)
#print axioms full_share
end
end ClosedCusp.Block32
