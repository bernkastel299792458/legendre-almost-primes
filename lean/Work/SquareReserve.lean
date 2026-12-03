import S8UnitShare226
open LegendreP2.Skeleton LegendreP2.Proofs G28 Finset Real
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace ClosedCusp.Reserve
def fee16 : ℚ := 1396122857/1000000000000
def fee17 : ℚ := 261416189/200000000000
def fee18 : ℚ := 1008679037/1000000000000
def fee19 : ℚ := 125942029/200000000000
def fee20 : ℚ := 273832347/500000000000
def fee21 : ℚ := 2822811/4000000000
def fee22 : ℚ := 33538011/50000000000
def fee23 : ℚ := 860213967/1000000000000
def fee24 : ℚ := 75513373/1000000000000
def fee25 : ℚ := 84135941/1000000000000
def fee26 : ℚ := 103051539/1000000000000
def fee27 : ℚ := 116421651/1000000000000
def fee28 : ℚ := 66654817/500000000000
def fee29 : ℚ := 33084837/200000000000
def fee30 : ℚ := 13576181/1000000000000
def fee31 : ℚ := 101178829/500000000000
def fee32 : ℚ := 230387111/1000000000000
def lookup (u : ℚ) : ℚ :=
  if u = job226_16.block.lo then fee16 else
  if u = job226_17.block.lo then fee17 else
  if u = job226_18.block.lo then fee18 else
  if u = job226_19.block.lo then fee19 else
  if u = job226_20.block.lo then fee20 else
  if u = job226_21.block.lo then fee21 else
  if u = job226_22.block.lo then fee22 else
  if u = job226_23.block.lo then fee23 else
  if u = job226_24.block.lo then fee24 else
  if u = job226_25.block.lo then fee25 else
  if u = job226_26.block.lo then fee26 else
  if u = job226_27.block.lo then fee27 else
  if u = job226_28.block.lo then fee28 else
  if u = job226_29.block.lo then fee29 else
  if u = job226_30.block.lo then fee30 else
  if u = job226_31.block.lo then fee31 else
  if u = job226_32.block.lo then fee32 else
  0
def heightJob (j : BlockJob) : BlockJob := match j.model with
  | .square .. => {UnitShare.full j with block := {j.block with oscillation := lookup j.block.lo}}
  | _ => j
def plan : OuterPlan := {plan226 with jobs := plan226.jobs.map heightJob}
end ClosedCusp.Reserve
namespace ClosedCusp.Block16
noncomputable section
private theorem reserved_original (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n)) :
    (∑ q∈primes n,job.model.remainderAt row n q) ≤ row.unitMass n*((1:ℝ)*(Reserve.fee16:ℝ)) := by
  apply (le_abs_self _).trans
  let sc := (row.tau:ℝ)/(1-(row.delta:ℝ))
  have p0 : 0 ≤ primeMass n := by unfold primeMass;positivity
  have nn : 0<(n:ℝ) := by exact_mod_cast hn
  have tau : 0<(row.tau:ℝ) := by change 0<((13/25:ℚ):ℝ);norm_num
  have dl : 0<1-(row.delta:ℝ) := by change 0<1-((8/25:ℚ):ℝ);norm_num
  have lo : (226:ℝ) ≤ logX n := by exact_mod_cast onRow.1
  have hi : logX n ≤ 228 := by exact_mod_cast onRow.2 228 (by decide +kernel)
  have posL : 0<logX n := by linarith
  have score : sc*Real.sqrt (primeMass n) ≤ (411/1000:ℝ)*(229/1000) := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,Real.sq_sqrt p0]
    exact weighted_outer_mass pe n hn onRow
  have numer : (0:ℝ) ≤ rawPrice := by
    unfold rawPrice body Budget16.peak0 Budget16.peak1 Budget16.peak2 Budget16.peak3 Budget16.inverseCap Budget16.sharedCap
    norm_num
  have computed : (411/1000:ℝ)*(229/1000)*228*rawPrice ≤ ((1:ℝ)*(Reserve.fee16:ℝ)) := by
    have q := (Rat.cast_le (K:=ℝ)).mpr (by decide +kernel : Budget16.spent ≤ 1*Reserve.fee16)
    unfold Budget16.spent Budget16.constant at q
    push_cast at q
    simpa only [rawPrice,body,mul_assoc,one_mul] using q
  have money : (sc*Real.sqrt (primeMass n))*logX n*rawPrice ≤ ((1:ℝ)*(Reserve.fee16:ℝ)) :=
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
theorem reserved (pe : LegendreInputs.PrimeEstimates) : OscillationJob row (Reserve.heightJob job) := by
  intro n hn hc
  change (∑ q∈primes n,(UnitShare.full job).model.remainderAt row n q) ≤ row.unitMass n*(Reserve.lookup job.block.lo:ℝ)
  rw [show Reserve.lookup job.block.lo = Reserve.fee16 by decide +kernel]
  have eq : (UnitShare.full job).model = job.model := by change OuterKernel.square rad rad 1 = OuterKernel.square rad rad 1; rfl
  rw [eq]
  simpa only [one_mul] using reserved_original pe n hn hc
#print axioms reserved
end
end ClosedCusp.Block16
namespace ClosedCusp.Block17
noncomputable section
private theorem reserved_original (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n)) :
    (∑ q∈primes n,job.model.remainderAt row n q) ≤ row.unitMass n*((1:ℝ)*(Reserve.fee17:ℝ)) := by
  apply (le_abs_self _).trans
  let sc := (row.tau:ℝ)/(1-(row.delta:ℝ))
  have p0 : 0 ≤ primeMass n := by unfold primeMass;positivity
  have nn : 0<(n:ℝ) := by exact_mod_cast hn
  have tau : 0<(row.tau:ℝ) := by change 0<((13/25:ℚ):ℝ);norm_num
  have dl : 0<1-(row.delta:ℝ) := by change 0<1-((8/25:ℚ):ℝ);norm_num
  have lo : (226:ℝ) ≤ logX n := by exact_mod_cast onRow.1
  have hi : logX n ≤ 228 := by exact_mod_cast onRow.2 228 (by decide +kernel)
  have posL : 0<logX n := by linarith
  have score : sc*Real.sqrt (primeMass n) ≤ (394/1000:ℝ)*(224/1000) := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,Real.sq_sqrt p0]
    exact weighted_outer_mass pe n hn onRow
  have numer : (0:ℝ) ≤ rawPrice := by
    unfold rawPrice body Budget17.peak0 Budget17.peak1 Budget17.peak2 Budget17.peak3 Budget17.inverseCap Budget17.sharedCap
    norm_num
  have computed : (394/1000:ℝ)*(224/1000)*228*rawPrice ≤ ((1:ℝ)*(Reserve.fee17:ℝ)) := by
    have q := (Rat.cast_le (K:=ℝ)).mpr (by decide +kernel : Budget17.spent ≤ 1*Reserve.fee17)
    unfold Budget17.spent Budget17.constant at q
    push_cast at q
    simpa only [rawPrice,body,mul_assoc,one_mul] using q
  have money : (sc*Real.sqrt (primeMass n))*logX n*rawPrice ≤ ((1:ℝ)*(Reserve.fee17:ℝ)) :=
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
theorem reserved (pe : LegendreInputs.PrimeEstimates) : OscillationJob row (Reserve.heightJob job) := by
  intro n hn hc
  change (∑ q∈primes n,(UnitShare.full job).model.remainderAt row n q) ≤ row.unitMass n*(Reserve.lookup job.block.lo:ℝ)
  rw [show Reserve.lookup job.block.lo = Reserve.fee17 by decide +kernel]
  have eq : (UnitShare.full job).model = job.model := by change OuterKernel.square rad rad 1 = OuterKernel.square rad rad 1; rfl
  rw [eq]
  simpa only [one_mul] using reserved_original pe n hn hc
#print axioms reserved
end
end ClosedCusp.Block17
namespace ClosedCusp.Block18
noncomputable section
private theorem reserved_original (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n)) :
    (∑ q∈primes n,job.model.remainderAt row n q) ≤ row.unitMass n*((1:ℝ)*(Reserve.fee18:ℝ)) := by
  apply (le_abs_self _).trans
  let sc := (row.tau:ℝ)/(1-(row.delta:ℝ))
  have p0 : 0 ≤ primeMass n := by unfold primeMass;positivity
  have nn : 0<(n:ℝ) := by exact_mod_cast hn
  have tau : 0<(row.tau:ℝ) := by change 0<((13/25:ℚ):ℝ);norm_num
  have dl : 0<1-(row.delta:ℝ) := by change 0<1-((8/25:ℚ):ℝ);norm_num
  have lo : (226:ℝ) ≤ logX n := by exact_mod_cast onRow.1
  have hi : logX n ≤ 228 := by exact_mod_cast onRow.2 228 (by decide +kernel)
  have posL : 0<logX n := by linarith
  have score : sc*Real.sqrt (primeMass n) ≤ (378/1000:ℝ)*(218/1000) := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,Real.sq_sqrt p0]
    exact weighted_outer_mass pe n hn onRow
  have numer : (0:ℝ) ≤ rawPrice := by
    unfold rawPrice body Budget18.peak0 Budget18.peak1 Budget18.peak2 Budget18.peak3 Budget18.inverseCap Budget18.sharedCap
    norm_num
  have computed : (378/1000:ℝ)*(218/1000)*228*rawPrice ≤ ((1:ℝ)*(Reserve.fee18:ℝ)) := by
    have q := (Rat.cast_le (K:=ℝ)).mpr (by decide +kernel : Budget18.spent ≤ 1*Reserve.fee18)
    unfold Budget18.spent Budget18.constant at q
    push_cast at q
    simpa only [rawPrice,body,mul_assoc,one_mul] using q
  have money : (sc*Real.sqrt (primeMass n))*logX n*rawPrice ≤ ((1:ℝ)*(Reserve.fee18:ℝ)) :=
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
theorem reserved (pe : LegendreInputs.PrimeEstimates) : OscillationJob row (Reserve.heightJob job) := by
  intro n hn hc
  change (∑ q∈primes n,(UnitShare.full job).model.remainderAt row n q) ≤ row.unitMass n*(Reserve.lookup job.block.lo:ℝ)
  rw [show Reserve.lookup job.block.lo = Reserve.fee18 by decide +kernel]
  have eq : (UnitShare.full job).model = job.model := by change OuterKernel.square rad rad 1 = OuterKernel.square rad rad 1; rfl
  rw [eq]
  simpa only [one_mul] using reserved_original pe n hn hc
#print axioms reserved
end
end ClosedCusp.Block18
namespace ClosedCusp.Block19
noncomputable section
private theorem reserved_original (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n)) :
    (∑ q∈primes n,job.model.remainderAt row n q) ≤ row.unitMass n*((1:ℝ)*(Reserve.fee19:ℝ)) := by
  apply (le_abs_self _).trans
  let sc := (row.tau:ℝ)/(1-(row.delta:ℝ))
  have p0 : 0 ≤ primeMass n := by unfold primeMass;positivity
  have nn : 0<(n:ℝ) := by exact_mod_cast hn
  have tau : 0<(row.tau:ℝ) := by change 0<((13/25:ℚ):ℝ);norm_num
  have dl : 0<1-(row.delta:ℝ) := by change 0<1-((8/25:ℚ):ℝ);norm_num
  have lo : (226:ℝ) ≤ logX n := by exact_mod_cast onRow.1
  have hi : logX n ≤ 228 := by exact_mod_cast onRow.2 228 (by decide +kernel)
  have posL : 0<logX n := by linarith
  have score : sc*Real.sqrt (primeMass n) ≤ (361/1000:ℝ)*(151/1000) := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,Real.sq_sqrt p0]
    exact weighted_outer_mass pe n hn onRow
  have numer : (0:ℝ) ≤ rawPrice := by
    unfold rawPrice body Budget19.peak0 Budget19.peak1 Budget19.peak2 Budget19.peak3 Budget19.inverseCap Budget19.sharedCap
    norm_num
  have computed : (361/1000:ℝ)*(151/1000)*228*rawPrice ≤ ((1:ℝ)*(Reserve.fee19:ℝ)) := by
    have q := (Rat.cast_le (K:=ℝ)).mpr (by decide +kernel : Budget19.spent ≤ 1*Reserve.fee19)
    unfold Budget19.spent Budget19.constant at q
    push_cast at q
    simpa only [rawPrice,body,mul_assoc,one_mul] using q
  have money : (sc*Real.sqrt (primeMass n))*logX n*rawPrice ≤ ((1:ℝ)*(Reserve.fee19:ℝ)) :=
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
theorem reserved (pe : LegendreInputs.PrimeEstimates) : OscillationJob row (Reserve.heightJob job) := by
  intro n hn hc
  change (∑ q∈primes n,(UnitShare.full job).model.remainderAt row n q) ≤ row.unitMass n*(Reserve.lookup job.block.lo:ℝ)
  rw [show Reserve.lookup job.block.lo = Reserve.fee19 by decide +kernel]
  have eq : (UnitShare.full job).model = job.model := by change OuterKernel.square rad rad 1 = OuterKernel.square rad rad 1; rfl
  rw [eq]
  simpa only [one_mul] using reserved_original pe n hn hc
#print axioms reserved
end
end ClosedCusp.Block19
namespace ClosedCusp.Block20
noncomputable section
private theorem reserved_original (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n)) :
    (∑ q∈primes n,job.model.remainderAt row n q) ≤ row.unitMass n*((1:ℝ)*(Reserve.fee20:ℝ)) := by
  apply (le_abs_self _).trans
  let sc := (row.tau:ℝ)/(1-(row.delta:ℝ))
  have p0 : 0 ≤ primeMass n := by unfold primeMass;positivity
  have nn : 0<(n:ℝ) := by exact_mod_cast hn
  have tau : 0<(row.tau:ℝ) := by change 0<((13/25:ℚ):ℝ);norm_num
  have dl : 0<1-(row.delta:ℝ) := by change 0<1-((8/25:ℚ):ℝ);norm_num
  have lo : (226:ℝ) ≤ logX n := by exact_mod_cast onRow.1
  have hi : logX n ≤ 228 := by exact_mod_cast onRow.2 228 (by decide +kernel)
  have posL : 0<logX n := by linarith
  have score : sc*Real.sqrt (primeMass n) ≤ (353/1000:ℝ)*(149/1000) := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,Real.sq_sqrt p0]
    exact weighted_outer_mass pe n hn onRow
  have numer : (0:ℝ) ≤ rawPrice := by
    unfold rawPrice body Budget20.peak0 Budget20.peak1 Budget20.peak2 Budget20.peak3 Budget20.inverseCap Budget20.sharedCap
    norm_num
  have computed : (353/1000:ℝ)*(149/1000)*228*rawPrice ≤ ((1:ℝ)*(Reserve.fee20:ℝ)) := by
    have q := (Rat.cast_le (K:=ℝ)).mpr (by decide +kernel : Budget20.spent ≤ 1*Reserve.fee20)
    unfold Budget20.spent Budget20.constant at q
    push_cast at q
    simpa only [rawPrice,body,mul_assoc,one_mul] using q
  have money : (sc*Real.sqrt (primeMass n))*logX n*rawPrice ≤ ((1:ℝ)*(Reserve.fee20:ℝ)) :=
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
theorem reserved (pe : LegendreInputs.PrimeEstimates) : OscillationJob row (Reserve.heightJob job) := by
  intro n hn hc
  change (∑ q∈primes n,(UnitShare.full job).model.remainderAt row n q) ≤ row.unitMass n*(Reserve.lookup job.block.lo:ℝ)
  rw [show Reserve.lookup job.block.lo = Reserve.fee20 by decide +kernel]
  have eq : (UnitShare.full job).model = job.model := by change OuterKernel.square rad rad 1 = OuterKernel.square rad rad 1; rfl
  rw [eq]
  simpa only [one_mul] using reserved_original pe n hn hc
#print axioms reserved
end
end ClosedCusp.Block20
namespace ClosedCusp.Block21
noncomputable section
private theorem reserved_original (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n)) :
    (∑ q∈primes n,job.model.remainderAt row n q) ≤ row.unitMass n*((1:ℝ)*(Reserve.fee21:ℝ)) := by
  apply (le_abs_self _).trans
  let sc := (row.tau:ℝ)/(1-(row.delta:ℝ))
  have p0 : 0 ≤ primeMass n := by unfold primeMass;positivity
  have nn : 0<(n:ℝ) := by exact_mod_cast hn
  have tau : 0<(row.tau:ℝ) := by change 0<((13/25:ℚ):ℝ);norm_num
  have dl : 0<1-(row.delta:ℝ) := by change 0<1-((8/25:ℚ):ℝ);norm_num
  have lo : (226:ℝ) ≤ logX n := by exact_mod_cast onRow.1
  have hi : logX n ≤ 228 := by exact_mod_cast onRow.2 228 (by decide +kernel)
  have posL : 0<logX n := by linarith
  have score : sc*Real.sqrt (primeMass n) ≤ (344/1000:ℝ)*(173/1000) := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,Real.sq_sqrt p0]
    exact weighted_outer_mass pe n hn onRow
  have numer : (0:ℝ) ≤ rawPrice := by
    unfold rawPrice body Budget21.peak0 Budget21.peak1 Budget21.peak2 Budget21.peak3 Budget21.inverseCap Budget21.sharedCap
    norm_num
  have computed : (344/1000:ℝ)*(173/1000)*228*rawPrice ≤ ((1:ℝ)*(Reserve.fee21:ℝ)) := by
    have q := (Rat.cast_le (K:=ℝ)).mpr (by decide +kernel : Budget21.spent ≤ 1*Reserve.fee21)
    unfold Budget21.spent Budget21.constant at q
    push_cast at q
    simpa only [rawPrice,body,mul_assoc,one_mul] using q
  have money : (sc*Real.sqrt (primeMass n))*logX n*rawPrice ≤ ((1:ℝ)*(Reserve.fee21:ℝ)) :=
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
theorem reserved (pe : LegendreInputs.PrimeEstimates) : OscillationJob row (Reserve.heightJob job) := by
  intro n hn hc
  change (∑ q∈primes n,(UnitShare.full job).model.remainderAt row n q) ≤ row.unitMass n*(Reserve.lookup job.block.lo:ℝ)
  rw [show Reserve.lookup job.block.lo = Reserve.fee21 by decide +kernel]
  have eq : (UnitShare.full job).model = job.model := by change OuterKernel.square rad rad 1 = OuterKernel.square rad rad 1; rfl
  rw [eq]
  simpa only [one_mul] using reserved_original pe n hn hc
#print axioms reserved
end
end ClosedCusp.Block21
namespace ClosedCusp.Block22
noncomputable section
private theorem reserved_original (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n)) :
    (∑ q∈primes n,job.model.remainderAt row n q) ≤ row.unitMass n*((1:ℝ)*(Reserve.fee22:ℝ)) := by
  apply (le_abs_self _).trans
  let sc := (row.tau:ℝ)/(1-(row.delta:ℝ))
  have p0 : 0 ≤ primeMass n := by unfold primeMass;positivity
  have nn : 0<(n:ℝ) := by exact_mod_cast hn
  have tau : 0<(row.tau:ℝ) := by change 0<((13/25:ℚ):ℝ);norm_num
  have dl : 0<1-(row.delta:ℝ) := by change 0<1-((8/25:ℚ):ℝ);norm_num
  have lo : (226:ℝ) ≤ logX n := by exact_mod_cast onRow.1
  have hi : logX n ≤ 228 := by exact_mod_cast onRow.2 228 (by decide +kernel)
  have posL : 0<logX n := by linarith
  have score : sc*Real.sqrt (primeMass n) ≤ (333/1000:ℝ)*(146/1000) := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,Real.sq_sqrt p0]
    exact weighted_outer_mass pe n hn onRow
  have numer : (0:ℝ) ≤ rawPrice := by
    unfold rawPrice body Budget22.peak0 Budget22.peak1 Budget22.peak2 Budget22.peak3 Budget22.inverseCap Budget22.sharedCap
    norm_num
  have computed : (333/1000:ℝ)*(146/1000)*228*rawPrice ≤ ((1:ℝ)*(Reserve.fee22:ℝ)) := by
    have q := (Rat.cast_le (K:=ℝ)).mpr (by decide +kernel : Budget22.spent ≤ 1*Reserve.fee22)
    unfold Budget22.spent Budget22.constant at q
    push_cast at q
    simpa only [rawPrice,body,mul_assoc,one_mul] using q
  have money : (sc*Real.sqrt (primeMass n))*logX n*rawPrice ≤ ((1:ℝ)*(Reserve.fee22:ℝ)) :=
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
theorem reserved (pe : LegendreInputs.PrimeEstimates) : OscillationJob row (Reserve.heightJob job) := by
  intro n hn hc
  change (∑ q∈primes n,(UnitShare.full job).model.remainderAt row n q) ≤ row.unitMass n*(Reserve.lookup job.block.lo:ℝ)
  rw [show Reserve.lookup job.block.lo = Reserve.fee22 by decide +kernel]
  have eq : (UnitShare.full job).model = job.model := by change OuterKernel.square rad rad 1 = OuterKernel.square rad rad 1; rfl
  rw [eq]
  simpa only [one_mul] using reserved_original pe n hn hc
#print axioms reserved
end
end ClosedCusp.Block22
namespace ClosedCusp.Block23
noncomputable section
private theorem reserved_original (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n)) :
    (∑ q∈primes n,job.model.remainderAt row n q) ≤ row.unitMass n*((1:ℝ)*(Reserve.fee23:ℝ)) := by
  apply (le_abs_self _).trans
  let sc := (row.tau:ℝ)/(1-(row.delta:ℝ))
  have p0 : 0 ≤ primeMass n := by unfold primeMass;positivity
  have nn : 0<(n:ℝ) := by exact_mod_cast hn
  have tau : 0<(row.tau:ℝ) := by change 0<((13/25:ℚ):ℝ);norm_num
  have dl : 0<1-(row.delta:ℝ) := by change 0<1-((8/25:ℚ):ℝ);norm_num
  have lo : (226:ℝ) ≤ logX n := by exact_mod_cast onRow.1
  have hi : logX n ≤ 228 := by exact_mod_cast onRow.2 228 (by decide +kernel)
  have posL : 0<logX n := by linarith
  have score : sc*Real.sqrt (primeMass n) ≤ (325/1000:ℝ)*(144/1000) := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,Real.sq_sqrt p0]
    exact weighted_outer_mass pe n hn onRow
  have numer : (0:ℝ) ≤ rawPrice := by
    unfold rawPrice body Budget23.peak0 Budget23.peak1 Budget23.peak2 Budget23.peak3 Budget23.inverseCap Budget23.sharedCap
    norm_num
  have computed : (325/1000:ℝ)*(144/1000)*228*rawPrice ≤ ((1:ℝ)*(Reserve.fee23:ℝ)) := by
    have q := (Rat.cast_le (K:=ℝ)).mpr (by decide +kernel : Budget23.spent ≤ 1*Reserve.fee23)
    unfold Budget23.spent Budget23.constant at q
    push_cast at q
    simpa only [rawPrice,body,mul_assoc,one_mul] using q
  have money : (sc*Real.sqrt (primeMass n))*logX n*rawPrice ≤ ((1:ℝ)*(Reserve.fee23:ℝ)) :=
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
theorem reserved (pe : LegendreInputs.PrimeEstimates) : OscillationJob row (Reserve.heightJob job) := by
  intro n hn hc
  change (∑ q∈primes n,(UnitShare.full job).model.remainderAt row n q) ≤ row.unitMass n*(Reserve.lookup job.block.lo:ℝ)
  rw [show Reserve.lookup job.block.lo = Reserve.fee23 by decide +kernel]
  have eq : (UnitShare.full job).model = job.model := by change OuterKernel.square rad rad 1 = OuterKernel.square rad rad 1; rfl
  rw [eq]
  simpa only [one_mul] using reserved_original pe n hn hc
#print axioms reserved
end
end ClosedCusp.Block23
namespace ClosedCusp.Block24
noncomputable section
private theorem reserved_original (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n)) :
    (∑ q∈primes n,job.model.remainderAt row n q) ≤ row.unitMass n*((1:ℝ)*(Reserve.fee24:ℝ)) := by
  apply (le_abs_self _).trans
  let sc := (row.tau:ℝ)/(1-(row.delta:ℝ))
  have p0 : 0 ≤ primeMass n := by unfold primeMass;positivity
  have nn : 0<(n:ℝ) := by exact_mod_cast hn
  have tau : 0<(row.tau:ℝ) := by change 0<((13/25:ℚ):ℝ);norm_num
  have dl : 0<1-(row.delta:ℝ) := by change 0<1-((8/25:ℚ):ℝ);norm_num
  have lo : (226:ℝ) ≤ logX n := by exact_mod_cast onRow.1
  have hi : logX n ≤ 228 := by exact_mod_cast onRow.2 228 (by decide +kernel)
  have posL : 0<logX n := by linarith
  have score : sc*Real.sqrt (primeMass n) ≤ (317/1000:ℝ)*(101/1000) := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,Real.sq_sqrt p0]
    exact weighted_outer_mass pe n hn onRow
  have numer : (0:ℝ) ≤ rawPrice := by
    unfold rawPrice body Budget24.peak0 Budget24.peak1 Budget24.peak2 Budget24.peak3 Budget24.inverseCap Budget24.sharedCap
    norm_num
  have computed : (317/1000:ℝ)*(101/1000)*228*rawPrice ≤ ((1:ℝ)*(Reserve.fee24:ℝ)) := by
    have q := (Rat.cast_le (K:=ℝ)).mpr (by decide +kernel : Budget24.spent ≤ 1*Reserve.fee24)
    unfold Budget24.spent Budget24.constant at q
    push_cast at q
    simpa only [rawPrice,body,mul_assoc,one_mul] using q
  have money : (sc*Real.sqrt (primeMass n))*logX n*rawPrice ≤ ((1:ℝ)*(Reserve.fee24:ℝ)) :=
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
theorem reserved (pe : LegendreInputs.PrimeEstimates) : OscillationJob row (Reserve.heightJob job) := by
  intro n hn hc
  change (∑ q∈primes n,(UnitShare.full job).model.remainderAt row n q) ≤ row.unitMass n*(Reserve.lookup job.block.lo:ℝ)
  rw [show Reserve.lookup job.block.lo = Reserve.fee24 by decide +kernel]
  have eq : (UnitShare.full job).model = job.model := by change OuterKernel.square rad rad 1 = OuterKernel.square rad rad 1; rfl
  rw [eq]
  simpa only [one_mul] using reserved_original pe n hn hc
#print axioms reserved
end
end ClosedCusp.Block24
namespace ClosedCusp.Block25
noncomputable section
private theorem reserved_original (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n)) :
    (∑ q∈primes n,job.model.remainderAt row n q) ≤ row.unitMass n*((1:ℝ)*(Reserve.fee25:ℝ)) := by
  apply (le_abs_self _).trans
  let sc := (row.tau:ℝ)/(1-(row.delta:ℝ))
  have p0 : 0 ≤ primeMass n := by unfold primeMass;positivity
  have nn : 0<(n:ℝ) := by exact_mod_cast hn
  have tau : 0<(row.tau:ℝ) := by change 0<((13/25:ℚ):ℝ);norm_num
  have dl : 0<1-(row.delta:ℝ) := by change 0<1-((8/25:ℚ):ℝ);norm_num
  have lo : (226:ℝ) ≤ logX n := by exact_mod_cast onRow.1
  have hi : logX n ≤ 228 := by exact_mod_cast onRow.2 228 (by decide +kernel)
  have posL : 0<logX n := by linarith
  have score : sc*Real.sqrt (primeMass n) ≤ (312/1000:ℝ)*(100/1000) := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,Real.sq_sqrt p0]
    exact weighted_outer_mass pe n hn onRow
  have numer : (0:ℝ) ≤ rawPrice := by
    unfold rawPrice body Budget25.peak0 Budget25.peak1 Budget25.peak2 Budget25.peak3 Budget25.inverseCap Budget25.sharedCap
    norm_num
  have computed : (312/1000:ℝ)*(100/1000)*228*rawPrice ≤ ((1:ℝ)*(Reserve.fee25:ℝ)) := by
    have q := (Rat.cast_le (K:=ℝ)).mpr (by decide +kernel : Budget25.spent ≤ 1*Reserve.fee25)
    unfold Budget25.spent Budget25.constant at q
    push_cast at q
    simpa only [rawPrice,body,mul_assoc,one_mul] using q
  have money : (sc*Real.sqrt (primeMass n))*logX n*rawPrice ≤ ((1:ℝ)*(Reserve.fee25:ℝ)) :=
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
theorem reserved (pe : LegendreInputs.PrimeEstimates) : OscillationJob row (Reserve.heightJob job) := by
  intro n hn hc
  change (∑ q∈primes n,(UnitShare.full job).model.remainderAt row n q) ≤ row.unitMass n*(Reserve.lookup job.block.lo:ℝ)
  rw [show Reserve.lookup job.block.lo = Reserve.fee25 by decide +kernel]
  have eq : (UnitShare.full job).model = job.model := by change OuterKernel.square rad rad 1 = OuterKernel.square rad rad 1; rfl
  rw [eq]
  simpa only [one_mul] using reserved_original pe n hn hc
#print axioms reserved
end
end ClosedCusp.Block25
namespace ClosedCusp.Block26
noncomputable section
private theorem reserved_original (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n)) :
    (∑ q∈primes n,job.model.remainderAt row n q) ≤ row.unitMass n*((1:ℝ)*(Reserve.fee26:ℝ)) := by
  apply (le_abs_self _).trans
  let sc := (row.tau:ℝ)/(1-(row.delta:ℝ))
  have p0 : 0 ≤ primeMass n := by unfold primeMass;positivity
  have nn : 0<(n:ℝ) := by exact_mod_cast hn
  have tau : 0<(row.tau:ℝ) := by change 0<((13/25:ℚ):ℝ);norm_num
  have dl : 0<1-(row.delta:ℝ) := by change 0<1-((8/25:ℚ):ℝ);norm_num
  have lo : (226:ℝ) ≤ logX n := by exact_mod_cast onRow.1
  have hi : logX n ≤ 228 := by exact_mod_cast onRow.2 228 (by decide +kernel)
  have posL : 0<logX n := by linarith
  have score : sc*Real.sqrt (primeMass n) ≤ (308/1000:ℝ)*(100/1000) := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,Real.sq_sqrt p0]
    exact weighted_outer_mass pe n hn onRow
  have numer : (0:ℝ) ≤ rawPrice := by
    unfold rawPrice body Budget26.peak0 Budget26.peak1 Budget26.peak2 Budget26.peak3 Budget26.inverseCap Budget26.sharedCap
    norm_num
  have computed : (308/1000:ℝ)*(100/1000)*228*rawPrice ≤ ((1:ℝ)*(Reserve.fee26:ℝ)) := by
    have q := (Rat.cast_le (K:=ℝ)).mpr (by decide +kernel : Budget26.spent ≤ 1*Reserve.fee26)
    unfold Budget26.spent Budget26.constant at q
    push_cast at q
    simpa only [rawPrice,body,mul_assoc,one_mul] using q
  have money : (sc*Real.sqrt (primeMass n))*logX n*rawPrice ≤ ((1:ℝ)*(Reserve.fee26:ℝ)) :=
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
theorem reserved (pe : LegendreInputs.PrimeEstimates) : OscillationJob row (Reserve.heightJob job) := by
  intro n hn hc
  change (∑ q∈primes n,(UnitShare.full job).model.remainderAt row n q) ≤ row.unitMass n*(Reserve.lookup job.block.lo:ℝ)
  rw [show Reserve.lookup job.block.lo = Reserve.fee26 by decide +kernel]
  have eq : (UnitShare.full job).model = job.model := by change OuterKernel.square rad rad 1 = OuterKernel.square rad rad 1; rfl
  rw [eq]
  simpa only [one_mul] using reserved_original pe n hn hc
#print axioms reserved
end
end ClosedCusp.Block26
namespace ClosedCusp.Block27
noncomputable section
private theorem reserved_original (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n)) :
    (∑ q∈primes n,job.model.remainderAt row n q) ≤ row.unitMass n*((1:ℝ)*(Reserve.fee27:ℝ)) := by
  apply (le_abs_self _).trans
  let sc := (row.tau:ℝ)/(1-(row.delta:ℝ))
  have p0 : 0 ≤ primeMass n := by unfold primeMass;positivity
  have nn : 0<(n:ℝ) := by exact_mod_cast hn
  have tau : 0<(row.tau:ℝ) := by change 0<((13/25:ℚ):ℝ);norm_num
  have dl : 0<1-(row.delta:ℝ) := by change 0<1-((8/25:ℚ):ℝ);norm_num
  have lo : (226:ℝ) ≤ logX n := by exact_mod_cast onRow.1
  have hi : logX n ≤ 228 := by exact_mod_cast onRow.2 228 (by decide +kernel)
  have posL : 0<logX n := by linarith
  have score : sc*Real.sqrt (primeMass n) ≤ (304/1000:ℝ)*(99/1000) := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,Real.sq_sqrt p0]
    exact weighted_outer_mass pe n hn onRow
  have numer : (0:ℝ) ≤ rawPrice := by
    unfold rawPrice body Budget27.peak0 Budget27.peak1 Budget27.peak2 Budget27.peak3 Budget27.inverseCap Budget27.sharedCap
    norm_num
  have computed : (304/1000:ℝ)*(99/1000)*228*rawPrice ≤ ((1:ℝ)*(Reserve.fee27:ℝ)) := by
    have q := (Rat.cast_le (K:=ℝ)).mpr (by decide +kernel : Budget27.spent ≤ 1*Reserve.fee27)
    unfold Budget27.spent Budget27.constant at q
    push_cast at q
    simpa only [rawPrice,body,mul_assoc,one_mul] using q
  have money : (sc*Real.sqrt (primeMass n))*logX n*rawPrice ≤ ((1:ℝ)*(Reserve.fee27:ℝ)) :=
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
theorem reserved (pe : LegendreInputs.PrimeEstimates) : OscillationJob row (Reserve.heightJob job) := by
  intro n hn hc
  change (∑ q∈primes n,(UnitShare.full job).model.remainderAt row n q) ≤ row.unitMass n*(Reserve.lookup job.block.lo:ℝ)
  rw [show Reserve.lookup job.block.lo = Reserve.fee27 by decide +kernel]
  have eq : (UnitShare.full job).model = job.model := by change OuterKernel.square rad rad 1 = OuterKernel.square rad rad 1; rfl
  rw [eq]
  simpa only [one_mul] using reserved_original pe n hn hc
#print axioms reserved
end
end ClosedCusp.Block27
namespace ClosedCusp.Block28
noncomputable section
private theorem reserved_original (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n)) :
    (∑ q∈primes n,job.model.remainderAt row n q) ≤ row.unitMass n*((1:ℝ)*(Reserve.fee28:ℝ)) := by
  apply (le_abs_self _).trans
  let sc := (row.tau:ℝ)/(1-(row.delta:ℝ))
  have p0 : 0 ≤ primeMass n := by unfold primeMass;positivity
  have nn : 0<(n:ℝ) := by exact_mod_cast hn
  have tau : 0<(row.tau:ℝ) := by change 0<((13/25:ℚ):ℝ);norm_num
  have dl : 0<1-(row.delta:ℝ) := by change 0<1-((8/25:ℚ):ℝ);norm_num
  have lo : (226:ℝ) ≤ logX n := by exact_mod_cast onRow.1
  have hi : logX n ≤ 228 := by exact_mod_cast onRow.2 228 (by decide +kernel)
  have posL : 0<logX n := by linarith
  have score : sc*Real.sqrt (primeMass n) ≤ (300/1000:ℝ)*(99/1000) := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,Real.sq_sqrt p0]
    exact weighted_outer_mass pe n hn onRow
  have numer : (0:ℝ) ≤ rawPrice := by
    unfold rawPrice body Budget28.peak0 Budget28.peak1 Budget28.peak2 Budget28.peak3 Budget28.inverseCap Budget28.sharedCap
    norm_num
  have computed : (300/1000:ℝ)*(99/1000)*228*rawPrice ≤ ((1:ℝ)*(Reserve.fee28:ℝ)) := by
    have q := (Rat.cast_le (K:=ℝ)).mpr (by decide +kernel : Budget28.spent ≤ 1*Reserve.fee28)
    unfold Budget28.spent Budget28.constant at q
    push_cast at q
    simpa only [rawPrice,body,mul_assoc,one_mul] using q
  have money : (sc*Real.sqrt (primeMass n))*logX n*rawPrice ≤ ((1:ℝ)*(Reserve.fee28:ℝ)) :=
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
theorem reserved (pe : LegendreInputs.PrimeEstimates) : OscillationJob row (Reserve.heightJob job) := by
  intro n hn hc
  change (∑ q∈primes n,(UnitShare.full job).model.remainderAt row n q) ≤ row.unitMass n*(Reserve.lookup job.block.lo:ℝ)
  rw [show Reserve.lookup job.block.lo = Reserve.fee28 by decide +kernel]
  have eq : (UnitShare.full job).model = job.model := by change OuterKernel.square rad rad 1 = OuterKernel.square rad rad 1; rfl
  rw [eq]
  simpa only [one_mul] using reserved_original pe n hn hc
#print axioms reserved
end
end ClosedCusp.Block28
namespace ClosedCusp.Block29
noncomputable section
private theorem reserved_original (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n)) :
    (∑ q∈primes n,job.model.remainderAt row n q) ≤ row.unitMass n*((361/400:ℝ)*(Reserve.fee29:ℝ)) := by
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
  have computed : (267/1000:ℝ)*(99/1000)*228*rawPrice ≤ ((361/400:ℝ)*(Reserve.fee29:ℝ)) := by
    have q := (Rat.cast_le (K:=ℝ)).mpr (by decide +kernel : Budget29.spent ≤ 361/400*Reserve.fee29)
    unfold Budget29.spent Budget29.constant at q
    push_cast at q
    simpa only [rawPrice,body,mul_assoc,one_mul] using q
  have money : (sc*Real.sqrt (primeMass n))*logX n*rawPrice ≤ ((361/400:ℝ)*(Reserve.fee29:ℝ)) :=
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
theorem reserved (pe : LegendreInputs.PrimeEstimates) : OscillationJob row (Reserve.heightJob job) := by
  intro n hn hc
  change (∑ q∈primes n,(UnitShare.full job).model.remainderAt row n q) ≤ row.unitMass n*(Reserve.lookup job.block.lo:ℝ)
  rw [show Reserve.lookup job.block.lo = Reserve.fee29 by decide +kernel]
  apply le_of_mul_le_mul_left (a:=(361/400:ℝ)) _ (by norm_num)
  have scale (q : ℕ) : job.model.remainderAt row n q = (361/400:ℝ)*(UnitShare.full job).model.remainderAt row n q := by
    change (OuterKernel.square rad rad (361/400)).remainderAt row n q = (361/400:ℝ)*(OuterKernel.square rad rad 1).remainderAt row n q
    simp only [OuterKernel.remainderAt,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,mul_one]
    ring
  have paid := reserved_original pe n hn hc
  simp_rw [scale] at paid
  rw [←Finset.mul_sum] at paid
  exact paid.trans_eq (by ring)

#print axioms reserved
end
end ClosedCusp.Block29
namespace ClosedCusp.Block30
noncomputable section
private theorem reserved_original (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n)) :
    (∑ q∈primes n,job.model.remainderAt row n q) ≤ row.unitMass n*((1:ℝ)*(Reserve.fee30:ℝ)) := by
  apply (le_abs_self _).trans
  let sc := (row.tau:ℝ)/(1-(row.delta:ℝ))
  have p0 : 0 ≤ primeMass n := by unfold primeMass;positivity
  have nn : 0<(n:ℝ) := by exact_mod_cast hn
  have tau : 0<(row.tau:ℝ) := by change 0<((13/25:ℚ):ℝ);norm_num
  have dl : 0<1-(row.delta:ℝ) := by change 0<1-((8/25:ℚ):ℝ);norm_num
  have lo : (226:ℝ) ≤ logX n := by exact_mod_cast onRow.1
  have hi : logX n ≤ 228 := by exact_mod_cast onRow.2 228 (by decide +kernel)
  have posL : 0<logX n := by linarith
  have score : sc*Real.sqrt (primeMass n) ≤ (292/1000:ℝ)*(69/1000) := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,Real.sq_sqrt p0]
    exact weighted_outer_mass pe n hn onRow
  have numer : (0:ℝ) ≤ rawPrice := by
    unfold rawPrice body Budget30.peak0 Budget30.peak1 Budget30.peak2 Budget30.peak3 Budget30.inverseCap Budget30.sharedCap
    norm_num
  have computed : (292/1000:ℝ)*(69/1000)*228*rawPrice ≤ ((1:ℝ)*(Reserve.fee30:ℝ)) := by
    have q := (Rat.cast_le (K:=ℝ)).mpr (by decide +kernel : Budget30.spent ≤ 1*Reserve.fee30)
    unfold Budget30.spent Budget30.constant at q
    push_cast at q
    simpa only [rawPrice,body,mul_assoc,one_mul] using q
  have money : (sc*Real.sqrt (primeMass n))*logX n*rawPrice ≤ ((1:ℝ)*(Reserve.fee30:ℝ)) :=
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
theorem reserved (pe : LegendreInputs.PrimeEstimates) : OscillationJob row (Reserve.heightJob job) := by
  intro n hn hc
  change (∑ q∈primes n,(UnitShare.full job).model.remainderAt row n q) ≤ row.unitMass n*(Reserve.lookup job.block.lo:ℝ)
  rw [show Reserve.lookup job.block.lo = Reserve.fee30 by decide +kernel]
  have eq : (UnitShare.full job).model = job.model := by change OuterKernel.square rad rad 1 = OuterKernel.square rad rad 1; rfl
  rw [eq]
  simpa only [one_mul] using reserved_original pe n hn hc
#print axioms reserved
end
end ClosedCusp.Block30
namespace ClosedCusp.Block31
noncomputable section
private theorem reserved_original (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n)) :
    (∑ q∈primes n,job.model.remainderAt row n q) ≤ row.unitMass n*((361/400:ℝ)*(Reserve.fee31:ℝ)) := by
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
  have computed : (262/1000:ℝ)*(98/1000)*228*rawPrice ≤ ((361/400:ℝ)*(Reserve.fee31:ℝ)) := by
    have q := (Rat.cast_le (K:=ℝ)).mpr (by decide +kernel : Budget31.spent ≤ 361/400*Reserve.fee31)
    unfold Budget31.spent Budget31.constant at q
    push_cast at q
    simpa only [rawPrice,body,mul_assoc,one_mul] using q
  have money : (sc*Real.sqrt (primeMass n))*logX n*rawPrice ≤ ((361/400:ℝ)*(Reserve.fee31:ℝ)) :=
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
theorem reserved (pe : LegendreInputs.PrimeEstimates) : OscillationJob row (Reserve.heightJob job) := by
  intro n hn hc
  change (∑ q∈primes n,(UnitShare.full job).model.remainderAt row n q) ≤ row.unitMass n*(Reserve.lookup job.block.lo:ℝ)
  rw [show Reserve.lookup job.block.lo = Reserve.fee31 by decide +kernel]
  apply le_of_mul_le_mul_left (a:=(361/400:ℝ)) _ (by norm_num)
  have scale (q : ℕ) : job.model.remainderAt row n q = (361/400:ℝ)*(UnitShare.full job).model.remainderAt row n q := by
    change (OuterKernel.square rad rad (361/400)).remainderAt row n q = (361/400:ℝ)*(OuterKernel.square rad rad 1).remainderAt row n q
    simp only [OuterKernel.remainderAt,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,mul_one]
    ring
  have paid := reserved_original pe n hn hc
  simp_rw [scale] at paid
  rw [←Finset.mul_sum] at paid
  exact paid.trans_eq (by ring)

#print axioms reserved
end
end ClosedCusp.Block31
namespace ClosedCusp.Block32
noncomputable section
private theorem reserved_original (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n)) :
    (∑ q∈primes n,job.model.remainderAt row n q) ≤ row.unitMass n*((361/400:ℝ)*(Reserve.fee32:ℝ)) := by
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
  have computed : (258/1000:ℝ)*(97/1000)*228*rawPrice ≤ ((361/400:ℝ)*(Reserve.fee32:ℝ)) := by
    have q := (Rat.cast_le (K:=ℝ)).mpr (by decide +kernel : Budget32.spent ≤ 361/400*Reserve.fee32)
    unfold Budget32.spent Budget32.constant at q
    push_cast at q
    simpa only [rawPrice,body,mul_assoc,one_mul] using q
  have money : (sc*Real.sqrt (primeMass n))*logX n*rawPrice ≤ ((361/400:ℝ)*(Reserve.fee32:ℝ)) :=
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
theorem reserved (pe : LegendreInputs.PrimeEstimates) : OscillationJob row (Reserve.heightJob job) := by
  intro n hn hc
  change (∑ q∈primes n,(UnitShare.full job).model.remainderAt row n q) ≤ row.unitMass n*(Reserve.lookup job.block.lo:ℝ)
  rw [show Reserve.lookup job.block.lo = Reserve.fee32 by decide +kernel]
  apply le_of_mul_le_mul_left (a:=(361/400:ℝ)) _ (by norm_num)
  have scale (q : ℕ) : job.model.remainderAt row n q = (361/400:ℝ)*(UnitShare.full job).model.remainderAt row n q := by
    change (OuterKernel.square rad rad (361/400)).remainderAt row n q = (361/400:ℝ)*(OuterKernel.square rad rad 1).remainderAt row n q
    simp only [OuterKernel.remainderAt,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,mul_one]
    ring
  have paid := reserved_original pe n hn hc
  simp_rw [scale] at paid
  rw [←Finset.mul_sum] at paid
  exact paid.trans_eq (by ring)

#print axioms reserved
end
end ClosedCusp.Block32
namespace ClosedCusp.Reserve
theorem square_oscillation (pe : LegendreInputs.PrimeEstimates) (j : BlockJob) (h : j ∈ allSquares226) : OscillationJob Block16.row (heightJob j) := by
  simp only [allSquares226,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Block16.reserved pe
  · exact Block17.reserved pe
  · exact Block18.reserved pe
  · exact Block19.reserved pe
  · exact Block20.reserved pe
  · exact Block21.reserved pe
  · exact Block22.reserved pe
  · exact Block23.reserved pe
  · exact Block24.reserved pe
  · exact Block25.reserved pe
  · exact Block26.reserved pe
  · exact Block27.reserved pe
  · exact Block28.reserved pe
  · exact Block29.reserved pe
  · exact Block30.reserved pe
  · exact Block31.reserved pe
  · exact Block32.reserved pe
theorem reserve : plan.receipt.amount + 188/100000 ≤ plan226.receipt.amount := by
  have budget : (plan.receipt.blocks.map OuterBlock.oscillation).sum + 188/100000 ≤ (plan226.receipt.blocks.map OuterBlock.oscillation).sum := by decide +kernel
  unfold NegativeReceipt.amount
  have same : plan.receipt.blocks.flatMap OuterBlock.steps = plan226.receipt.blocks.flatMap OuterBlock.steps := rfl
  rw [same]
  change abelCharge plan226.lastError 0 _ + _ + _ ≤ abelCharge plan226.lastError 0 _ + _
  linarith only [budget]
#print axioms square_oscillation
#print axioms reserve
end ClosedCusp.Reserve
