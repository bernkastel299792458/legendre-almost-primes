import LegendreP2.Proofs.G03.Gamma
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace DusartWork
open Filter Real
open scoped Topology

theorem logStep (x : ℝ) (hx : 0 < x) :
    2/(2*x+1) ≤ log (x+1) - log x ∧
    log (x+1) - log x ≤ (1/x + 1/(x+1))/2 := by
  let z := (2*x+1)⁻¹
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hz' : z < 1 := (inv_lt_one₀ (by positivity : 0 < 2*x+1)).mpr (by linarith)
  have eq : (1+z)/(1-z) = (x+1)/x := by
    dsimp [z]
    field_simp (disch := first | positivity | linarith)
    ring
  have low := Real.sum_range_le_log_div hz hz' 1
  have up := Real.log_div_le_sum_range_add hz hz' 0
  simp only [Finset.sum_range_one, Finset.sum_range_zero, zero_add,
    Nat.cast_zero, mul_zero, pow_one, div_one, eq, Real.log_div (by positivity : x+1≠0) hx.ne'] at low up
  have fee : z/(1-z^2) = (1/x+1/(x+1))/4 := by
    dsimp [z]
    field_simp (disch := first | positivity | nlinarith)
    ring
  rw [fee] at up
  constructor
  · dsimp [z] at low
    rw [div_eq_mul_inv]
    linarith only [low]
  · linarith only [up]

noncomputable def low (n : ℕ) : ℝ :=
  (harmonic (n+1) : ℝ) - log ((n:ℝ)+1) - 1/(2*((n:ℝ)+1))
noncomputable def high (n : ℕ) : ℝ :=
  (harmonic (n+1) : ℝ) - log ((n:ℝ)+1) - 1/(2*((n:ℝ)+2))

theorem low_mono : Monotone low := by
  apply monotone_nat_of_le_succ
  intro n
  have h := (logStep (n+1) (by positivity)).2
  simp only [low, harmonic_succ (n+1), Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add_one]
  simp only [Rat.cast_one, one_div, mul_inv_rev] at h ⊢
  linarith only [h]

theorem high_anti : Antitone high := by
  apply antitone_nat_of_succ_le
  intro n
  have h := (logStep (n+1) (by positivity)).1
  simp only [high, harmonic_succ (n+1), Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add_one]
  have b : 1/((n:ℝ)+1+1) + (1/(2*(n+2))-1/(2*(n+1+2))) ≤ 2/(2*(n+1)+1) := by
    field_simp
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  simp only [Rat.cast_one, one_div] at h b ⊢
  linarith only [h, b]

theorem gamma_interval (n : ℕ) : low n ≤ eulerMascheroniConstant ∧
    eulerMascheroniConstant ≤ high n := by
  have shift : Tendsto (fun k : ℕ => k+1) atTop atTop := tendsto_add_atTop_nat 1
  have limit := Real.tendsto_harmonic_sub_log.comp shift
  simp only [Function.comp_def, Nat.cast_add_one] at limit
  have small : Tendsto (fun k : ℕ => (1:ℝ)/(2*((k:ℝ)+1))) atTop (𝓝 0) := by
    have prod := (tendsto_const_nhds (x := (1/2:ℝ)) (f := atTop (α:=ℕ))).mul
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [mul_zero, zero_mul, one_div, mul_inv_rev, mul_comm (2:ℝ)⁻¹] using prod
  have small' := small.comp shift
  simp only [Function.comp_def, Nat.cast_add_one] at small'
  have llim : Tendsto low atTop (𝓝 eulerMascheroniConstant) := by
    unfold low
    simpa only [sub_zero] using limit.sub small
  have hlim : Tendsto high atTop (𝓝 eulerMascheroniConstant) := by
    unfold high
    simpa only [sub_zero, add_assoc, one_add_one_eq_two] using limit.sub small'
  exact ⟨low_mono.ge_of_tendsto llim n, high_anti.le_of_tendsto hlim n⟩

#print axioms gamma_interval
end DusartWork

