import PrimeAlternative.ExactGESpectrum
import PrimeAlternative.ACUniform

namespace PrimeAlternative.K1Ray
open Real Finset LegendreP2.Skeleton LegendreP2.Proofs G28 H28 K1Next.Wide DC950_0
noncomputable section

theorem exact_AC (mean : ExactMean) (rate : Rate48) (v : Entry) (hv : v∈rows) (ly : v.layout=.ge) (n : ℕ)
    (hn : 1≤n) (onrow : r.Contains (logX n)) :
    squareAC v.layout r n (B v) v.rad (freqOrder v.kappa n) ≤ r.unitMass n*((B v).oscillation-cap v:ℚ) := by
  have large : 950 ≤ logX n := by exact_mod_cast onrow.1
  let L := logX n
  let K := freqOrder v.kappa n
  let A := (1/200:ℝ)*exp ((mainPower v:ℝ)*L)
  let sig := blockSignal v n
  let x := (n:ℝ)^2
  let h := 2*(n:ℝ)
  have hi : 0≤h := by dsimp [h];positivity
  have arg {y : ℝ} (hy : y=x ∨ y=x+h) : y∈Set.Icc x (x+h) := by
    rcases hy with rfl|rfl <;> exact ⟨by linarith,by linarith⟩
  have lp : 0<L := by dsimp [L];linarith
  have result := PhysicalAC.ac_uniform sig x h K A (by dsimp [A];positivity)
    (fun k hk y hy => strong_signal_bound mean rate v hv ly n hn onrow k hk y (arg hy) false)
    (fun k hk y hy => strong_signal_bound mean rate v hv ly n hn onrow k hk y (arg hy) true)
  have checked : shape v=true := by simpa [ly] using List.all_eq_true.mp shapes v hv
  obtain ⟨_,_,_,_,_,_,k0,kcap,_⟩ := of_decide_eq_true checked
  have r0 := (Rat.cast_nonneg (K:=ℝ)).mpr k0
  have rm := (Rat.cast_le (K:=ℝ)).mpr kcap
  push_cast at rm
  have hL := mul_le_mul_of_nonneg_right rm lp.le
  have ex := one_le_exp_iff.mpr (mul_nonneg r0 lp.le)
  have kp : 0 < (K:ℝ) := by exact_mod_cast (Nat.ceil_pos.mpr (exp_pos ((v.kappa:ℝ)*L)))
  have ceil : (K:ℝ) < exp ((v.kappa:ℝ)*L)+1 := Nat.ceil_lt_add_one (exp_pos _).le
  have ce : (K:ℝ) ≤ exp ((v.kappa:ℝ)*L+1) := by
    rw [exp_add]
    nlinarith only [ex,ceil,mul_le_mul_of_nonneg_left Real.exp_one_gt_two.le (exp_pos ((v.kappa:ℝ)*L)).le]
  have logk := (log_le_log kp ce).trans_eq (log_exp _)
  have fac : 2*(2+log K) ≤ 9/100*L := by linarith only [logk,hL,large]
  rw [ly]
  apply (result.trans (mul_le_mul_of_nonneg_right fac (by dsimp [A];positivity))).trans
  have bill := exact_tariff v hv ly large
  have nt : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have eq : exp (logX n/2)=n := by change exp (log ((n:ℝ)^2)/2) = n;rw [log_pow];norm_num;exact exp_log nt
  rw [eq] at bill
  apply bill.trans_eq
  change _ = ((1-((0:ℚ):ℝ))*(2*n)/((r.tau:ℝ)*L))*((B v).oscillation-cap v:ℚ)
  norm_num [L]

#print axioms exact_AC
end
end PrimeAlternative.K1Ray
