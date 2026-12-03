import PrimeAlternative.RaySpectrum
import PrimeAlternative.ACUniform

namespace PrimeAlternative.K1Ray
open Real Finset LegendreP2.Skeleton LegendreP2.Proofs G28 K1Next.Wide DC950_0
noncomputable section

private theorem tailTariff {L : ℝ} (h : 3000 ≤ L) :
    (9/100:ℝ)*L*((8*2100)*L*exp ((243/500)*L)) ≤
      2*exp (L/2)/((267/500)*L)*(1/100000) := by
  have p : 0<L := by linarith
  have lin : L/3000 ≤ exp ((7/1500)*(L-3000)) :=
    (show L/3000 ≤ (7/1500)*(L-3000)+1 by linarith).trans (add_one_le_exp _)
  have grow : (L/3000)^3 ≤ exp ((7/500)*(L-3000)) := by
    calc _ ≤ (exp ((7/1500)*(L-3000)))^3 := by gcongr
         _ = _ := by rw [←exp_nat_mul]; congr 1; push_cast;ring
  have base : (9/100:ℝ)*(8*2100)*(267/1000)*3000^3 < (1/100000)*exp ((7/500)*3000) := by interval_cert 48 24
  have scl := mul_le_mul base.le grow (by positivity) (by positivity)
  rw [mul_assoc (1/100000:ℝ),←exp_add, show (7/500:ℝ)*3000+(7/500)*(L-3000)=(7/500)*L by ring] at scl
  have eq := mul_le_mul_of_nonneg_right scl (exp_pos ((243/500)*L)).le
  rw [mul_assoc (1/100000:ℝ),←exp_add,show (7/500:ℝ)*L+(243/500)*L=L/2 by ring] at eq
  rw [show 2*exp (L/2)/((267/500)*L)*(1/100000) =
    (2*exp (L/2)*(1/100000))/((267/500)*L) by ring,le_div_iff₀ (by positivity)]
  linarith only [eq]

/-- Complete original AC, all physical moduli, signs, endpoints, and moving Fourier orders. -/
theorem full_AC (rate : Rate48) (v : Entry) (hv : v∈rows) (ly : v.layout=.ge) (n : ℕ)
    (hn : 1≤n) (onrow : r.Contains (logX n)) (large : 3000≤logX n) :
    squareAC v.layout r n (B v) v.rad (freqOrder v.kappa n) ≤ r.unitMass n*(1/100000:ℝ) := by
  let L := logX n
  let K := freqOrder v.kappa n
  let A := (8*2100:ℝ)*L*exp ((243/500)*L)
  let sig := blockSignal v n
  let x := (n:ℝ)^2
  let h := 2*(n:ℝ)
  have hi : 0≤h := by dsimp [h];positivity
  have arg {y : ℝ} (hy : y=x ∨ y=x+h) : y∈Set.Icc x (x+h) := by
    rcases hy with rfl|rfl <;> exact ⟨by linarith,by linarith⟩
  have lp : 0<L := by dsimp [L];linarith
  have result := PhysicalAC.ac_uniform sig x h K A (by dsimp [A];positivity)
    (fun k hk y hy => signal_bound rate v hv ly n hn onrow k hk y (arg hy) false)
    (fun k hk y hy => signal_bound rate v hv ly n hn onrow k hk y (arg hy) true)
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
  have bill := tailTariff large
  have nt : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have eq : exp (logX n/2)=n := by change exp (log ((n:ℝ)^2)/2) = n;rw [log_pow];norm_num;exact exp_log nt
  rw [eq] at bill
  apply bill.trans_eq
  change _ = ((1-((0:ℚ):ℝ))*(2*n)/(((267/500:ℚ):ℝ)*L))*(1/100000:ℝ)
  push_cast
  ring

/-- Store only the compact range [950,3000) for these eight original jobs. -/
theorem nonzero_of_finite (rate : Rate48) (v : Entry) (hv : v∈rows) (ly : v.layout=.ge)
    (front : ∀ n : ℕ, 1≤n → r.Contains (logX n) → logX n<3000 →
      remainingAC v n ≤ r.unitMass n*((B v).oscillation-cap v-(1/1000000:ℚ))) :
    NonzeroJob v.layout r (B v) v.rad v.kappa (cap v) := by
  intro n hn hc
  by_cases big : 3000 ≤ logX n
  · have head := full_AC rate v hv ly n hn hc big
    have money := (of_decide_eq_true ((by simpa [ly] using List.all_eq_true.mp extras v hv) : extra v=true)).2
    apply head.trans
    apply mul_le_mul_of_nonneg_left _ ?_
    · have c := (Rat.cast_le (K:=ℝ)).mpr money
      push_cast at c ⊢
      exact c
    · change 0 ≤ (1-((0:ℚ):ℝ))*(2*n)/(((267/500:ℚ):ℝ)*logX n)
      push_cast
      have l : 0 ≤ logX n := by linarith
      positivity
  · rw [ly]
    have split := PhysicalAC.ac_split (blockSignal v n)
      (fun i => (blockSignal v n).modulus i ≤ threshold n) ((n:ℝ)^2) (2*n) (freqOrder v.kappa n)
    have a := low_paid_from rate v hv ly n hn hc
    have b := front n hn hc (lt_of_not_ge big)
    change _ ≤ smallAC v n+remainingAC v n at split
    apply split.trans
    push_cast at b ⊢
    linarith only [a,b]

#print axioms full_AC
#print axioms nonzero_of_finite
end
end PrimeAlternative.K1Ray
