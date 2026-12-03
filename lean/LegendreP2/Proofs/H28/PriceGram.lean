import LegendreP2.Proofs.G28.RestrictedSlab
import LegendreP2.Proofs.G28.OddRates
import LegendreP2.Proofs.G28.SquareCells

/-! S7 EXTENSION_PROOF §IV and S5 ASSEMBLY §4. Check the primary Gram
price independently of the remaining marks and of the signed discrepancy.
The residue of every frozen height is an explicit rational number. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton LegendreP2.Proofs.G28
noncomputable section

structure PrimaryWitness where
  radius : ℚ
  cut : ℚ
  slope : ℚ
  gram : GramWitness

def PrimaryWitness.reserve (v : PrimaryWitness) (r : BandRow) (s : AbelStep) : ℚ :=
  s.height - oddAmplitude r s.lo / v.slope

def PrimaryWitness.check (v : PrimaryWitness) (r : BandRow) (hi : ℚ)
    (ss : List AbelStep) : Bool :=
  decide (r.hi = some hi ∧ 0 < r.tau ∧ 0 < r.lo ∧ 0 < v.slope ∧
    restrictedSlabOK v.radius v.cut (r.tau*r.lo) (r.tau*hi) (v.slope-v.radius) v.gram) &&
    ss.all (fun s => decide (0 ≤ s.lo ∧ 0 ≤ v.reserve r s))

/-- Uniform in the integer window and the exterior prime, with no
discrepancy estimates or assumptions on the residual singleton. -/
theorem primary_of_check (h : LegendreInputs.PrimeEstimates) (sq : SelbergAPI)
    (v : PrimaryWitness) (r : BandRow) (hi : ℚ) (ss : List AbelStep)
    (ck : v.check r hi ss = true) (s : AbelStep) (hs : s ∈ ss)
    (n q : ℕ) (hc : r.Contains (logX n)) (hk : (r.kernel n).Valid)
    (hq : 0 < q) (hl : r.cut n s.lo ≤ (q : ℝ)) :
    0 ≤ v.reserve r s ∧
    ((r.kernel n).W - (r.kernel n).w q) * ((r.tau : ℝ)*logX n) /
      gram (gramSupport (r.cut n v.radius) (r.cut n v.cut)) ≤
      (s.height : ℝ) - v.reserve r s := by
  simp only [PrimaryWitness.check, Bool.and_eq_true, decide_eq_true_eq] at ck
  obtain ⟨⟨high, ht, lo, slope, witness⟩, cells⟩ := ck
  obtain ⟨left, spare⟩ := of_decide_eq_true (List.all_eq_true.mp cells _ hs)
  refine ⟨spare, ?_⟩
  let ell := (r.tau : ℝ)*logX n
  let G := gram (gramSupport (r.cut n v.radius) (r.cut n v.cut))
  have tau : 0 < (r.tau : ℝ) := by exact_mod_cast ht
  have gain : 0 < (v.slope : ℝ) := by exact_mod_cast slope
  have ellPos : 0 < ell := mul_pos tau ((Rat.cast_pos.mpr lo).trans_le hc.1)
  have cutExp (u : ℚ) : Real.exp ((u : ℝ)*ell) = r.cut n u := by
    change _ = Real.exp ell ^ (u : ℝ)
    rw [← Real.exp_mul, mul_comm]
  have gp := restrictedSlab_lower h sq _ _ _ _ _ _ witness ell
    (by simpa [ell] using mul_le_mul_of_nonneg_left hc.1 tau.le)
    (by simpa [ell] using mul_le_mul_of_nonneg_left (hc.2 hi high) tau.le)
  simp only [Rat.cast_sub, add_sub_cancel, cutExp] at gp
  have bound : (v.slope : ℝ)*ell ≤ G := by convert gp using 1 <;> ring
  have posG := (mul_pos gain ellPos).trans_le bound
  have amp := amplitude_le r n q s hk hq left hl
  have a0 := (sub_nonneg.mpr (min_le_left _ _) : 0 ≤ (r.kernel n).W - (r.kernel n).w q)
  have nonneg := a0.trans amp
  have cap : ((r.kernel n).W - (r.kernel n).w q)*ell/G ≤
      (oddAmplitude r s.lo : ℝ)/v.slope := by
    apply (div_le_div_iff₀ posG gain).mpr
    calc
      _ ≤ (oddAmplitude r s.lo : ℝ)*ell*v.slope := by gcongr
      _ = (oddAmplitude r s.lo : ℝ)*((v.slope:ℝ)*ell) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left bound nonneg
  simpa only [PrimaryWitness.reserve, Rat.cast_sub, Rat.cast_div, sub_sub_cancel] using cap

/-- Add a bound for the actual unpaid marks to the normalized main price
to obtain the original G28 tariff, for either hard or trapezoid windows. -/
theorem squareTariff_of_reserve (r : BandRow) (s : AbelStep) (v : PrimaryWitness)
    (delta : r.delta ≤ 1)
    (ellPos : OnRow r fun n => 0 < (r.tau : ℝ)*logX n)
    (main : OnRow r fun n => ∀ q ∈ LegendreInputs.primesLT (r.cut n s.hi),
      r.cut n s.lo ≤ (q : ℝ) →
      ((r.kernel n).W - (r.kernel n).w q)*((r.tau:ℝ)*logX n) /
        gram (gramSupport (r.cut n v.radius) (r.cut n v.cut)) ≤
        (s.height : ℝ) - v.reserve r s)
    (marks : OnRow r fun n => ∀ q ∈ LegendreInputs.primesLT (r.cut n s.hi),
      r.cut n s.lo ≤ (q : ℝ) →
      quotientTotal r n q (remainingMarks (r.kernel n) q
        (gramSupport (r.cut n v.radius) (r.cut n v.cut))) ≤
          r.unitMass n*v.reserve r s/q) :
    SquareTariff r s v.radius v.cut := by
  intro n hn hc q hq hl
  let C := (r.kernel n).W - (r.kernel n).w q
  let ell := (r.tau : ℝ)*logX n
  let G := gram (gramSupport (r.cut n v.radius) (r.cut n v.cut))
  let H := (1-(r.delta:ℝ))*(2*n)
  have ep : 0 < ell := ellPos n hn hc
  have Q : 0 < (q : ℝ) := by exact_mod_cast (Nat.mem_primesBelow.mp hq).2.pos
  have H0 : 0 ≤ H := mul_nonneg (sub_nonneg.mpr (by exact_mod_cast delta)) (by positivity)
  have unit : r.unitMass n = H/ell := rfl
  have scale : 0 ≤ r.unitMass n/q := by rw [unit]; positivity
  have a : C*(H/q*(1/G)) = (r.unitMass n/q)*(C*ell/G) := by
    rw [unit]; field_simp [ep.ne']
  have m := mul_le_mul_of_nonneg_left (main n hn hc q hq hl) scale
  change C*(H/q*(1/G))+_ ≤ _
  rw [a]
  exact (add_le_add m (marks n hn hc q hq hl)).trans_eq (by ring)

#print axioms primary_of_check
#print axioms squareTariff_of_reserve
end
end LegendreP2.Proofs.H28
