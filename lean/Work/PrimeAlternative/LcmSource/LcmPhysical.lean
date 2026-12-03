import LegendreP2.Interval.Tactic
import LegendreP2.Proofs.H28.FreqGEAxes
import LegendreP2.Proofs.H28.FreqOddBox

/-! U2t F-SQ. Density on every nonempty prime-axis bin and the
extent of the physical lcm support. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton G28 Finset
noncomputable section

theorem lcmExtent (S : Finset ℕ) (R : ℝ) (closed : divClosed S)
    (size : ∀ n ∈ S, (n:ℝ) < R) (m : ℕ) (hm : m ∈ lcmSupport S) :
    0 < m ∧ (m:ℝ) ≤ R^2 := by
  obtain ⟨⟨a,b⟩,hs,rfl⟩ := mem_image.mp hm
  obtain ⟨ha,hb⟩ := mem_product.mp hs
  have ap := (closed.2.1 a ha).1
  have bp := (closed.2.1 b hb).1
  have rn := (Nat.cast_nonneg a).trans (size a ha).le
  refine ⟨Nat.lcm_pos ap bp,?_⟩
  exact (show ((a.lcm b:ℕ):ℝ) ≤ (a:ℝ)*b by exact_mod_cast Nat.lcm_le_mul ap bp).trans
    ((mul_le_mul (size a ha).le (size b hb).le (Nat.cast_nonneg _) rn).trans_eq (by ring))

def lcmDensityQ (a b y : ℚ) :=
  let s := y-7/10
  min (b/a-1+(42/100)/y^3) (1/(2*s)+(42/100)/s^3)

theorem lcmPrimeCount (pe : LegendreInputs.PrimeEstimates) (Q : Finset ℕ) (ell : ℝ)
    (a b y ρ : ℚ) (ep : 0 < ell) (ap : 0 < a) (ord : a≤b) (tier : 23≤y-7/10)
    (low : (y:ℝ) ≤ ell*a) (receipt : lcmDensityQ a b y ≤ ρ)
    (bounds : ∀ q ∈ Q, q.Prime ∧ Real.exp (ell*a) ≤ q ∧ (q:ℝ) < Real.exp (ell*b))
    (i : ℕ) (hi : i ∈ Q.image (oddBin (Real.exp (ell*b)))) :
    ((boxFiber Q (oddBin (Real.exp (ell*b))) i).card:ℝ) ≤ ρ*oddBoxTop (Real.exp (ell*b)) i := by
  let T := Real.exp (ell*b)
  let U := oddBoxTop T i
  let I := boxFiber Q (oddBin T) i
  have up : 0 < U := div_pos (Real.exp_pos _) (by positivity)
  have oa (q : ℕ) (hq : q ∈ Q) := (bounds q hq).1
  have ax (q : ℕ) (hq : q ∈ Q) : 0 < q ∧ (q:ℝ)≤T := ⟨(oa q hq).pos,(bounds q hq).2.2.le⟩
  have s0 : (23:ℝ) ≤ (y:ℝ)-7/10 := by
    simpa only [Rat.cast_ofNat,Rat.cast_sub,Rat.cast_div] using (Rat.cast_le (K:=ℝ)).mpr tier
  have y0 : (23:ℝ) ≤ y := by linarith only [s0]
  have large : (128:ℝ) ≤ Real.exp (ell*a) := (by interval_cert 20 8 : (128:ℝ) < Real.exp 6).le.trans
    (Real.exp_le_exp.mpr (by linarith only [y0,low]))
  obtain ⟨q,hq,eq⟩ := mem_image.mp hi
  have lb := (bounds q hq).2.1.trans (geFiberBounds Q T i ax q (mem_filter.mpr ⟨hq,eq⟩)).2
  have odds : I ⊆ oddAxis U := by
    intro p hp
    have m := (mem_filter.mp hp).1
    have p128 := large.trans (bounds p m).2.1
    exact mem_filter.mpr ⟨geFiberFull Q T i ax hp,(oa p m).odd_of_ne_two (by
      intro h; subst p; norm_num at p128)⟩
  have half : (y:ℝ)-7/10 ≤ Real.log (U/2) := by
    have u := Real.log_le_log (Real.exp_pos _) lb
    change Real.log (Real.exp _) ≤ Real.log U at u
    rw [Real.log_exp] at u
    rw [Real.log_div up.ne' (by norm_num)]
    linarith only [low,u,Real.log_two_lt_d9]
  have ordR : (a:ℝ)≤b := by exact_mod_cast ord
  have estimate := oddPrimeBox_count pe I U (ell*a) (ell*b) ((y:ℝ)-7/10) y
    (large.trans lb) odds (mul_le_mul_of_nonneg_left ordR ep.le) y0 low s0 half
    (fun p hp => bounds p (mem_filter.mp hp).1)
  have a0 : (0:ℝ) < a := by exact_mod_cast ap
  have ratio : (ell*(b:ℝ))/(ell*a)=b/a := by field_simp
  have log := Real.log_le_sub_one_of_pos (div_pos (a0.trans_le ordR) a0)
  have cap : oddPrimeDensity (ell*a) (ell*b) ((y:ℝ)-7/10) y ≤ ρ := by
    unfold oddPrimeDensity
    rw [ratio]
    apply (min_le_right _ _).trans
    apply (min_le_min (add_le_add log le_rfl) le_rfl).trans
    simpa only [lcmDensityQ,Rat.cast_min,Rat.cast_div,Rat.cast_mul,Rat.cast_sub,
      Rat.cast_add,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_one] using (Rat.cast_le (K:=ℝ)).mpr receipt
  exact estimate.trans (mul_le_mul_of_nonneg_right cap up.le)

#print axioms lcmExtent
#print axioms lcmPrimeCount
end
end LegendreP2.Proofs.H28
