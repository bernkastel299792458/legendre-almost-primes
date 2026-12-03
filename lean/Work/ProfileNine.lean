import MaskedBill
import BudgetNumbers
import LegendreP2.Proofs.H28.FreqGESeries

namespace ClosedCusp.Block16
open ClosedCusp LegendreP2.Skeleton LegendreP2.Proofs H28 G28 Real Finset
open scoped BigOperators
noncomputable section

def excess (N z : ℕ) := primeProduct totientExcess (largePrimes N) z

theorem excess_ge_one (N z : ℕ) : 1 ≤ excess N z := by
  change 1 ≤ ∏ p ∈ largePrimes N, _
  apply (prod_const_one (s:=largePrimes N) (M:=ℝ)).ge.trans
  apply prod_le_prod₀ (fun _ _ => (zero_le_one : (0:ℝ) ≤ 1))
  intro p hp
  have prime := (mem_filter.mp hp).2.1
  have pp : (1:ℝ)<p := by exact_mod_cast prime.one_lt
  have h : 1 ≤ primeRatio p := by unfold primeRatio; rw [one_le_div (by linarith)]; linarith
  unfold totientExcess
  split <;> nlinarith [sq_nonneg (primeRatio p-1)]

def unitProfile (d j : ℕ) : ℝ := if j<9 then (Budget16.weight d j:ℝ) else 1

theorem profile_nonneg (z j : ℕ) : 0≤unitProfile (z.gcd 210) j := by
  unfold unitProfile
  split
  next hj =>
    exact_mod_cast (Budget16.weight_ok _ (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,by decide⟩)
      j (mem_range.mpr hj)).1
  next => norm_num

private theorem same_head : ∀ d∈(210:ℕ).divisors, ∀ j∈range 9,
    Early.capNum d j/axisScale = Budget16.cap d j := by decide +kernel

/-- Remove all dependence on z from each of the nine small-prime weights;
only the large-prime Euler product remains for the g,e Dirichlet series. -/
theorem profile_lift (N z j : ℕ) (sq : Squarefree z) (hz : z≤N) :
    multiplier z j ≤ Real.sqrt (excess N z)*unitProfile (z.gcd 210) j := by
  let d := z.gcd 210
  have dv : d∈(210:ℕ).divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,by decide⟩
  have pge := excess_ge_one N z
  have spos : 0≤Real.sqrt (excess N z) := Real.sqrt_nonneg _
  have p0 := zero_le_one.trans pge
  have ss := Real.sq_sqrt p0
  have s1 : 1≤Real.sqrt (excess N z) := by nlinarith only [ss,pge,spos]
  by_cases hj : j<9
  · rw [multiplier,if_pos hj,unitProfile,if_pos hj]
    obtain ⟨w0,one|small⟩ := Budget16.weight_ok d dv j (mem_range.mpr hj)
    · change min _ _ ≤ _ * (Budget16.weight d j:ℝ)
      rw [one,Rat.cast_one,mul_one]
      exact (min_le_left ..).trans s1
    · have w0' : 0≤(Budget16.weight d j:ℝ) := by exact_mod_cast w0
      have sm : ((d:ℝ)/(d.totient:ℝ))^2*(Budget16.cap d j:ℝ)*(2143/2000:ℝ) ≤
          (34*(Budget16.weight d j:ℝ))^2 := by
        have cast := (Rat.cast_le (K:=ℝ)).mpr small
        push_cast at cast;exact cast
      apply (min_le_right ..).trans
      apply (div_le_iff₀ (by norm_num : (0:ℝ)<34)).mpr
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      unfold NineMasks.maskRate
      rw [same_head d dv j (mem_range.mpr hj),splitTotient z N sq hz]
      change ((d:ℝ)/d.totient)^2 * excess N z * _ * 1.0715 ≤ _
      calc
        _ = (((d:ℝ)/d.totient)^2*(Budget16.cap d j:ℝ)*(2143/2000))*excess N z := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right sm p0
        _ = _ := by simp only [mul_pow,ss,d];ring
  · simpa only [multiplier,unitProfile,if_neg hj,mul_one] using s1

/-- A finite physical axis may omit arbitrary depths. The bound includes
the complete nine-term prefix and the full geometric tail. -/
theorem profile_axis (N z : ℕ) (sq : Squarefree z) (hz : z≤N) (J : Finset ℕ)
    (p : ℝ) (pp : 0<p) :
    (∑ j∈J, multiplier z j * dyadicRatio p^j) ≤
    Real.sqrt (excess N z) * geAxisSeries (unitProfile (z.gcd 210)) 1 (dyadicRatio p) 9 := by
  have r0 : 0≤dyadicRatio p := Real.rpow_nonneg (by norm_num) _
  have r1 : dyadicRatio p<1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have head := geSeries J (unitProfile (z.gcd 210)) 1 (dyadicRatio p) 9
    (profile_nonneg z) zero_le_one r0 r1 (fun j hj => by simp only [unitProfile,if_neg (by omega : ¬j<9),le_refl])
  calc
    _ ≤ ∑ j∈J, (Real.sqrt (excess N z)*unitProfile (z.gcd 210) j)*dyadicRatio p^j :=
      sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (profile_lift N z j sq hz) (pow_nonneg r0 _))
    _ = _ := by simp_rw [mul_assoc]; rw [← mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left head (Real.sqrt_nonneg _)

#print axioms profile_lift
#print axioms profile_axis
end
end ClosedCusp.Block16
