import RaySharp
import LegendreP2.Proofs.G15.Moments
import LegendreP2.Proofs.G15.Euler
import LegendreP2.Proofs.G14.Rankin

namespace K1Next
open LegendreP2.Skeleton LegendreP2.Proofs Finset Real
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def factor (p : ℕ) : ℝ := 2 / ((p:ℝ)-1)
def localFactor (p : ℕ) : ℝ := 1 + 2 / ((p:ℝ)*(p-1))
theorem factor_nonneg {p : ℕ} (hp : Nat.Prime p) : 0≤factor p := by
  have h : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  exact div_nonneg (by norm_num) (by linarith)
theorem local_one {p : ℕ} (hp : Nat.Prime p) : 1≤localFactor p := by
  have h : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  simp only [localFactor,le_add_iff_nonneg_right]
  exact div_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (by linarith))

theorem euler (P : Finset ℕ) (hP : ∀p∈P, Nat.Prime p) :
    (∏ p ∈ P, localFactor p) ≤ 18/5 := by
  let A := (range 20).filter Nat.Prime
  let B := P.filter (fun p => p ≤ 19)
  let T := P.filter (fun p => ¬p ≤ 19)
  have sub : B ⊆ A := by
    intro p hp
    obtain ⟨hp,h⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hP p hp⟩
  have hb : (∏ p ∈ B, localFactor p) ≤ ∏ p ∈ A, localFactor p :=
    prod_le_prod_of_subset_of_one_le₀ sub (fun p hp => zero_le_one.trans (local_one (hP p (mem_filter.mp hp).1))) (fun p hp _ => local_one (mem_filter.mp hp).2)
  have ht := G15.zeroth_moment_euler_one T 19 (by decide) (fun p hp => lt_of_not_ge (mem_filter.mp hp).2)
  have ha : A = {2,3,5,7,11,13,17,19} := by decide +kernel
  have hval : (∏ p ∈ A, localFactor p) ≤ 3211/1000 := by
    rw [ha]; norm_num [localFactor]
  have he : exp (2/(19:ℝ)) ≤ 10/9 := by apply le_of_lt; interval_cert 36 18
  rw [← Finset.prod_filter_mul_prod_filter_not (s:=P) (p:=fun p => p≤19)]
  change (∏ p ∈ B, _) * (∏ p ∈ T, _) ≤ _
  have hc := mul_le_mul (hb.trans hval) (ht.trans he)
    (Finset.prod_nonneg (fun p hp => zero_le_one.trans (local_one (hP p (mem_filter.mp hp).1)))) (by norm_num)
  exact hc.trans (by norm_num)

theorem weight_nonneg (u : ℕ) : 0 ≤ classWeight 0 u := by
  apply prod_nonneg
  intro p hp
  have h : (2:ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  exact div_nonneg (by positivity) (by linarith)

theorem weight_sum (S : Finset ℕ) (R : ℝ) (hR : 0≤R)
    (hb : ∀ m ∈ S, 0 < m ∧ (m:ℝ)≤R) :
    (∑ u ∈ S, classWeight 0 u) ≤ R*(18/5) := by
  classical
  let P := (range (⌊R⌋₊+1)).filter Nat.Prime
  let W (U : Finset ℕ) := ∏ p ∈ U, factor p
  have hP (m : ℕ) (hm : m∈S) : m.primeFactors ⊆ P := by
    intro p hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_of_mem_primeFactors hp).trans (Nat.le_floor (hb m hm).2))), Nat.prime_of_mem_primeFactors hp⟩
  have hx (m : ℕ) (hm : m∈S) : classWeight 0 m =
      ∑ U ∈ P.powerset, if U ⊆ m.primeFactors then W U else 0 := by
    have hf : P.powerset.filter (fun U => U ⊆ m.primeFactors) = m.primeFactors.powerset := by
      ext U; simp only [mem_filter,mem_powerset]
      exact ⟨And.right,fun h => ⟨h.trans (hP m hm),h⟩⟩
    rw [←sum_filter,hf,←prod_one_add]
    apply prod_congr rfl
    intro p hp
    have h : (2:ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    simp only [zero_add,pow_one,factor]
    field_simp [show (p:ℝ)-1≠0 by linarith] <;> ring
  have hc (U : Finset ℕ) (hu : U ∈ P.powerset) :
      (∑ m ∈ S, if U ⊆ m.primeFactors then W U else 0) ≤ R*(∏ p ∈ U, factor p/(p:ℝ)) := by
    let d := ∏ p ∈ U, p
    have Uprime (p : ℕ) (hp : p∈U) := (mem_filter.mp ((mem_powerset.mp hu) hp)).2
    have hd : 0 < d := Finset.prod_pos fun p hp => (Uprime p hp).pos
    have dr : 0<(d:ℝ) := by exact_mod_cast hd
    have sub : S.filter (fun m => U ⊆ m.primeFactors) ⊆
        (range (⌊R⌋₊+1)).filter (fun m => m ≠ 0 ∧ d ∣ m) := by
      intro m hm
      obtain ⟨hm,hU⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hb m hm).2)),
        (hb m hm).1.ne',(prod_dvd_prod_of_subset U m.primeFactors id hU).trans m.prod_primeFactors_dvd⟩
    have count := card_le_card sub
    rw [Nat.card_multiples'] at count
    rw [←sum_filter,sum_const,nsmul_eq_mul,Finset.prod_div_distrib,← Nat.cast_prod]
    change _ ≤ R*(W U/(d:ℝ))
    have bound : ((S.filter (fun m => U ⊆ m.primeFactors)).card:ℝ) ≤ R/d :=
      (show _ ≤ ((⌊R⌋₊/d:ℕ):ℝ) by exact_mod_cast count).trans
        (Nat.cast_div_le.trans (div_le_div_of_nonneg_right (Nat.floor_le hR) dr.le))
    calc _ ≤ (R/d)* W U := mul_le_mul_of_nonneg_right bound
                  (prod_nonneg (fun p hp => factor_nonneg (Uprime p hp)))
         _ = _ := by ring
  calc
    _ = ∑ m ∈ S, ∑ U ∈ P.powerset, if U ⊆ m.primeFactors then W U else 0 := sum_congr rfl hx
    _ = _ := sum_comm
    _ ≤ ∑ U ∈ P.powerset, R*(∏ p ∈ U, factor p/(p:ℝ)) := sum_le_sum hc
    _ = R*(∏ p ∈ P, (1+factor p/(p:ℝ))) := by rw [prod_one_add,mul_sum]
    _ = R*(∏ p ∈ P, localFactor p) := by
      congr 1
      apply prod_congr rfl; intro p _
      unfold factor localFactor
      rw [div_div, mul_comm ((p:ℝ)-1)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (euler P (fun _ hp => (mem_filter.mp hp).2)) hR

theorem hardMoment (S : Finset ℕ) (R : ℝ) (hS : divClosed S)
    (hR : 0≤R) (hb : ∀m∈S, (m:ℝ)≤R) :
    (gram S)^2 * (∑ l ∈ lcmSupport S, |lcmCoeff S (selbergCoeff S) l|) ≤ (R*(18/5))^2 := by
  have hi := G15.signed_moments S hS 0 (by decide)
  simp only [pow_zero,one_mul] at hi
  have cap (u v : ℕ) : (∏ p ∈ (Nat.gcd u v).primeFactors, sharedDiscount 0 p) ≤ 1 := by
    apply prod_le_one₀
    · intro p hp
      have h : (2:ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      unfold sharedDiscount
      exact div_nonneg (by positivity) (sq_nonneg _)
    · intro p hp
      have h : (2:ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      unfold sharedDiscount; simp only [zero_add,pow_one]
      rw [div_le_one (by positivity)]; nlinarith
  calc _ ≤ _ := hi
       _ ≤ ∑ u ∈ S, ∑ v ∈ S, classWeight 0 u*classWeight 0 v :=
         sum_le_sum (fun u _ => sum_le_sum (fun v _ => mul_le_of_le_one_right
           (mul_nonneg (weight_nonneg _) (weight_nonneg _)) (cap u v)))
       _ = (∑ u ∈ S, classWeight 0 u)^2 := by rw [pow_two,sum_mul]; apply sum_congr rfl; intro u _; rw [mul_sum]
       _ ≤ _ := pow_le_pow_left₀ (sum_nonneg (fun u _ => weight_nonneg u))
         (weight_sum S R hR (fun u hu => ⟨(hS.2.1 u hu).1,hb u hu⟩)) 2

#print axioms hardMoment
end
end K1Next
