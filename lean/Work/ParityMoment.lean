import ParityCount
import ParityEuler
namespace K1Next.Parity
open LegendreP2.Skeleton LegendreP2.Proofs Finset Real
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 500000

theorem splitWeight (m : ℕ) (sf : Squarefree m) :
    classWeight 0 m = parityWeight m * ∏ p ∈ m.primeFactors.erase 2, (1+factor p) := by
  have repr : classWeight 0 m = ∏ p ∈ m.primeFactors, (1+factor p) := by
    apply prod_congr rfl; intro p hp
    have h : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    simp only [zero_add,pow_one,factor]
    field_simp [show (p:ℝ)-1≠0 by linarith];ring
  rw [repr]
  have no4 : m%4≠0 := fun h => (Nat.squarefree_iff_prime_squarefree.mp sf 2 (by decide)) (Nat.dvd_of_mod_eq_zero h)
  by_cases even : 2∈m.primeFactors
  · have e := Nat.dvd_of_mem_primeFactors even
    have eq : m%4=2 := by omega
    rw [←prod_erase_mul _ (fun p : ℕ => 1+factor p) even]
    simp only [parityWeight,no4,eq,if_false,if_true]
    norm_num [factor];ring
  · have nod : ¬ 2∣m := fun h => even (Nat.prime_two.mem_primeFactors h sf.ne_zero)
    have ne : m%4≠2 := by omega
    simp [parityWeight,no4,ne,erase_eq_of_notMem even]

private theorem product_odd (U : Finset ℕ) (h : ∀p∈U,Odd p) : Odd (∏ p ∈ U,p) := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert p U notMem ih =>
    rw [prod_insert notMem]
    exact (h p (mem_insert_self ..)).mul (ih (fun q hq => h q (mem_insert_of_mem hq)))

theorem sharpWeight (S : Finset ℕ) (R : ℝ) (hR : 0≤R)
    (hb : ∀m∈S,0 < m ∧ Squarefree m ∧ (m:ℝ)≤R) :
    ∑ m ∈ S, classWeight 0 m ≤ (9/4)*R + 30*Real.sqrt R := by
  classical
  let P := ((range (⌊R⌋₊+1)).filter Nat.Prime).erase 2
  let W (U : Finset ℕ) := ∏ p ∈ U,factor p
  have pir (p : ℕ) (hp : p∈P) : p.Prime := (mem_filter.mp (mem_erase.mp hp).2).2
  have odd : 2∉P := notMem_erase _ _
  have hP (m : ℕ) (hm : m∈S) : m.primeFactors.erase 2 ⊆ P := by
    intro p hp
    obtain ⟨ne,hf⟩ := mem_erase.mp hp
    exact mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_of_mem_primeFactors hf).trans (Nat.le_floor (hb m hm).2.2))),Nat.prime_of_mem_primeFactors hf⟩⟩
  have expand (m : ℕ) (hm : m∈S) : classWeight 0 m =
      ∑ U ∈ P.powerset, if U ⊆ m.primeFactors.erase 2 then parityWeight m * W U else 0 := by
    have hf : P.powerset.filter (fun U => U ⊆ m.primeFactors.erase 2) = (m.primeFactors.erase 2).powerset := by
      ext U; simp only [mem_filter,mem_powerset]
      exact ⟨And.right,fun h => ⟨h.trans (hP m hm),h⟩⟩
    rw [←sum_filter,hf,←mul_sum,splitWeight m (hb m hm).2.1,prod_one_add]
  have counted (U : Finset ℕ) (hu : U∈P.powerset) :
      (∑ m ∈ S, if U ⊆ m.primeFactors.erase 2 then parityWeight m*W U else 0) ≤
      ((5/4)*R)*(∏ p ∈ U,factor p/(p:ℝ)) + ((3/2)*Real.sqrt R)*(∏ p ∈ U,halfFactor p) := by
    let d := ∏ p ∈ U,p
    have od := product_odd U (fun p hp => (pir p ((mem_powerset.mp hu) hp)).odd_of_ne_two
      (mem_erase.mp ((mem_powerset.mp hu) hp)).1)
    have c := count (S.filter (fun m => U⊆m.primeFactors.erase 2)) R hR d od (by
      intro m hm
      obtain ⟨hm,hU⟩ := mem_filter.mp hm
      exact ⟨(hb m hm).1,(hb m hm).2.2,(prod_dvd_prod_of_subset U m.primeFactors id
        (hU.trans (erase_subset ..))).trans m.prod_primeFactors_dvd⟩)
    have w0 : 0≤W U := prod_nonneg (fun p hp => factor_nonneg (pir p (mem_powerset.mp hu hp)))
    rw [←sum_filter,←sum_mul]
    apply (mul_le_mul_of_nonneg_right c w0).trans
    have sq : (∏ p ∈ U,Real.sqrt (p:ℝ))=Real.sqrt (d:ℝ) := by
      dsimp [d];rw [Nat.cast_prod,Real.sqrt_prod U (fun _ _ => Nat.cast_nonneg _)]
    have dv : (∏ x ∈ U, (x:ℝ)) = (d:ℝ) := by dsimp [d];rw [Nat.cast_prod]
    simp only [halfFactor,prod_div_distrib,sq,dv,Real.sqrt_div hR]
    change _ ≤ 5/4*R*(W U/(d:ℝ)) + 3/2*Real.sqrt R*(W U/Real.sqrt (d:ℝ))
    ring_nf
    exact le_rfl
  calc
    _ = ∑ m ∈ S, ∑ U ∈ P.powerset, if U ⊆ m.primeFactors.erase 2 then parityWeight m*W U else 0 := sum_congr rfl expand
    _ = _ := sum_comm
    _ ≤ _ := sum_le_sum counted
    _ = (5/4*R)*(∏ p ∈ P,localFactor p) + (3/2*Real.sqrt R)*(∏ p ∈ P,(1+halfFactor p)) := by
      rw [sum_add_distrib,←mul_sum,←mul_sum,←prod_one_add,←prod_one_add]
      congr 2
      apply prod_congr rfl; intro p _
      unfold factor localFactor
      rw [div_div,mul_comm ((p:ℝ)-1)]
    _ ≤ _ := by
      have a := mul_le_mul_of_nonneg_left (oddEuler P pir odd) (show 0≤5/4*R by positivity)
      have b := mul_le_mul_of_nonneg_left (halfEuler P pir odd) (show 0 ≤ 3/2*Real.sqrt R by positivity)
      linarith only [a,b]

theorem parityMoment (S : Finset ℕ) (R : ℝ) (hS : divClosed S)
    (hR : 0≤R) (hb : ∀m∈S, (m:ℝ)≤R) :
    (gram S)^2 * (∑ l ∈ lcmSupport S, |lcmCoeff S (selbergCoeff S) l|) ≤ ((9/4)*R + 30*Real.sqrt R)^2 := by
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
         (sharpWeight S R hR (fun u hu => ⟨(hS.2.1 u hu).1,(hS.2.1 u hu).2,hb u hu⟩)) 2


#print axioms parityMoment
#print axioms sharpWeight
end
end K1Next.Parity
