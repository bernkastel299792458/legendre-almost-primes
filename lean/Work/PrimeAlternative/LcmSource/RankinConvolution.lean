import LegendreP2.Proofs.H28.MeanWheel
import LegendreP2.Proofs.H28.WheelHarmonic

/-! S7 JOINT_PROOF §V. Expand the unweighted choice of a common prime
separately from its positive Euler correction. -/
namespace LegendreP2.Proofs.H28
open Finset
noncomputable section

def primeSubsetProduct (U : Finset ℕ) := ∏ p ∈ U, p

private theorem factorDivides (T U : Finset ℕ) (pr : ∀ p ∈ T, p.Prime) (sub : U ⊆ T)
    (n : ℕ) (np : 0 < n) : (∀ p ∈ U, p ∣ n) ↔ primeSubsetProduct U ∣ n := by
  constructor
  · intro h
    have inc : U ⊆ n.primeFactors := fun p hp => (pr p (sub hp)).mem_primeFactors (h p hp) np.ne'
    exact (prod_dvd_prod_of_subset _ _ id inc).trans n.prod_primeFactors_dvd
  · intro h p hp
    exact (dvd_prod_of_mem id hp).trans h

private theorem expandChoices (v : ℕ → ℝ) (T : Finset ℕ) (pr : ∀ p ∈ T, p.Prime)
    (n : ℕ) (np : 0 < n) :
    primeProduct (fun p => 1+v p) T n =
      ∑ U ∈ T.powerset, if primeSubsetProduct U ∣ n then primeProduct v (T \ U) n else 0 := by
  let A := fun p : ℕ => if p ∣ n then (1:ℝ) else 0
  let B := fun p : ℕ => 1+if p ∣ n then v p else 0
  have e : primeProduct (fun p => 1+v p) T n = ∏ p ∈ T, (A p+B p) := by
    apply prod_congr rfl
    intro p _
    by_cases h : p ∣ n <;> simp [A,B,h] <;> ring
  rw [e,prod_add]
  apply sum_congr rfl
  intro U hU
  dsimp only [A,B]
  rw [prod_boole]
  have eq := factorDivides T U pr (mem_powerset.mp hU) n np
  by_cases h : primeSubsetProduct U ∣ n
  · simp only [if_pos h,if_pos (eq.mpr h),one_mul,primeProduct]
  · simp only [if_neg h,if_neg (mt eq.mp h),zero_mul]

private theorem unaffected (T U : Finset ℕ) (sub : U ⊆ T) (pr : ∀ p ∈ T, p.Prime)
    (v : ℕ → ℝ) (m : ℕ) :
    primeProduct v (T \ U) (primeSubsetProduct U*m) = primeProduct v (T \ U) m := by
  apply prod_congr rfl
  intro p hp
  obtain ⟨hT,out⟩ := mem_sdiff.mp hp
  have prime := pr p hT
  have no : ¬p ∣ primeSubsetProduct U := by
    intro h
    have pos : 0 < primeSubsetProduct U := prod_pos (fun q hq => (pr q (sub hq)).pos)
    have inc := prime.mem_primeFactors h pos.ne'
    change p ∈ (∏ q ∈ U, q).primeFactors at inc
    rw [Nat.primeFactors_prod (fun q hq => pr q (sub hq))] at inc
    exact out inc
  simp [prime.dvd_mul,no]

theorem subsetCoprimeSum (T : Finset ℕ) (N : ℕ) (pr : ∀ p ∈ T, p.Prime ∧ p.Coprime 210)
    (f : ℕ → ℝ) (fn : ∀ i ∈ Ioc 0 N, 0 ≤ f i) :
    (∑ U ∈ T.powerset.filter (fun U => primeSubsetProduct U ≤ N), f (primeSubsetProduct U)) ≤
      ∑ n ∈ Ioc 0 N, if n.Coprime 210 then f n else 0 := by
  let A := T.powerset.filter (fun U => primeSubsetProduct U ≤ N)
  have sub (U : Finset ℕ) (h : U ∈ A) : U ⊆ T := mem_powerset.mp (mem_filter.mp h).1
  have recover (U : Finset ℕ) (h : U ∈ A) : (primeSubsetProduct U).primeFactors = U :=
    Nat.primeFactors_prod (fun p hp => (pr p (sub U h hp)).1)
  have inj : Set.InjOn primeSubsetProduct (A: Set (Finset ℕ)) := fun U hu V hv eq =>
    (recover U hu).symm.trans ((congrArg Nat.primeFactors eq).trans (recover V hv))
  have inc : A.image primeSubsetProduct ⊆ (Ioc 0 N).filter (fun n : ℕ => n.Coprime 210) := by
    intro n imageMember
    obtain ⟨U,inA,rfl⟩ := mem_image.mp imageMember
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨prod_pos (fun p hp => (pr p (sub U inA hp)).1.pos),
      (mem_filter.mp inA).2⟩,Nat.coprime_prod_left_iff.mpr (fun p hp => (pr p (sub U inA hp)).2)⟩
  rw [← sum_filter,← sum_image (f:=f) inj]
  exact sum_le_sum_of_subset_of_nonneg inc (fun i hi _ => fn i (mem_filter.mp hi).1)

theorem expandRankinPrefix (w : ℕ → ℚ) (v : ℕ → ℝ) (T : Finset ℕ)
    (pr : ∀ p ∈ T, p.Prime ∧ p.Coprime 210) (N : ℕ) :
    weightedPrefix (wheelMix w) (fun p => 1+v p) T N =
      ∑ U ∈ T.powerset, weightedPrefix (wheelMix w) v (T \ U) (N/primeSubsetProduct U) := by
  let F := fun U : Finset ℕ => weightedPrefix (wheelMix w) v (T \ U) (N/primeSubsetProduct U)
  have one (U : Finset ℕ) (hu : U ∈ T.powerset) :
      (∑ n ∈ Icc 1 N, wheelMix w n*(if primeSubsetProduct U ∣ n then primeProduct v (T \ U) n else 0)) = F U := by
    let d := primeSubsetProduct U
    have sub := mem_powerset.mp hu
    have cop : d.Coprime 210 := Nat.coprime_prod_left_iff.mpr (fun p hp => (pr p (sub hp)).2)
    have dp : 0 < d := prod_pos (fun p hp => (pr p (sub hp)).1.pos)
    simp only [mul_ite,mul_zero,← sum_filter]
    rw [sum_on_multiples _ _ _ dp]
    apply sum_congr rfl
    intro m _
    rw [unaffected T U sub (fun p hp => (pr p hp).1)]
    congr 1
    unfold wheelMix
    simp_rw [wheel_invar 0 _ d m cop]
  unfold weightedPrefix
  apply Eq.trans (sum_congr rfl (fun n hn => congrArg (wheelMix w n*·)
    (expandChoices v T (fun p hp => (pr p hp).1) n (mem_Icc.mp hn).1)))
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl one

theorem rankinConvolution (w : ℕ → ℚ) (cap : ℚ) (cp : 0 ≤ cap)
    (base : ∀ m : ℕ, classPrefix w m ≤ cap*m) (v : ℕ → ℝ) (T : Finset ℕ)
    (pr : ∀ p ∈ T, p.Prime ∧ p.Coprime 210 ∧ 0 ≤ v p) (N : ℕ) (np : 0<N) :
    weightedPrefix (wheelMix w) (fun p => 1+v p) T N ≤
      (cap:ℝ)*N*(∏ p ∈ T, (1+v p/p))*(1+(8/35)*Real.log N) := by
  let E := ∏ p ∈ T, (1+v p/p)
  let F := fun U : Finset ℕ => weightedPrefix (wheelMix w) v (T \ U) (N/primeSubsetProduct U)
  have e0 : 0 ≤ E := prod_nonneg (fun p hp => by have := (pr p hp).2.2; positivity)
  have c0 : 0 ≤ (cap:ℝ) := by exact_mod_cast cp
  have loc (U : Finset ℕ) (hu : U ∈ T.powerset) :
      F U ≤ if primeSubsetProduct U ≤ N then ((cap:ℝ)*N*E)*(1/(primeSubsetProduct U:ℝ)) else 0 := by
    let d := primeSubsetProduct U
    have dp : (0:ℝ)<d := by exact_mod_cast (prod_pos (fun p hp => (pr p (mem_powerset.mp hu hp)).1.pos) : 0<primeSubsetProduct U)
    by_cases small : primeSubsetProduct U ≤ N
    · rw [if_pos small]
      have bill := wheelMixTransfer w cap v (T \ U) cp base (fun p hp => pr p (mem_sdiff.mp hp).1) (N/d)
      have e : (∏ p ∈ T \ U, (1+v p/p)) ≤ E := by
        apply prod_le_prod_of_subset_of_one_le₀ sdiff_subset
        · intro p hp; have := (pr p (mem_sdiff.mp hp).1).2.2; positivity
        intro p hp _
        linarith [div_nonneg (pr p hp).2.2 (Nat.cast_nonneg p)]
      have ub : ((N/d:ℕ):ℝ) ≤ (N:ℝ)/d := by
        rw [le_div_iff₀ dp]; exact_mod_cast Nat.div_mul_le_self N d
      exact bill.trans ((mul_le_mul (mul_le_mul_of_nonneg_left e c0) ub (Nat.cast_nonneg _)
        (mul_nonneg c0 e0)).trans_eq (by dsimp only [d]; ring))
    · simp [F,small,Nat.div_eq_of_lt (lt_of_not_ge small),weightedPrefix]
  calc
    _ = ∑ U ∈ T.powerset, F U :=
      expandRankinPrefix w v T (fun p hp => ⟨(pr p hp).1,(pr p hp).2.1⟩) N
    _ ≤ _ := sum_le_sum loc
    _ = (cap:ℝ)*N*E*∑ U ∈ T.powerset.filter (fun U => primeSubsetProduct U ≤ N), 1/(primeSubsetProduct U:ℝ) := by
      rw [← sum_filter,mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((subsetCoprimeSum T N (fun p hp =>
      ⟨(pr p hp).1,(pr p hp).2.1⟩) (fun n => 1/(n:ℝ)) (fun _ _ => by positivity)).trans (coprimeHarmonic_le N np)) (by positivity)

#print axioms rankinConvolution
end
end LegendreP2.Proofs.H28
