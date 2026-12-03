import LegendreP2.Proofs.G15.Classes
import LegendreP2.Proofs.G15.Price
import LegendreP2.Proofs.K2.Tariff

/-! S8 SMOOTH_PROOF "按最小公倍数的一阶矩收费". Uniform first-moment caps for integer radii R ≤ 101^4 - 1, and prime mass tables below 2000.
Ported verbatim (namespace renamed) from the H25A task by work/port.py. -/

-- ==== from H25A FutureSquare26Part03.lean lines 119-1449 ====

namespace LegendreP2.Proofs.K2.FiniteMomentA
open LegendreP2.Proofs.H25
open Finset LegendreP2.Skeleton LegendreP2.Proofs.G15
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

private def weighted : ℕ → ℕ
  | 0 => 0
  | n+1 => weighted n + if (n+1).Coprime 210 then n+1 else 0

private theorem weighted_period (n : ℕ) :
    weighted (n+210) = weighted n + 210 * coprimePrefix n + 5040 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    change weighted (n+210) + (if (n+1+210).Coprime 210 then n+1+210 else 0) =
      (weighted n+(if (n+1).Coprime 210 then n+1 else 0))+
      210*(coprimePrefix n+(if (n+1).Coprime 210 then 1 else 0))+5040
    rw [ih]
    by_cases h : (n+1).Coprime 210
    · have h' : (n+1+210).Coprime 210 := Nat.coprime_add_self_left.mpr h
      simp only [if_pos h',if_pos h] <;> omega
    · have h' : ¬ (n+1+210).Coprime 210 := fun v => h (Nat.coprime_add_self_left.mp v)
      simp only [if_neg h',if_neg h] <;> omega

private theorem weighted_bound (n : ℕ) : 35*weighted n ≤ 4*n^2+54*n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 210
    · have block : ∀ k : Fin 211, 35*weighted k ≤ 4*k.val^2+54*k.val := by decide +kernel
      exact block ⟨n,by omega⟩
    let x := n-210
    have hs : x+210 = n := by dsimp [x]; omega
    have small := ih x (by dsimp [x]; omega)
    have count := (coprimePrefix_band x).1
    rw [←hs,weighted_period]
    nlinarith only [small,count]

private theorem weighted_sum (n : ℕ) :
    ∑ i ∈ (range (n+1)).filter (fun i => i.Coprime 210), i = weighted n := by
  induction n with
  | zero => simp [weighted]
  | succ n ih =>
    simp only [sum_filter] at ih ⊢
    rw [sum_range_succ,ih,weighted]

private def small : Finset ℕ := {11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97}
def addend (p : ℕ) : ℚ := ((p:ℚ)+1)/(p*(p-1))
def ratio (p : ℕ) : ℚ := 1 + addend p

private theorem smallFacts : (∀ p ∈ small, p.Prime ∧ 7 < p) ∧
    (∏ p ∈ small, ratio p) ≤ 2 ∧
    (∑ p ∈ small, addend p) ≤ 7/10 ∧
    (∑ p ∈ small, addend p/(p:ℚ)) ≤ 33/1000 := by decide +kernel

private theorem tag_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ addend p := by
  have h : (2:ℚ) ≤ p := by exact_mod_cast hp.two_le
  unfold addend
  exact div_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg _) (by linarith))

private theorem weight_eq (u : ℕ) (hu : Squarefree u) :
    weightQ 1 u = (u:ℚ) * ∏ p ∈ u.primeFactors, ratio p := by
  have cast : (u:ℚ) = ∏ p ∈ u.primeFactors, (p:ℚ) := by
    rw [← Nat.cast_prod]
    exact congrArg (fun v : ℕ => (v:ℚ)) (Nat.prod_primeFactors_of_squarefree hu).symm
  rw [cast,←prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have hh : (2:ℚ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  simp only [ratio,addend]
  have h0 : (p:ℚ) ≠ 0 := by linarith
  have h1 : (p:ℚ)-1 ≠ 0 := by linarith
  field_simp [h0,h1] <;> ring

theorem weight_pos (d : ℕ) : 0 ≤ weightQ 1 d := by
  apply prod_nonneg
  intro p hp
  have h : (2:ℚ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  exact div_nonneg (by positivity) (by linarith)

theorem split_factor {d v : ℕ} (hd : d ∣ 210) (hu : Squarefree (d*v))
    (hc : v.Coprime 210) :
    weightQ 1 (d*v) = weightQ 1 d * ((v:ℚ)* ∏ p ∈ v.primeFactors, ratio p) := by
  have hv := hu.squarefree_of_dvd (dvd_mul_left v d)
  have cd := (Nat.Coprime.of_dvd_right hd hc).symm
  have dd : Disjoint d.primeFactors v.primeFactors := cd.disjoint_primeFactors
  have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos hd (by decide)).ne'
  rw [←weight_eq _ hv]
  unfold weightQ
  rw [Nat.primeFactors_mul hd0 hv.ne_zero,prod_union dd]

private theorem large_addend {p : ℕ} (hp : 101 ≤ p) : addend p ≤ 102/(101*100) := by
  have h : (101:ℚ) ≤ p := by exact_mod_cast hp
  unfold addend
  apply (div_le_iff₀ (mul_pos (by linarith) (by linarith))).mpr
  nlinarith [mul_nonneg (show (0:ℚ) ≤ p-101 by linarith) (show (0:ℚ) ≤ p by positivity)]

private theorem tail_bound (v : ℕ) (hv : 0 < v) (hR : v ≤ 104060400) :
    (∏ p ∈ v.primeFactors.filter (fun p => 101 ≤ p), ratio p) ≤ 1031/1000 := by
  let T := v.primeFactors.filter (fun p => 101 ≤ p)
  have hn : T.card ≤ 3 := by
    by_contra! hn
    have h₁ : 101^T.card ≤ ∏ p ∈ T, p := by
      simpa only [prod_const] using (prod_le_prod' (fun p (hp : p ∈ T) =>
        (mem_filter.mp hp).2 : ∀ p ∈ T, 101 ≤ p))
    have h₂ : (∏ p ∈ T, p) ∣ v := (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans v.prod_primeFactors_dvd
    have h₃ := Nat.le_of_dvd hv h₂
    have h₄ := Nat.pow_le_pow_right (by decide : 0 < 101) (show 4 ≤ T.card by omega)
    omega
  have h₁ : (∏ p ∈ T, ratio p) ≤ (1+102/(101*100):ℚ)^T.card := by
    rw [←prod_const]
    exact prod_le_prod₀ (fun p hp => add_nonneg zero_le_one (tag_nonneg
      (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)))
      (fun p hp => add_le_add_right (large_addend (mem_filter.mp hp).2) _)
  exact h₁.trans ((pow_le_pow_right₀ (by norm_num) hn).trans (by norm_num))

private theorem small_linear (T : Finset ℕ) (hT : T ⊆ small) :
    (∏ p ∈ T, ratio p) ≤ 1+2*∑ p ∈ T, addend p := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hnot ih =>
    have hp := hT (mem_insert_self ..)
    have sub : T ⊆ small := fun i hi => hT (mem_insert_of_mem hi)
    have hpos (i : ℕ) (hi : i ∈ small) := tag_nonneg (smallFacts.1 i hi).1
    have total : (∏ i ∈ T, ratio i) ≤ 2 := by
      refine le_trans (prod_le_prod_of_subset_of_one_le₀ sub
        (fun i hi => add_nonneg zero_le_one (hpos i (sub hi))) (fun i hi _ => ?_)) smallFacts.2.1
      exact le_add_of_nonneg_right (hpos i hi)
    rw [prod_insert hnot,sum_insert hnot]
    have hx := mul_le_mul_of_nonneg_left total (hpos p hp)
    dsimp only [ratio] at *
    linarith only [ih sub,hx]

private theorem product_bound (v : ℕ) (hv : 0 < v) (hR : v ≤ 104060400)
    (hc : v.Coprime 210) :
    (∏ p ∈ v.primeFactors, ratio p) ≤ (1031/1000)*(1+2*∑ p ∈ small, if p ∣ v then addend p else 0) := by
  let T := v.primeFactors.filter (fun p => p < 101)
  have sub : T ⊆ small := by
    intro p hp
    obtain ⟨hp',hl⟩ := mem_filter.mp hp
    have ⟨pr,pv,_⟩ := Nat.mem_primeFactors.mp hp'
    have hnot : ¬p ∣ 210 := by
      intro hd
      exact pr.not_dvd_one (hc ▸ Nat.dvd_gcd pv hd)
    have finite : ∀ x : Fin 101, x.val.Prime → ¬x.val ∣ 210 → x.val ∈ small := by decide +kernel
    exact finite ⟨p,hl⟩ pr hnot
  have split : (∏ p ∈ v.primeFactors, ratio p) =
      (∏ p ∈ T, ratio p) * ∏ p ∈ v.primeFactors.filter (fun p => 101 ≤ p), ratio p := by
    simpa only [T,not_lt] using (prod_filter_mul_prod_filter_not v.primeFactors (fun p => p<101) ratio).symm
  have hsum : (∑ p ∈ T, addend p) ≤ ∑ p ∈ small, if p ∣ v then addend p else 0 := by
    rw [←sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp; exact mem_filter.mpr ⟨sub hp,(Nat.mem_primeFactors.mp (mem_filter.mp hp).1).2.1⟩
    · intro p hp _; exact tag_nonneg (smallFacts.1 p (mem_filter.mp hp).1).1
  rw [split,mul_comm]
  exact mul_le_mul (tail_bound v hv hR) ((small_linear T sub).trans (by linarith only [hsum]))
    (prod_nonneg fun p hp => add_nonneg zero_le_one (tag_nonneg (smallFacts.1 p (sub hp)).1)) (by norm_num)

end LegendreP2.Proofs.K2.FiniteMomentA

namespace LegendreP2.Proofs.K2.FiniteMomentA
open LegendreP2.Proofs.H25
open Finset LegendreP2.Skeleton LegendreP2.Proofs.G15
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000
set_option Elab.async false

/-- A once-weighted count on any subset of a dilated wheel class. -/
theorem multiple_sum_sharp (T : Finset ℕ) (a R : ℕ) (ha : 0 < a)
    (ht : ∀ u ∈ T, a ∣ u ∧ u < R ∧ (u/a).Coprime 210) :
    ∑ u ∈ T, (u:ℚ) ≤ (4/35)*(R:ℚ)^2/a+(54/35)*R := by
  let N := R/a
  let V := (range (N+1)).filter fun i => i.Coprime 210
  have hinj : Set.InjOn (fun u : ℕ => u/a) ↑T := by
    intro x hx y hy h
    rw [←Nat.mul_div_cancel' (ht x hx).1,←Nat.mul_div_cancel' (ht y hy).1]
    exact congrArg (fun v : ℕ => a*v) h
  have im : ∀ u ∈ T, u/a ∈ V := by
    intro u hu
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (ht u hu).2.1.le)),(ht u hu).2.2⟩
  have hh : ∑ u ∈ T, u ≤ ∑ i ∈ V, a*i :=
    sum_le_sum_of_injOn (fun u => u/a) hinj (Finset.image_subset_iff.mpr im)
      (fun u hu => (Nat.mul_div_cancel' (ht u hu).1).ge) (fun _ _ _ => Nat.zero_le _)
  rw [←mul_sum,show (∑ i ∈ V, i) = weighted N from weighted_sum N] at hh
  have hquote : ∑ u ∈ T, (u:ℚ) ≤ (a:ℚ)*weighted N := by
    rw [← Nat.cast_sum]
    exact_mod_cast hh
  have bound : (35:ℚ)*weighted N ≤ 4*(N:ℚ)^2+54*N := by exact_mod_cast weighted_bound N
  have ha' : (0:ℚ) < a := by exact_mod_cast ha
  have hN : (N:ℚ) ≤ (R:ℚ)/a := (le_div_iff₀ ha').mpr (by exact_mod_cast Nat.div_mul_le_self R a)
  calc
    _ ≤ (a:ℚ)*weighted N := hquote
    _ ≤ (a:ℚ)*((4/35)*(N:ℚ)^2+(54/35)*N) := mul_le_mul_of_nonneg_left (by linarith only [bound]) ha'.le
    _ ≤ (a:ℚ)*((4/35)*((R:ℚ)/a)^2+(54/35)*((R:ℚ)/a)) := by gcongr
    _ = _ := by field_simp <;> ring

private theorem multiple_sum (T : Finset ℕ) (a R : ℕ) (ha : 0 < a)
    (ht : ∀ u ∈ T, a ∣ u ∧ u < R ∧ (u/a).Coprime 210) :
    ∑ u ∈ T, (u:ℚ) ≤ (4/35)*(R:ℚ)^2/a+4*R := by
  refine (multiple_sum_sharp T a R ha ht).trans ?_
  linarith only [Nat.cast_nonneg (α := ℚ) R]

private theorem exchange (T : Finset ℕ) (d : ℕ) :
    (∑ u ∈ T, (u:ℚ)*(1+2*∑ p ∈ small, if p ∣ u/d then addend p else 0)) =
      (∑ u ∈ T, (u:ℚ))+2*(∑ p ∈ small, addend p*∑ u ∈ T.filter (fun u => p ∣ u/d), (u:ℚ)) := by
  calc
    _ = ∑ u ∈ T, ((u:ℚ)+2*∑ p ∈ small, addend p*(if p ∣ u/d then (u:ℚ) else 0)) := by
      refine sum_congr rfl fun u _ => ?_
      rw [mul_add,mul_one,mul_left_comm (u:ℚ) 2,mul_sum]
      congr 2
      apply sum_congr rfl
      intro p hp
      split_ifs <;> ring
    _ = _ := by
      rw [sum_add_distrib,←mul_sum,sum_comm (s := T) (t := small)]
      simp only [sum_filter,mul_sum]

private theorem class_bound (R K d : ℕ) (hlo : 4000000 ≤ R) (hhi : R ≤ 104060400)
    (hd : d ∈ (210:ℕ).divisors) :
    massQ R K 1 d ≤ (1262/10000)*(R:ℚ)^2*weightQ 1 d/(d:ℚ)^2 := by
  let T := (priceSupport R K).filter fun u => u.gcd 210 = d
  have hdiv := (Nat.mem_divisors.mp hd).1
  have hd0 := Nat.pos_of_dvd_of_pos hdiv (by decide)
  have dh : (0:ℚ) < d := by exact_mod_cast hd0
  have dmax : (d:ℚ) ≤ 210 := by exact_mod_cast Nat.le_of_dvd (by decide : 0<210) hdiv
  have rmin : (4000000:ℚ) ≤ R := by exact_mod_cast hlo
  have shape (u : ℕ) (hu : u ∈ T) : d ∣ u ∧ u < R ∧ (u/d).Coprime 210 ∧ Squarefree u := by
    obtain ⟨hs,hh⟩ := mem_filter.mp hu
    obtain ⟨hR,_,hsf,_⟩ := mem_filter.mp hs
    rw [←hh]
    exact ⟨Nat.gcd_dvd_left ..,mem_range.mp hR,Nat.coprime_div_gcd_of_squarefree hsf (by decide),hsf⟩
  let W := (1031/1000:ℚ)*weightQ 1 d/d
  have hW : 0 ≤ W := div_nonneg (mul_nonneg (by norm_num) (weight_pos _)) dh.le
  have point (u : ℕ) (hu : u ∈ T) : weightQ 1 u ≤ W*((u:ℚ)*(1+2*∑ p ∈ small,
      if p ∣ u/d then addend p else 0)) := by
    obtain ⟨dv,hr,hc,hs⟩ := shape u hu
    have eq := Nat.mul_div_cancel' dv
    have pos := Nat.div_pos (Nat.le_of_dvd hs.ne_zero.bot_lt dv) hd0
    have fit := product_bound (u/d) pos ((Nat.div_le_self ..).trans (hr.le.trans hhi)) hc
    have sq : Squarefree (d*(u/d)) := by rwa [eq]
    have hf := split_factor hdiv sq hc
    rw [eq] at hf
    have cast : (d:ℚ)*((u/d:ℕ):ℚ) = u := by exact_mod_cast eq
    rw [hf]
    calc
      _ ≤ weightQ 1 d*(((u/d:ℕ):ℚ)*((1031/1000)*(1+2*∑ p ∈ small, if p ∣ u/d then addend p else 0))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left fit (Nat.cast_nonneg _)) (weight_pos _)
      _ = _ := by dsimp [W]; rw [←cast]; field_simp
  let X : ℚ := (4/35)*(R:ℚ)^2/d
  have main : ∑ u ∈ T, (u:ℚ) ≤ X+4*R := multiple_sum T d R hd0 (fun u hu =>
    ⟨(shape u hu).1,(shape u hu).2.1,(shape u hu).2.2.1⟩)
  have marked (p : ℕ) (hp : p ∈ small) :
      (∑ u ∈ T.filter (fun u => p ∣ u/d), (u:ℚ)) ≤ X/p+4*R := by
    have pp := (smallFacts.1 p hp).1.pos
    have key := multiple_sum (T.filter fun u => p ∣ u/d) (d*p) R (Nat.mul_pos hd0 pp) (by
      intro u hu
      obtain ⟨hut,pv⟩ := mem_filter.mp hu
      obtain ⟨du,ub,co,_⟩ := shape u hut
      refine ⟨?_,ub,?_⟩
      · exact (Nat.dvd_div_iff_mul_dvd du).mp pv
      · rw [←Nat.div_div_eq_div_mul]
        exact Nat.Coprime.of_dvd_left (Nat.div_dvd_of_dvd pv) co)
    simpa only [X,Nat.cast_mul,div_mul_eq_div_div] using key
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have rates : (∑ p ∈ small, addend p*∑ u ∈ T.filter (fun u => p ∣ u/d), (u:ℚ)) ≤
      X*(33/1000)+4*(R:ℚ)*(7/10) := calc
    _ ≤ ∑ p ∈ small, addend p*(X/p+4*(R:ℚ)) := sum_le_sum (fun p hp =>
      mul_le_mul_of_nonneg_left (marked p hp) (tag_nonneg (smallFacts.1 p hp).1))
    _ = X*(∑ p ∈ small, addend p/(p:ℚ))+4*(R:ℚ)*(∑ p ∈ small, addend p) := by
      rw [mul_sum,mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intros
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left smallFacts.2.2.2 hX)
      (mul_le_mul_of_nonneg_left smallFacts.2.2.1 (by positivity))
  have hrem : 10*(R:ℚ) ≤ (55/100000)*(R:ℚ)^2/d := by
    apply (le_div_iff₀ dh).mpr
    have hdR : 10*(d:ℚ) ≤ (55/100000)*R := by linarith only [dmax,rmin]
    nlinarith only [mul_le_mul_of_nonneg_left hdR (Nat.cast_nonneg (α := ℚ) R)]
  calc
    _ ≤ ∑ u ∈ T, W*((u:ℚ)*(1+2*∑ p ∈ small, if p ∣ u/d then addend p else 0)) := sum_le_sum point
    _ = W*((∑ u ∈ T, (u:ℚ))+2*(∑ p ∈ small, addend p*∑ u ∈ T.filter (fun u => p ∣ u/d), (u:ℚ))) := by
      rw [←mul_sum,exchange]
    _ ≤ W*(X*(1066/1000)+10*R) := mul_le_mul_of_nonneg_left (by linarith only [main,rates,Nat.cast_nonneg (α := ℚ) R]) hW
    _ ≤ W*(X*(1066/1000)+(55/100000)*(R:ℚ)^2/d) := mul_le_mul_of_nonneg_left (add_le_add_right hrem _) hW
    _ ≤ _ := by
      dsimp [W,X]
      field_simp
      linarith only [weight_pos d]

private def classScale (d : ℕ) : ℚ := (1262/10000)*weightQ 1 d/(d:ℚ)^2
def kernel (d e : ℕ) : ℚ := ∏ p ∈ (d.gcd e).primeFactors, discountQ 1 p
private theorem matrix : (∑ d ∈ (210:ℕ).divisors, ∑ e ∈ (210:ℕ).divisors,
    classScale d*classScale e*kernel d e) ≤ 1/4 := by decide +kernel

private theorem price_cap (R K : ℕ) (hl : 4000000 ≤ R) (hh : R ≤ 104060400) :
    wheelPrice R K 1 ≤ (1/4)*(R:ℚ)^4 := by
  let S := (210:ℕ).divisors
  have cub (d : ℕ) (hd : d ∈ S) : massQ R K 1 d ≤ (R:ℚ)^2*classScale d :=
    (class_bound R K d hl hh hd).trans_eq (by unfold classScale; ring)
  have wc (d : ℕ) : 0 ≤ classScale d := by
    unfold classScale
    exact div_nonneg (mul_nonneg (by norm_num) (weight_pos d)) (sq_nonneg _)
  have wm (d : ℕ) : 0 ≤ massQ R K 1 d := sum_nonneg (fun i _ => weight_pos i)
  have kg (d e : ℕ) : 0 ≤ kernel d e := by
    apply prod_nonneg; intro p hp
    have h : (2:ℚ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    unfold discountQ
    exact div_nonneg (add_nonneg zero_le_one (mul_nonneg (by linarith) (by positivity))) (sq_nonneg _)
  calc
    _ ≤ ∑ d ∈ S, ∑ e ∈ S, (R:ℚ)^4*(classScale d*classScale e*kernel d e) := by
      apply sum_le_sum; intro d hd
      apply sum_le_sum; intro e he
      have h := mul_le_mul_of_nonneg_right (mul_le_mul (cub d hd) (cub e he)
        (wm e) (mul_nonneg (sq_nonneg _) (wc d))) (kg d e)
      exact h.trans_eq (by ring)
    _ = (R:ℚ)^4*(∑ d ∈ S, ∑ e ∈ S, classScale d*classScale e*kernel d e) := by simp only [mul_sum]
    _ ≤ _ := (mul_le_mul_of_nonneg_left matrix (by positivity : 0 ≤ (R:ℚ)^4)).trans_eq (mul_comm ..)

/-- A first absolute moment for every strict cutoff and each integer radius in the certified range. -/
theorem moment_cap_quarter (R : ℕ) (C : ℝ) (hlo : 4000000 ≤ R) (hhi : R ≤ 104060400) :
    let S := gramSupport (R:ℝ) C
    (gram S)^2 * (∑ m ∈ lcmSupport S, (m:ℝ) * |lcmCoeff S (selbergCoeff S) m|) ≤
      (1/4)*(R:ℝ)^4 := by
  dsimp only
  have h := signed_moments_price (R:ℝ) C (by exact_mod_cast (show 1 < R by omega)) 1 (by decide)
  simp only [pow_one,Nat.ceil_natCast] at h
  refine h.trans ?_
  have hcast := (Rat.cast_le (K := ℝ)).mpr (price_cap R ⌈C⌉₊ hlo hhi)
  push_cast at hcast
  exact hcast

#print axioms moment_cap_quarter
/-- The original job interface specialized to its requested radius window. -/
theorem moment_cap (R : ℕ) (C : ℝ) (hlo : 20000000 ≤ R) (hhi : R ≤ 55000000) :
    let S := gramSupport (R:ℝ) C
    (gram S)^2 * (∑ m ∈ lcmSupport S, (m:ℝ) * |lcmCoeff S (selbergCoeff S) m|) ≤
      (3/10)*(R:ℝ)^4 := by
  refine (moment_cap_quarter R C (by omega) (by omega)).trans ?_
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

#print axioms moment_cap
private theorem medium_addend {p : ℕ} (hp : 601 ≤ p) : addend p ≤ 602/(601*600) := by
  have h : (601:ℚ) ≤ p := by exact_mod_cast hp
  unfold addend
  apply (div_le_iff₀ (mul_pos (by linarith) (by linarith))).mpr
  nlinarith [mul_nonneg (show (0:ℚ) ≤ p-601 by linarith) (show (0:ℚ) ≤ p by positivity)]

private theorem medium_tail (v : ℕ) (hv : 0 < v) (hR : v ≤ 104060400) :
    (∏ p ∈ v.primeFactors.filter (fun p => 601 ≤ p), ratio p) ≤ 1004/1000 := by
  let T := v.primeFactors.filter (fun p => 601 ≤ p)
  have hn : T.card ≤ 2 := by
    by_contra! hn
    have h₁ : 601^T.card ≤ ∏ p ∈ T, p := by
      simpa only [prod_const] using (prod_le_prod' (fun p (hp : p ∈ T) =>
        (mem_filter.mp hp).2 : ∀ p ∈ T, 601 ≤ p))
    have h₂ : (∏ p ∈ T, p) ∣ v := (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans v.prod_primeFactors_dvd
    have h₃ := Nat.le_of_dvd hv h₂
    have h₄ := Nat.pow_le_pow_right (by decide : 0 < 601) (show 3 ≤ T.card by omega)
    omega
  have h₁ : (∏ p ∈ T, ratio p) ≤ (1+602/(601*600):ℚ)^T.card := by
    rw [←prod_const]
    exact prod_le_prod₀ (fun p hp => add_nonneg zero_le_one (tag_nonneg
      (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)))
      (fun p hp => add_le_add_right (medium_addend (mem_filter.mp hp).2) _)
  exact h₁.trans ((pow_le_pow_right₀ (by norm_num) hn).trans (by norm_num))


def localFactor (q v : ℕ) : ℚ := if q ∣ v then ratio q else 1

/-- Expand each permitted prime on its multiples, retaining the coprime wheel count. -/
theorem prime_product_sum (Q U : Finset ℕ) (a R : ℕ)
    (hq : ∀ q ∈ Q, q.Prime) (ha : 0 < a)
    (hu : ∀ u ∈ U, a ∣ u ∧ u < R ∧ (u/a).Coprime 210) :
    (∑ u ∈ U, (u:ℚ) * ∏ q ∈ Q, localFactor q (u/a)) ≤
      (4/35)*(R:ℚ)^2/a*(∏ q ∈ Q, (1+addend q/(q:ℚ)))+
        (54/35)*R*(∏ q ∈ Q, (1+addend q)) := by
  induction Q using Finset.induction_on generalizing U a with
  | empty => simpa using multiple_sum_sharp U a R ha hu
  | @insert p Q hp ih =>
    have pp := hq p (mem_insert_self ..)
    have hq' (q : ℕ) (hh : q ∈ Q) := hq q (mem_insert_of_mem hh)
    let V := U.filter (fun u => p ∣ u/a)
    have hv : ∀ u ∈ V, a*p ∣ u ∧ u < R ∧ (u/(a*p)).Coprime 210 := by
      intro u h
      obtain ⟨ut,pv⟩ := mem_filter.mp h
      obtain ⟨au,ub,co⟩ := hu u ut
      refine ⟨(Nat.dvd_div_iff_mul_dvd au).mp pv,ub,?_⟩
      rw [← Nat.div_div_eq_div_mul]
      exact Nat.Coprime.of_dvd_left (Nat.div_dvd_of_dvd pv) co
    have other (u : ℕ) (pv : p ∣ u/a) : (∏ q ∈ Q, localFactor q (u/a)) =
        ∏ q ∈ Q, localFactor q (u/(a*p)) := by
      rw [←Nat.div_div_eq_div_mul]
      apply prod_congr rfl
      intro q hh
      have ne : q ≠ p := fun eq => hp (eq ▸ hh)
      have co := (Nat.coprime_primes (hq' q hh) pp).2 ne
      have dvdq : q ∣ u/a ↔ q ∣ u/a/p := calc
        _ ↔ q ∣ (u/a/p)*p := by rw [Nat.div_mul_cancel pv]
        _ ↔ _ := co.dvd_mul_right
      simp only [localFactor,dvdq]
    calc
      _ = (∑ u ∈ U, (u:ℚ)*∏ q ∈ Q, localFactor q (u/a)) +
          addend p*(∑ u ∈ V, (u:ℚ)*∏ q ∈ Q, localFactor q (u/(a*p))) := by
        simp only [V,mul_sum,sum_filter,←sum_add_distrib,prod_insert hp]
        apply sum_congr rfl
        intro u uu
        by_cases up : p ∣ u/a
        · simp only [up,ite_true,show localFactor p (u/a) = 1+addend p by simp [localFactor,ratio,up],other u up] <;> ring
        · simp only [up,ite_false,show localFactor p (u/a) = 1 by simp [localFactor,up],one_mul,mul_zero,add_zero]
      _ ≤ _ := add_le_add (ih U a hq' ha hu)
        (mul_le_mul_of_nonneg_left (ih V (a*p) hq' (Nat.mul_pos ha pp.pos) hv) (tag_nonneg pp))
      _ = _ := by
        simp only [prod_insert hp,Nat.cast_mul,div_mul_eq_div_div]
        ring

def medium : Finset ℕ := (range 601).filter (fun p => 7 < p ∧ p.Prime)

theorem medium_facts :
    (∏ q ∈ medium, (1+addend q/(q:ℚ))) ≤ 1035/1000 ∧
    (∏ q ∈ medium, (1+addend q)) ≤ 27/10 := by
  let b0 : Finset ℕ := {11,13,17,19,23,29,31,37,41,43,47,53}
  let b1 : Finset ℕ := {59,61,67,71,73,79,83,89,97,101,103,107}
  let b2 : Finset ℕ := {109,113,127,131,137,139,149,151,157,163,167,173}
  let b3 : Finset ℕ := {179,181,191,193,197,199,211,223,227,229,233,239}
  let b4 : Finset ℕ := {241,251,257,263,269,271,277,281,283,293,307,311}
  let b5 : Finset ℕ := {313,317,331,337,347,349,353,359,367,373,379,383}
  let b6 : Finset ℕ := {389,397,401,409,419,421,431,433,439,443,449,457}
  let b7 : Finset ℕ := {461,463,467,479,487,491,499,503,509,521,523,541}
  let b8 : Finset ℕ := {547,557,563,569,571,577,587,593,599}
  have cover0 : ∀ k : Fin 54, (0+k.val).Prime → 7 < 0+k.val → 0+k.val ∈ b0 := by decide +kernel
  have safe0 : ∀ p ∈ b0, p < 601 ∧ 7 < p ∧ p.Prime := by decide +kernel
  have cover1 : ∀ k : Fin 54, (54+k.val).Prime → 7 < 54+k.val → 54+k.val ∈ b1 := by decide +kernel
  have safe1 : ∀ p ∈ b1, p < 601 ∧ 7 < p ∧ p.Prime := by decide +kernel
  have cover2 : ∀ k : Fin 66, (108+k.val).Prime → 7 < 108+k.val → 108+k.val ∈ b2 := by decide +kernel
  have safe2 : ∀ p ∈ b2, p < 601 ∧ 7 < p ∧ p.Prime := by decide +kernel
  have cover3 : ∀ k : Fin 66, (174+k.val).Prime → 7 < 174+k.val → 174+k.val ∈ b3 := by decide +kernel
  have safe3 : ∀ p ∈ b3, p < 601 ∧ 7 < p ∧ p.Prime := by decide +kernel
  have cover4 : ∀ k : Fin 72, (240+k.val).Prime → 7 < 240+k.val → 240+k.val ∈ b4 := by decide +kernel
  have safe4 : ∀ p ∈ b4, p < 601 ∧ 7 < p ∧ p.Prime := by decide +kernel
  have cover5 : ∀ k : Fin 72, (312+k.val).Prime → 7 < 312+k.val → 312+k.val ∈ b5 := by decide +kernel
  have safe5 : ∀ p ∈ b5, p < 601 ∧ 7 < p ∧ p.Prime := by decide +kernel
  have cover6 : ∀ k : Fin 74, (384+k.val).Prime → 7 < 384+k.val → 384+k.val ∈ b6 := by decide +kernel
  have safe6 : ∀ p ∈ b6, p < 601 ∧ 7 < p ∧ p.Prime := by decide +kernel
  have cover7 : ∀ k : Fin 84, (458+k.val).Prime → 7 < 458+k.val → 458+k.val ∈ b7 := by decide +kernel
  have safe7 : ∀ p ∈ b7, p < 601 ∧ 7 < p ∧ p.Prime := by decide +kernel
  have cover8 : ∀ k : Fin 59, (542+k.val).Prime → 7 < 542+k.val → 542+k.val ∈ b8 := by decide +kernel
  have safe8 : ∀ p ∈ b8, p < 601 ∧ 7 < p ∧ p.Prime := by decide +kernel
  have blocks : medium = (b0 ∪ (b1 ∪ (b2 ∪ (b3 ∪ (b4 ∪ (b5 ∪ (b6 ∪ (b7 ∪ b8)))))))) := by
    ext p
    simp only [medium,mem_filter,mem_range,mem_union]
    constructor
    · rintro ⟨hp,h7,pr⟩
      by_cases cap0 : p < 54
      · left
        have v : 0+(p-0) = p := by omega
        have h := cover0 ⟨p-0,by omega⟩ (by change (0+(p-0)).Prime; rwa [v])
          (by change 7 < 0+(p-0); rwa [v])
        change 0+(p-0) ∈ b0 at h
        rwa [v] at h
      right
      by_cases cap1 : p < 108
      · left
        have v : 54+(p-54) = p := by omega
        have h := cover1 ⟨p-54,by omega⟩ (by change (54+(p-54)).Prime; rwa [v])
          (by change 7 < 54+(p-54); rwa [v])
        change 54+(p-54) ∈ b1 at h
        rwa [v] at h
      right
      by_cases cap2 : p < 174
      · left
        have v : 108+(p-108) = p := by omega
        have h := cover2 ⟨p-108,by omega⟩ (by change (108+(p-108)).Prime; rwa [v])
          (by change 7 < 108+(p-108); rwa [v])
        change 108+(p-108) ∈ b2 at h
        rwa [v] at h
      right
      by_cases cap3 : p < 240
      · left
        have v : 174+(p-174) = p := by omega
        have h := cover3 ⟨p-174,by omega⟩ (by change (174+(p-174)).Prime; rwa [v])
          (by change 7 < 174+(p-174); rwa [v])
        change 174+(p-174) ∈ b3 at h
        rwa [v] at h
      right
      by_cases cap4 : p < 312
      · left
        have v : 240+(p-240) = p := by omega
        have h := cover4 ⟨p-240,by omega⟩ (by change (240+(p-240)).Prime; rwa [v])
          (by change 7 < 240+(p-240); rwa [v])
        change 240+(p-240) ∈ b4 at h
        rwa [v] at h
      right
      by_cases cap5 : p < 384
      · left
        have v : 312+(p-312) = p := by omega
        have h := cover5 ⟨p-312,by omega⟩ (by change (312+(p-312)).Prime; rwa [v])
          (by change 7 < 312+(p-312); rwa [v])
        change 312+(p-312) ∈ b5 at h
        rwa [v] at h
      right
      by_cases cap6 : p < 458
      · left
        have v : 384+(p-384) = p := by omega
        have h := cover6 ⟨p-384,by omega⟩ (by change (384+(p-384)).Prime; rwa [v])
          (by change 7 < 384+(p-384); rwa [v])
        change 384+(p-384) ∈ b6 at h
        rwa [v] at h
      right
      by_cases cap7 : p < 542
      · left
        have v : 458+(p-458) = p := by omega
        have h := cover7 ⟨p-458,by omega⟩ (by change (458+(p-458)).Prime; rwa [v])
          (by change 7 < 458+(p-458); rwa [v])
        change 458+(p-458) ∈ b7 at h
        rwa [v] at h
      right
      have v : 542+(p-542) = p := by omega
      have h := cover8 ⟨p-542,by omega⟩ (by change (542+(p-542)).Prime; rwa [v])
        (by change 7 < 542+(p-542); rwa [v])
      change 542+(p-542) ∈ b8 at h
      rwa [v] at h
    · rintro (h | h | h | h | h | h | h | h | h)
      · exact safe0 p h
      · exact safe1 p h
      · exact safe2 p h
      · exact safe3 p h
      · exact safe4 p h
      · exact safe5 p h
      · exact safe6 p h
      · exact safe7 p h
      · exact safe8 p h
  have dis0 : Disjoint b0 (b1 ∪ (b2 ∪ (b3 ∪ (b4 ∪ (b5 ∪ (b6 ∪ (b7 ∪ b8))))))) := by decide +kernel
  have dis1 : Disjoint b1 (b2 ∪ (b3 ∪ (b4 ∪ (b5 ∪ (b6 ∪ (b7 ∪ b8)))))) := by decide +kernel
  have dis2 : Disjoint b2 (b3 ∪ (b4 ∪ (b5 ∪ (b6 ∪ (b7 ∪ b8))))) := by decide +kernel
  have dis3 : Disjoint b3 (b4 ∪ (b5 ∪ (b6 ∪ (b7 ∪ b8)))) := by decide +kernel
  have dis4 : Disjoint b4 (b5 ∪ (b6 ∪ (b7 ∪ b8))) := by decide +kernel
  have dis5 : Disjoint b5 (b6 ∪ (b7 ∪ b8)) := by decide +kernel
  have dis6 : Disjoint b6 (b7 ∪ b8) := by decide +kernel
  have dis7 : Disjoint b7 b8 := by decide +kernel
  simp only [blocks,prod_union dis0,prod_union dis1,prod_union dis2,prod_union dis3,prod_union dis4,prod_union dis5,prod_union dis6,prod_union dis7]
  have pair {a b A B : ℚ} (p : 0 ≤ a ∧ a ≤ A) (q : 0 ≤ b ∧ b ≤ B) :
      0 ≤ a*b ∧ a*b ≤ A*B := ⟨mul_nonneg p.1 q.1,mul_le_mul p.2 q.2 q.1 (p.1.trans p.2)⟩
  have b0h0 : 0 ≤ (∏ q ∈ b0, (1+addend q/(q:ℚ))) ∧ (∏ q ∈ b0, (1+addend q/(q:ℚ))) ≤ 103143657/100000000 := by decide +kernel
  have b0h1 : 0 ≤ (∏ q ∈ b0, (1+addend q)) ∧ (∏ q ∈ b0, (1+addend q)) ≤ 172580898/100000000 := by decide +kernel
  have b1h0 : 0 ≤ (∏ q ∈ b1, (1+addend q/(q:ℚ))) ∧ (∏ q ∈ b1, (1+addend q/(q:ℚ))) ≤ 100203893/100000000 := by decide +kernel
  have b1h1 : 0 ≤ (∏ q ∈ b1, (1+addend q)) ∧ (∏ q ∈ b1, (1+addend q)) ≤ 116677172/100000000 := by decide +kernel
  have b2h0 : 0 ≤ (∏ q ∈ b2, (1+addend q/(q:ℚ))) ∧ (∏ q ∈ b2, (1+addend q/(q:ℚ))) ≤ 100063373/100000000 := by decide +kernel
  have b2h1 : 0 ≤ (∏ q ∈ b2, (1+addend q)) ∧ (∏ q ∈ b2, (1+addend q)) ≤ 109042713/100000000 := by decide +kernel
  have b3h0 : 0 ≤ (∏ q ∈ b3, (1+addend q/(q:ℚ))) ∧ (∏ q ∈ b3, (1+addend q/(q:ℚ))) ≤ 100028684/100000000 := by decide +kernel
  have b3h1 : 0 ≤ (∏ q ∈ b3, (1+addend q)) ∧ (∏ q ∈ b3, (1+addend q)) ≤ 106027446/100000000 := by decide +kernel
  have b4h0 : 0 ≤ (∏ q ∈ b4, (1+addend q/(q:ℚ))) ∧ (∏ q ∈ b4, (1+addend q/(q:ℚ))) ≤ 100016211/100000000 := by decide +kernel
  have b4h1 : 0 ≤ (∏ q ∈ b4, (1+addend q)) ∧ (∏ q ∈ b4, (1+addend q)) ≤ 104504920/100000000 := by decide +kernel
  have b5h0 : 0 ≤ (∏ q ∈ b5, (1+addend q/(q:ℚ))) ∧ (∏ q ∈ b5, (1+addend q/(q:ℚ))) ≤ 100009936/100000000 := by decide +kernel
  have b5h1 : 0 ≤ (∏ q ∈ b5, (1+addend q)) ∧ (∏ q ∈ b5, (1+addend q)) ≤ 103510932/100000000 := by decide +kernel
  have b6h0 : 0 ≤ (∏ q ∈ b6, (1+addend q/(q:ℚ))) ∧ (∏ q ∈ b6, (1+addend q/(q:ℚ))) ≤ 100006757/100000000 := by decide +kernel
  have b6h1 : 0 ≤ (∏ q ∈ b6, (1+addend q)) ∧ (∏ q ∈ b6, (1+addend q)) ≤ 102888062/100000000 := by decide +kernel
  have b7h0 : 0 ≤ (∏ q ∈ b7, (1+addend q/(q:ℚ))) ∧ (∏ q ∈ b7, (1+addend q/(q:ℚ))) ≤ 100004947/100000000 := by decide +kernel
  have b7h1 : 0 ≤ (∏ q ∈ b7, (1+addend q)) ∧ (∏ q ∈ b7, (1+addend q)) ≤ 102465769/100000000 := by decide +kernel
  have b8h0 : 0 ≤ (∏ q ∈ b8, (1+addend q/(q:ℚ))) ∧ (∏ q ∈ b8, (1+addend q/(q:ℚ))) ≤ 100002751/100000000 := by decide +kernel
  have b8h1 : 0 ≤ (∏ q ∈ b8, (1+addend q)) ∧ (∏ q ∈ b8, (1+addend q)) ≤ 101586664/100000000 := by decide +kernel
  constructor
  · exact (pair b0h0 (pair b1h0 (pair b2h0 (pair b3h0 (pair b4h0 (pair b5h0 (pair b6h0 (pair b7h0 b8h0)))))))).2.trans (by decide +kernel)
  · exact (pair b0h1 (pair b1h1 (pair b2h1 (pair b3h1 (pair b4h1 (pair b5h1 (pair b6h1 (pair b7h1 b8h1)))))))).2.trans (by decide +kernel)

theorem product_medium (v : ℕ) (hv : 0 < v) (hr : v ≤ 104060400)
    (hc : v.Coprime 210) :
    (∏ p ∈ v.primeFactors, ratio p) ≤ (1004/1000)*(∏ p ∈ medium, localFactor p v) := by
  let T := v.primeFactors.filter (fun p => p < 601)
  have eq : medium.filter (fun p => p ∣ v) = T := by
    ext p
    simp only [medium,T,mem_filter,mem_range,Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨less,big,pr⟩,pv⟩
      exact ⟨⟨pr,pv,hv.ne'⟩,less⟩
    · rintro ⟨⟨pr,pv,_⟩,less⟩
      have big : 7 < p := by
        by_contra! little
        have finite : ∀ k : Fin 8, k.val.Prime → k.val ∣ 210 := by decide +kernel
        have pd := finite ⟨p,by omega⟩ pr
        exact pr.not_dvd_one (hc ▸ Nat.dvd_gcd pv pd)
      exact ⟨⟨less,big,pr⟩,pv⟩
  have eqp : (∏ p ∈ medium, localFactor p v) = ∏ p ∈ T, ratio p := by
    rw [←eq,prod_filter]
    rfl
  rw [eqp,show (∏ p ∈ v.primeFactors, ratio p) =
    (∏ p ∈ T, ratio p) * ∏ p ∈ v.primeFactors.filter (fun p => 601 ≤ p), ratio p from
      (by simpa only [T,not_lt] using (prod_filter_mul_prod_filter_not v.primeFactors (fun p => p<601) ratio).symm),
    mul_comm]
  apply mul_le_mul_of_nonneg_right (medium_tail v hv hr)
  apply prod_nonneg
  intro p hp
  exact add_nonneg zero_le_one (tag_nonneg (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1))

private def mediumScale (d : ℕ) : ℚ := (1004/1000)*weightQ 1 d/(d:ℚ)^2*
  ((4/35)*(1035/1000)+(4*(d:ℚ)/100000)*(27/10))

private theorem medium_class (R K d : ℕ) (hlo : 100000 ≤ R) (hhi : R ≤ 104060400)
    (hd : d ∈ (210:ℕ).divisors) :
    massQ R K 1 d ≤ (R:ℚ)^2*mediumScale d := by
  let T := (priceSupport R K).filter fun u => u.gcd 210 = d
  have hdiv := (Nat.mem_divisors.mp hd).1
  have hd0 := Nat.pos_of_dvd_of_pos hdiv (by decide)
  have dh : (0:ℚ) < d := by exact_mod_cast hd0
  have rmin : (100000:ℚ) ≤ R := by exact_mod_cast hlo
  have shape (u : ℕ) (hu : u ∈ T) : d ∣ u ∧ u < R ∧ (u/d).Coprime 210 ∧ Squarefree u := by
    obtain ⟨hs,hh⟩ := mem_filter.mp hu
    obtain ⟨hR,_,hsf,_⟩ := mem_filter.mp hs
    rw [←hh]
    exact ⟨Nat.gcd_dvd_left ..,mem_range.mp hR,Nat.coprime_div_gcd_of_squarefree hsf (by decide),hsf⟩
  let W := (1004/1000:ℚ)*weightQ 1 d/d
  have hW : 0 ≤ W := div_nonneg (mul_nonneg (by norm_num) (weight_pos _)) dh.le
  have point (u : ℕ) (hu : u ∈ T) : weightQ 1 u ≤ W*((u:ℚ)*∏ p ∈ medium, localFactor p (u/d)) := by
    obtain ⟨dv,hr,hc,hs⟩ := shape u hu
    have eq := Nat.mul_div_cancel' dv
    have pos := Nat.div_pos (Nat.le_of_dvd hs.ne_zero.bot_lt dv) hd0
    have fit := product_medium (u/d) pos ((Nat.div_le_self ..).trans (hr.le.trans hhi)) hc
    have sq : Squarefree (d*(u/d)) := by rwa [eq]
    have hf := split_factor hdiv sq hc
    rw [eq] at hf
    have cast : (d:ℚ)*((u/d:ℕ):ℚ) = u := by exact_mod_cast eq
    rw [hf]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left fit (Nat.cast_nonneg _)) (weight_pos _)).trans_eq ?_
    dsimp [W]; rw [←cast]; field_simp <;> ring
  have B := prime_product_sum medium T d R (fun q hq => (mem_filter.mp hq).2.2) hd0 (fun u hu =>
    ⟨(shape u hu).1,(shape u hu).2.1,(shape u hu).2.2.1⟩)
  have hrem : 4*(R:ℚ)*(27/10) ≤ (R:ℚ)^2*(4/100000)*(27/10) := by
    nlinarith only [mul_le_mul_of_nonneg_right rmin (Nat.cast_nonneg (α := ℚ) R)]
  have B' := B.trans (add_le_add
    (mul_le_mul_of_nonneg_left medium_facts.1 (by positivity : 0 ≤ (4/35)*(R:ℚ)^2/d))
    ((mul_le_mul_of_nonneg_left medium_facts.2 (by positivity : 0 ≤ (54/35)*(R:ℚ))).trans
      ((show (54/35)*(R:ℚ)*(27/10) ≤ 4*R*(27/10) by linarith only [Nat.cast_nonneg (α := ℚ) R]).trans hrem)))
  calc
    _ ≤ ∑ u ∈ T, W*((u:ℚ)*∏ p ∈ medium, localFactor p (u/d)) := sum_le_sum point
    _ = _ := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left B' hW
    _ = _ := by dsimp [W,mediumScale]; field_simp <;> ring
private theorem medium_matrix : (∑ d ∈ (210:ℕ).divisors, ∑ e ∈ (210:ℕ).divisors,
    mediumScale d*mediumScale e*kernel d e) ≤ 224/1000 := by decide +kernel

private theorem medium_price (R K : ℕ) (hl : 100000 ≤ R) (hh : R ≤ 104060400) :
    wheelPrice R K 1 ≤ (224/1000)*(R:ℚ)^4 := by
  let S := (210:ℕ).divisors
  have cub (d : ℕ) (hd : d ∈ S) : massQ R K 1 d ≤ (R:ℚ)^2*mediumScale d :=
    medium_class R K d hl hh hd
  have wc (d : ℕ) : 0 ≤ mediumScale d := by
    unfold mediumScale
    have hx := weight_pos d
    positivity
  have wm (d : ℕ) : 0 ≤ massQ R K 1 d := sum_nonneg (fun i _ => weight_pos i)
  have kg (d e : ℕ) : 0 ≤ kernel d e := by
    apply prod_nonneg; intro p hp
    have h : (2:ℚ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    unfold discountQ
    exact div_nonneg (add_nonneg zero_le_one (mul_nonneg (by linarith) (by positivity))) (sq_nonneg _)
  calc
    _ ≤ ∑ d ∈ S, ∑ e ∈ S, (R:ℚ)^4*(mediumScale d*mediumScale e*kernel d e) := by
      apply sum_le_sum; intro d hd
      apply sum_le_sum; intro e he
      have h := mul_le_mul_of_nonneg_right (mul_le_mul (cub d hd) (cub e he)
        (wm e) (mul_nonneg (sq_nonneg _) (wc d))) (kg d e)
      exact h.trans_eq (by ring)
    _ = (R:ℚ)^4*(∑ d ∈ S, ∑ e ∈ S, mediumScale d*mediumScale e*kernel d e) := by simp only [mul_sum]
    _ ≤ _ := (mul_le_mul_of_nonneg_left medium_matrix (by positivity : 0 ≤ (R:ℚ)^4)).trans_eq (mul_comm ..)

/-- A first absolute moment for every strict cutoff and each integer radius in the certified range. -/
theorem moment_cap_224 (R : ℕ) (C : ℝ) (hlo : 100000 ≤ R) (hhi : R ≤ 104060400) :
    let S := gramSupport (R:ℝ) C
    (gram S)^2 * (∑ m ∈ lcmSupport S, (m:ℝ) * |lcmCoeff S (selbergCoeff S) m|) ≤
      (224/1000)*(R:ℝ)^4 := by
  dsimp only
  have h := signed_moments_price (R:ℝ) C (by exact_mod_cast (show 1 < R by omega)) 1 (by decide)
  simp only [pow_one,Nat.ceil_natCast] at h
  refine h.trans ?_
  have hcast := (Rat.cast_le (K := ℝ)).mpr (medium_price R ⌈C⌉₊ hlo hhi)
  push_cast at hcast
  exact hcast

#print axioms moment_cap_224
end LegendreP2.Proofs.K2.FiniteMomentA

namespace LegendreP2.Proofs.K2.PrimeMassA
open LegendreP2.Proofs.H25
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000
set_option Elab.async false

/-- One unit of the reciprocal ledger represents 10⁻⁷. -/
private def units (p : ℕ) : ℕ := 10000000 / p + 1

/-- Number and upward-rounded reciprocal mass of primes strictly below an endpoint. -/
private def massPrefix (n : ℕ) : ℕ × ℕ :=
  if n ≤ 881 then
    if n ≤ 383 then
      if n ≤ 163 then
        if n ≤ 67 then
          if n ≤ 29 then
            if n ≤ 11 then
              if n ≤ 5 then
                if n ≤ 3 then if n ≤ 2 then (0,0) else (1,5000001) else (2,8333335)
              else
                if n ≤ 7 then (3,10333336) else (4,11761908)
            else
              if n ≤ 19 then
                if n ≤ 17 then if n ≤ 13 then (5,12670999) else (6,13440230) else (7,14028466)
              else
                if n ≤ 23 then (8,14554782) else (9,14989565)
          else
            if n ≤ 47 then
              if n ≤ 41 then
                if n ≤ 37 then if n ≤ 31 then (10,15334393) else (11,15656974) else (12,15927245)
              else
                if n ≤ 43 then (13,16171148) else (14,16403707)
            else
              if n ≤ 59 then
                if n ≤ 53 then (15,16616473) else (16,16805153)
              else
                if n ≤ 61 then (17,16974645) else (18,17138580)
        else
          if n ≤ 109 then
            if n ≤ 89 then
              if n ≤ 79 then
                if n ≤ 73 then if n ≤ 71 then (19,17287834) else (20,17428680) else (21,17565667)
              else
                if n ≤ 83 then (22,17692250) else (23,17812732)
            else
              if n ≤ 103 then
                if n ≤ 101 then if n ≤ 97 then (24,17925092) else (25,18028185) else (26,18127195)
              else
                if n ≤ 107 then (27,18224283) else (28,18317741)
          else
            if n ≤ 139 then
              if n ≤ 131 then
                if n ≤ 127 then if n ≤ 113 then (29,18409485) else (30,18497981) else (31,18576722)
              else
                if n ≤ 137 then (32,18653058) else (33,18726051)
            else
              if n ≤ 151 then
                if n ≤ 149 then (34,18797994) else (35,18865109)
              else
                if n ≤ 157 then (36,18931335) else (37,18995030)
      else
        if n ≤ 269 then
          if n ≤ 223 then
            if n ≤ 191 then
              if n ≤ 179 then
                if n ≤ 173 then if n ≤ 167 then (38,19056380) else (39,19116261) else (40,19174065)
              else
                if n ≤ 181 then (41,19229931) else (42,19285180)
            else
              if n ≤ 199 then
                if n ≤ 197 then if n ≤ 193 then (43,19337537) else (44,19389351) else (45,19440113)
              else
                if n ≤ 211 then (46,19490365) else (47,19537759)
          else
            if n ≤ 241 then
              if n ≤ 233 then
                if n ≤ 229 then if n ≤ 227 then (48,19582603) else (49,19626656) else (50,19670325)
              else
                if n ≤ 239 then (51,19713244) else (52,19755086)
            else
              if n ≤ 257 then
                if n ≤ 251 then (53,19796580) else (54,19836421)
              else
                if n ≤ 263 then (55,19875332) else (56,19913355)
        else
          if n ≤ 331 then
            if n ≤ 293 then
              if n ≤ 281 then
                if n ≤ 277 then if n ≤ 271 then (57,19950530) else (58,19987431) else (59,20023533)
              else
                if n ≤ 283 then (60,20059121) else (61,20094457)
            else
              if n ≤ 313 then
                if n ≤ 311 then if n ≤ 307 then (62,20128587) else (63,20161161) else (64,20193316)
              else
                if n ≤ 317 then (65,20225265) else (66,20256811)
          else
            if n ≤ 359 then
              if n ≤ 349 then
                if n ≤ 347 then if n ≤ 337 then (67,20287023) else (68,20316697) else (69,20345516)
              else
                if n ≤ 353 then (70,20374170) else (71,20402499)
            else
              if n ≤ 373 then
                if n ≤ 367 then (72,20430355) else (73,20457603)
              else
                if n ≤ 379 then (74,20484413) else (75,20510799)
    else
      if n ≤ 619 then
        if n ≤ 499 then
          if n ≤ 443 then
            if n ≤ 419 then
              if n ≤ 401 then
                if n ≤ 397 then if n ≤ 389 then (76,20536909) else (77,20562616) else (78,20587805)
              else
                if n ≤ 409 then (79,20612743) else (80,20637193)
            else
              if n ≤ 433 then
                if n ≤ 431 then if n ≤ 421 then (81,20661060) else (82,20684813) else (83,20708015)
              else
                if n ≤ 439 then (84,20731110) else (85,20753890)
          else
            if n ≤ 467 then
              if n ≤ 461 then
                if n ≤ 457 then if n ≤ 449 then (86,20776464) else (87,20798736) else (88,20820618)
              else
                if n ≤ 463 then (89,20842310) else (90,20863909)
            else
              if n ≤ 487 then
                if n ≤ 479 then (91,20885323) else (92,20906200)
              else
                if n ≤ 491 then (93,20926734) else (94,20947101)
        else
          if n ≤ 571 then
            if n ≤ 541 then
              if n ≤ 521 then
                if n ≤ 509 then if n ≤ 503 then (95,20967142) else (96,20987023) else (97,21006670)
              else
                if n ≤ 523 then (98,21025864) else (99,21044985)
            else
              if n ≤ 563 then
                if n ≤ 557 then if n ≤ 547 then (100,21063470) else (101,21081752) else (102,21099706)
              else
                if n ≤ 569 then (103,21117468) else (104,21135043)
          else
            if n ≤ 601 then
              if n ≤ 593 then
                if n ≤ 587 then if n ≤ 577 then (105,21152557) else (106,21169889) else (107,21186925)
              else
                if n ≤ 599 then (108,21203789) else (109,21220484)
            else
              if n ≤ 613 then
                if n ≤ 607 then (110,21237123) else (111,21253598)
              else
                if n ≤ 617 then (112,21269912) else (113,21286120)
      else
        if n ≤ 751 then
          if n ≤ 683 then
            if n ≤ 653 then
              if n ≤ 643 then
                if n ≤ 641 then if n ≤ 631 then (114,21302276) else (115,21318124) else (116,21333725)
              else
                if n ≤ 647 then (117,21349278) else (118,21364734)
            else
              if n ≤ 673 then
                if n ≤ 661 then if n ≤ 659 then (119,21380048) else (120,21395223) else (121,21410352)
              else
                if n ≤ 677 then (122,21425211) else (123,21439983)
          else
            if n ≤ 727 then
              if n ≤ 709 then
                if n ≤ 701 then if n ≤ 691 then (124,21454625) else (125,21469097) else (126,21483363)
              else
                if n ≤ 719 then (127,21497468) else (128,21511377)
            else
              if n ≤ 739 then
                if n ≤ 733 then (129,21525133) else (130,21538776)
              else
                if n ≤ 743 then (131,21552308) else (132,21565767)
        else
          if n ≤ 823 then
            if n ≤ 787 then
              if n ≤ 769 then
                if n ≤ 761 then if n ≤ 757 then (133,21579083) else (134,21592294) else (135,21605435)
              else
                if n ≤ 773 then (136,21618439) else (137,21631376)
            else
              if n ≤ 811 then
                if n ≤ 809 then if n ≤ 797 then (138,21644083) else (139,21656631) else (140,21668992)
              else
                if n ≤ 821 then (141,21681323) else (142,21693504)
          else
            if n ≤ 857 then
              if n ≤ 839 then
                if n ≤ 829 then if n ≤ 827 then (143,21705655) else (144,21717747) else (145,21729810)
              else
                if n ≤ 853 then (146,21741729) else (147,21753453)
            else
              if n ≤ 863 then
                if n ≤ 859 then (148,21765122) else (149,21776764)
              else
                if n ≤ 877 then (150,21788352) else (151,21799755)
  else
    if n ≤ 1439 then
      if n ≤ 1151 then
        if n ≤ 1019 then
          if n ≤ 953 then
            if n ≤ 919 then
              if n ≤ 907 then
                if n ≤ 887 then if n ≤ 883 then (152,21811106) else (153,21822432) else (154,21833706)
              else
                if n ≤ 911 then (155,21844732) else (156,21855709)
            else
              if n ≤ 941 then
                if n ≤ 937 then if n ≤ 929 then (157,21866591) else (158,21877356) else (159,21888029)
              else
                if n ≤ 947 then (160,21898656) else (161,21909216)
          else
            if n ≤ 991 then
              if n ≤ 977 then
                if n ≤ 971 then if n ≤ 967 then (162,21919710) else (163,21930052) else (164,21940351)
              else
                if n ≤ 983 then (165,21950587) else (166,21960760)
            else
              if n ≤ 1009 then
                if n ≤ 997 then (167,21970851) else (168,21980882)
              else
                if n ≤ 1013 then (169,21990793) else (170,22000665)
        else
          if n ≤ 1087 then
            if n ≤ 1049 then
              if n ≤ 1033 then
                if n ≤ 1031 then if n ≤ 1021 then (171,22010479) else (172,22020274) else (173,22029974)
              else
                if n ≤ 1039 then (174,22039655) else (175,22049280)
            else
              if n ≤ 1063 then
                if n ≤ 1061 then if n ≤ 1051 then (176,22058813) else (177,22068328) else (178,22077754)
              else
                if n ≤ 1069 then (179,22087162) else (180,22096517)
          else
            if n ≤ 1109 then
              if n ≤ 1097 then
                if n ≤ 1093 then if n ≤ 1091 then (181,22105717) else (182,22114883) else (183,22124033)
              else
                if n ≤ 1103 then (184,22133149) else (185,22142216)
            else
              if n ≤ 1123 then
                if n ≤ 1117 then (186,22151234) else (187,22160187)
              else
                if n ≤ 1129 then (188,22169092) else (189,22177950)
      else
        if n ≤ 1289 then
          if n ≤ 1223 then
            if n ≤ 1187 then
              if n ≤ 1171 then
                if n ≤ 1163 then if n ≤ 1153 then (190,22186639) else (191,22195313) else (192,22203912)
              else
                if n ≤ 1181 then (193,22212452) else (194,22220920)
            else
              if n ≤ 1213 then
                if n ≤ 1201 then if n ≤ 1193 then (195,22229345) else (196,22237728) else (197,22246055)
              else
                if n ≤ 1217 then (198,22254300) else (199,22262517)
          else
            if n ≤ 1259 then
              if n ≤ 1237 then
                if n ≤ 1231 then if n ≤ 1229 then (200,22270694) else (201,22278831) else (202,22286955)
              else
                if n ≤ 1249 then (203,22295040) else (204,22303047)
            else
              if n ≤ 1279 then
                if n ≤ 1277 then (205,22310990) else (206,22318821)
              else
                if n ≤ 1283 then (207,22326640) else (208,22334435)
        else
          if n ≤ 1367 then
            if n ≤ 1307 then
              if n ≤ 1301 then
                if n ≤ 1297 then if n ≤ 1291 then (209,22342193) else (210,22349939) else (211,22357650)
              else
                if n ≤ 1303 then (212,22365337) else (213,22373012)
            else
              if n ≤ 1327 then
                if n ≤ 1321 then if n ≤ 1319 then (214,22380664) else (215,22388246) else (216,22395817)
              else
                if n ≤ 1361 then (217,22403353) else (218,22410701)
          else
            if n ≤ 1423 then
              if n ≤ 1399 then
                if n ≤ 1381 then if n ≤ 1373 then (219,22418017) else (220,22425301) else (221,22432543)
              else
                if n ≤ 1409 then (222,22439691) else (223,22446789)
            else
              if n ≤ 1429 then
                if n ≤ 1427 then (224,22453817) else (225,22460825)
              else
                if n ≤ 1433 then (226,22467823) else (227,22474802)
    else
      if n ≤ 1699 then
        if n ≤ 1567 then
          if n ≤ 1493 then
            if n ≤ 1471 then
              if n ≤ 1453 then
                if n ≤ 1451 then if n ≤ 1447 then (228,22481752) else (229,22488663) else (230,22495555)
              else
                if n ≤ 1459 then (231,22502438) else (232,22509293)
            else
              if n ≤ 1487 then
                if n ≤ 1483 then if n ≤ 1481 then (233,22516092) else (234,22522845) else (235,22529589)
              else
                if n ≤ 1489 then (236,22536314) else (237,22543030)
          else
            if n ≤ 1543 then
              if n ≤ 1523 then
                if n ≤ 1511 then if n ≤ 1499 then (238,22549728) else (239,22556400) else (240,22563019)
              else
                if n ≤ 1531 then (241,22569585) else (242,22576117)
            else
              if n ≤ 1553 then
                if n ≤ 1549 then (243,22582598) else (244,22589054)
              else
                if n ≤ 1559 then (245,22595494) else (246,22601909)
        else
          if n ≤ 1621 then
            if n ≤ 1601 then
              if n ≤ 1583 then
                if n ≤ 1579 then if n ≤ 1571 then (247,22608291) else (248,22614657) else (249,22620991)
              else
                if n ≤ 1597 then (250,22627309) else (251,22633571)
            else
              if n ≤ 1613 then
                if n ≤ 1609 then if n ≤ 1607 then (252,22639818) else (253,22646041) else (254,22652257)
              else
                if n ≤ 1619 then (255,22658457) else (256,22664634)
          else
            if n ≤ 1667 then
              if n ≤ 1657 then
                if n ≤ 1637 then if n ≤ 1627 then (257,22670804) else (258,22676951) else (259,22683060)
              else
                if n ≤ 1663 then (260,22689096) else (261,22695110)
            else
              if n ≤ 1693 then
                if n ≤ 1669 then (262,22701109) else (263,22707101)
              else
                if n ≤ 1697 then (264,22713008) else (265,22718901)
      else
        if n ≤ 1867 then
          if n ≤ 1783 then
            if n ≤ 1741 then
              if n ≤ 1723 then
                if n ≤ 1721 then if n ≤ 1709 then (266,22724787) else (267,22730639) else (268,22736450)
              else
                if n ≤ 1733 then (269,22742254) else (270,22748025)
            else
              if n ≤ 1759 then
                if n ≤ 1753 then if n ≤ 1747 then (271,22753769) else (272,22759494) else (273,22765199)
              else
                if n ≤ 1777 then (274,22770885) else (275,22776513)
          else
            if n ≤ 1823 then
              if n ≤ 1801 then
                if n ≤ 1789 then if n ≤ 1787 then (276,22782122) else (277,22787718) else (278,22793308)
              else
                if n ≤ 1811 then (279,22798861) else (280,22804383)
            else
              if n ≤ 1847 then
                if n ≤ 1831 then (281,22809869) else (282,22815331)
              else
                if n ≤ 1861 then (283,22820746) else (284,22826120)
        else
          if n ≤ 1933 then
            if n ≤ 1889 then
              if n ≤ 1877 then
                if n ≤ 1873 then if n ≤ 1871 then (285,22831477) else (286,22836822) else (287,22842162)
              else
                if n ≤ 1879 then (288,22847490) else (289,22852812)
            else
              if n ≤ 1913 then
                if n ≤ 1907 then if n ≤ 1901 then (290,22858106) else (291,22863367) else (292,22868611)
              else
                if n ≤ 1931 then (293,22873839) else (294,22879018)
          else
            if n ≤ 1987 then
              if n ≤ 1973 then
                if n ≤ 1951 then if n ≤ 1949 then (295,22884192) else (296,22889323) else (297,22894449)
              else
                if n ≤ 1979 then (298,22899518) else (299,22904572)
            else
              if n ≤ 1997 then
                if n ≤ 1993 then (300,22909605) else (301,22914623)
              else
                if n ≤ 1999 then (302,22919631) else (303,22924634)

private def goodStep (p : ℕ) : Prop :=
  massPrefix (p+1) = if p.Prime then ((massPrefix p).1+1,(massPrefix p).2+units p) else massPrefix p

private instance (p : ℕ) : Decidable (goodStep p) := by unfold goodStep; infer_instance
private theorem block0 : ∀ k : Fin 32, goodStep (0+k.val) := by decide +kernel
private theorem block32 : ∀ k : Fin 32, goodStep (32+k.val) := by decide +kernel
private theorem block64 : ∀ k : Fin 32, goodStep (64+k.val) := by decide +kernel
private theorem block96 : ∀ k : Fin 32, goodStep (96+k.val) := by decide +kernel
private theorem block128 : ∀ k : Fin 32, goodStep (128+k.val) := by decide +kernel
private theorem block160 : ∀ k : Fin 32, goodStep (160+k.val) := by decide +kernel
private theorem block192 : ∀ k : Fin 32, goodStep (192+k.val) := by decide +kernel
private theorem block224 : ∀ k : Fin 32, goodStep (224+k.val) := by decide +kernel
private theorem block256 : ∀ k : Fin 32, goodStep (256+k.val) := by decide +kernel
private theorem block288 : ∀ k : Fin 32, goodStep (288+k.val) := by decide +kernel
private theorem block320 : ∀ k : Fin 32, goodStep (320+k.val) := by decide +kernel
private theorem block352 : ∀ k : Fin 32, goodStep (352+k.val) := by decide +kernel
private theorem block384 : ∀ k : Fin 32, goodStep (384+k.val) := by decide +kernel
private theorem block416 : ∀ k : Fin 32, goodStep (416+k.val) := by decide +kernel
private theorem block448 : ∀ k : Fin 32, goodStep (448+k.val) := by decide +kernel
private theorem block480 : ∀ k : Fin 32, goodStep (480+k.val) := by decide +kernel
private theorem block512 : ∀ k : Fin 32, goodStep (512+k.val) := by decide +kernel
private theorem block544 : ∀ k : Fin 32, goodStep (544+k.val) := by decide +kernel
private theorem block576 : ∀ k : Fin 32, goodStep (576+k.val) := by decide +kernel
private theorem block608 : ∀ k : Fin 32, goodStep (608+k.val) := by decide +kernel
private theorem block640 : ∀ k : Fin 32, goodStep (640+k.val) := by decide +kernel
private theorem block672 : ∀ k : Fin 32, goodStep (672+k.val) := by decide +kernel
private theorem block704 : ∀ k : Fin 32, goodStep (704+k.val) := by decide +kernel
private theorem block736 : ∀ k : Fin 32, goodStep (736+k.val) := by decide +kernel
private theorem block768 : ∀ k : Fin 32, goodStep (768+k.val) := by decide +kernel
private theorem block800 : ∀ k : Fin 32, goodStep (800+k.val) := by decide +kernel
private theorem block832 : ∀ k : Fin 32, goodStep (832+k.val) := by decide +kernel
private theorem block864 : ∀ k : Fin 32, goodStep (864+k.val) := by decide +kernel
private theorem block896 : ∀ k : Fin 32, goodStep (896+k.val) := by decide +kernel
private theorem block928 : ∀ k : Fin 32, goodStep (928+k.val) := by decide +kernel
private theorem block960 : ∀ k : Fin 32, goodStep (960+k.val) := by decide +kernel
private theorem block992 : ∀ k : Fin 32, goodStep (992+k.val) := by decide +kernel
private theorem block1024 : ∀ k : Fin 32, goodStep (1024+k.val) := by decide +kernel
private theorem block1056 : ∀ k : Fin 32, goodStep (1056+k.val) := by decide +kernel
private theorem block1088 : ∀ k : Fin 32, goodStep (1088+k.val) := by decide +kernel
private theorem block1120 : ∀ k : Fin 32, goodStep (1120+k.val) := by decide +kernel
private theorem block1152 : ∀ k : Fin 32, goodStep (1152+k.val) := by decide +kernel
private theorem block1184 : ∀ k : Fin 32, goodStep (1184+k.val) := by decide +kernel
private theorem block1216 : ∀ k : Fin 32, goodStep (1216+k.val) := by decide +kernel
private theorem block1248 : ∀ k : Fin 32, goodStep (1248+k.val) := by decide +kernel
private theorem block1280 : ∀ k : Fin 32, goodStep (1280+k.val) := by decide +kernel
private theorem block1312 : ∀ k : Fin 32, goodStep (1312+k.val) := by decide +kernel
private theorem block1344 : ∀ k : Fin 32, goodStep (1344+k.val) := by decide +kernel
private theorem block1376 : ∀ k : Fin 32, goodStep (1376+k.val) := by decide +kernel
private theorem block1408 : ∀ k : Fin 32, goodStep (1408+k.val) := by decide +kernel
private theorem block1440 : ∀ k : Fin 32, goodStep (1440+k.val) := by decide +kernel
private theorem block1472 : ∀ k : Fin 32, goodStep (1472+k.val) := by decide +kernel
private theorem block1504 : ∀ k : Fin 32, goodStep (1504+k.val) := by decide +kernel
private theorem block1536 : ∀ k : Fin 32, goodStep (1536+k.val) := by decide +kernel
private theorem block1568 : ∀ k : Fin 32, goodStep (1568+k.val) := by decide +kernel
private theorem block1600 : ∀ k : Fin 32, goodStep (1600+k.val) := by decide +kernel
private theorem block1632 : ∀ k : Fin 32, goodStep (1632+k.val) := by decide +kernel
private theorem block1664 : ∀ k : Fin 32, goodStep (1664+k.val) := by decide +kernel
private theorem block1696 : ∀ k : Fin 32, goodStep (1696+k.val) := by decide +kernel
private theorem block1728 : ∀ k : Fin 32, goodStep (1728+k.val) := by decide +kernel
private theorem block1760 : ∀ k : Fin 32, goodStep (1760+k.val) := by decide +kernel
private theorem block1792 : ∀ k : Fin 32, goodStep (1792+k.val) := by decide +kernel
private theorem block1824 : ∀ k : Fin 32, goodStep (1824+k.val) := by decide +kernel
private theorem block1856 : ∀ k : Fin 32, goodStep (1856+k.val) := by decide +kernel
private theorem block1888 : ∀ k : Fin 32, goodStep (1888+k.val) := by decide +kernel
private theorem block1920 : ∀ k : Fin 32, goodStep (1920+k.val) := by decide +kernel
private theorem block1952 : ∀ k : Fin 32, goodStep (1952+k.val) := by decide +kernel
private theorem block1984 : ∀ k : Fin 16, goodStep (1984+k.val) := by decide +kernel

private theorem step (n : ℕ) (hn : n < 2000) : goodStep n := by
  by_cases h0 : n < 32
  · simpa only [show 0+(n-0) = n by omega] using block0 ⟨n-0,by omega⟩
  by_cases h32 : n < 64
  · simpa only [show 32+(n-32) = n by omega] using block32 ⟨n-32,by omega⟩
  by_cases h64 : n < 96
  · simpa only [show 64+(n-64) = n by omega] using block64 ⟨n-64,by omega⟩
  by_cases h96 : n < 128
  · simpa only [show 96+(n-96) = n by omega] using block96 ⟨n-96,by omega⟩
  by_cases h128 : n < 160
  · simpa only [show 128+(n-128) = n by omega] using block128 ⟨n-128,by omega⟩
  by_cases h160 : n < 192
  · simpa only [show 160+(n-160) = n by omega] using block160 ⟨n-160,by omega⟩
  by_cases h192 : n < 224
  · simpa only [show 192+(n-192) = n by omega] using block192 ⟨n-192,by omega⟩
  by_cases h224 : n < 256
  · simpa only [show 224+(n-224) = n by omega] using block224 ⟨n-224,by omega⟩
  by_cases h256 : n < 288
  · simpa only [show 256+(n-256) = n by omega] using block256 ⟨n-256,by omega⟩
  by_cases h288 : n < 320
  · simpa only [show 288+(n-288) = n by omega] using block288 ⟨n-288,by omega⟩
  by_cases h320 : n < 352
  · simpa only [show 320+(n-320) = n by omega] using block320 ⟨n-320,by omega⟩
  by_cases h352 : n < 384
  · simpa only [show 352+(n-352) = n by omega] using block352 ⟨n-352,by omega⟩
  by_cases h384 : n < 416
  · simpa only [show 384+(n-384) = n by omega] using block384 ⟨n-384,by omega⟩
  by_cases h416 : n < 448
  · simpa only [show 416+(n-416) = n by omega] using block416 ⟨n-416,by omega⟩
  by_cases h448 : n < 480
  · simpa only [show 448+(n-448) = n by omega] using block448 ⟨n-448,by omega⟩
  by_cases h480 : n < 512
  · simpa only [show 480+(n-480) = n by omega] using block480 ⟨n-480,by omega⟩
  by_cases h512 : n < 544
  · simpa only [show 512+(n-512) = n by omega] using block512 ⟨n-512,by omega⟩
  by_cases h544 : n < 576
  · simpa only [show 544+(n-544) = n by omega] using block544 ⟨n-544,by omega⟩
  by_cases h576 : n < 608
  · simpa only [show 576+(n-576) = n by omega] using block576 ⟨n-576,by omega⟩
  by_cases h608 : n < 640
  · simpa only [show 608+(n-608) = n by omega] using block608 ⟨n-608,by omega⟩
  by_cases h640 : n < 672
  · simpa only [show 640+(n-640) = n by omega] using block640 ⟨n-640,by omega⟩
  by_cases h672 : n < 704
  · simpa only [show 672+(n-672) = n by omega] using block672 ⟨n-672,by omega⟩
  by_cases h704 : n < 736
  · simpa only [show 704+(n-704) = n by omega] using block704 ⟨n-704,by omega⟩
  by_cases h736 : n < 768
  · simpa only [show 736+(n-736) = n by omega] using block736 ⟨n-736,by omega⟩
  by_cases h768 : n < 800
  · simpa only [show 768+(n-768) = n by omega] using block768 ⟨n-768,by omega⟩
  by_cases h800 : n < 832
  · simpa only [show 800+(n-800) = n by omega] using block800 ⟨n-800,by omega⟩
  by_cases h832 : n < 864
  · simpa only [show 832+(n-832) = n by omega] using block832 ⟨n-832,by omega⟩
  by_cases h864 : n < 896
  · simpa only [show 864+(n-864) = n by omega] using block864 ⟨n-864,by omega⟩
  by_cases h896 : n < 928
  · simpa only [show 896+(n-896) = n by omega] using block896 ⟨n-896,by omega⟩
  by_cases h928 : n < 960
  · simpa only [show 928+(n-928) = n by omega] using block928 ⟨n-928,by omega⟩
  by_cases h960 : n < 992
  · simpa only [show 960+(n-960) = n by omega] using block960 ⟨n-960,by omega⟩
  by_cases h992 : n < 1024
  · simpa only [show 992+(n-992) = n by omega] using block992 ⟨n-992,by omega⟩
  by_cases h1024 : n < 1056
  · simpa only [show 1024+(n-1024) = n by omega] using block1024 ⟨n-1024,by omega⟩
  by_cases h1056 : n < 1088
  · simpa only [show 1056+(n-1056) = n by omega] using block1056 ⟨n-1056,by omega⟩
  by_cases h1088 : n < 1120
  · simpa only [show 1088+(n-1088) = n by omega] using block1088 ⟨n-1088,by omega⟩
  by_cases h1120 : n < 1152
  · simpa only [show 1120+(n-1120) = n by omega] using block1120 ⟨n-1120,by omega⟩
  by_cases h1152 : n < 1184
  · simpa only [show 1152+(n-1152) = n by omega] using block1152 ⟨n-1152,by omega⟩
  by_cases h1184 : n < 1216
  · simpa only [show 1184+(n-1184) = n by omega] using block1184 ⟨n-1184,by omega⟩
  by_cases h1216 : n < 1248
  · simpa only [show 1216+(n-1216) = n by omega] using block1216 ⟨n-1216,by omega⟩
  by_cases h1248 : n < 1280
  · simpa only [show 1248+(n-1248) = n by omega] using block1248 ⟨n-1248,by omega⟩
  by_cases h1280 : n < 1312
  · simpa only [show 1280+(n-1280) = n by omega] using block1280 ⟨n-1280,by omega⟩
  by_cases h1312 : n < 1344
  · simpa only [show 1312+(n-1312) = n by omega] using block1312 ⟨n-1312,by omega⟩
  by_cases h1344 : n < 1376
  · simpa only [show 1344+(n-1344) = n by omega] using block1344 ⟨n-1344,by omega⟩
  by_cases h1376 : n < 1408
  · simpa only [show 1376+(n-1376) = n by omega] using block1376 ⟨n-1376,by omega⟩
  by_cases h1408 : n < 1440
  · simpa only [show 1408+(n-1408) = n by omega] using block1408 ⟨n-1408,by omega⟩
  by_cases h1440 : n < 1472
  · simpa only [show 1440+(n-1440) = n by omega] using block1440 ⟨n-1440,by omega⟩
  by_cases h1472 : n < 1504
  · simpa only [show 1472+(n-1472) = n by omega] using block1472 ⟨n-1472,by omega⟩
  by_cases h1504 : n < 1536
  · simpa only [show 1504+(n-1504) = n by omega] using block1504 ⟨n-1504,by omega⟩
  by_cases h1536 : n < 1568
  · simpa only [show 1536+(n-1536) = n by omega] using block1536 ⟨n-1536,by omega⟩
  by_cases h1568 : n < 1600
  · simpa only [show 1568+(n-1568) = n by omega] using block1568 ⟨n-1568,by omega⟩
  by_cases h1600 : n < 1632
  · simpa only [show 1600+(n-1600) = n by omega] using block1600 ⟨n-1600,by omega⟩
  by_cases h1632 : n < 1664
  · simpa only [show 1632+(n-1632) = n by omega] using block1632 ⟨n-1632,by omega⟩
  by_cases h1664 : n < 1696
  · simpa only [show 1664+(n-1664) = n by omega] using block1664 ⟨n-1664,by omega⟩
  by_cases h1696 : n < 1728
  · simpa only [show 1696+(n-1696) = n by omega] using block1696 ⟨n-1696,by omega⟩
  by_cases h1728 : n < 1760
  · simpa only [show 1728+(n-1728) = n by omega] using block1728 ⟨n-1728,by omega⟩
  by_cases h1760 : n < 1792
  · simpa only [show 1760+(n-1760) = n by omega] using block1760 ⟨n-1760,by omega⟩
  by_cases h1792 : n < 1824
  · simpa only [show 1792+(n-1792) = n by omega] using block1792 ⟨n-1792,by omega⟩
  by_cases h1824 : n < 1856
  · simpa only [show 1824+(n-1824) = n by omega] using block1824 ⟨n-1824,by omega⟩
  by_cases h1856 : n < 1888
  · simpa only [show 1856+(n-1856) = n by omega] using block1856 ⟨n-1856,by omega⟩
  by_cases h1888 : n < 1920
  · simpa only [show 1888+(n-1888) = n by omega] using block1888 ⟨n-1888,by omega⟩
  by_cases h1920 : n < 1952
  · simpa only [show 1920+(n-1920) = n by omega] using block1920 ⟨n-1920,by omega⟩
  by_cases h1952 : n < 1984
  · simpa only [show 1952+(n-1952) = n by omega] using block1952 ⟨n-1952,by omega⟩
  simpa only [show 1984+(n-1984) = n by omega] using block1984 ⟨n-1984,by omega⟩

private theorem spec (P : ℕ) (hp : P ≤ 2000) :
    (massPrefix P).1 = P.primesBelow.card ∧ (massPrefix P).2 = ∑ p ∈ P.primesBelow, units p := by
  induction P with
  | zero => decide +kernel
  | succ n ih =>
    have hs := step n (by omega)
    obtain ⟨hc,hw⟩ := ih (by omega)
    unfold goodStep at hs
    rw [Nat.primesBelow_succ]
    by_cases hn : n.Prime
    · simp only [hn,ite_true] at hs ⊢
      rw [hs,card_insert_of_notMem (Nat.notMem_primesBelow n),sum_insert (Nat.notMem_primesBelow n)]
      exact ⟨congrArg (fun x : ℕ => x+1) hc,
        (congrArg (fun x : ℕ => x+units n) hw).trans (Nat.add_comm ..)⟩
    · simp only [hn,ite_false] at hs ⊢
      rw [hs]; exact ⟨hc,hw⟩

/-- Exact number of primes in [m,P) whenever P ≤ 2000. -/
def primeCard (m P : ℕ) : ℕ := (massPrefix P).1-(massPrefix (min m P)).1

/-- Upper reciprocal mass in [m,P), rounded upwards at each prime. -/
def primeRecipCap (m P : ℕ) : ℚ :=
  (((massPrefix P).2-(massPrefix (min m P)).2 : ℕ):ℚ)/10000000

private theorem window (m P : ℕ) :
    (P.primesBelow.filter (m ≤ ·)) = P.primesBelow \ (min m P).primesBelow := by
  ext p
  simp only [mem_filter,mem_sdiff,Nat.mem_primesBelow,lt_min_iff]
  grind

theorem card_le (m P : ℕ) (hp : P ≤ 2000) :
    (P.primesBelow.filter (m ≤ ·)).card ≤ primeCard m P := by
  unfold primeCard
  rw [window,card_sdiff_of_subset (Nat.primesBelow_mono (min_le_right m P)),
    (spec P hp).1,(spec (min m P) ((min_le_right ..).trans hp)).1]

theorem recip_le (m P : ℕ) (hp : P ≤ 2000) :
    (∑ p ∈ P.primesBelow.filter (m ≤ ·), (1:ℝ)/p) ≤ (primeRecipCap m P : ℝ) := by
  let V := P.primesBelow.filter (m ≤ ·)
  have hsum : ∑ p ∈ V, units p = (massPrefix P).2-(massPrefix (min m P)).2 := by
    rw [(spec P hp).2,(spec (min m P) ((min_le_right ..).trans hp)).2]
    dsimp [V]
    rw [window]
    have h := sum_sdiff (f := units) (Nat.primesBelow_mono (min_le_right m P))
    omega
  have point (p : ℕ) (hm : p ∈ V) : (1:ℝ)/p ≤ (units p:ℝ)/10000000 := by
    have pos := (Nat.mem_primesBelow.mp (mem_filter.mp hm).1).2.pos
    have c : (10000000:ℕ) ≤ p*units p := (Nat.lt_mul_div_succ _ pos).le
    have h : (10000000:ℝ) ≤ (p:ℝ)*(units p:ℝ) := by exact_mod_cast c
    apply (div_le_div_iff₀ (by exact_mod_cast pos) (by norm_num)).mpr
    nlinarith only [h]
  calc
    _ ≤ ∑ p ∈ V, (units p:ℝ)/10000000 := sum_le_sum point
    _ = (primeRecipCap m P:ℝ) := by
      rw [←Finset.sum_div,←Nat.cast_sum,hsum]
      unfold primeRecipCap
      push_cast <;> rfl

#print axioms recip_le
#print axioms card_le
end LegendreP2.Proofs.K2.PrimeMassA
