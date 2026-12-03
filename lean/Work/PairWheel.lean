import LegendreP2.Proofs.H28.FreqGECoprime
import LegendreP2.Proofs.H28.MeanEuler

/-! Factor the two small-prime heads out of the g,e Dirichlet series.
The remaining integers on each side are individually coprime to 210. -/
namespace LegendreP2.Proofs.H28
open Finset
noncomputable section

theorem geHeadCoprime {n d : ℕ} (sq : Squarefree n) (head : n.gcd 210=d) :
    (n/d).Coprime 210 := by
  have dn : d ∣ n := head ▸ Nat.gcd_dvd_left n 210
  have cp : d.Coprime (n/d) := Nat.coprime_of_squarefree_mul (by rwa [Nat.mul_div_cancel' dn])
  have left := Nat.gcd_dvd_left (n/d) 210
  have right := Nat.gcd_dvd_right (n/d) 210
  have divides := Nat.dvd_gcd (left.trans (Nat.div_dvd_of_dvd dn)) right
  rw [head] at divides
  have both := Nat.dvd_gcd divides left
  rw [cp.gcd_eq_one] at both
  exact Nat.eq_one_of_dvd_one both

theorem geClassDirichlet (J T : Finset ℕ) (a : ℝ) (d N : ℕ)
    (ha : 1 < a) (d210 : d ∣ 210)
    (pr : ∀ p ∈ T, p.Prime ∧ p.Coprime 210 ∧ 7 < p ∧ 0 ≤ totientExcess p)
    (members : ∀ n ∈ J, Squarefree n ∧ n.gcd 210=d ∧ n ≤ N) :
    (∑ n ∈ J, (n:ℝ)^(-a)*primeProduct totientExcess T n) ≤
      (d:ℝ)^(-a)*(dirichletWheelCap a*1.0715) := by
  let P := primeProduct totientExcess T
  let F := J.image (fun n => n/d)
  let f := fun m => coprimePower a m*P m
  have split (n : ℕ) (hn : n ∈ J) : d*(n/d)=n :=
    Nat.mul_div_cancel' ((members n hn).2.1 ▸ Nat.gcd_dvd_left n 210)
  have inj : Set.InjOn (fun n : ℕ => n/d) J := by
    intro n hn m hm eq
    exact (split n hn).symm.trans ((congrArg (d*·) eq).trans (split m hm))
  have inv (m : ℕ) : P (d*m)=P m := by
    apply prod_congr rfl
    intro p hp
    obtain ⟨prime,cop,_,_⟩ := pr p hp
    have no : ¬p ∣ d := fun dvd => (prime.coprime_iff_not_dvd.mp cop) (dvd.trans d210)
    simp [prime.dvd_mul,no]
  have eq (n : ℕ) (hn : n ∈ J) : (n:ℝ)^(-a)*P n = (d:ℝ)^(-a)*f (n/d) := by
    obtain ⟨sq,head,_⟩ := members n hn
    dsimp only [f]
    rw [coprimePower,if_pos (geHeadCoprime sq head)]
    conv_lhs => rw [← split n hn,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),inv]
    ring
  have sub : F ⊆ Icc 1 N := by
    intro m hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    obtain ⟨sq,head,up⟩ := members n hn
    have positive : 0 < d*(n/d) := by rw [split n hn]; exact Nat.pos_of_ne_zero sq.ne_zero
    exact mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left positive,(Nat.div_le_self ..).trans up⟩
  have cap0 : 0 ≤ dirichletWheelCap a :=
    (by simpa using coprimeDirichlet a ha 0 : 0 ≤ dirichletWheelCap a)
  have nonneg (m : ℕ) : 0 ≤ f m := by
    apply mul_nonneg
    · unfold coprimePower; split <;> positivity
    · apply prod_nonneg
      intro p hp
      have vp := (pr p hp).2.2.2
      split <;> linarith
  calc
    _ = (d:ℝ)^(-a)*∑ m ∈ F, f m := by rw [sum_congr rfl eq,← mul_sum,sum_image inj]
    _ ≤ (d:ℝ)^(-a)*weightedPrefix (coprimePower a) totientExcess T N :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub (fun m _ _ => nonneg m))
        (Real.rpow_nonneg (by positivity) _)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by positivity) _)
      apply (dirichletEulerTransfer a T totientExcess _ ha.le cap0 (fun p hp =>
        ⟨(pr p hp).1,(pr p hp).2.1,(pr p hp).2.2.2⟩) (coprimeDirichlet a ha) N).trans
      exact mul_le_mul_of_nonneg_left (meanEulerBound T (fun p hp =>
        ⟨(pr p hp).1,(pr p hp).2.2.1⟩)) cap0

#print axioms geHeadCoprime
#print axioms geClassDirichlet
end
end LegendreP2.Proofs.H28

/-! Fully separated double Dirichlet charge, including the dependence of
the amplitude table on the gcd of ge with 210. -/
namespace LegendreP2.Proofs.H28
open Finset
noncomputable section

def gePairClasses := (((210:ℕ).divisors ×ˢ (210:ℕ).divisors).filter
  (fun t : ℕ × ℕ => t.1.Coprime t.2))

def gePairFactor (a b : ℝ) (F : ℕ → ℝ) :=
  (∑ z ∈ gePairClasses, (z.1:ℝ)^(-a)*(z.2:ℝ)^(-b)*F (z.1*z.2))*
    ((dirichletWheelCap a*1.0715)*(dirichletWheelCap b*1.0715))

theorem gePairDirichlet (J : Finset (ℕ × ℕ)) (T : Finset ℕ) (N : ℕ)
    (a b : ℝ) (F : ℕ → ℝ) (ha : 1 < a) (hb : 1 < b) (f0 : ∀ d, 0 ≤ F d)
    (pr : ∀ p ∈ T, p.Prime ∧ p.Coprime 210 ∧ 7 < p ∧ 0 ≤ totientExcess p)
    (valid : ∀ z ∈ J, Squarefree (z.1*z.2) ∧ z.1 ≤ N ∧ z.2 ≤ N) :
    (∑ z ∈ J, ((z.1:ℝ)^(-a)*primeProduct totientExcess T z.1)*
      ((z.2:ℝ)^(-b)*primeProduct totientExcess T z.2)*F ((z.1*z.2).gcd 210)) ≤
      gePairFactor a b F := by
  let key := fun z : ℕ × ℕ => (z.1.gcd 210,z.2.gcd 210)
  let vals := fun (x : ℝ) (n : ℕ) => (n:ℝ)^(-x)*primeProduct totientExcess T n
  let cell := fun d : ℕ => (Icc 1 N).filter (fun n => Squarefree n ∧ n.gcd 210=d)
  have positive (x : ℝ) (n : ℕ) : 0 ≤ vals x n := by
    apply mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    apply prod_nonneg
    intro p hp
    have := (pr p hp).2.2.2
    split <;> linarith
  have cap0 (x : ℝ) (hx : 1<x) : 0 ≤ dirichletWheelCap x := by simpa using coprimeDirichlet x hx 0
  have image (z : ℕ × ℕ) (hz : z ∈ J) : key z ∈ gePairClasses := by
    have h := Nat.coprime_of_squarefree_mul (valid z hz).1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,by decide⟩,
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,by decide⟩⟩,
      Nat.Coprime.of_dvd_left (Nat.gcd_dvd_left ..) (Nat.Coprime.of_dvd_right (Nat.gcd_dvd_left ..) h)⟩
  have head (z : ℕ × ℕ) (hz : z ∈ J) : (z.1*z.2).gcd 210=(key z).1*(key z).2 := by
    have cop := Nat.coprime_of_squarefree_mul (valid z hz).1
    simpa only [key,Nat.gcd_comm] using Nat.Coprime.gcd_mul 210 cop
  have oneClass (x : ℝ) (hx : 1 < x) (d : ℕ) (hd : d ∣ 210) :
      (∑ n ∈ cell d, vals x n) ≤ (d:ℝ)^(-x)*(dirichletWheelCap x*1.0715) :=
    geClassDirichlet _ T x d N hx hd pr (fun n hn => ⟨(mem_filter.mp hn).2.1,
      (mem_filter.mp hn).2.2,(mem_Icc.mp (mem_filter.mp hn).1).2⟩)
  change (∑ z ∈ J, vals a z.1*vals b z.2*F _) ≤ _
  rw [← sum_fiberwise_of_maps_to image (fun z => vals a z.1*vals b z.2*F ((z.1*z.2).gcd 210))]
  unfold gePairFactor
  rw [sum_mul]
  apply sum_le_sum
  intro c hc
  have sub : J.filter (fun z => key z=c) ⊆ cell c.1 ×ˢ cell c.2 := by
    intro z hz
    obtain ⟨mem,eq⟩ := mem_filter.mp hz
    obtain ⟨sq,gl,el⟩ := valid z mem
    have gs := sq.squarefree_of_dvd (dvd_mul_right z.1 z.2)
    have es := sq.squarefree_of_dvd (dvd_mul_left z.2 z.1)
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero gs.ne_zero,gl⟩,
      gs,congrArg Prod.fst eq⟩,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero es.ne_zero,el⟩,
      es,congrArg Prod.snd eq⟩⟩
  have fixed (z : ℕ × ℕ) (hz : z ∈ J.filter (fun z => key z=c)) :
      vals a z.1*vals b z.2*F ((z.1*z.2).gcd 210) = vals a z.1*vals b z.2*F (c.1*c.2) := by
    rw [head z (mem_filter.mp hz).1,(mem_filter.mp hz).2]
  rw [sum_congr rfl fixed,← sum_mul]
  have bounds := mem_product.mp (mem_filter.mp hc).1
  have outer := oneClass a ha c.1 (Nat.dvd_of_mem_divisors bounds.1)
  have inner := oneClass b hb c.2 (Nat.dvd_of_mem_divisors bounds.2)
  have multiply := mul_le_mul outer inner (sum_nonneg (fun _ _ => positive b _))
    (mul_nonneg (Real.rpow_nonneg (by positivity) _) (mul_nonneg (cap0 a ha) (by norm_num)))
  have inc := sum_le_sum_of_subset_of_nonneg (f:=fun z : ℕ × ℕ => vals a z.1*vals b z.2) sub
    (fun z _ _ => mul_nonneg (positive _ _) (positive _ _))
  rw [sum_product] at inc
  simp only [← mul_sum,← sum_mul] at inc
  exact (mul_le_mul_of_nonneg_right (inc.trans multiply) (f0 _)).trans_eq (by ring)

#print axioms gePairDirichlet
end
end LegendreP2.Proofs.H28
