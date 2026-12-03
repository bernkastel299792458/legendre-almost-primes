import LegendreP2.Proofs.H28.FreqGEDirichlet
import LegendreP2.Proofs.H28.FreqRayMoments

/-! The 210-coprime Dirichlet series at every exponent > 1, bounded by
its first 210 integers and an integral for subsequent blocks of 210. -/
namespace LegendreP2.Proofs.H28
open Finset
noncomputable section

def dirichletWheelCap (a : ℝ) :=
  (∑ n ∈ Icc 1 210, coprimePower a n) + 48*(210:ℝ)^(-a)*(1+1/(a-1))

private theorem wheelCard (T : Finset ℕ) (k : ℕ) (cop : ∀ n ∈ T, n.Coprime 210) :
    (T.filter (fun n => n/210=k)).card ≤ 48 := by
  let res := (range 210).filter (Nat.Coprime 210)
  have size : res.card=48 := by decide
  rw [← size]
  apply card_le_card_of_injOn (fun n => n%210)
  · intro n hn
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩
    change Nat.gcd 210 (n%210)=1
    rw [Nat.gcd_comm,← Nat.gcd_rec]
    exact (cop n (mem_filter.mp hn).1).symm
  · intro n hn m hm eq
    have same := (mem_filter.mp hn).2.trans (mem_filter.mp hm).2.symm
    change n%210=m%210 at eq
    omega

private theorem powerAll (a : ℝ) (ha : 1 < a) (N : ℕ) :
    (∑ n ∈ Icc 1 N, (n:ℝ)^(-a)) ≤ 1+1/(a-1) := by
  have pos : 0 < a-1 := sub_pos.mpr ha
  cases N with
  | zero => simp; positivity
  | succ N =>
    have h := boundedPowerSum (N+1) (by omega) (-a) (by linarith) (by linarith)
    apply h.trans
    rw [show -a+1 = -(a-1) by ring,div_neg,← neg_div,neg_sub]
    gcongr
    exact sub_le_self _ (by positivity)

theorem coprimeDirichlet (a : ℝ) (ha : 1 < a) (N : ℕ) :
    (∑ n ∈ Icc 1 N, coprimePower a n) ≤ dirichletWheelCap a := by
  let T := (Icc 1 N).filter (fun n : ℕ => 210 < n ∧ n.Coprime 210)
  let D := (48:ℝ)*210^(-a)
  have D0 : 0 ≤ D := by dsimp [D]; positivity
  have subset : (Icc 1 N).filter (fun n : ℕ => n ≤ 210) ⊆ Icc 1 210 := by
    intro n hn
    exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hn).1).1,(mem_filter.mp hn).2⟩
  have tail : (∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ¬ n ≤ 210), coprimePower a n) =
      ∑ n ∈ T, (n:ℝ)^(-a) := by
    unfold coprimePower
    simp only [← sum_filter,filter_filter,T,not_le]
  have index (n : ℕ) (hn : n ∈ T) : n/210 ∈ Icc 1 N := by
    obtain ⟨bounds,pos,_⟩ := mem_filter.mp hn
    exact mem_Icc.mpr ⟨by omega,(Nat.div_le_self ..).trans (mem_Icc.mp bounds).2⟩
  have one (k : ℕ) (hk : k ∈ Icc 1 N) :
      (∑ n ∈ T.filter (fun n => n/210=k), (n:ℝ)^(-a)) ≤ D*(k:ℝ)^(-a) := by
    let F := T.filter (fun n => n/210=k)
    have kp : (0:ℝ)<k := by exact_mod_cast (mem_Icc.mp hk).1
    calc
      _ ≤ ∑ _n ∈ F, (210*(k:ℝ))^(-a) := by
        apply sum_le_sum
        intro n hn
        apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
        have eq := (mem_filter.mp hn).2
        exact_mod_cast (show 210*k ≤ n by omega)
      _ = (F.card:ℝ)*(210*(k:ℝ))^(-a) := by simp
      _ ≤ 48*(210*(k:ℝ))^(-a) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast wheelCard T k (fun n hn => (mem_filter.mp hn).2.2)) (by positivity)
      _ = _ := by rw [Real.mul_rpow (by norm_num) kp.le]; dsimp [D]; ring
  rw [← sum_filter_add_sum_filter_not (Icc 1 N) (fun n : ℕ => n ≤ 210) (coprimePower a),tail]
  apply add_le_add (sum_le_sum_of_subset_of_nonneg subset (fun n _ _ => by
    unfold coprimePower; split <;> positivity))
  rw [← sum_fiberwise_of_maps_to index (fun n : ℕ => (n:ℝ)^(-a))]
  apply (sum_le_sum one).trans
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (powerAll a ha N) D0

#print axioms coprimeDirichlet
end
end LegendreP2.Proofs.H28
