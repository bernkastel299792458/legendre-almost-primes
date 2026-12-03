import LegendreP2.Proofs.G28.Spectrum
import LegendreP2.Proofs.G17.B1
import Mathlib.NumberTheory.Harmonic.Bounds

namespace PrimeAlternative.PhysicalAC
open LegendreP2.Skeleton LegendreP2.Proofs G28 Real Finset
noncomputable section

def part {ι : Type*} (a : HardSignal ι) (p : ι → Prop) [DecidablePred p] : HardSignal ι :=
  ⟨a.support.filter p,a.weight,a.modulus⟩

def mass {ι : Type*} (a : HardSignal ι) : ℝ := ∑ i ∈ a.support, |a.weight i|

private theorem price {k K : ℕ} (hk : k ∈ Icc 1 K) :
    0 ≤ vaalerW (k/(K+1:ℝ))/(Real.pi*k) ∧ vaalerW (k/(K+1:ℝ))/(Real.pi*k) ≤ (k:ℝ)⁻¹ ∧
    0 ≤ (1-k/(K+1:ℝ))/(K+1:ℝ) ∧ (1-k/(K+1:ℝ))/(K+1:ℝ) ≤ (K+1:ℝ)⁻¹ := by
  obtain ⟨lo,hi⟩ := mem_Icc.mp hk
  have kp : 0 < (k:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt lo)
  have kl : (k:ℝ) < K+1 := by exact_mod_cast (Nat.lt_succ_of_le hi)
  have pos : 0 < (K+1:ℝ) := by positivity
  have z : k/(K+1:ℝ) ∈ Set.Ioo (0:ℝ) 1 := ⟨div_pos kp pos,(div_lt_one pos).mpr kl⟩
  have w := G17.vaalerBound.1 _ z
  refine ⟨div_nonneg w.1 (mul_nonneg Real.pi_pos.le kp.le), ?_, by exact div_nonneg (sub_nonneg.mpr z.2.le) pos.le, ?_⟩
  · rw [← one_div]
    exact div_le_div₀ (by norm_num) w.2 kp
      (by nlinarith only [mul_le_mul_of_nonneg_right Real.pi_gt_three.le kp.le,kp])
  · rw [← one_div]
    exact div_le_div_of_nonneg_right (by linarith only [z.1]) pos.le

private theorem transformBound {ι : Type*} (a : HardSignal ι) (w : ι → ℝ) (x : ℝ) (k : ℕ) :
    ‖a.transform w x k‖ ≤ ∑ i ∈ a.support, |w i| := by
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact le_of_eq (by rw [show ‖fourierE (k*(x/a.modulus i))‖ = 1 from Complex.norm_exp_ofReal_mul_I _,mul_one])

theorem ac_mass {ι : Type*} (a : HardSignal ι) (x h : ℝ) (K : ℕ) :
    a.ac x h K ≤ 2*(2+log K)*mass a := by
  let J := (K+1:ℝ)
  let A := mass a
  have ap : 0 ≤ A := sum_nonneg fun _ _ => abs_nonneg _
  have one (y : ℝ) (k : ℕ) : ‖a.transform a.weight y k‖ ≤ A := transformBound .. 
  have two (y : ℝ) (k : ℕ) : ‖a.transform (fun i => |a.weight i|) y k‖ ≤ A := by
    simpa only [A,mass,abs_abs] using transformBound a (fun i => |a.weight i|) y k
  have each (k : ℕ) (hk : k ∈ Icc 1 K) := price hk
  have harmonic_bound : (∑ k ∈ Icc 1 K, (k:ℝ)⁻¹) ≤ 1+log K := by
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log K
  have ave : (∑ _k ∈ Icc 1 K, J⁻¹) ≤ 1 := by
    simp only [sum_const, Nat.card_Icc,add_tsub_cancel_right,nsmul_eq_mul]
    change (K:ℝ)*(K+1:ℝ)⁻¹ ≤ 1
    rw [← div_eq_mul_inv]
    apply (div_le_one (by positivity)).mpr
    linarith
  calc
    a.ac x h K ≤ ∑ k ∈ Icc 1 K, ((k:ℝ)⁻¹ + J⁻¹)*(2*A) := by
      apply sum_le_sum
      intro k hk
      obtain ⟨v0,v,f0,f⟩ := each k hk
      have sz := (norm_sub_le _ _).trans (add_le_add (one x k) (one (x+h) k))
      have az := add_le_add (two x k) (two (x+h) k)
      rw [two_mul,add_mul]
      exact add_le_add (mul_le_mul v sz (norm_nonneg _) (by positivity))
        (mul_le_mul f az (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by dsimp [J]; positivity))
    _ = ((∑ k ∈ Icc 1 K,(k:ℝ)⁻¹)+(∑ _k ∈ Icc 1 K,J⁻¹))*(2*A) := by
      rw [← sum_add_distrib, sum_mul]
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right (add_le_add harmonic_bound ave) ap]

private theorem transform_split {ι : Type*} (a : HardSignal ι) (p : ι → Prop) [DecidablePred p]
    (w : ι → ℝ) (y : ℝ) (k : ℕ) :
    a.transform w y k = (part a p).transform w y k + (part a (fun i => ¬p i)).transform w y k := by
  unfold HardSignal.transform part
  exact (sum_filter_add_sum_filter_not ..).symm

theorem ac_split {ι : Type*} (a : HardSignal ι) (p : ι → Prop) [DecidablePred p] (x h : ℝ) (K : ℕ) :
    a.ac x h K ≤ (part a p).ac x h K + (part a (fun i => ¬p i)).ac x h K := by
  unfold HardSignal.ac
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro k hk
  obtain ⟨v0,_,f0,_⟩ := price hk
  let c := part a p
  let d := part a (fun i => ¬p i)
  let w := a.weight
  let u := fun i => |w i|
  have tv (z : ℝ) : a.transform w z k = c.transform w z k+d.transform w z k := transform_split ..
  have tu (z : ℝ) : ‖a.transform u z k‖ ≤ ‖c.transform u z k‖+‖d.transform u z k‖ :=
    (transform_split a p u z k ▸ norm_add_le _ _)
  have diff : ‖a.transform w x k-a.transform w (x+h) k‖ ≤
      ‖c.transform w x k-c.transform w (x+h) k‖+‖d.transform w x k-d.transform w (x+h) k‖ := by
    rw [tv,tv,show c.transform w x k+d.transform w x k-(c.transform w (x+h) k+d.transform w (x+h) k) =
      (c.transform w x k-c.transform w (x+h) k)+(d.transform w x k-d.transform w (x+h) k) by abel]
    exact norm_add_le _ _
  change _ ≤ _ 
  dsimp only [part,c,d,w,u] at diff tu ⊢
  linarith only [mul_le_mul_of_nonneg_left diff v0,
    mul_le_mul_of_nonneg_left (add_le_add (tu x) (tu (x+h))) f0]

#print axioms ac_mass
#print axioms ac_split
end
end PrimeAlternative.PhysicalAC

