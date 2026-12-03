import LegendreP2.Proofs.G18.OddHarmonic
import LegendreP2.Proofs.H28.ACBoxes

/-! S7 FOURIER_PROOF §3. Keep the actual square mass on the inner
axis in the harmonic pair term of the spacing estimate. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton Finset
noncomputable section

theorem harmonicCorrelation (J : Finset ℕ) (b : ℕ → ℝ) (H : ℝ)
    (rows : ∀ v ∈ J, (∑ w ∈ J, 1/|(v:ℝ)-w|) ≤ H) :
    (∑ v ∈ J, ∑ w ∈ J, |b v| * |b w| * (1/|(v:ℝ)-w|)) ≤
      (∑ v ∈ J, |b v|^2)*H := by
  let D := fun v w : ℕ => 1/|(v:ℝ)-w|
  have swap : (∑ v ∈ J, ∑ w ∈ J, |b w|^2*D v w) =
      ∑ v ∈ J, ∑ w ∈ J, |b v|^2*D v w := by
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro w _
    simp only [D,abs_sub_comm (w:ℝ) (v:ℝ)]
  have one : (∑ v ∈ J, ∑ w ∈ J, |b v|^2*D v w) ≤ (∑ v ∈ J, |b v|^2)*H := by
    rw [sum_mul]
    apply sum_le_sum
    intro v hv
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (rows v hv) (sq_nonneg _)
  have localPair (v w : ℕ) :
      2*(|b v| * |b w| * D v w) ≤ |b v|^2*D v w + |b w|^2*D v w := by
    have d : 0 ≤ D v w := by dsimp [D]; positivity
    have a := mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg (|b v| - |b w|)] :
      2*(|b v| * |b w|) ≤ |b v|^2+|b w|^2) d
    linarith only [a]
  have price := sum_le_sum (s := J) (fun v _ => sum_le_sum (s := J) (fun w _ => localPair v w))
  simp only [← mul_sum,sum_add_distrib,swap] at price
  simp only [← mul_sum] at one
  change (∑ v ∈ J, ∑ w ∈ J, |b v| * |b w| * D v w) ≤ _
  linarith only [price,one]

theorem fullRowHarmonic (V : ℝ) (hV : 1 ≤ V) (J : Finset ℕ)
    (inBox : ∀ w ∈ J, V/2 < (w:ℝ) ∧ (w:ℝ) ≤ V) (v : ℕ) (hv : v ∈ J) :
    (∑ w ∈ J, 1/|(v:ℝ)-w|) ≤ 2*(1+Real.log (2*V+2)) := by
  let f := fun w : ℕ => 2*w+1
  have included : J.image f ⊆ oddAxis (2*V+2) := by
    intro n hn
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hn
    have both := inBox w hw
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,⟨w,rfl⟩⟩
    · apply (Nat.floor_lt (by linarith : 0 ≤ (2*V+2)/2)).mpr
      dsimp [f]; push_cast; linarith
    · apply Nat.le_floor
      dsimp [f]; push_cast; linarith
  have h := G18.oddRowHarmonic (by linarith : 2 ≤ 2*V+2) included (mem_image_of_mem f hv)
  rw [sum_image (by intro i _ j _ e; dsimp [f] at e; omega)] at h
  calc
    _ = 2*∑ w ∈ J, 1/|((f v:ℕ):ℝ)-(f w:ℕ)| := by
      rw [mul_sum]
      apply sum_congr rfl
      intro w _
      dsimp [f]; push_cast
      rw [show 2*(v:ℝ)+1-(2*(w:ℝ)+1)=2*((v:ℝ)-w) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)

#print axioms harmonicCorrelation
#print axioms fullRowHarmonic
end
end LegendreP2.Proofs.H28
