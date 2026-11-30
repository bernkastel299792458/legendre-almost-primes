import LegendreP2.Skeleton.Oscillation
import LegendreP2.Vaaler.Coefficients

/-! S7 FOURIER_PROOF §1. All frozen root truncations are even. Pair
k and K+1-k to eliminate all evaluations of cotangent from the three
aggregated Vaaler moments. -/

namespace LegendreP2.Proofs.G27
open LegendreP2.Skeleton Finset

theorem vaalerHalfMoment (m : ℕ) (v : ℕ → ℝ) (hdec : AntitoneOn v (Icc 1 (2*m) : Finset ℕ)) :
    (∑ k ∈ Icc 1 (2*m), vaalerW ((k:ℝ)/((2*m:ℕ)+1:ℝ))*v k) ≤
      ∑ k ∈ Icc 1 m, v k := by
  classical
  let P := Icc 1 m
  let K := 2*m
  let rev (k : ℕ) := K+1-k
  let J : ℝ := (K:ℝ)+1
  have hK : K = 2*m := rfl
  have hJ : 0 < J := by dsimp [J]; positivity
  have pair {k} (hk : k ∈ P) : k ≤ rev k ∧ rev k ≤ K ∧ m < rev k := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp hk
    dsimp only [rev,K] at *
    omega
  have hu : Icc 1 K = P ∪ P.image rev := by
    ext k
    simp only [mem_union,mem_image,mem_Icc,P]
    constructor
    · rintro ⟨hl,hr⟩
      by_cases hk : k ≤ m
      · exact Or.inl ⟨hl,hk⟩
      · exact Or.inr ⟨rev k, by dsimp only [rev,K] at *; omega,
          by dsimp only [rev,K] at *; omega⟩
    · rintro (⟨hl,hr⟩ | ⟨i,hi,rfl⟩)
      · exact ⟨hl,by omega⟩
      · have h := pair (mem_Icc.mpr hi)
        omega
  have hd : Disjoint P (P.image rev) := by
    refine disjoint_left.mpr fun k hk hkr => ?_
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hkr
    exact (not_lt_of_ge (mem_Icc.mp hk).2) (pair hi).2.2
  have hinj : Set.InjOn rev P := by
    intro k hk l hl he
    obtain ⟨_,hk'⟩ := mem_Icc.mp hk
    obtain ⟨_,hl'⟩ := mem_Icc.mp hl
    dsimp [rev,K] at he
    omega
  change (∑ k ∈ Icc 1 K, vaalerW (k/J)*v k) ≤ ∑ k ∈ P,v k
  rw [hu,sum_union hd,sum_image hinj,← sum_add_distrib]
  apply sum_le_sum
  intro k hk
  have hl := (mem_Icc.mp hk).1
  have hr := (mem_Icc.mp hk).2
  obtain ⟨hkr,hrK,hmr⟩ := pair hk
  have hkv : v (rev k) ≤ v k :=
    hdec (mem_Icc.mpr ⟨hl,by omega⟩) (mem_Icc.mpr ⟨by omega,by omega⟩) hkr
  have hs : (rev k:ℝ)/J = 1-(k:ℝ)/J := by
    simp only [rev, Nat.cast_sub (show k ≤ K+1 by omega),Nat.cast_add,Nat.cast_one,J]
    field_simp
    <;> ring
  have weightEq (x : ℝ) : vaalerW x = LegendreP2.Vaaler.weight x := add_comm _ _
  rw [hs,weightEq,weightEq,LegendreP2.Vaaler.weight_reflect]
  have hlo : 0 < (k:ℝ) := by exact_mod_cast hl
  have hhi : (k:ℝ) < J := by dsimp [J]; exact_mod_cast (show k < K+1 by omega)
  have hw := (LegendreP2.Vaaler.weight_bounds (div_pos hlo hJ) ((div_lt_one hJ).mpr hhi)).2
  linarith only [mul_le_mul_of_nonneg_left hkv (sub_nonneg.mpr hw)]

end LegendreP2.Proofs.G27
